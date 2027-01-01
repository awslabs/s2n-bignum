// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// ChaCha20 encryption of four 64-byte blocks, out := in XOR keystream
// Inputs in[256], key[8], counter[4]; output out[256]
//
// XORs the input with four consecutive blocks of the ChaCha20 keystream of
// RFC 8439 and writes the result to the output. key[i] is the i-th
// little-endian 32-bit word of the 32-byte key. counter[0] is the block
// counter of the first block and counter[1..3] is the nonce, read the same
// way. The four blocks use the block counters counter[0],
// counter[0] + 1, counter[0] + 2 and counter[0] + 3 modulo 2^32. Encryption
// and decryption are the same operation. The output may be the same buffer
// as the input but may not otherwise overlap it.
//
// extern void chacha20_4block_xor(uint8_t out[static 256],
//                                 const uint8_t in[static 256],
//                                 const uint32_t key[static 8],
//                                 const uint32_t counter[static 4]);
//
// Standard ARM ABI: X0 = out, X1 = in, X2 = key, X3 = counter
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(chacha20_4block_xor)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(chacha20_4block_xor)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(chacha20_4block_xor)
        .text
        .balign 4

// The four blocks are computed side by side: vector register v16+i holds
// word i of the state of all four blocks, with block j in lane j. Then a
// double round is the same column and diagonal quarter rounds as for one
// block, on whole vectors. Rotations by 16 use rev32 on halfwords, by 8 a
// tbl byte permutation (index vector in v4), and by 12 and 7 a shift and a
// shift-insert from a temporary. Only v0-v7 and v16-v31 are used, so no
// vector register needs saving. At the end the input state is added back,
// each group of four state vectors is transposed into four 16-byte rows, one
// per block, and those are XORed with the input.

S2N_BN_SYMBOL(chacha20_4block_xor):
        CFI_START

// Load the key into w4-w11 and the counter and nonce into w12-w15

        ldp     w4, w5, [x2]
        ldp     w6, w7, [x2, #8]
        ldp     w8, w9, [x2, #16]
        ldp     w10, w11, [x2, #24]
        ldp     w12, w13, [x3]
        ldp     w14, w15, [x3, #8]

// v4 = the tbl indices for a rotation left by 8 in each 32-bit lane,
// v7 = the lane numbers [0,1,2,3] to add to the block counter

        movz    x3, #0x3
        movk    x3, #0x201, lsl #16
        movk    x3, #0x407, lsl #32
        movk    x3, #0x605, lsl #48
        fmov    d4, x3
        movz    x3, #0x80b
        movk    x3, #0xa09, lsl #16
        movk    x3, #0xc0f, lsl #32
        movk    x3, #0xe0d, lsl #48
        mov     v4.d[1], x3
        movz    x3, #0x0
        movk    x3, #0x1, lsl #32
        fmov    d7, x3
        movz    x3, #0x2
        movk    x3, #0x3, lsl #32
        mov     v7.d[1], x3

// Initial state: constants, key, block counters and nonce

        movz    w16, #0x7865
        movk    w16, #0x6170, lsl #16
        movz    w17, #0x646e
        movk    w17, #0x3320, lsl #16
        dup     v16.4s, w16
        dup     v17.4s, w17
        movz    w16, #0x2d32
        movk    w16, #0x7962, lsl #16
        movz    w17, #0x6574
        movk    w17, #0x6b20, lsl #16
        dup     v18.4s, w16
        dup     v19.4s, w17
        dup     v20.4s, w4
        dup     v21.4s, w5
        dup     v22.4s, w6
        dup     v23.4s, w7
        dup     v24.4s, w8
        dup     v25.4s, w9
        dup     v26.4s, w10
        dup     v27.4s, w11
        dup     v28.4s, w12
        add     v28.4s, v28.4s, v7.4s
        dup     v29.4s, w13
        dup     v30.4s, w14
        dup     v31.4s, w15

// Ten double rounds

        mov     x2, #10
Lchacha20_4block_xor_loop:

// Column round

        add     v16.4s, v16.4s, v20.4s
        add     v17.4s, v17.4s, v21.4s
        add     v18.4s, v18.4s, v22.4s
        add     v19.4s, v19.4s, v23.4s
        eor     v28.16b, v16.16b, v28.16b
        eor     v29.16b, v17.16b, v29.16b
        eor     v30.16b, v18.16b, v30.16b
        eor     v31.16b, v19.16b, v31.16b
        rev32   v28.8h, v28.8h
        rev32   v29.8h, v29.8h
        rev32   v30.8h, v30.8h
        rev32   v31.8h, v31.8h
        add     v24.4s, v24.4s, v28.4s
        add     v25.4s, v25.4s, v29.4s
        add     v26.4s, v26.4s, v30.4s
        add     v27.4s, v27.4s, v31.4s
        eor     v0.16b, v24.16b, v20.16b
        eor     v1.16b, v25.16b, v21.16b
        eor     v2.16b, v26.16b, v22.16b
        eor     v3.16b, v27.16b, v23.16b
        ushr    v20.4s, v0.4s, #20
        ushr    v21.4s, v1.4s, #20
        ushr    v22.4s, v2.4s, #20
        ushr    v23.4s, v3.4s, #20
        sli     v20.4s, v0.4s, #12
        sli     v21.4s, v1.4s, #12
        sli     v22.4s, v2.4s, #12
        sli     v23.4s, v3.4s, #12
        add     v16.4s, v16.4s, v20.4s
        add     v17.4s, v17.4s, v21.4s
        add     v18.4s, v18.4s, v22.4s
        add     v19.4s, v19.4s, v23.4s
        eor     v28.16b, v16.16b, v28.16b
        eor     v29.16b, v17.16b, v29.16b
        eor     v30.16b, v18.16b, v30.16b
        eor     v31.16b, v19.16b, v31.16b
        tbl     v28.16b, {v28.16b}, v4.16b
        tbl     v29.16b, {v29.16b}, v4.16b
        tbl     v30.16b, {v30.16b}, v4.16b
        tbl     v31.16b, {v31.16b}, v4.16b
        add     v24.4s, v24.4s, v28.4s
        add     v25.4s, v25.4s, v29.4s
        add     v26.4s, v26.4s, v30.4s
        add     v27.4s, v27.4s, v31.4s
        eor     v0.16b, v24.16b, v20.16b
        eor     v1.16b, v25.16b, v21.16b
        eor     v2.16b, v26.16b, v22.16b
        eor     v3.16b, v27.16b, v23.16b
        ushr    v20.4s, v0.4s, #25
        ushr    v21.4s, v1.4s, #25
        ushr    v22.4s, v2.4s, #25
        ushr    v23.4s, v3.4s, #25
        sli     v20.4s, v0.4s, #7
        sli     v21.4s, v1.4s, #7
        sli     v22.4s, v2.4s, #7
        sli     v23.4s, v3.4s, #7

// Diagonal round

        add     v16.4s, v16.4s, v21.4s
        add     v17.4s, v17.4s, v22.4s
        add     v18.4s, v18.4s, v23.4s
        add     v19.4s, v19.4s, v20.4s
        eor     v31.16b, v16.16b, v31.16b
        eor     v28.16b, v17.16b, v28.16b
        eor     v29.16b, v18.16b, v29.16b
        eor     v30.16b, v19.16b, v30.16b
        rev32   v31.8h, v31.8h
        rev32   v28.8h, v28.8h
        rev32   v29.8h, v29.8h
        rev32   v30.8h, v30.8h
        add     v26.4s, v26.4s, v31.4s
        add     v27.4s, v27.4s, v28.4s
        add     v24.4s, v24.4s, v29.4s
        add     v25.4s, v25.4s, v30.4s
        eor     v0.16b, v26.16b, v21.16b
        eor     v1.16b, v27.16b, v22.16b
        eor     v2.16b, v24.16b, v23.16b
        eor     v3.16b, v25.16b, v20.16b
        ushr    v21.4s, v0.4s, #20
        ushr    v22.4s, v1.4s, #20
        ushr    v23.4s, v2.4s, #20
        ushr    v20.4s, v3.4s, #20
        sli     v21.4s, v0.4s, #12
        sli     v22.4s, v1.4s, #12
        sli     v23.4s, v2.4s, #12
        sli     v20.4s, v3.4s, #12
        add     v16.4s, v16.4s, v21.4s
        add     v17.4s, v17.4s, v22.4s
        add     v18.4s, v18.4s, v23.4s
        add     v19.4s, v19.4s, v20.4s
        eor     v31.16b, v16.16b, v31.16b
        eor     v28.16b, v17.16b, v28.16b
        eor     v29.16b, v18.16b, v29.16b
        eor     v30.16b, v19.16b, v30.16b
        tbl     v31.16b, {v31.16b}, v4.16b
        tbl     v28.16b, {v28.16b}, v4.16b
        tbl     v29.16b, {v29.16b}, v4.16b
        tbl     v30.16b, {v30.16b}, v4.16b
        add     v26.4s, v26.4s, v31.4s
        add     v27.4s, v27.4s, v28.4s
        add     v24.4s, v24.4s, v29.4s
        add     v25.4s, v25.4s, v30.4s
        eor     v0.16b, v26.16b, v21.16b
        eor     v1.16b, v27.16b, v22.16b
        eor     v2.16b, v24.16b, v23.16b
        eor     v3.16b, v25.16b, v20.16b
        ushr    v21.4s, v0.4s, #25
        ushr    v22.4s, v1.4s, #25
        ushr    v23.4s, v2.4s, #25
        ushr    v20.4s, v3.4s, #25
        sli     v21.4s, v0.4s, #7
        sli     v22.4s, v1.4s, #7
        sli     v23.4s, v2.4s, #7
        sli     v20.4s, v3.4s, #7

        subs    x2, x2, #1
        bne     Lchacha20_4block_xor_loop

// Add the input state

        movz    w16, #0x7865
        movk    w16, #0x6170, lsl #16
        movz    w17, #0x646e
        movk    w17, #0x3320, lsl #16
        dup     v5.4s, w16
        add     v16.4s, v16.4s, v5.4s
        dup     v6.4s, w17
        add     v17.4s, v17.4s, v6.4s
        movz    w16, #0x2d32
        movk    w16, #0x7962, lsl #16
        movz    w17, #0x6574
        movk    w17, #0x6b20, lsl #16
        dup     v5.4s, w16
        add     v18.4s, v18.4s, v5.4s
        dup     v6.4s, w17
        add     v19.4s, v19.4s, v6.4s
        dup     v5.4s, w4
        add     v20.4s, v20.4s, v5.4s
        dup     v6.4s, w5
        add     v21.4s, v21.4s, v6.4s
        dup     v5.4s, w6
        add     v22.4s, v22.4s, v5.4s
        dup     v6.4s, w7
        add     v23.4s, v23.4s, v6.4s
        dup     v5.4s, w8
        add     v24.4s, v24.4s, v5.4s
        dup     v6.4s, w9
        add     v25.4s, v25.4s, v6.4s
        dup     v5.4s, w10
        add     v26.4s, v26.4s, v5.4s
        dup     v6.4s, w11
        add     v27.4s, v27.4s, v6.4s
        dup     v5.4s, w12
        add     v5.4s, v5.4s, v7.4s
        add     v28.4s, v28.4s, v5.4s
        dup     v6.4s, w13
        add     v29.4s, v29.4s, v6.4s
        dup     v5.4s, w14
        add     v30.4s, v30.4s, v5.4s
        dup     v6.4s, w15
        add     v31.4s, v31.4s, v6.4s

// Words 0-3: transpose to one row per block, XOR and store

        trn1    v0.4s, v16.4s, v17.4s
        trn2    v1.4s, v16.4s, v17.4s
        trn1    v2.4s, v18.4s, v19.4s
        trn2    v3.4s, v18.4s, v19.4s
        trn1    v4.2d, v0.2d, v2.2d
        trn1    v5.2d, v1.2d, v3.2d
        trn2    v6.2d, v0.2d, v2.2d
        trn2    v7.2d, v1.2d, v3.2d
        ldr     q0, [x1, #0]
        ldr     q1, [x1, #64]
        ldr     q2, [x1, #128]
        ldr     q3, [x1, #192]
        eor     v4.16b, v4.16b, v0.16b
        eor     v5.16b, v5.16b, v1.16b
        eor     v6.16b, v6.16b, v2.16b
        eor     v7.16b, v7.16b, v3.16b
        str     q4, [x0, #0]
        str     q5, [x0, #64]
        str     q6, [x0, #128]
        str     q7, [x0, #192]

// Words 4-7: transpose to one row per block, XOR and store

        trn1    v0.4s, v20.4s, v21.4s
        trn2    v1.4s, v20.4s, v21.4s
        trn1    v2.4s, v22.4s, v23.4s
        trn2    v3.4s, v22.4s, v23.4s
        trn1    v4.2d, v0.2d, v2.2d
        trn1    v5.2d, v1.2d, v3.2d
        trn2    v6.2d, v0.2d, v2.2d
        trn2    v7.2d, v1.2d, v3.2d
        ldr     q0, [x1, #16]
        ldr     q1, [x1, #80]
        ldr     q2, [x1, #144]
        ldr     q3, [x1, #208]
        eor     v4.16b, v4.16b, v0.16b
        eor     v5.16b, v5.16b, v1.16b
        eor     v6.16b, v6.16b, v2.16b
        eor     v7.16b, v7.16b, v3.16b
        str     q4, [x0, #16]
        str     q5, [x0, #80]
        str     q6, [x0, #144]
        str     q7, [x0, #208]

// Words 8-11: transpose to one row per block, XOR and store

        trn1    v0.4s, v24.4s, v25.4s
        trn2    v1.4s, v24.4s, v25.4s
        trn1    v2.4s, v26.4s, v27.4s
        trn2    v3.4s, v26.4s, v27.4s
        trn1    v4.2d, v0.2d, v2.2d
        trn1    v5.2d, v1.2d, v3.2d
        trn2    v6.2d, v0.2d, v2.2d
        trn2    v7.2d, v1.2d, v3.2d
        ldr     q0, [x1, #32]
        ldr     q1, [x1, #96]
        ldr     q2, [x1, #160]
        ldr     q3, [x1, #224]
        eor     v4.16b, v4.16b, v0.16b
        eor     v5.16b, v5.16b, v1.16b
        eor     v6.16b, v6.16b, v2.16b
        eor     v7.16b, v7.16b, v3.16b
        str     q4, [x0, #32]
        str     q5, [x0, #96]
        str     q6, [x0, #160]
        str     q7, [x0, #224]

// Words 12-15: transpose to one row per block, XOR and store

        trn1    v0.4s, v28.4s, v29.4s
        trn2    v1.4s, v28.4s, v29.4s
        trn1    v2.4s, v30.4s, v31.4s
        trn2    v3.4s, v30.4s, v31.4s
        trn1    v4.2d, v0.2d, v2.2d
        trn1    v5.2d, v1.2d, v3.2d
        trn2    v6.2d, v0.2d, v2.2d
        trn2    v7.2d, v1.2d, v3.2d
        ldr     q0, [x1, #48]
        ldr     q1, [x1, #112]
        ldr     q2, [x1, #176]
        ldr     q3, [x1, #240]
        eor     v4.16b, v4.16b, v0.16b
        eor     v5.16b, v5.16b, v1.16b
        eor     v6.16b, v6.16b, v2.16b
        eor     v7.16b, v7.16b, v3.16b
        str     q4, [x0, #48]
        str     q5, [x0, #112]
        str     q6, [x0, #176]
        str     q7, [x0, #240]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(chacha20_4block_xor)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
