// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// ChaCha20 encryption of four blocks stitched with Poly1305 of 16 blocks
// Inputs in[256], key[8], counter[4], st[5], hm[256]; output out[256], st[3]
//
// Does the work of chacha20_4block_xor(out, in, key, counter) followed by
// poly1305_blocks(st, hm, 16), interleaving the two so that the vector and
// scalar units run together. Thus out := in XOR the ChaCha20 keystream of
// RFC 8439 for block counters counter[0], ..., counter[0] + 3 modulo 2^32, and
// the Poly1305 accumulator h in st[0..2] absorbs the 16 16-byte blocks of hm
// using the clamped key r in st[3..4], with st[2] < 8 required on input and
// holding on output, as for poly1305_blocks. All of hm is read before any of
// out is written, so hm may be any readable buffer, including in or out. For
// decryption hm is the ciphertext in; for encryption it can be the output of
// the previous call. The output may be the same buffer as the input but may
// not otherwise overlap it.
//
// extern void chacha20_poly1305_4block_xor_hash(uint8_t out[static 256],
//                                               const uint8_t in[static 256],
//                                               const uint32_t key[static 8],
//                                               const uint32_t counter[static 4],
//                                               uint64_t st[static 5],
//                                               const uint8_t hm[static 256]);
//
// Standard ARM ABI: X0 = out, X1 = in, X2 = key, X3 = counter, X4 = st,
//                   X5 = hm
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(chacha20_poly1305_4block_xor_hash)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(chacha20_poly1305_4block_xor_hash)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(chacha20_poly1305_4block_xor_hash)
        .text
        .balign 4

#define st x4
#define m x5
#define h0 x6
#define h1 x7
#define h2 x8
#define r0 x9
#define r1 x10
#define s1 x11
#define one x12
#define d0 x13
#define d1 x14
#define d2 x15
#define t0 x16
#define t1 x17

// The ChaCha20 part is as in chacha20_4block_xor, with the four states side
// by side in v16-v31, except that the key and counter words are reloaded
// from memory when they are added back at the end, so that x6-x17 are free
// for Poly1305, and x19-x21 serve as temporaries and the loop counter. The
// Poly1305 blocks are as in poly1305_blocks: three during the setup, one in
// each double round and three while the input state is added back.

S2N_BN_SYMBOL(chacha20_poly1305_4block_xor_hash):
        CFI_START

// Save the callee-saved registers used as ChaCha20 temporaries

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)

// Load the Poly1305 accumulator and key, s1 = 5 * r1 / 4

        ldp     h0, h1, [st]
        ldr     h2, [st, #16]
        ldp     r0, r1, [st, #24]
        add     s1, r1, r1, lsr #2
        mov     one, #1

// v4 = the tbl indices for a rotation left by 8 in each 32-bit lane,
// v7 = the lane numbers [0,1,2,3] to add to the block counter

        movz    x19, #0x3
        movk    x19, #0x201, lsl #16
        movk    x19, #0x407, lsl #32
        movk    x19, #0x605, lsl #48
        fmov    d4, x19
        movz    x19, #0x80b
        movk    x19, #0xa09, lsl #16
        movk    x19, #0xc0f, lsl #32
        movk    x19, #0xe0d, lsl #48
        mov     v4.d[1], x19
        movz    x19, #0x0
        movk    x19, #0x1, lsl #32
        fmov    d7, x19
        movz    x19, #0x2
        movk    x19, #0x3, lsl #32
        mov     v7.d[1], x19

// Poly1305 block: the first of 16

        ldp     t0, t1, [m], #16
        adds    h0, h0, t0
        adcs    h1, h1, t1
        adc     h2, h2, one
        mul     d0, h0, r0
        umulh   d1, h0, r0
        mul     t0, h1, s1
        umulh   t1, h1, s1
        adds    d0, d0, t0
        adc     d1, d1, t1
        mul     t0, h0, r1
        umulh   d2, h0, r1
        adds    d1, d1, t0
        adc     d2, d2, xzr
        mul     t0, h1, r0
        umulh   t1, h1, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        mul     t0, h2, s1
        mul     t1, h2, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        and     h2, d2, #3
        lsr     t0, d2, #2
        add     t0, t0, t0, lsl #2
        adds    h0, d0, t0
        adcs    h1, d1, xzr
        adc     h2, h2, xzr

// Initial state: constants, key, block counters and nonce

        movz    w19, #0x7865
        movk    w19, #0x6170, lsl #16
        movz    w20, #0x646e
        movk    w20, #0x3320, lsl #16
        dup     v16.4s, w19
        dup     v17.4s, w20
        movz    w19, #0x2d32
        movk    w19, #0x7962, lsl #16
        movz    w20, #0x6574
        movk    w20, #0x6b20, lsl #16
        dup     v18.4s, w19
        dup     v19.4s, w20
        ldp     w19, w20, [x2]
        dup     v20.4s, w19
        dup     v21.4s, w20
        ldp     w19, w20, [x2, #8]
        dup     v22.4s, w19
        dup     v23.4s, w20

// Poly1305 block: the second of 16

        ldp     t0, t1, [m], #16
        adds    h0, h0, t0
        adcs    h1, h1, t1
        adc     h2, h2, one
        mul     d0, h0, r0
        umulh   d1, h0, r0
        mul     t0, h1, s1
        umulh   t1, h1, s1
        adds    d0, d0, t0
        adc     d1, d1, t1
        mul     t0, h0, r1
        umulh   d2, h0, r1
        adds    d1, d1, t0
        adc     d2, d2, xzr
        mul     t0, h1, r0
        umulh   t1, h1, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        mul     t0, h2, s1
        mul     t1, h2, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        and     h2, d2, #3
        lsr     t0, d2, #2
        add     t0, t0, t0, lsl #2
        adds    h0, d0, t0
        adcs    h1, d1, xzr
        adc     h2, h2, xzr

        ldp     w19, w20, [x2, #16]
        dup     v24.4s, w19
        dup     v25.4s, w20
        ldp     w19, w20, [x2, #24]
        dup     v26.4s, w19
        dup     v27.4s, w20
        ldp     w19, w20, [x3]
        dup     v28.4s, w19
        add     v28.4s, v28.4s, v7.4s
        dup     v29.4s, w20
        ldp     w19, w20, [x3, #8]
        dup     v30.4s, w19
        dup     v31.4s, w20

// Poly1305 block: the third of 16

        ldp     t0, t1, [m], #16
        adds    h0, h0, t0
        adcs    h1, h1, t1
        adc     h2, h2, one
        mul     d0, h0, r0
        umulh   d1, h0, r0
        mul     t0, h1, s1
        umulh   t1, h1, s1
        adds    d0, d0, t0
        adc     d1, d1, t1
        mul     t0, h0, r1
        umulh   d2, h0, r1
        adds    d1, d1, t0
        adc     d2, d2, xzr
        mul     t0, h1, r0
        umulh   t1, h1, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        mul     t0, h2, s1
        mul     t1, h2, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        and     h2, d2, #3
        lsr     t0, d2, #2
        add     t0, t0, t0, lsl #2
        adds    h0, d0, t0
        adcs    h1, d1, xzr
        adc     h2, h2, xzr

// Ten double rounds, each with one Poly1305 block

        mov     x21, #10

Lchacha20_poly1305_4block_xor_hash_loop:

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

// Poly1305 block: one per double round

        ldp     t0, t1, [m], #16
        adds    h0, h0, t0
        adcs    h1, h1, t1
        adc     h2, h2, one
        mul     d0, h0, r0
        umulh   d1, h0, r0
        mul     t0, h1, s1
        umulh   t1, h1, s1
        adds    d0, d0, t0
        adc     d1, d1, t1
        mul     t0, h0, r1
        umulh   d2, h0, r1
        adds    d1, d1, t0
        adc     d2, d2, xzr
        mul     t0, h1, r0
        umulh   t1, h1, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        mul     t0, h2, s1
        mul     t1, h2, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        and     h2, d2, #3
        lsr     t0, d2, #2
        add     t0, t0, t0, lsl #2
        adds    h0, d0, t0
        adcs    h1, d1, xzr
        adc     h2, h2, xzr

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

        subs    x21, x21, #1
        bne     Lchacha20_poly1305_4block_xor_hash_loop

// Add the input state, reloading the key and counter, with the last three
// Poly1305 blocks, all before anything is stored to out

        movz    w19, #0x7865
        movk    w19, #0x6170, lsl #16
        movz    w20, #0x646e
        movk    w20, #0x3320, lsl #16
        dup     v5.4s, w19
        add     v16.4s, v16.4s, v5.4s
        dup     v6.4s, w20
        add     v17.4s, v17.4s, v6.4s
        movz    w19, #0x2d32
        movk    w19, #0x7962, lsl #16
        movz    w20, #0x6574
        movk    w20, #0x6b20, lsl #16
        dup     v5.4s, w19
        add     v18.4s, v18.4s, v5.4s
        dup     v6.4s, w20

// Poly1305 block: the fourteenth of 16

        ldp     t0, t1, [m], #16
        adds    h0, h0, t0
        adcs    h1, h1, t1
        adc     h2, h2, one
        mul     d0, h0, r0
        umulh   d1, h0, r0
        mul     t0, h1, s1
        umulh   t1, h1, s1
        adds    d0, d0, t0
        adc     d1, d1, t1
        mul     t0, h0, r1
        umulh   d2, h0, r1
        adds    d1, d1, t0
        adc     d2, d2, xzr
        mul     t0, h1, r0
        umulh   t1, h1, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        mul     t0, h2, s1
        mul     t1, h2, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        and     h2, d2, #3
        lsr     t0, d2, #2
        add     t0, t0, t0, lsl #2
        adds    h0, d0, t0
        adcs    h1, d1, xzr
        adc     h2, h2, xzr

        add     v19.4s, v19.4s, v6.4s
        ldp     w19, w20, [x2]
        dup     v5.4s, w19
        add     v20.4s, v20.4s, v5.4s
        dup     v6.4s, w20
        add     v21.4s, v21.4s, v6.4s
        ldp     w19, w20, [x2, #8]
        dup     v5.4s, w19
        add     v22.4s, v22.4s, v5.4s
        dup     v6.4s, w20
        add     v23.4s, v23.4s, v6.4s
        ldp     w19, w20, [x2, #16]
        dup     v5.4s, w19
        add     v24.4s, v24.4s, v5.4s
        dup     v6.4s, w20
        add     v25.4s, v25.4s, v6.4s

// Poly1305 block: the fifteenth of 16

        ldp     t0, t1, [m], #16
        adds    h0, h0, t0
        adcs    h1, h1, t1
        adc     h2, h2, one
        mul     d0, h0, r0
        umulh   d1, h0, r0
        mul     t0, h1, s1
        umulh   t1, h1, s1
        adds    d0, d0, t0
        adc     d1, d1, t1
        mul     t0, h0, r1
        umulh   d2, h0, r1
        adds    d1, d1, t0
        adc     d2, d2, xzr
        mul     t0, h1, r0
        umulh   t1, h1, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        mul     t0, h2, s1
        mul     t1, h2, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        and     h2, d2, #3
        lsr     t0, d2, #2
        add     t0, t0, t0, lsl #2
        adds    h0, d0, t0
        adcs    h1, d1, xzr
        adc     h2, h2, xzr

        ldp     w19, w20, [x2, #24]
        dup     v5.4s, w19
        add     v26.4s, v26.4s, v5.4s
        dup     v6.4s, w20
        add     v27.4s, v27.4s, v6.4s
        ldp     w19, w20, [x3]
        dup     v5.4s, w19
        add     v5.4s, v5.4s, v7.4s
        add     v28.4s, v28.4s, v5.4s
        dup     v6.4s, w20
        add     v29.4s, v29.4s, v6.4s
        ldp     w19, w20, [x3, #8]
        dup     v5.4s, w19
        add     v30.4s, v30.4s, v5.4s
        dup     v6.4s, w20
        add     v31.4s, v31.4s, v6.4s

// Poly1305 block: the last of 16

        ldp     t0, t1, [m], #16
        adds    h0, h0, t0
        adcs    h1, h1, t1
        adc     h2, h2, one
        mul     d0, h0, r0
        umulh   d1, h0, r0
        mul     t0, h1, s1
        umulh   t1, h1, s1
        adds    d0, d0, t0
        adc     d1, d1, t1
        mul     t0, h0, r1
        umulh   d2, h0, r1
        adds    d1, d1, t0
        adc     d2, d2, xzr
        mul     t0, h1, r0
        umulh   t1, h1, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        mul     t0, h2, s1
        mul     t1, h2, r0
        adds    d1, d1, t0
        adc     d2, d2, t1
        and     h2, d2, #3
        lsr     t0, d2, #2
        add     t0, t0, t0, lsl #2
        adds    h0, d0, t0
        adcs    h1, d1, xzr
        adc     h2, h2, xzr

// Store the Poly1305 accumulator

        stp     h0, h1, [st]
        str     h2, [st, #16]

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

        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(chacha20_poly1305_4block_xor_hash)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
