// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// ChaCha20 encryption of eight 64-byte blocks, out := in XOR keystream
// Inputs in[512], key[8], counter[4]; output out[512]
//
// XORs the input with eight consecutive blocks of the ChaCha20 keystream of
// RFC 8439 and writes the result to the output. key[i] is the i-th
// little-endian 32-bit word of the 32-byte key. counter[0] is the block
// counter of the first block and counter[1..3] is the nonce, read the same
// way. Block j uses the block counter counter[0] + j modulo 2^32.
// Encryption and decryption are the same operation. The output may be the
// same buffer as the input but may not otherwise overlap it.
//
// extern void chacha20_8block_xor(uint8_t out[static 512],
//                                 const uint8_t in[static 512],
//                                 const uint32_t key[static 8],
//                                 const uint32_t counter[static 4]);
//
// Standard ARM ABI: X0 = out, X1 = in, X2 = key, X3 = counter
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(chacha20_8block_xor)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(chacha20_8block_xor)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(chacha20_8block_xor)
        .text
        .balign 4

// Blocks 2-7 are in vector registers, one row of four state words per
// register: block k + 2 in v(4k) to v(4k+3), with temporaries v24-v29. A
// round works on whole rows, and lane rotations with ext move the diagonals
// into columns and back. Blocks 0 and 1 are in general-purpose registers,
// state word i in w(4+i) for i < 14 and w19, w20 for words 14 and 15. The
// scalar instructions are interleaved with the vector ones so that both
// kinds of pipeline stay busy. The scalar block needs two double rounds for
// each vector double round, so block 0 is done in a first loop of five
// iterations and block 1 in a second, while the vector blocks get five
// double rounds in each. v30 holds the constant row and v31 the vector
// [1,0,0,0] that steps the block counter.

S2N_BN_SYMBOL(chacha20_8block_xor):
        CFI_START

// Save the callee-saved registers that are used, d8-d15 and x19-x22, above
// 64 bytes for block 0's keystream. All reads of the key and counter come
// before the first store to the output, so the output may overlap them.

        CFI_DEC_SP(160)
        CFI_STACKSAVE2X(d8,d9,64,72)
        CFI_STACKSAVE2X(d10,d11,80,88)
        CFI_STACKSAVE2X(d12,d13,96,104)
        CFI_STACKSAVE2X(d14,d15,112,120)
        CFI_STACKSAVE2(x19,x20,128)
        CFI_STACKSAVE2(x21,x22,144)

// v30 = the constant row, v31 = [1,0,0,0], vector initial state

        movz    x21, #0x7865
        movk    x21, #0x6170, lsl #16
        movk    x21, #0x646e, lsl #32
        movk    x21, #0x3320, lsl #48
        fmov    d30, x21
        movz    x21, #0x2d32
        movk    x21, #0x7962, lsl #16
        movk    x21, #0x6574, lsl #32
        movk    x21, #0x6b20, lsl #48
        mov     v30.d[1], x21
        movz    x21, #0x1
        fmov    d31, x21
        ldp     q1, q2, [x2]
        ldr     q3, [x3]
        add     v3.4s, v3.4s, v31.4s
        add     v3.4s, v3.4s, v31.4s
        mov     v0.16b, v30.16b
        mov     v4.16b, v30.16b
        mov     v5.16b, v1.16b
        mov     v6.16b, v2.16b
        add     v7.4s, v3.4s, v31.4s
        mov     v8.16b, v30.16b
        mov     v9.16b, v1.16b
        mov     v10.16b, v2.16b
        add     v11.4s, v7.4s, v31.4s
        mov     v12.16b, v30.16b
        mov     v13.16b, v1.16b
        mov     v14.16b, v2.16b
        add     v15.4s, v11.4s, v31.4s
        mov     v16.16b, v30.16b
        mov     v17.16b, v1.16b
        mov     v18.16b, v2.16b
        add     v19.4s, v15.4s, v31.4s
        mov     v20.16b, v30.16b
        mov     v21.16b, v1.16b
        mov     v22.16b, v2.16b
        add     v23.4s, v19.4s, v31.4s

// Block 0 initial state

        movz    w4, #0x7865
        movk    w4, #0x6170, lsl #16
        movz    w5, #0x646e
        movk    w5, #0x3320, lsl #16
        movz    w6, #0x2d32
        movk    w6, #0x7962, lsl #16
        movz    w7, #0x6574
        movk    w7, #0x6b20, lsl #16
        ldp     w8, w9, [x2, #0]
        ldp     w10, w11, [x2, #8]
        ldp     w12, w13, [x2, #16]
        ldp     w14, w15, [x2, #24]
        ldp     w16, w17, [x3]
        ldp     w19, w20, [x3, #8]

// Five vector double rounds, ten on block 0

        mov     x21, #5
Lchacha20_8block_xor_loop0:
        add     v0.4s, v0.4s, v1.4s
        add     w4, w4, w8
        add     v4.4s, v4.4s, v5.4s
        add     w5, w5, w9
        add     v8.4s, v8.4s, v9.4s
        add     w6, w6, w10
        add     v12.4s, v12.4s, v13.4s
        add     w7, w7, w11
        add     v16.4s, v16.4s, v17.4s
        eor     w16, w16, w4
        add     v20.4s, v20.4s, v21.4s
        eor     w17, w17, w5
        eor     v3.16b, v0.16b, v3.16b
        eor     w19, w19, w6
        eor     v7.16b, v4.16b, v7.16b
        eor     w20, w20, w7
        eor     v11.16b, v8.16b, v11.16b
        ror     w16, w16, #16
        eor     v15.16b, v12.16b, v15.16b
        ror     w17, w17, #16
        eor     v19.16b, v16.16b, v19.16b
        ror     w19, w19, #16
        eor     v23.16b, v20.16b, v23.16b
        ror     w20, w20, #16
        rev32   v3.8h, v3.8h
        add     w12, w12, w16
        rev32   v7.8h, v7.8h
        add     w13, w13, w17
        rev32   v11.8h, v11.8h
        add     w14, w14, w19
        rev32   v15.8h, v15.8h
        add     w15, w15, w20
        rev32   v19.8h, v19.8h
        eor     w8, w8, w12
        rev32   v23.8h, v23.8h
        eor     w9, w9, w13
        add     v2.4s, v2.4s, v3.4s
        eor     w10, w10, w14
        add     v6.4s, v6.4s, v7.4s
        eor     w11, w11, w15
        add     v10.4s, v10.4s, v11.4s
        ror     w8, w8, #20
        add     v14.4s, v14.4s, v15.4s
        ror     w9, w9, #20
        add     v18.4s, v18.4s, v19.4s
        ror     w10, w10, #20
        add     v22.4s, v22.4s, v23.4s
        ror     w11, w11, #20
        eor     v24.16b, v2.16b, v1.16b
        add     w4, w4, w8
        eor     v25.16b, v6.16b, v5.16b
        add     w5, w5, w9
        eor     v26.16b, v10.16b, v9.16b
        add     w6, w6, w10
        eor     v27.16b, v14.16b, v13.16b
        add     w7, w7, w11
        eor     v28.16b, v18.16b, v17.16b
        eor     w16, w16, w4
        eor     v29.16b, v22.16b, v21.16b
        eor     w17, w17, w5
        ushr    v1.4s, v24.4s, #20
        eor     w19, w19, w6
        ushr    v5.4s, v25.4s, #20
        eor     w20, w20, w7
        ushr    v9.4s, v26.4s, #20
        ror     w16, w16, #24
        ushr    v13.4s, v27.4s, #20
        ror     w17, w17, #24
        ushr    v17.4s, v28.4s, #20
        ror     w19, w19, #24
        ushr    v21.4s, v29.4s, #20
        ror     w20, w20, #24
        sli     v1.4s, v24.4s, #12
        add     w12, w12, w16
        sli     v5.4s, v25.4s, #12
        add     w13, w13, w17
        sli     v9.4s, v26.4s, #12
        add     w14, w14, w19
        sli     v13.4s, v27.4s, #12
        add     w15, w15, w20
        sli     v17.4s, v28.4s, #12
        eor     w8, w8, w12
        sli     v21.4s, v29.4s, #12
        eor     w9, w9, w13
        add     v0.4s, v0.4s, v1.4s
        eor     w10, w10, w14
        add     v4.4s, v4.4s, v5.4s
        eor     w11, w11, w15
        add     v8.4s, v8.4s, v9.4s
        ror     w8, w8, #25
        add     v12.4s, v12.4s, v13.4s
        ror     w9, w9, #25
        add     v16.4s, v16.4s, v17.4s
        ror     w10, w10, #25
        add     v20.4s, v20.4s, v21.4s
        ror     w11, w11, #25
        eor     v24.16b, v0.16b, v3.16b
        add     w4, w4, w9
        eor     v25.16b, v4.16b, v7.16b
        add     w5, w5, w10
        eor     v26.16b, v8.16b, v11.16b
        add     w6, w6, w11
        eor     v27.16b, v12.16b, v15.16b
        add     w7, w7, w8
        eor     v28.16b, v16.16b, v19.16b
        eor     w20, w20, w4
        eor     v29.16b, v20.16b, v23.16b
        eor     w16, w16, w5
        ushr    v3.4s, v24.4s, #24
        eor     w17, w17, w6
        ushr    v7.4s, v25.4s, #24
        eor     w19, w19, w7
        ushr    v11.4s, v26.4s, #24
        ror     w20, w20, #16
        ushr    v15.4s, v27.4s, #24
        ror     w16, w16, #16
        ushr    v19.4s, v28.4s, #24
        ror     w17, w17, #16
        ushr    v23.4s, v29.4s, #24
        ror     w19, w19, #16
        sli     v3.4s, v24.4s, #8
        add     w14, w14, w20
        sli     v7.4s, v25.4s, #8
        add     w15, w15, w16
        sli     v11.4s, v26.4s, #8
        add     w12, w12, w17
        sli     v15.4s, v27.4s, #8
        add     w13, w13, w19
        sli     v19.4s, v28.4s, #8
        eor     w9, w9, w14
        sli     v23.4s, v29.4s, #8
        eor     w10, w10, w15
        add     v2.4s, v2.4s, v3.4s
        eor     w11, w11, w12
        add     v6.4s, v6.4s, v7.4s
        eor     w8, w8, w13
        add     v10.4s, v10.4s, v11.4s
        ror     w9, w9, #20
        add     v14.4s, v14.4s, v15.4s
        ror     w10, w10, #20
        add     v18.4s, v18.4s, v19.4s
        ror     w11, w11, #20
        add     v22.4s, v22.4s, v23.4s
        ror     w8, w8, #20
        eor     v24.16b, v2.16b, v1.16b
        add     w4, w4, w9
        eor     v25.16b, v6.16b, v5.16b
        add     w5, w5, w10
        eor     v26.16b, v10.16b, v9.16b
        add     w6, w6, w11
        eor     v27.16b, v14.16b, v13.16b
        add     w7, w7, w8
        eor     v28.16b, v18.16b, v17.16b
        eor     w20, w20, w4
        eor     v29.16b, v22.16b, v21.16b
        eor     w16, w16, w5
        ushr    v1.4s, v24.4s, #25
        eor     w17, w17, w6
        ushr    v5.4s, v25.4s, #25
        eor     w19, w19, w7
        ushr    v9.4s, v26.4s, #25
        ror     w20, w20, #24
        ushr    v13.4s, v27.4s, #25
        ror     w16, w16, #24
        ushr    v17.4s, v28.4s, #25
        ror     w17, w17, #24
        ushr    v21.4s, v29.4s, #25
        ror     w19, w19, #24
        sli     v1.4s, v24.4s, #7
        add     w14, w14, w20
        sli     v5.4s, v25.4s, #7
        add     w15, w15, w16
        sli     v9.4s, v26.4s, #7
        add     w12, w12, w17
        sli     v13.4s, v27.4s, #7
        add     w13, w13, w19
        sli     v17.4s, v28.4s, #7
        eor     w9, w9, w14
        sli     v21.4s, v29.4s, #7
        eor     w10, w10, w15
        ext     v2.16b, v2.16b, v2.16b, #8
        eor     w11, w11, w12
        ext     v6.16b, v6.16b, v6.16b, #8
        eor     w8, w8, w13
        ext     v10.16b, v10.16b, v10.16b, #8
        ror     w9, w9, #25
        ext     v14.16b, v14.16b, v14.16b, #8
        ror     w10, w10, #25
        ext     v18.16b, v18.16b, v18.16b, #8
        ror     w11, w11, #25
        ext     v22.16b, v22.16b, v22.16b, #8
        ror     w8, w8, #25
        ext     v3.16b, v3.16b, v3.16b, #12
        ext     v7.16b, v7.16b, v7.16b, #12
        ext     v11.16b, v11.16b, v11.16b, #12
        ext     v15.16b, v15.16b, v15.16b, #12
        ext     v19.16b, v19.16b, v19.16b, #12
        ext     v23.16b, v23.16b, v23.16b, #12
        ext     v1.16b, v1.16b, v1.16b, #4
        ext     v5.16b, v5.16b, v5.16b, #4
        ext     v9.16b, v9.16b, v9.16b, #4
        ext     v13.16b, v13.16b, v13.16b, #4
        ext     v17.16b, v17.16b, v17.16b, #4
        ext     v21.16b, v21.16b, v21.16b, #4
        add     v0.4s, v0.4s, v1.4s
        add     w4, w4, w8
        add     v4.4s, v4.4s, v5.4s
        add     w5, w5, w9
        add     v8.4s, v8.4s, v9.4s
        add     w6, w6, w10
        add     v12.4s, v12.4s, v13.4s
        add     w7, w7, w11
        add     v16.4s, v16.4s, v17.4s
        eor     w16, w16, w4
        add     v20.4s, v20.4s, v21.4s
        eor     w17, w17, w5
        eor     v3.16b, v0.16b, v3.16b
        eor     w19, w19, w6
        eor     v7.16b, v4.16b, v7.16b
        eor     w20, w20, w7
        eor     v11.16b, v8.16b, v11.16b
        ror     w16, w16, #16
        eor     v15.16b, v12.16b, v15.16b
        ror     w17, w17, #16
        eor     v19.16b, v16.16b, v19.16b
        ror     w19, w19, #16
        eor     v23.16b, v20.16b, v23.16b
        ror     w20, w20, #16
        rev32   v3.8h, v3.8h
        add     w12, w12, w16
        rev32   v7.8h, v7.8h
        add     w13, w13, w17
        rev32   v11.8h, v11.8h
        add     w14, w14, w19
        rev32   v15.8h, v15.8h
        add     w15, w15, w20
        rev32   v19.8h, v19.8h
        eor     w8, w8, w12
        rev32   v23.8h, v23.8h
        eor     w9, w9, w13
        add     v2.4s, v2.4s, v3.4s
        eor     w10, w10, w14
        add     v6.4s, v6.4s, v7.4s
        eor     w11, w11, w15
        add     v10.4s, v10.4s, v11.4s
        ror     w8, w8, #20
        add     v14.4s, v14.4s, v15.4s
        ror     w9, w9, #20
        add     v18.4s, v18.4s, v19.4s
        ror     w10, w10, #20
        add     v22.4s, v22.4s, v23.4s
        ror     w11, w11, #20
        eor     v24.16b, v2.16b, v1.16b
        add     w4, w4, w8
        eor     v25.16b, v6.16b, v5.16b
        add     w5, w5, w9
        eor     v26.16b, v10.16b, v9.16b
        add     w6, w6, w10
        eor     v27.16b, v14.16b, v13.16b
        add     w7, w7, w11
        eor     v28.16b, v18.16b, v17.16b
        eor     w16, w16, w4
        eor     v29.16b, v22.16b, v21.16b
        eor     w17, w17, w5
        ushr    v1.4s, v24.4s, #20
        eor     w19, w19, w6
        ushr    v5.4s, v25.4s, #20
        eor     w20, w20, w7
        ushr    v9.4s, v26.4s, #20
        ror     w16, w16, #24
        ushr    v13.4s, v27.4s, #20
        ror     w17, w17, #24
        ushr    v17.4s, v28.4s, #20
        ror     w19, w19, #24
        ushr    v21.4s, v29.4s, #20
        ror     w20, w20, #24
        sli     v1.4s, v24.4s, #12
        add     w12, w12, w16
        sli     v5.4s, v25.4s, #12
        add     w13, w13, w17
        sli     v9.4s, v26.4s, #12
        add     w14, w14, w19
        sli     v13.4s, v27.4s, #12
        add     w15, w15, w20
        sli     v17.4s, v28.4s, #12
        eor     w8, w8, w12
        sli     v21.4s, v29.4s, #12
        eor     w9, w9, w13
        add     v0.4s, v0.4s, v1.4s
        eor     w10, w10, w14
        add     v4.4s, v4.4s, v5.4s
        eor     w11, w11, w15
        add     v8.4s, v8.4s, v9.4s
        ror     w8, w8, #25
        add     v12.4s, v12.4s, v13.4s
        ror     w9, w9, #25
        add     v16.4s, v16.4s, v17.4s
        ror     w10, w10, #25
        add     v20.4s, v20.4s, v21.4s
        ror     w11, w11, #25
        eor     v24.16b, v0.16b, v3.16b
        add     w4, w4, w9
        eor     v25.16b, v4.16b, v7.16b
        add     w5, w5, w10
        eor     v26.16b, v8.16b, v11.16b
        add     w6, w6, w11
        eor     v27.16b, v12.16b, v15.16b
        add     w7, w7, w8
        eor     v28.16b, v16.16b, v19.16b
        eor     w20, w20, w4
        eor     v29.16b, v20.16b, v23.16b
        eor     w16, w16, w5
        ushr    v3.4s, v24.4s, #24
        eor     w17, w17, w6
        ushr    v7.4s, v25.4s, #24
        eor     w19, w19, w7
        ushr    v11.4s, v26.4s, #24
        ror     w20, w20, #16
        ushr    v15.4s, v27.4s, #24
        ror     w16, w16, #16
        ushr    v19.4s, v28.4s, #24
        ror     w17, w17, #16
        ushr    v23.4s, v29.4s, #24
        ror     w19, w19, #16
        sli     v3.4s, v24.4s, #8
        add     w14, w14, w20
        sli     v7.4s, v25.4s, #8
        add     w15, w15, w16
        sli     v11.4s, v26.4s, #8
        add     w12, w12, w17
        sli     v15.4s, v27.4s, #8
        add     w13, w13, w19
        sli     v19.4s, v28.4s, #8
        eor     w9, w9, w14
        sli     v23.4s, v29.4s, #8
        eor     w10, w10, w15
        add     v2.4s, v2.4s, v3.4s
        eor     w11, w11, w12
        add     v6.4s, v6.4s, v7.4s
        eor     w8, w8, w13
        add     v10.4s, v10.4s, v11.4s
        ror     w9, w9, #20
        add     v14.4s, v14.4s, v15.4s
        ror     w10, w10, #20
        add     v18.4s, v18.4s, v19.4s
        ror     w11, w11, #20
        add     v22.4s, v22.4s, v23.4s
        ror     w8, w8, #20
        eor     v24.16b, v2.16b, v1.16b
        add     w4, w4, w9
        eor     v25.16b, v6.16b, v5.16b
        add     w5, w5, w10
        eor     v26.16b, v10.16b, v9.16b
        add     w6, w6, w11
        eor     v27.16b, v14.16b, v13.16b
        add     w7, w7, w8
        eor     v28.16b, v18.16b, v17.16b
        eor     w20, w20, w4
        eor     v29.16b, v22.16b, v21.16b
        eor     w16, w16, w5
        ushr    v1.4s, v24.4s, #25
        eor     w17, w17, w6
        ushr    v5.4s, v25.4s, #25
        eor     w19, w19, w7
        ushr    v9.4s, v26.4s, #25
        ror     w20, w20, #24
        ushr    v13.4s, v27.4s, #25
        ror     w16, w16, #24
        ushr    v17.4s, v28.4s, #25
        ror     w17, w17, #24
        ushr    v21.4s, v29.4s, #25
        ror     w19, w19, #24
        sli     v1.4s, v24.4s, #7
        add     w14, w14, w20
        sli     v5.4s, v25.4s, #7
        add     w15, w15, w16
        sli     v9.4s, v26.4s, #7
        add     w12, w12, w17
        sli     v13.4s, v27.4s, #7
        add     w13, w13, w19
        sli     v17.4s, v28.4s, #7
        eor     w9, w9, w14
        sli     v21.4s, v29.4s, #7
        eor     w10, w10, w15
        ext     v2.16b, v2.16b, v2.16b, #8
        eor     w11, w11, w12
        ext     v6.16b, v6.16b, v6.16b, #8
        eor     w8, w8, w13
        ext     v10.16b, v10.16b, v10.16b, #8
        ror     w9, w9, #25
        ext     v14.16b, v14.16b, v14.16b, #8
        ror     w10, w10, #25
        ext     v18.16b, v18.16b, v18.16b, #8
        ror     w11, w11, #25
        ext     v22.16b, v22.16b, v22.16b, #8
        ror     w8, w8, #25
        ext     v3.16b, v3.16b, v3.16b, #4
        ext     v7.16b, v7.16b, v7.16b, #4
        ext     v11.16b, v11.16b, v11.16b, #4
        ext     v15.16b, v15.16b, v15.16b, #4
        ext     v19.16b, v19.16b, v19.16b, #4
        ext     v23.16b, v23.16b, v23.16b, #4
        ext     v1.16b, v1.16b, v1.16b, #12
        ext     v5.16b, v5.16b, v5.16b, #12
        ext     v9.16b, v9.16b, v9.16b, #12
        ext     v13.16b, v13.16b, v13.16b, #12
        ext     v17.16b, v17.16b, v17.16b, #12
        ext     v21.16b, v21.16b, v21.16b, #12
        subs    x21, x21, #1
        bne     Lchacha20_8block_xor_loop0

// Block 0: add the input state and keep the keystream on the stack

        movz    w21, #0x7865
        movk    w21, #0x6170, lsl #16
        add     w4, w4, w21
        movz    w21, #0x646e
        movk    w21, #0x3320, lsl #16
        add     w5, w5, w21
        movz    w21, #0x2d32
        movk    w21, #0x7962, lsl #16
        add     w6, w6, w21
        movz    w21, #0x6574
        movk    w21, #0x6b20, lsl #16
        add     w7, w7, w21
        ldp     w21, w22, [x2, #0]
        add     w8, w8, w21
        add     w9, w9, w22
        ldp     w21, w22, [x2, #8]
        add     w10, w10, w21
        add     w11, w11, w22
        ldp     w21, w22, [x2, #16]
        add     w12, w12, w21
        add     w13, w13, w22
        ldp     w21, w22, [x2, #24]
        add     w14, w14, w21
        add     w15, w15, w22
        ldp     w21, w22, [x3]
        add     w16, w16, w21
        add     w17, w17, w22
        ldp     w21, w22, [x3, #8]
        add     w19, w19, w21
        add     w20, w20, w22
        orr     x4, x4, x5, lsl #32
        orr     x6, x6, x7, lsl #32
        orr     x8, x8, x9, lsl #32
        orr     x10, x10, x11, lsl #32
        orr     x12, x12, x13, lsl #32
        orr     x14, x14, x15, lsl #32
        orr     x16, x16, x17, lsl #32
        orr     x19, x19, x20, lsl #32
        stp     x4, x6, [sp, #0]
        stp     x8, x10, [sp, #16]
        stp     x12, x14, [sp, #32]
        stp     x16, x19, [sp, #48]

// Block 1 initial state

        movz    w4, #0x7865
        movk    w4, #0x6170, lsl #16
        movz    w5, #0x646e
        movk    w5, #0x3320, lsl #16
        movz    w6, #0x2d32
        movk    w6, #0x7962, lsl #16
        movz    w7, #0x6574
        movk    w7, #0x6b20, lsl #16
        ldp     w8, w9, [x2, #0]
        ldp     w10, w11, [x2, #8]
        ldp     w12, w13, [x2, #16]
        ldp     w14, w15, [x2, #24]
        ldp     w16, w17, [x3]
        ldp     w19, w20, [x3, #8]
        add     w16, w16, #1

// Five more vector double rounds, ten on block 1

        mov     x21, #5
Lchacha20_8block_xor_loop1:
        add     v0.4s, v0.4s, v1.4s
        add     w4, w4, w8
        add     v4.4s, v4.4s, v5.4s
        add     w5, w5, w9
        add     v8.4s, v8.4s, v9.4s
        add     w6, w6, w10
        add     v12.4s, v12.4s, v13.4s
        add     w7, w7, w11
        add     v16.4s, v16.4s, v17.4s
        eor     w16, w16, w4
        add     v20.4s, v20.4s, v21.4s
        eor     w17, w17, w5
        eor     v3.16b, v0.16b, v3.16b
        eor     w19, w19, w6
        eor     v7.16b, v4.16b, v7.16b
        eor     w20, w20, w7
        eor     v11.16b, v8.16b, v11.16b
        ror     w16, w16, #16
        eor     v15.16b, v12.16b, v15.16b
        ror     w17, w17, #16
        eor     v19.16b, v16.16b, v19.16b
        ror     w19, w19, #16
        eor     v23.16b, v20.16b, v23.16b
        ror     w20, w20, #16
        rev32   v3.8h, v3.8h
        add     w12, w12, w16
        rev32   v7.8h, v7.8h
        add     w13, w13, w17
        rev32   v11.8h, v11.8h
        add     w14, w14, w19
        rev32   v15.8h, v15.8h
        add     w15, w15, w20
        rev32   v19.8h, v19.8h
        eor     w8, w8, w12
        rev32   v23.8h, v23.8h
        eor     w9, w9, w13
        add     v2.4s, v2.4s, v3.4s
        eor     w10, w10, w14
        add     v6.4s, v6.4s, v7.4s
        eor     w11, w11, w15
        add     v10.4s, v10.4s, v11.4s
        ror     w8, w8, #20
        add     v14.4s, v14.4s, v15.4s
        ror     w9, w9, #20
        add     v18.4s, v18.4s, v19.4s
        ror     w10, w10, #20
        add     v22.4s, v22.4s, v23.4s
        ror     w11, w11, #20
        eor     v24.16b, v2.16b, v1.16b
        add     w4, w4, w8
        eor     v25.16b, v6.16b, v5.16b
        add     w5, w5, w9
        eor     v26.16b, v10.16b, v9.16b
        add     w6, w6, w10
        eor     v27.16b, v14.16b, v13.16b
        add     w7, w7, w11
        eor     v28.16b, v18.16b, v17.16b
        eor     w16, w16, w4
        eor     v29.16b, v22.16b, v21.16b
        eor     w17, w17, w5
        ushr    v1.4s, v24.4s, #20
        eor     w19, w19, w6
        ushr    v5.4s, v25.4s, #20
        eor     w20, w20, w7
        ushr    v9.4s, v26.4s, #20
        ror     w16, w16, #24
        ushr    v13.4s, v27.4s, #20
        ror     w17, w17, #24
        ushr    v17.4s, v28.4s, #20
        ror     w19, w19, #24
        ushr    v21.4s, v29.4s, #20
        ror     w20, w20, #24
        sli     v1.4s, v24.4s, #12
        add     w12, w12, w16
        sli     v5.4s, v25.4s, #12
        add     w13, w13, w17
        sli     v9.4s, v26.4s, #12
        add     w14, w14, w19
        sli     v13.4s, v27.4s, #12
        add     w15, w15, w20
        sli     v17.4s, v28.4s, #12
        eor     w8, w8, w12
        sli     v21.4s, v29.4s, #12
        eor     w9, w9, w13
        add     v0.4s, v0.4s, v1.4s
        eor     w10, w10, w14
        add     v4.4s, v4.4s, v5.4s
        eor     w11, w11, w15
        add     v8.4s, v8.4s, v9.4s
        ror     w8, w8, #25
        add     v12.4s, v12.4s, v13.4s
        ror     w9, w9, #25
        add     v16.4s, v16.4s, v17.4s
        ror     w10, w10, #25
        add     v20.4s, v20.4s, v21.4s
        ror     w11, w11, #25
        eor     v24.16b, v0.16b, v3.16b
        add     w4, w4, w9
        eor     v25.16b, v4.16b, v7.16b
        add     w5, w5, w10
        eor     v26.16b, v8.16b, v11.16b
        add     w6, w6, w11
        eor     v27.16b, v12.16b, v15.16b
        add     w7, w7, w8
        eor     v28.16b, v16.16b, v19.16b
        eor     w20, w20, w4
        eor     v29.16b, v20.16b, v23.16b
        eor     w16, w16, w5
        ushr    v3.4s, v24.4s, #24
        eor     w17, w17, w6
        ushr    v7.4s, v25.4s, #24
        eor     w19, w19, w7
        ushr    v11.4s, v26.4s, #24
        ror     w20, w20, #16
        ushr    v15.4s, v27.4s, #24
        ror     w16, w16, #16
        ushr    v19.4s, v28.4s, #24
        ror     w17, w17, #16
        ushr    v23.4s, v29.4s, #24
        ror     w19, w19, #16
        sli     v3.4s, v24.4s, #8
        add     w14, w14, w20
        sli     v7.4s, v25.4s, #8
        add     w15, w15, w16
        sli     v11.4s, v26.4s, #8
        add     w12, w12, w17
        sli     v15.4s, v27.4s, #8
        add     w13, w13, w19
        sli     v19.4s, v28.4s, #8
        eor     w9, w9, w14
        sli     v23.4s, v29.4s, #8
        eor     w10, w10, w15
        add     v2.4s, v2.4s, v3.4s
        eor     w11, w11, w12
        add     v6.4s, v6.4s, v7.4s
        eor     w8, w8, w13
        add     v10.4s, v10.4s, v11.4s
        ror     w9, w9, #20
        add     v14.4s, v14.4s, v15.4s
        ror     w10, w10, #20
        add     v18.4s, v18.4s, v19.4s
        ror     w11, w11, #20
        add     v22.4s, v22.4s, v23.4s
        ror     w8, w8, #20
        eor     v24.16b, v2.16b, v1.16b
        add     w4, w4, w9
        eor     v25.16b, v6.16b, v5.16b
        add     w5, w5, w10
        eor     v26.16b, v10.16b, v9.16b
        add     w6, w6, w11
        eor     v27.16b, v14.16b, v13.16b
        add     w7, w7, w8
        eor     v28.16b, v18.16b, v17.16b
        eor     w20, w20, w4
        eor     v29.16b, v22.16b, v21.16b
        eor     w16, w16, w5
        ushr    v1.4s, v24.4s, #25
        eor     w17, w17, w6
        ushr    v5.4s, v25.4s, #25
        eor     w19, w19, w7
        ushr    v9.4s, v26.4s, #25
        ror     w20, w20, #24
        ushr    v13.4s, v27.4s, #25
        ror     w16, w16, #24
        ushr    v17.4s, v28.4s, #25
        ror     w17, w17, #24
        ushr    v21.4s, v29.4s, #25
        ror     w19, w19, #24
        sli     v1.4s, v24.4s, #7
        add     w14, w14, w20
        sli     v5.4s, v25.4s, #7
        add     w15, w15, w16
        sli     v9.4s, v26.4s, #7
        add     w12, w12, w17
        sli     v13.4s, v27.4s, #7
        add     w13, w13, w19
        sli     v17.4s, v28.4s, #7
        eor     w9, w9, w14
        sli     v21.4s, v29.4s, #7
        eor     w10, w10, w15
        ext     v2.16b, v2.16b, v2.16b, #8
        eor     w11, w11, w12
        ext     v6.16b, v6.16b, v6.16b, #8
        eor     w8, w8, w13
        ext     v10.16b, v10.16b, v10.16b, #8
        ror     w9, w9, #25
        ext     v14.16b, v14.16b, v14.16b, #8
        ror     w10, w10, #25
        ext     v18.16b, v18.16b, v18.16b, #8
        ror     w11, w11, #25
        ext     v22.16b, v22.16b, v22.16b, #8
        ror     w8, w8, #25
        ext     v3.16b, v3.16b, v3.16b, #12
        ext     v7.16b, v7.16b, v7.16b, #12
        ext     v11.16b, v11.16b, v11.16b, #12
        ext     v15.16b, v15.16b, v15.16b, #12
        ext     v19.16b, v19.16b, v19.16b, #12
        ext     v23.16b, v23.16b, v23.16b, #12
        ext     v1.16b, v1.16b, v1.16b, #4
        ext     v5.16b, v5.16b, v5.16b, #4
        ext     v9.16b, v9.16b, v9.16b, #4
        ext     v13.16b, v13.16b, v13.16b, #4
        ext     v17.16b, v17.16b, v17.16b, #4
        ext     v21.16b, v21.16b, v21.16b, #4
        add     v0.4s, v0.4s, v1.4s
        add     w4, w4, w8
        add     v4.4s, v4.4s, v5.4s
        add     w5, w5, w9
        add     v8.4s, v8.4s, v9.4s
        add     w6, w6, w10
        add     v12.4s, v12.4s, v13.4s
        add     w7, w7, w11
        add     v16.4s, v16.4s, v17.4s
        eor     w16, w16, w4
        add     v20.4s, v20.4s, v21.4s
        eor     w17, w17, w5
        eor     v3.16b, v0.16b, v3.16b
        eor     w19, w19, w6
        eor     v7.16b, v4.16b, v7.16b
        eor     w20, w20, w7
        eor     v11.16b, v8.16b, v11.16b
        ror     w16, w16, #16
        eor     v15.16b, v12.16b, v15.16b
        ror     w17, w17, #16
        eor     v19.16b, v16.16b, v19.16b
        ror     w19, w19, #16
        eor     v23.16b, v20.16b, v23.16b
        ror     w20, w20, #16
        rev32   v3.8h, v3.8h
        add     w12, w12, w16
        rev32   v7.8h, v7.8h
        add     w13, w13, w17
        rev32   v11.8h, v11.8h
        add     w14, w14, w19
        rev32   v15.8h, v15.8h
        add     w15, w15, w20
        rev32   v19.8h, v19.8h
        eor     w8, w8, w12
        rev32   v23.8h, v23.8h
        eor     w9, w9, w13
        add     v2.4s, v2.4s, v3.4s
        eor     w10, w10, w14
        add     v6.4s, v6.4s, v7.4s
        eor     w11, w11, w15
        add     v10.4s, v10.4s, v11.4s
        ror     w8, w8, #20
        add     v14.4s, v14.4s, v15.4s
        ror     w9, w9, #20
        add     v18.4s, v18.4s, v19.4s
        ror     w10, w10, #20
        add     v22.4s, v22.4s, v23.4s
        ror     w11, w11, #20
        eor     v24.16b, v2.16b, v1.16b
        add     w4, w4, w8
        eor     v25.16b, v6.16b, v5.16b
        add     w5, w5, w9
        eor     v26.16b, v10.16b, v9.16b
        add     w6, w6, w10
        eor     v27.16b, v14.16b, v13.16b
        add     w7, w7, w11
        eor     v28.16b, v18.16b, v17.16b
        eor     w16, w16, w4
        eor     v29.16b, v22.16b, v21.16b
        eor     w17, w17, w5
        ushr    v1.4s, v24.4s, #20
        eor     w19, w19, w6
        ushr    v5.4s, v25.4s, #20
        eor     w20, w20, w7
        ushr    v9.4s, v26.4s, #20
        ror     w16, w16, #24
        ushr    v13.4s, v27.4s, #20
        ror     w17, w17, #24
        ushr    v17.4s, v28.4s, #20
        ror     w19, w19, #24
        ushr    v21.4s, v29.4s, #20
        ror     w20, w20, #24
        sli     v1.4s, v24.4s, #12
        add     w12, w12, w16
        sli     v5.4s, v25.4s, #12
        add     w13, w13, w17
        sli     v9.4s, v26.4s, #12
        add     w14, w14, w19
        sli     v13.4s, v27.4s, #12
        add     w15, w15, w20
        sli     v17.4s, v28.4s, #12
        eor     w8, w8, w12
        sli     v21.4s, v29.4s, #12
        eor     w9, w9, w13
        add     v0.4s, v0.4s, v1.4s
        eor     w10, w10, w14
        add     v4.4s, v4.4s, v5.4s
        eor     w11, w11, w15
        add     v8.4s, v8.4s, v9.4s
        ror     w8, w8, #25
        add     v12.4s, v12.4s, v13.4s
        ror     w9, w9, #25
        add     v16.4s, v16.4s, v17.4s
        ror     w10, w10, #25
        add     v20.4s, v20.4s, v21.4s
        ror     w11, w11, #25
        eor     v24.16b, v0.16b, v3.16b
        add     w4, w4, w9
        eor     v25.16b, v4.16b, v7.16b
        add     w5, w5, w10
        eor     v26.16b, v8.16b, v11.16b
        add     w6, w6, w11
        eor     v27.16b, v12.16b, v15.16b
        add     w7, w7, w8
        eor     v28.16b, v16.16b, v19.16b
        eor     w20, w20, w4
        eor     v29.16b, v20.16b, v23.16b
        eor     w16, w16, w5
        ushr    v3.4s, v24.4s, #24
        eor     w17, w17, w6
        ushr    v7.4s, v25.4s, #24
        eor     w19, w19, w7
        ushr    v11.4s, v26.4s, #24
        ror     w20, w20, #16
        ushr    v15.4s, v27.4s, #24
        ror     w16, w16, #16
        ushr    v19.4s, v28.4s, #24
        ror     w17, w17, #16
        ushr    v23.4s, v29.4s, #24
        ror     w19, w19, #16
        sli     v3.4s, v24.4s, #8
        add     w14, w14, w20
        sli     v7.4s, v25.4s, #8
        add     w15, w15, w16
        sli     v11.4s, v26.4s, #8
        add     w12, w12, w17
        sli     v15.4s, v27.4s, #8
        add     w13, w13, w19
        sli     v19.4s, v28.4s, #8
        eor     w9, w9, w14
        sli     v23.4s, v29.4s, #8
        eor     w10, w10, w15
        add     v2.4s, v2.4s, v3.4s
        eor     w11, w11, w12
        add     v6.4s, v6.4s, v7.4s
        eor     w8, w8, w13
        add     v10.4s, v10.4s, v11.4s
        ror     w9, w9, #20
        add     v14.4s, v14.4s, v15.4s
        ror     w10, w10, #20
        add     v18.4s, v18.4s, v19.4s
        ror     w11, w11, #20
        add     v22.4s, v22.4s, v23.4s
        ror     w8, w8, #20
        eor     v24.16b, v2.16b, v1.16b
        add     w4, w4, w9
        eor     v25.16b, v6.16b, v5.16b
        add     w5, w5, w10
        eor     v26.16b, v10.16b, v9.16b
        add     w6, w6, w11
        eor     v27.16b, v14.16b, v13.16b
        add     w7, w7, w8
        eor     v28.16b, v18.16b, v17.16b
        eor     w20, w20, w4
        eor     v29.16b, v22.16b, v21.16b
        eor     w16, w16, w5
        ushr    v1.4s, v24.4s, #25
        eor     w17, w17, w6
        ushr    v5.4s, v25.4s, #25
        eor     w19, w19, w7
        ushr    v9.4s, v26.4s, #25
        ror     w20, w20, #24
        ushr    v13.4s, v27.4s, #25
        ror     w16, w16, #24
        ushr    v17.4s, v28.4s, #25
        ror     w17, w17, #24
        ushr    v21.4s, v29.4s, #25
        ror     w19, w19, #24
        sli     v1.4s, v24.4s, #7
        add     w14, w14, w20
        sli     v5.4s, v25.4s, #7
        add     w15, w15, w16
        sli     v9.4s, v26.4s, #7
        add     w12, w12, w17
        sli     v13.4s, v27.4s, #7
        add     w13, w13, w19
        sli     v17.4s, v28.4s, #7
        eor     w9, w9, w14
        sli     v21.4s, v29.4s, #7
        eor     w10, w10, w15
        ext     v2.16b, v2.16b, v2.16b, #8
        eor     w11, w11, w12
        ext     v6.16b, v6.16b, v6.16b, #8
        eor     w8, w8, w13
        ext     v10.16b, v10.16b, v10.16b, #8
        ror     w9, w9, #25
        ext     v14.16b, v14.16b, v14.16b, #8
        ror     w10, w10, #25
        ext     v18.16b, v18.16b, v18.16b, #8
        ror     w11, w11, #25
        ext     v22.16b, v22.16b, v22.16b, #8
        ror     w8, w8, #25
        ext     v3.16b, v3.16b, v3.16b, #4
        ext     v7.16b, v7.16b, v7.16b, #4
        ext     v11.16b, v11.16b, v11.16b, #4
        ext     v15.16b, v15.16b, v15.16b, #4
        ext     v19.16b, v19.16b, v19.16b, #4
        ext     v23.16b, v23.16b, v23.16b, #4
        ext     v1.16b, v1.16b, v1.16b, #12
        ext     v5.16b, v5.16b, v5.16b, #12
        ext     v9.16b, v9.16b, v9.16b, #12
        ext     v13.16b, v13.16b, v13.16b, #12
        ext     v17.16b, v17.16b, v17.16b, #12
        ext     v21.16b, v21.16b, v21.16b, #12
        subs    x21, x21, #1
        bne     Lchacha20_8block_xor_loop1

// Block 1: add the input state

        movz    w21, #0x7865
        movk    w21, #0x6170, lsl #16
        add     w4, w4, w21
        movz    w21, #0x646e
        movk    w21, #0x3320, lsl #16
        add     w5, w5, w21
        movz    w21, #0x2d32
        movk    w21, #0x7962, lsl #16
        add     w6, w6, w21
        movz    w21, #0x6574
        movk    w21, #0x6b20, lsl #16
        add     w7, w7, w21
        ldp     w21, w22, [x2, #0]
        add     w8, w8, w21
        add     w9, w9, w22
        ldp     w21, w22, [x2, #8]
        add     w10, w10, w21
        add     w11, w11, w22
        ldp     w21, w22, [x2, #16]
        add     w12, w12, w21
        add     w13, w13, w22
        ldp     w21, w22, [x2, #24]
        add     w14, w14, w21
        add     w15, w15, w22
        ldp     w21, w22, [x3]
        add     w21, w21, #1
        add     w16, w16, w21
        add     w17, w17, w22
        ldp     w21, w22, [x3, #8]
        add     w19, w19, w21
        add     w20, w20, w22
        orr     x4, x4, x5, lsl #32
        orr     x6, x6, x7, lsl #32
        orr     x8, x8, x9, lsl #32
        orr     x10, x10, x11, lsl #32
        orr     x12, x12, x13, lsl #32
        orr     x14, x14, x15, lsl #32
        orr     x16, x16, x17, lsl #32
        orr     x19, x19, x20, lsl #32

// Blocks 2-7: add the input state

        ldp     q24, q25, [x2]
        ldr     q26, [x3]
        add     v26.4s, v26.4s, v31.4s
        add     v26.4s, v26.4s, v31.4s
        add     v0.4s, v0.4s, v30.4s
        add     v1.4s, v1.4s, v24.4s
        add     v2.4s, v2.4s, v25.4s
        add     v3.4s, v3.4s, v26.4s
        add     v26.4s, v26.4s, v31.4s
        add     v4.4s, v4.4s, v30.4s
        add     v5.4s, v5.4s, v24.4s
        add     v6.4s, v6.4s, v25.4s
        add     v7.4s, v7.4s, v26.4s
        add     v26.4s, v26.4s, v31.4s
        add     v8.4s, v8.4s, v30.4s
        add     v9.4s, v9.4s, v24.4s
        add     v10.4s, v10.4s, v25.4s
        add     v11.4s, v11.4s, v26.4s
        add     v26.4s, v26.4s, v31.4s
        add     v12.4s, v12.4s, v30.4s
        add     v13.4s, v13.4s, v24.4s
        add     v14.4s, v14.4s, v25.4s
        add     v15.4s, v15.4s, v26.4s
        add     v26.4s, v26.4s, v31.4s
        add     v16.4s, v16.4s, v30.4s
        add     v17.4s, v17.4s, v24.4s
        add     v18.4s, v18.4s, v25.4s
        add     v19.4s, v19.4s, v26.4s
        add     v26.4s, v26.4s, v31.4s
        add     v20.4s, v20.4s, v30.4s
        add     v21.4s, v21.4s, v24.4s
        add     v22.4s, v22.4s, v25.4s
        add     v23.4s, v23.4s, v26.4s

// Block 1: XOR with the input and store

        ldp     x21, x22, [x1, #64]
        eor     x4, x4, x21
        eor     x6, x6, x22
        stp     x4, x6, [x0, #64]
        ldp     x21, x22, [x1, #80]
        eor     x8, x8, x21
        eor     x10, x10, x22
        stp     x8, x10, [x0, #80]
        ldp     x21, x22, [x1, #96]
        eor     x12, x12, x21
        eor     x14, x14, x22
        stp     x12, x14, [x0, #96]
        ldp     x21, x22, [x1, #112]
        eor     x16, x16, x21
        eor     x19, x19, x22
        stp     x16, x19, [x0, #112]

// Block 0: XOR the keystream from the stack with the input and store

        ldp     x4, x5, [sp, #0]
        ldp     x21, x22, [x1, #0]
        eor     x4, x4, x21
        eor     x5, x5, x22
        stp     x4, x5, [x0, #0]
        ldp     x4, x5, [sp, #16]
        ldp     x21, x22, [x1, #16]
        eor     x4, x4, x21
        eor     x5, x5, x22
        stp     x4, x5, [x0, #16]
        ldp     x4, x5, [sp, #32]
        ldp     x21, x22, [x1, #32]
        eor     x4, x4, x21
        eor     x5, x5, x22
        stp     x4, x5, [x0, #32]
        ldp     x4, x5, [sp, #48]
        ldp     x21, x22, [x1, #48]
        eor     x4, x4, x21
        eor     x5, x5, x22
        stp     x4, x5, [x0, #48]

// Blocks 2-7: XOR with the input and store

        ldp     q27, q28, [x1, #128]
        ldp     q29, q30, [x1, #160]
        eor     v0.16b, v0.16b, v27.16b
        eor     v1.16b, v1.16b, v28.16b
        eor     v2.16b, v2.16b, v29.16b
        eor     v3.16b, v3.16b, v30.16b
        stp     q0, q1, [x0, #128]
        stp     q2, q3, [x0, #160]
        ldp     q27, q28, [x1, #192]
        ldp     q29, q30, [x1, #224]
        eor     v4.16b, v4.16b, v27.16b
        eor     v5.16b, v5.16b, v28.16b
        eor     v6.16b, v6.16b, v29.16b
        eor     v7.16b, v7.16b, v30.16b
        stp     q4, q5, [x0, #192]
        stp     q6, q7, [x0, #224]
        ldp     q27, q28, [x1, #256]
        ldp     q29, q30, [x1, #288]
        eor     v8.16b, v8.16b, v27.16b
        eor     v9.16b, v9.16b, v28.16b
        eor     v10.16b, v10.16b, v29.16b
        eor     v11.16b, v11.16b, v30.16b
        stp     q8, q9, [x0, #256]
        stp     q10, q11, [x0, #288]
        ldp     q27, q28, [x1, #320]
        ldp     q29, q30, [x1, #352]
        eor     v12.16b, v12.16b, v27.16b
        eor     v13.16b, v13.16b, v28.16b
        eor     v14.16b, v14.16b, v29.16b
        eor     v15.16b, v15.16b, v30.16b
        stp     q12, q13, [x0, #320]
        stp     q14, q15, [x0, #352]
        ldp     q27, q28, [x1, #384]
        ldp     q29, q30, [x1, #416]
        eor     v16.16b, v16.16b, v27.16b
        eor     v17.16b, v17.16b, v28.16b
        eor     v18.16b, v18.16b, v29.16b
        eor     v19.16b, v19.16b, v30.16b
        stp     q16, q17, [x0, #384]
        stp     q18, q19, [x0, #416]
        ldp     q27, q28, [x1, #448]
        ldp     q29, q30, [x1, #480]
        eor     v20.16b, v20.16b, v27.16b
        eor     v21.16b, v21.16b, v28.16b
        eor     v22.16b, v22.16b, v29.16b
        eor     v23.16b, v23.16b, v30.16b
        stp     q20, q21, [x0, #448]
        stp     q22, q23, [x0, #480]

// Restore registers and return

        CFI_STACKLOAD2(x21,x22,144)
        CFI_STACKLOAD2(x19,x20,128)
        CFI_STACKLOAD2(d14,d15,112)
        CFI_STACKLOAD2(d12,d13,96)
        CFI_STACKLOAD2(d10,d11,80)
        CFI_STACKLOAD2(d8,d9,64)
        CFI_INC_SP(160)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(chacha20_8block_xor)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
