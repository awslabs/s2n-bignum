// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Unpack ML-KEM polynomial coefficients
// Input a[384] (bytes); output r[256] (signed 16-bit words)
//
// This unpacks the input array as 256 12-bit unsigned numbers, least
// significant bits first, and zero-extends them into the output array,
// so 0 <= r[i] < 4096. It is the inverse of mlkem_tobytes.
//
// extern void mlkem_frombytes
//      (int16_t r[static 256],const uint8_t a[static 384]);
//
// Standard ARM ABI: X0 = r, X1 = a
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_frombytes)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_frombytes)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_frombytes)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_frombytes):
        CFI_START

// This is a verbatim copy of the mlkem-native code at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/mlkem_poly_frombytes_aarch64_asm.S

        movi v16.16b, #0xf
        mov x2, #0x8                // =8

Lmlkem_frombytes_loop_start:
        ld3 { v0.16b, v1.16b, v2.16b }, [x1], #48
        and v3.16b, v1.16b, v16.16b
        zip1 v4.16b, v0.16b, v3.16b
        zip2 v6.16b, v0.16b, v3.16b
        zip1 v5.16b, v1.16b, v2.16b
        zip2 v7.16b, v1.16b, v2.16b
        ushr v5.8h, v5.8h, #0x4
        ushr v7.8h, v7.8h, #0x4
        st2 { v4.8h, v5.8h }, [x0], #32
        st2 { v6.8h, v7.8h }, [x0], #32
        subs x2, x2, #0x1
        cbnz x2, Lmlkem_frombytes_loop_start
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_frombytes)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
