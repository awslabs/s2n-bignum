(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Multiplication modulo p_384, the field characteristic for the NIST P-384  *)
(* curve, using a direct (non-Montgomery) Solinas-style reduction.           *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/p384/bignum_mul_p384_alt.o";;
 ****)

let bignum_mul_p384_alt_mc = define_assert_from_elf "bignum_mul_p384_alt_mc" "arm/p384/bignum_mul_p384_alt.o"
[
  0xa9bc53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &64))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9037ff9;       (* arm_STP X25 XZR SP (Immediate_Offset (iword (&48))) *)
  0xa9401023;       (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411825;       (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  0xa9402047;       (* arm_LDP X7 X8 X2 (Immediate_Offset (iword (&0))) *)
  0xb2407fe9;       (* arm_MOV X9 (rvalue (word 4294967295)) *)
  0xd280002a;       (* arm_MOV X10 (rvalue (word 1)) *)
  0xa9422c21;       (* arm_LDP X1 X11 X1 (Immediate_Offset (iword (&32))) *)
  0xa941344c;       (* arm_LDP X12 X13 X2 (Immediate_Offset (iword (&16))) *)
  0xa9423842;       (* arm_LDP X2 X14 X2 (Immediate_Offset (iword (&32))) *)
  0x9b077c8f;       (* arm_MUL X15 X4 X7 *)
  0x9bc77c70;       (* arm_UMULH X16 X3 X7 *)
  0x9b077cb1;       (* arm_MUL X17 X5 X7 *)
  0x9bc77c93;       (* arm_UMULH X19 X4 X7 *)
  0x9bc77cb4;       (* arm_UMULH X20 X5 X7 *)
  0x9b087c75;       (* arm_MUL X21 X3 X8 *)
  0x9b087c96;       (* arm_MUL X22 X4 X8 *)
  0xab1001ef;       (* arm_ADDS X15 X15 X16 *)
  0xba130230;       (* arm_ADCS X16 X17 X19 *)
  0x9b077cd1;       (* arm_MUL X17 X6 X7 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9b077c33;       (* arm_MUL X19 X1 X7 *)
  0x9bc77cd4;       (* arm_UMULH X20 X6 X7 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x9b077d74;       (* arm_MUL X20 X11 X7 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9bc77d77;       (* arm_UMULH X23 X11 X7 *)
  0x9a1f02f7;       (* arm_ADC X23 X23 XZR *)
  0x9b087cb8;       (* arm_MUL X24 X5 X8 *)
  0xab1501ef;       (* arm_ADDS X15 X15 X21 *)
  0xba160210;       (* arm_ADCS X16 X16 X22 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9b087cd5;       (* arm_MUL X21 X6 X8 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9b087c35;       (* arm_MUL X21 X1 X8 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0x9b087d75;       (* arm_MUL X21 X11 X8 *)
  0xba1502f5;       (* arm_ADCS X21 X23 X21 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b0c7c77;       (* arm_MUL X23 X3 X12 *)
  0x9b0c7c98;       (* arm_MUL X24 X4 X12 *)
  0x9bc87c79;       (* arm_UMULH X25 X3 X8 *)
  0xab190210;       (* arm_ADDS X16 X16 X25 *)
  0x9bc87c99;       (* arm_UMULH X25 X4 X8 *)
  0xba190231;       (* arm_ADCS X17 X17 X25 *)
  0x9bc87cb9;       (* arm_UMULH X25 X5 X8 *)
  0xba190273;       (* arm_ADCS X19 X19 X25 *)
  0x9bc87cd9;       (* arm_UMULH X25 X6 X8 *)
  0xba190294;       (* arm_ADCS X20 X20 X25 *)
  0x9bc87c39;       (* arm_UMULH X25 X1 X8 *)
  0xba1902b5;       (* arm_ADCS X21 X21 X25 *)
  0x9bc87d68;       (* arm_UMULH X8 X11 X8 *)
  0x9a0802c8;       (* arm_ADC X8 X22 X8 *)
  0xab170210;       (* arm_ADDS X16 X16 X23 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9b0c7cb6;       (* arm_MUL X22 X5 X12 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9b0c7cd6;       (* arm_MUL X22 X6 X12 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b0c7c36;       (* arm_MUL X22 X1 X12 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0c7d76;       (* arm_MUL X22 X11 X12 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b0d7c77;       (* arm_MUL X23 X3 X13 *)
  0x9b077c67;       (* arm_MUL X7 X3 X7 *)
  0x9bcc7c78;       (* arm_UMULH X24 X3 X12 *)
  0xab180231;       (* arm_ADDS X17 X17 X24 *)
  0x9bcc7c98;       (* arm_UMULH X24 X4 X12 *)
  0xba180273;       (* arm_ADCS X19 X19 X24 *)
  0x9bcc7cb8;       (* arm_UMULH X24 X5 X12 *)
  0xba180294;       (* arm_ADCS X20 X20 X24 *)
  0x9bcc7cd8;       (* arm_UMULH X24 X6 X12 *)
  0xba1802b5;       (* arm_ADCS X21 X21 X24 *)
  0x9bcc7c38;       (* arm_UMULH X24 X1 X12 *)
  0xba180108;       (* arm_ADCS X8 X8 X24 *)
  0x9bcc7d6c;       (* arm_UMULH X12 X11 X12 *)
  0x9a0c02cc;       (* arm_ADC X12 X22 X12 *)
  0xab170231;       (* arm_ADDS X17 X17 X23 *)
  0x9b0d7c96;       (* arm_MUL X22 X4 X13 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9b0d7cb6;       (* arm_MUL X22 X5 X13 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b0d7cd6;       (* arm_MUL X22 X6 X13 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0d7c36;       (* arm_MUL X22 X1 X13 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b0d7d76;       (* arm_MUL X22 X11 X13 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bcd7c77;       (* arm_UMULH X23 X3 X13 *)
  0xab170273;       (* arm_ADDS X19 X19 X23 *)
  0x9bcd7c97;       (* arm_UMULH X23 X4 X13 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9bcd7cb7;       (* arm_UMULH X23 X5 X13 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9bcd7cd7;       (* arm_UMULH X23 X6 X13 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0x9bcd7c37;       (* arm_UMULH X23 X1 X13 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9bcd7d6d;       (* arm_UMULH X13 X11 X13 *)
  0x9a0d02cd;       (* arm_ADC X13 X22 X13 *)
  0x9b027c76;       (* arm_MUL X22 X3 X2 *)
  0xab160273;       (* arm_ADDS X19 X19 X22 *)
  0x9b027c96;       (* arm_MUL X22 X4 X2 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b027cb6;       (* arm_MUL X22 X5 X2 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b027cd6;       (* arm_MUL X22 X6 X2 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b027c36;       (* arm_MUL X22 X1 X2 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9b027d76;       (* arm_MUL X22 X11 X2 *)
  0xba1601ad;       (* arm_ADCS X13 X13 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bc27c77;       (* arm_UMULH X23 X3 X2 *)
  0xab170294;       (* arm_ADDS X20 X20 X23 *)
  0x9bc27c97;       (* arm_UMULH X23 X4 X2 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9bc27cb7;       (* arm_UMULH X23 X5 X2 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0x9bc27cd7;       (* arm_UMULH X23 X6 X2 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9bc27c37;       (* arm_UMULH X23 X1 X2 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9bc27d62;       (* arm_UMULH X2 X11 X2 *)
  0x9a0202c2;       (* arm_ADC X2 X22 X2 *)
  0x9b0e7c76;       (* arm_MUL X22 X3 X14 *)
  0x9bce7c63;       (* arm_UMULH X3 X3 X14 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9b0e7c96;       (* arm_MUL X22 X4 X14 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0e7cb6;       (* arm_MUL X22 X5 X14 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b0e7cd6;       (* arm_MUL X22 X6 X14 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9b0e7c36;       (* arm_MUL X22 X1 X14 *)
  0xba1601ad;       (* arm_ADCS X13 X13 X22 *)
  0x9b0e7d76;       (* arm_MUL X22 X11 X14 *)
  0xba160042;       (* arm_ADCS X2 X2 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bce7c84;       (* arm_UMULH X4 X4 X14 *)
  0xab0302a3;       (* arm_ADDS X3 X21 X3 *)
  0xba040104;       (* arm_ADCS X4 X8 X4 *)
  0x9bce7ca5;       (* arm_UMULH X5 X5 X14 *)
  0xba050185;       (* arm_ADCS X5 X12 X5 *)
  0x9bce7cc6;       (* arm_UMULH X6 X6 X14 *)
  0xba0601a6;       (* arm_ADCS X6 X13 X6 *)
  0x9bce7c21;       (* arm_UMULH X1 X1 X14 *)
  0xba010041;       (* arm_ADCS X1 X2 X1 *)
  0x9bce7d62;       (* arm_UMULH X2 X11 X14 *)
  0x9a0202c2;       (* arm_ADC X2 X22 X2 *)
  0xab0300e7;       (* arm_ADDS X7 X7 X3 *)
  0xba0401e8;       (* arm_ADCS X8 X15 X4 *)
  0xba05020b;       (* arm_ADCS X11 X16 X5 *)
  0xba06022c;       (* arm_ADCS X12 X17 X6 *)
  0xba01026d;       (* arm_ADCS X13 X19 X1 *)
  0xba02028e;       (* arm_ADCS X14 X20 X2 *)
  0x9a1f03ef;       (* arm_ADC X15 XZR XZR *)
  0xd3607c70;       (* arm_LSL X16 X3 32 *)
  0x93c38091;       (* arm_EXTR X17 X4 X3 32 *)
  0xab030223;       (* arm_ADDS X3 X17 X3 *)
  0x93c480b3;       (* arm_EXTR X19 X5 X4 32 *)
  0xba040264;       (* arm_ADCS X4 X19 X4 *)
  0x93c580d4;       (* arm_EXTR X20 X6 X5 32 *)
  0xba050285;       (* arm_ADCS X5 X20 X5 *)
  0x93c68035;       (* arm_EXTR X21 X1 X6 32 *)
  0xba0602a6;       (* arm_ADCS X6 X21 X6 *)
  0x93c18056;       (* arm_EXTR X22 X2 X1 32 *)
  0xba0102c1;       (* arm_ADCS X1 X22 X1 *)
  0xd360fc57;       (* arm_LSR X23 X2 32 *)
  0xba0202e2;       (* arm_ADCS X2 X23 X2 *)
  0x9a1f03f8;       (* arm_ADC X24 XZR XZR *)
  0xab100108;       (* arm_ADDS X8 X8 X16 *)
  0xba030163;       (* arm_ADCS X3 X11 X3 *)
  0xba040184;       (* arm_ADCS X4 X12 X4 *)
  0xba0501a5;       (* arm_ADCS X5 X13 X5 *)
  0xba0601c6;       (* arm_ADCS X6 X14 X6 *)
  0xba0101e1;       (* arm_ADCS X1 X15 X1 *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0x9a1f030b;       (* arm_ADC X11 X24 XZR *)
  0xeb1000e7;       (* arm_SUBS X7 X7 X16 *)
  0xfa110108;       (* arm_SBCS X8 X8 X17 *)
  0xfa130063;       (* arm_SBCS X3 X3 X19 *)
  0xfa140084;       (* arm_SBCS X4 X4 X20 *)
  0xfa1500a5;       (* arm_SBCS X5 X5 X21 *)
  0xfa1600c6;       (* arm_SBCS X6 X6 X22 *)
  0xfa170021;       (* arm_SBCS X1 X1 X23 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f016b;       (* arm_SBC X11 X11 XZR *)
  0xd3607c2c;       (* arm_LSL X12 X1 32 *)
  0x93c1804d;       (* arm_EXTR X13 X2 X1 32 *)
  0xab0c004e;       (* arm_ADDS X14 X2 X12 *)
  0xba0d002f;       (* arm_ADCS X15 X1 X13 *)
  0x93c28170;       (* arm_EXTR X16 X11 X2 32 *)
  0xba100042;       (* arm_ADCS X2 X2 X16 *)
  0x9a1f0171;       (* arm_ADC X17 X11 XZR *)
  0xeb0c0021;       (* arm_SUBS X1 X1 X12 *)
  0xfa0d01cc;       (* arm_SBCS X12 X14 X13 *)
  0xcb0b020b;       (* arm_SUB X11 X16 X11 *)
  0xfa0b01eb;       (* arm_SBCS X11 X15 X11 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f022d;       (* arm_SBC X13 X17 XZR *)
  0xab0100e1;       (* arm_ADDS X1 X7 X1 *)
  0xba0c0107;       (* arm_ADCS X7 X8 X12 *)
  0xba0b0063;       (* arm_ADCS X3 X3 X11 *)
  0xba020082;       (* arm_ADCS X2 X4 X2 *)
  0xba0d00a4;       (* arm_ADCS X4 X5 X13 *)
  0xba1f00c5;       (* arm_ADCS X5 X6 XZR *)
  0x9a1f03e6;       (* arm_ADC X6 XZR XZR *)
  0xeb090028;       (* arm_SUBS X8 X1 X9 *)
  0xba0900e9;       (* arm_ADCS X9 X7 X9 *)
  0xba0a006a;       (* arm_ADCS X10 X3 X10 *)
  0xba1f004b;       (* arm_ADCS X11 X2 XZR *)
  0xba1f008c;       (* arm_ADCS X12 X4 XZR *)
  0xba1f00ad;       (* arm_ADCS X13 X5 XZR *)
  0xfa1f00df;       (* arm_SBCS XZR X6 XZR *)
  0x9a883021;       (* arm_CSEL X1 X1 X8 Condition_CC *)
  0x9a8930e6;       (* arm_CSEL X6 X7 X9 Condition_CC *)
  0x9a8a3063;       (* arm_CSEL X3 X3 X10 Condition_CC *)
  0x9a8b3042;       (* arm_CSEL X2 X2 X11 Condition_CC *)
  0x9a8c3084;       (* arm_CSEL X4 X4 X12 Condition_CC *)
  0x9a8d30a5;       (* arm_CSEL X5 X5 X13 Condition_CC *)
  0xa9001801;       (* arm_STP X1 X6 X0 (Immediate_Offset (iword (&0))) *)
  0xa9010803;       (* arm_STP X3 X2 X0 (Immediate_Offset (iword (&16))) *)
  0xa9021404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  0xa9437ff9;       (* arm_LDP X25 XZR SP (Immediate_Offset (iword (&48))) *)
  0xa94263f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8c453f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&64))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_MUL_P384_ALT_EXEC = ARM_MK_EXEC_RULE bignum_mul_p384_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the reduction. Since p_384 = 2^384 - c where                   *)
(* c = 2^128 + 2^96 - 2^32 + 1, a term 2^384 * h is congruent to c * h. The  *)
(* code forms the 2^32 * h part of c * h using lsl, extr and lsr, both for   *)
(* the 6-word h and for the 3-word part g of the first fold above 2^384, and *)
(* since g's top word g2 is <= 1 it subtracts g2 directly from its extr. The *)
(* last lemma justifies ignoring the top carries out of the first fold.      *)
(* ------------------------------------------------------------------------- *)

let p_384 = new_definition `p_384 = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319`;;

let p384_shl32_lemma = prove
 (`!x. (2 EXP 32 * x) MOD 2 EXP 64 = 2 EXP 32 * x MOD 2 EXP 32`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`] THEN
  REWRITE_TAC[MOD_MULT2]);;

let p384_shift6_lemma = prove
 (`!h0 h1 h2 h3 h4 h5:int64.
      &(val(word_shl h0 32)) +
      &2 pow 64 *
      &(val(word_subword ((word_join:int64->int64->int128) h1 h0) (32,64)
            :int64)) +
      &2 pow 128 *
      &(val(word_subword ((word_join:int64->int64->int128) h2 h1) (32,64)
            :int64)) +
      &2 pow 192 *
      &(val(word_subword ((word_join:int64->int64->int128) h3 h2) (32,64)
            :int64)) +
      &2 pow 256 *
      &(val(word_subword ((word_join:int64->int64->int128) h4 h3) (32,64)
            :int64)) +
      &2 pow 320 *
      &(val(word_subword ((word_join:int64->int64->int128) h5 h4) (32,64)
            :int64)) +
      &2 pow 384 * &(val(word_ushr h5 32)):real =
      &2 pow 32 * &(bignum_of_wordlist [h0;h1;h2;h3;h4;h5])`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; VAL_WORD_SHL; VAL_WORD_USHR;
           DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p384_shl32_lemma] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [t; `4294967296`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(h0:int64)`; `val(h1:int64)`; `val(h2:int64)`;
    `val(h3:int64)`; `val(h4:int64)`; `val(h5:int64)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let p384_shift3_lemma = prove
 (`!g0 g1 g2:int64.
      val g2 < 2 EXP 32
      ==> &(val(word_shl g0 32)) +
          &2 pow 64 *
          &(val(word_subword ((word_join:int64->int64->int128) g1 g0) (32,64)
                :int64)) +
          &2 pow 128 *
          &(val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
                :int64)):real =
          &2 pow 32 * &(bignum_of_wordlist [g0;g1;g2])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; VAL_WORD_SHL; VAL_WORD_USHR;
           DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p384_shl32_lemma] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [t; `4294967296`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(g0:int64)`; `val(g1:int64)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let p384_sub_lemma = prove
 (`!g1 g2:int64.
      val g2 <= 1
      ==> &(val(word_sub
             (word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
              :int64)
             g2)):real =
          &(val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
                :int64)) -
          &(val g2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `val(g2:int64) <=
    val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64):int64)`
  ASSUME_TAC THENL
   [SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
     `n <= 1 ==> n = 0 \/ n = 1`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[VAL_WORD_SUB_CASES; REAL_OF_NUM_SUB]]);;

let p384_wrap_lemma = prove
 (`!k x y b c.
        &0 <= x /\ x < &2 pow k /\ &0 <= y /\ y < &2 pow k /\
        x = y + &2 pow k * (&(bitval b) - &(bitval c))
        ==> x = y`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof of the main correctness goal, starting after the initial setup, *)
(* taking the EXEC theorem as a parameter so that it can be reused for       *)
(* inlined copies of the code, e.g. in the P-384 point operations. The       *)
(* inputs are found from the assumptions and the steps are referred to by    *)
(* number, not by register.                                                  *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MUL_P384_ALT_TAC execth =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** The 12-word product l + 2^384 * h, by operand scanning ***)

  ARM_ACCSTEPS_TAC execth (1--151) (1--151) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `m * n =
    bignum_of_wordlist
     [mullo_s10; sum_s29; sum_s53; sum_s78; sum_s103; sum_s129;
      sum_s142; sum_s143; sum_s145; sum_s147; sum_s149; sum_s151]`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The first fold r1 = l + c * h, with s = 2^32 * h in the shifts. ***)
  (*** The top carries are in effect discarded, which is justified by  ***)
  (*** both sides being < 2^576 (they are in fact both zero here).     ***)

  ARM_ACCSTEPS_TAC execth
   ([152;153;154;155;156;157] @ [161;163;165;167;169;171] @ (173--189))
   (152--189) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s181; sum_s182; sum_s183; sum_s184; sum_s185; sum_s186;
        sum_s187; sum_s188; sum_s189]):real =
    &(bignum_of_wordlist
       [mullo_s10; sum_s29; sum_s53; sum_s78; sum_s103; sum_s129]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist
       [sum_s142; sum_s143; sum_s145; sum_s147; sum_s149; sum_s151])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`576`; `carry_s189:bool`; `carry_s180:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL [`sum_s142:int64`; `sum_s143:int64`; `sum_s145:int64`;
                    `sum_s147:int64`; `sum_s149:int64`; `sum_s151:int64`]
             p384_shift6_lemma) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The part g = r1 DIV 2^384 has a top word g2 <= 1 ***)

  SUBGOAL_THEN `val(sum_s189:int64) <= 1` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; GSYM REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c`) o
      concl)) THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`mullo_s10:int64`; `sum_s29:int64`; `sum_s53:int64`; `sum_s78:int64`;
      `sum_s103:int64`; `sum_s129:int64`; `sum_s142:int64`; `sum_s143:int64`;
      `sum_s145:int64`; `sum_s147:int64`; `sum_s149:int64`;
      `sum_s151:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The second fold t = r + c * g where r = r1 MOD 2^384 ***)

  ARM_ACCSTEPS_TAC execth
   [192;193;195;196;197;198;200;201;202;203;204;205;206;207;208]
   (190--209) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  FIRST_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_sub_lemma th])) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s203; sum_s204; sum_s205; sum_s206; sum_s207; sum_s208]) +
    &2 pow 384 * &(bitval carry_s208):real =
    &(bignum_of_wordlist
       [sum_s181; sum_s182; sum_s183; sum_s184; sum_s185; sum_s186]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist [sum_s187; sum_s188; sum_s189])`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`sum_s187:int64`; `sum_s188:int64`; `sum_s189:int64`]
           p384_shift3_lemma) THEN
    UNDISCH_TAC `val(sum_s189:int64) <= 1` THEN
    DISCH_THEN(fun bth ->
      ANTS_TAC THENL [MP_TAC bth THEN ARITH_TAC; ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        GEN_DECARRY_RULE [REWRITE_RULE[GSYM REAL_OF_NUM_LE] bth])) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Hence t == m * n (mod p_384) and t < 2 * p_384 ***)

  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s203; sum_s204; sum_s205; sum_s206; sum_s207; sum_s208;
          word(bitval carry_s208)]` THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s10; sum_s29; sum_s53; sum_s78; sum_s103; sum_s129;
      sum_s142; sum_s143; sum_s145; sum_s147; sum_s149; sum_s151] =
    (bignum_of_wordlist
      [sum_s142; sum_s143; sum_s145; sum_s147; sum_s149; sum_s151] +
     bignum_of_wordlist [sum_s187; sum_s188; sum_s189]) * p_384 + t /\
    t < 2 * p_384`
  (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a`) o concl))) THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l) + b:real = a`) o concl)) THEN
    UNDISCH_TAC `val(sum_s189:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`sum_s181:int64`; `sum_s182:int64`; `sum_s183:int64`; `sum_s184:int64`;
      `sum_s185:int64`; `sum_s186:int64`; `sum_s187:int64`;
      `sum_s188:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD]] THEN

  (*** The final correction, computing t + c and selecting via t < p_384 ***)

  ARM_ACCSTEPS_TAC execth
   [210;211;212;213;214;215;216] (210--225) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM WORD_BITVAL; COND_SWAP; REAL_BITVAL_NOT; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN `carry_s216 <=> t < p_384` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384;
                VAL_WORD_BITVAL] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`384`; `if t < p_384 then &t:real else &t - &p_384`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_CASES] THEN
    GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN
    SIMP_TAC[REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

(* ------------------------------------------------------------------------- *)
(* Correctness proof.                                                        *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MUL_P384_ALT_CORRECT = time prove
 (`!z x y m n pc.
        nonoverlapping (word pc,0x3a8) (z,8 * 6)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_mul_p384_alt_mc /\
                  read PC s = word(pc + 0x10) /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = m /\
                  bignum_from_memory (y,6) s = n)
             (\s. read PC s = word (pc + 0x394) /\
                  bignum_from_memory (z,6) s = (m * n) MOD p_384)
             (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15; X16; X17; X19; X20; X21; X22;
                         X23; X24; X25] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `m:num`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_MUL_P384_ALT_TAC BIGNUM_MUL_P384_ALT_EXEC);;

let BIGNUM_MUL_P384_ALT_SUBROUTINE_CORRECT = time prove
 (`!z x y m n pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x3a8) (z,8 * 6) /\
      ALL (nonoverlapping (word_sub stackpointer (word 64),64))
          [(word pc,0x3a8); (x,8 * 6); (y,8 * 6); (z,8 * 6)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_mul_p384_alt_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x; y] s /\
                bignum_from_memory (x,6) s = m /\
                bignum_from_memory (y,6) s = n)
           (\s. read PC s = returnaddress /\
                bignum_from_memory (z,6) s = (m * n) MOD p_384)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,8 * 6);
                       memory :> bytes(word_sub stackpointer (word 64),64)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_MUL_P384_ALT_EXEC BIGNUM_MUL_P384_ALT_CORRECT
   `[X19;X20;X21;X22;X23;X24;X25]` 64);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_mul_p384_alt" subroutine_signatures)
    BIGNUM_MUL_P384_ALT_CORRECT
    BIGNUM_MUL_P384_ALT_EXEC;;

let BIGNUM_MUL_P384_ALT_SAFE = time prove
 (`exists f_events.
       forall e z x y pc.
           nonoverlapping (word pc,936) (z,8 * 6)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mul_p384_alt_mc /\
                    read PC s = word (pc + 16) /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 916) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc /\
                         memaccess_inbounds e2 [x,48; y,48; z,48] [z,48]))
               (MAYCHANGE
                [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25] ,,
                MAYCHANGE [memory :> bytes (z,8 * 6)] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MUL_P384_ALT_EXEC);;

let BIGNUM_MUL_P384_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,936) (z,8 * 6) /\
           ALL (nonoverlapping (word_sub stackpointer (word 64),64))
           [word pc,936; x,8 * 6; y,8 * 6; z,8 * 6]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mul_p384_alt_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x y z pc (word_sub stackpointer (word 64))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,48; y,48; z,48;
                          word_sub stackpointer (word 64),64]
                         [z,48; word_sub stackpointer (word 64),64]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6);
                 memory :> bytes (word_sub stackpointer (word 64),64)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_MUL_P384_ALT_EXEC BIGNUM_MUL_P384_ALT_SAFE
   `[X19;X20;X21;X22;X23;X24;X25]` 64 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
