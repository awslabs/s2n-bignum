(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Squaring modulo p_384, the field characteristic for the NIST P-384 curve, *)
(* using a direct (non-Montgomery) Solinas-style reduction.                  *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/p384/bignum_sqr_p384_alt.o";;
 ****)

let bignum_sqr_p384_alt_mc = define_assert_from_elf "bignum_sqr_p384_alt_mc" "arm/p384/bignum_sqr_p384_alt.o"
[
  0xa9bc53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &64))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9037ff9;       (* arm_STP X25 XZR SP (Immediate_Offset (iword (&48))) *)
  0xa9401023;       (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411825;       (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  0xa9421c21;       (* arm_LDP X1 X7 X1 (Immediate_Offset (iword (&32))) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0x9b057c6a;       (* arm_MUL X10 X3 X5 *)
  0x9bc47c6b;       (* arm_UMULH X11 X3 X4 *)
  0x9b067c6c;       (* arm_MUL X12 X3 X6 *)
  0x9bc57c6d;       (* arm_UMULH X13 X3 X5 *)
  0x9b017c6e;       (* arm_MUL X14 X3 X1 *)
  0x9bc67c6f;       (* arm_UMULH X15 X3 X6 *)
  0x9bc17c70;       (* arm_UMULH X16 X3 X1 *)
  0x9b057c91;       (* arm_MUL X17 X4 X5 *)
  0xab0b014a;       (* arm_ADDS X10 X10 X11 *)
  0xba0d018b;       (* arm_ADCS X11 X12 X13 *)
  0xba0f01cc;       (* arm_ADCS X12 X14 X15 *)
  0x9b077c6d;       (* arm_MUL X13 X3 X7 *)
  0xba1001ad;       (* arm_ADCS X13 X13 X16 *)
  0x9bc77c6e;       (* arm_UMULH X14 X3 X7 *)
  0x9a1f01ce;       (* arm_ADC X14 X14 XZR *)
  0x9b067c8f;       (* arm_MUL X15 X4 X6 *)
  0x9bc57c90;       (* arm_UMULH X16 X4 X5 *)
  0xab11016b;       (* arm_ADDS X11 X11 X17 *)
  0xba0f018c;       (* arm_ADCS X12 X12 X15 *)
  0x9b017c8f;       (* arm_MUL X15 X4 X1 *)
  0xba0f01ad;       (* arm_ADCS X13 X13 X15 *)
  0x9b077c8f;       (* arm_MUL X15 X4 X7 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9a1f03ef;       (* arm_ADC X15 XZR XZR *)
  0x9bc67c91;       (* arm_UMULH X17 X4 X6 *)
  0x9bc17c93;       (* arm_UMULH X19 X4 X1 *)
  0x9bc77c94;       (* arm_UMULH X20 X4 X7 *)
  0x9b067cb5;       (* arm_MUL X21 X5 X6 *)
  0xab10018c;       (* arm_ADDS X12 X12 X16 *)
  0xba1101ad;       (* arm_ADCS X13 X13 X17 *)
  0xba1301ce;       (* arm_ADCS X14 X14 X19 *)
  0x9a1401ef;       (* arm_ADC X15 X15 X20 *)
  0x9b017cb0;       (* arm_MUL X16 X5 X1 *)
  0x9bc67cb1;       (* arm_UMULH X17 X5 X6 *)
  0x9b047c73;       (* arm_MUL X19 X3 X4 *)
  0x9b077cb4;       (* arm_MUL X20 X5 X7 *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0xba1001ce;       (* arm_ADCS X14 X14 X16 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0x9bc17cb4;       (* arm_UMULH X20 X5 X1 *)
  0x9bc37c75;       (* arm_UMULH X21 X3 X3 *)
  0x9bc77cb6;       (* arm_UMULH X22 X5 X7 *)
  0x9b017cd7;       (* arm_MUL X23 X6 X1 *)
  0xab1101ce;       (* arm_ADDS X14 X14 X17 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a160210;       (* arm_ADC X16 X16 X22 *)
  0x9b047c91;       (* arm_MUL X17 X4 X4 *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xab1701ef;       (* arm_ADDS X15 X15 X23 *)
  0x9b077cd4;       (* arm_MUL X20 X6 X7 *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc17cd6;       (* arm_UMULH X22 X6 X1 *)
  0xab160210;       (* arm_ADDS X16 X16 X22 *)
  0x9bc77cd6;       (* arm_UMULH X22 X6 X7 *)
  0x9a160294;       (* arm_ADC X20 X20 X22 *)
  0x9b077c36;       (* arm_MUL X22 X1 X7 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab130273;       (* arm_ADDS X19 X19 X19 *)
  0xba0a014a;       (* arm_ADCS X10 X10 X10 *)
  0xba0b016b;       (* arm_ADCS X11 X11 X11 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0xba0d01ad;       (* arm_ADCS X13 X13 X13 *)
  0xba0e01ce;       (* arm_ADCS X14 X14 X14 *)
  0xba0f01ef;       (* arm_ADCS X15 X15 X15 *)
  0xba100210;       (* arm_ADCS X16 X16 X16 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0x8b1702d6;       (* arm_ADD X22 X22 X23 *)
  0xba1602d6;       (* arm_ADCS X22 X22 X22 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0xba11014a;       (* arm_ADCS X10 X10 X17 *)
  0xba040164;       (* arm_ADCS X4 X11 X4 *)
  0x9b057cab;       (* arm_MUL X11 X5 X5 *)
  0xba0b018b;       (* arm_ADCS X11 X12 X11 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0xba0501a5;       (* arm_ADCS X5 X13 X5 *)
  0x9b067ccc;       (* arm_MUL X12 X6 X6 *)
  0xba0c01cc;       (* arm_ADCS X12 X14 X12 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xba0601e6;       (* arm_ADCS X6 X15 X6 *)
  0x9b017c2d;       (* arm_MUL X13 X1 X1 *)
  0xba0d020d;       (* arm_ADCS X13 X16 X13 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xba010281;       (* arm_ADCS X1 X20 X1 *)
  0x9b077cee;       (* arm_MUL X14 X7 X7 *)
  0xba0e02ce;       (* arm_ADCS X14 X22 X14 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x9a0702e7;       (* arm_ADC X7 X23 X7 *)
  0x9b037c63;       (* arm_MUL X3 X3 X3 *)
  0xd3607d8f;       (* arm_LSL X15 X12 32 *)
  0x93cc80d0;       (* arm_EXTR X16 X6 X12 32 *)
  0x93c681b1;       (* arm_EXTR X17 X13 X6 32 *)
  0xab0c0063;       (* arm_ADDS X3 X3 X12 *)
  0xba060273;       (* arm_ADCS X19 X19 X6 *)
  0xba0d014a;       (* arm_ADCS X10 X10 X13 *)
  0xba010084;       (* arm_ADCS X4 X4 X1 *)
  0xba0e016b;       (* arm_ADCS X11 X11 X14 *)
  0xba0700a5;       (* arm_ADCS X5 X5 X7 *)
  0x9a1f0134;       (* arm_ADC X20 X9 XZR *)
  0xeb0f0063;       (* arm_SUBS X3 X3 X15 *)
  0xfa100273;       (* arm_SBCS X19 X19 X16 *)
  0xfa11014a;       (* arm_SBCS X10 X10 X17 *)
  0x93cd8035;       (* arm_EXTR X21 X1 X13 32 *)
  0xfa150084;       (* arm_SBCS X4 X4 X21 *)
  0x93c181d6;       (* arm_EXTR X22 X14 X1 32 *)
  0xfa16016b;       (* arm_SBCS X11 X11 X22 *)
  0x93ce80f7;       (* arm_EXTR X23 X7 X14 32 *)
  0xfa1700a5;       (* arm_SBCS X5 X5 X23 *)
  0xd360fcf8;       (* arm_LSR X24 X7 32 *)
  0xfa180294;       (* arm_SBCS X20 X20 X24 *)
  0xda1f03f9;       (* arm_NGC X25 XZR *)
  0xab0c020c;       (* arm_ADDS X12 X16 X12 *)
  0xba060226;       (* arm_ADCS X6 X17 X6 *)
  0xba0d02ad;       (* arm_ADCS X13 X21 X13 *)
  0xba0102c1;       (* arm_ADCS X1 X22 X1 *)
  0xba0e02ee;       (* arm_ADCS X14 X23 X14 *)
  0xba070307;       (* arm_ADCS X7 X24 X7 *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0xab0f026f;       (* arm_ADDS X15 X19 X15 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0xba060084;       (* arm_ADCS X4 X4 X6 *)
  0xba0d0166;       (* arm_ADCS X6 X11 X13 *)
  0xba0100a1;       (* arm_ADCS X1 X5 X1 *)
  0xba0e0285;       (* arm_ADCS X5 X20 X14 *)
  0xba070327;       (* arm_ADCS X7 X25 X7 *)
  0x9a10032b;       (* arm_ADC X11 X25 X16 *)
  0xd3607cac;       (* arm_LSL X12 X5 32 *)
  0x93c580ed;       (* arm_EXTR X13 X7 X5 32 *)
  0xab0c00ee;       (* arm_ADDS X14 X7 X12 *)
  0xba0d00b0;       (* arm_ADCS X16 X5 X13 *)
  0x93c78171;       (* arm_EXTR X17 X11 X7 32 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0x9a1f0173;       (* arm_ADC X19 X11 XZR *)
  0xeb0c00a5;       (* arm_SUBS X5 X5 X12 *)
  0xfa0d01cc;       (* arm_SBCS X12 X14 X13 *)
  0xcb0b022b;       (* arm_SUB X11 X17 X11 *)
  0xfa0b020b;       (* arm_SBCS X11 X16 X11 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f026d;       (* arm_SBC X13 X19 XZR *)
  0xab050063;       (* arm_ADDS X3 X3 X5 *)
  0xba0c01e5;       (* arm_ADCS X5 X15 X12 *)
  0xba0b014a;       (* arm_ADCS X10 X10 X11 *)
  0xba070084;       (* arm_ADCS X4 X4 X7 *)
  0xba0d00c6;       (* arm_ADCS X6 X6 X13 *)
  0xba1f0021;       (* arm_ADCS X1 X1 XZR *)
  0xda9f23e8;       (* arm_CSETM X8 Condition_CC *)
  0x92407d09;       (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  0x92607d0b;       (* arm_AND X11 X8 (rvalue (word 18446744069414584320)) *)
  0x927ff90c;       (* arm_AND X12 X8 (rvalue (word 18446744073709551614)) *)
  0xab090063;       (* arm_ADDS X3 X3 X9 *)
  0xba0b00a5;       (* arm_ADCS X5 X5 X11 *)
  0xba0c0147;       (* arm_ADCS X7 X10 X12 *)
  0xba080084;       (* arm_ADCS X4 X4 X8 *)
  0xba0800c6;       (* arm_ADCS X6 X6 X8 *)
  0x9a080021;       (* arm_ADC X1 X1 X8 *)
  0xa9001403;       (* arm_STP X3 X5 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011007;       (* arm_STP X7 X4 X0 (Immediate_Offset (iword (&16))) *)
  0xa9020406;       (* arm_STP X6 X1 X0 (Immediate_Offset (iword (&32))) *)
  0xa9437ff9;       (* arm_LDP X25 XZR SP (Immediate_Offset (iword (&48))) *)
  0xa94263f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8c453f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&64))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_SQR_P384_ALT_EXEC = ARM_MK_EXEC_RULE bignum_sqr_p384_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the reduction. Since p_384 = 2^384 - c where                   *)
(* c = 2^128 + 2^96 - 2^32 + 1, a term 2^384 * h is congruent to c * h. The  *)
(* code forms the 2^32 * h part of c * h using lsl, extr and lsr, both for   *)
(* the 6-word h and for the 3-word part g of the first fold above 2^384, and *)
(* since g's top word g2 is <= 1 it subtracts g2 directly from its extr. The *)
(* first fold here has an intermediate sign word, and p384_wrap_lemma        *)
(* justifies ignoring the top carries out of the first fold. The first fold  *)
(* also adds 2^384, as 1 plus the carry in its top word (p384_inc_lemma).    *)
(* This makes 1 <= g, so that the result t of the second fold satisfies      *)
(* n^2 + 2^384 = q * p_384 + t with c <= t < 2^384 + p_384, and therefore    *)
(* n^2 MOD p_384 is t - 2^384 if bit 384 of t is set and t - c otherwise     *)
(* (p384_offset_lemma). The code computes this as a masked addition of       *)
(* p_384 modulo 2^384.                                                       *)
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

let p384_sign_lemma = prove
 (`!b. &(val(word_sub (word 0) (word(bitval b)):int64)):real =
       (&2 pow 64 - &1) * &(bitval b)`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let p384_inc_lemma = prove
 (`!b. val(word_add (word 1) (word(bitval b)):int64) = 1 + bitval b`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let p384_wrap_lemma = prove
 (`!k x y b c.
        &0 <= x /\ x < &2 pow k /\ &0 <= y /\ y < &2 pow k /\
        x = y + &2 pow k * (&(bitval b) - &(bitval c))
        ==> x = y`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

let p384_offset_lemma = prove
 (`!n q t z b.
        n + 2 EXP 384 = q * p_384 + t /\
        2 EXP 384 <= t + p_384 /\ t < 2 EXP 384 + p_384 /\
        (t < 2 EXP 384 <=> ~b) /\ z < 2 EXP 384 /\
        integer((&t - &z - &2 pow 384 + &(bitval(~b)) * &p_384) / &2 pow 384)
        ==> n MOD p_384 = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `384`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    SUBGOAL_THEN `n < q * p_384 <=> t < 2 EXP 384` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `&n:real = &q * &p_384 + &t - &2 pow 384` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH
       `n:real = q * p + t - e <=> n + e = q * p + t`] THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (MESON[]
       `integer x ==> x = y ==> integer y`)) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The proof of the main correctness goal, starting after the initial setup, *)
(* taking the EXEC theorem as a parameter so that it can be reused for       *)
(* inlined copies of the code, e.g. in the P-384 point operations. The       *)
(* inputs are found from the assumptions and the steps are referred to by    *)
(* number, not by register.                                                  *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_SQR_P384_ALT_TAC execth =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** The 12-word square l + 2^384 * h, doubling the cross products ***)

  ARM_ACCSTEPS_TAC execth (1--97) (1--97) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `n EXP 2 =
    bignum_of_wordlist
     [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84;
      sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96]`
  SUBST1_TAC THENL
   [EXPAND_TAC "n" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The first fold r1 = l + c * h + 2^384, with s = 2^32 * h in the   ***)
  (*** shifts and the 2^384 as 1 + carry in the top word. The sign word  ***)
  (*** from l + h + 2^384 - s and the top carry are in effect discarded, ***)
  (*** which is justified by both sides being < 2^576.                   ***)

  ARM_ACCSTEPS_TAC execth
   ((101--106) @ [108;109;110;112;114;116;118] @ (120--125) @ (127--134))
   (98--134) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; p384_inc_lemma; p384_sign_lemma]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s108; sum_s127; sum_s128; sum_s129; sum_s130; sum_s131;
        sum_s132; sum_s133; sum_s134]):real =
    &(bignum_of_wordlist
       [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist
       [sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96]) +
    &2 pow 384`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`576`; `carry_s118:bool`; `carry_s134:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL [`sum_s86:int64`; `sum_s88:int64`; `sum_s90:int64`;
                    `sum_s92:int64`; `sum_s94:int64`; `sum_s96:int64`]
             p384_shift6_lemma) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The part g = r1 DIV 2^384 has a top word g2 <= 1 ***)

  SUBGOAL_THEN `val(sum_s134:int64) <= 1` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&(bignum_of_wordlist
         [sum_s108; sum_s127; sum_s128; sum_s129; sum_s130; sum_s131;
          sum_s132; sum_s133; sum_s134]):real < &2 pow 513`
    MP_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
        can (term_match [] `&(bignum_of_wordlist l):real = a`) (concl th) &&
        free_in `sum_s134:int64` (concl th))) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; GSYM REAL_OF_NUM_LT] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN

  (*** The second fold t = r + c * g where r = r1 MOD 2^384 ***)

  ARM_ACCSTEPS_TAC execth
   [137;138;140;141;142;143;145;146;147;148;149;150;151;152;153]
   (135--153) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  FIRST_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_sub_lemma th])) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s148; sum_s149; sum_s150; sum_s151; sum_s152; sum_s153]) +
    &2 pow 384 * &(bitval carry_s153):real =
    &(bignum_of_wordlist
       [sum_s108; sum_s127; sum_s128; sum_s129; sum_s130; sum_s131]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist [sum_s132; sum_s133; sum_s134])`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`sum_s132:int64`; `sum_s133:int64`; `sum_s134:int64`]
           p384_shift3_lemma) THEN
    UNDISCH_TAC `val(sum_s134:int64) <= 1` THEN
    DISCH_THEN(fun bth ->
      ANTS_TAC THENL [MP_TAC bth THEN ARITH_TAC; ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        GEN_DECARRY_RULE [REWRITE_RULE[GSYM REAL_OF_NUM_LE] bth])) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Hence n^2 + 2^384 = (h + g) * p_384 + t where c <= t and   ***)
  (*** t < 2^384 + p_384, and bit 384 of t is the last carry      ***)

  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s148; sum_s149; sum_s150; sum_s151; sum_s152; sum_s153;
          word(bitval carry_s153)]` THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84;
      sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96] + 2 EXP 384 =
    (bignum_of_wordlist
      [sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96] +
     bignum_of_wordlist [sum_s132; sum_s133; sum_s134]) * p_384 + t /\
    2 EXP 384 <= t + p_384 /\ t < 2 EXP 384 + p_384 /\
    (t < 2 EXP 384 <=> ~carry_s153)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a`) o concl))) THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l) + b:real = a`) o concl)) THEN
    UNDISCH_TAC `val(sum_s134:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(MATCH_MP (ARITH_RULE
      `n < 2 EXP 64 ==> n <= 18446744073709551615`) (SPEC t VAL_BOUND_64)))
     [`sum_s108:int64`; `sum_s127:int64`; `sum_s128:int64`;
      `sum_s129:int64`; `sum_s130:int64`; `sum_s131:int64`;
      `sum_s132:int64`; `sum_s133:int64`;
      `sum_s148:int64`; `sum_s149:int64`; `sum_s150:int64`;
      `sum_s151:int64`; `sum_s152:int64`; `sum_s153:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    BOOL_CASES_TAC `carry_s153:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The final correction, a masked addition of p_384 modulo 2^384 ***)
  (*** giving t - c if t < 2^384 and t - 2^384 otherwise             ***)

  ARM_ACCSTEPS_TAC execth (158--163) (154--166) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC p384_offset_lemma THEN
  MAP_EVERY EXISTS_TAC
   [`bignum_of_wordlist
      [sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96] +
     bignum_of_wordlist [sum_s132; sum_s133; sum_s134]`;
    `t:num`; `carry_s153:bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "t" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384;
              VAL_WORD_BITVAL] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_CASES_TAC `carry_s153:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

(* ------------------------------------------------------------------------- *)
(* Correctness proof.                                                        *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_SQR_P384_ALT_CORRECT = time prove
 (`!z x n pc.
        nonoverlapping (word pc,0x2bc) (z,8 * 6)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_sqr_p384_alt_mc /\
                  read PC s = word(pc + 0x10) /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,6) s = n)
             (\s. read PC s = word (pc + 0x2a8) /\
                  bignum_from_memory (z,6) s = (n EXP 2) MOD p_384)
             (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15; X16; X17; X19; X20; X21; X22;
                         X23; X24; X25] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_SQR_P384_ALT_TAC BIGNUM_SQR_P384_ALT_EXEC);;

let BIGNUM_SQR_P384_ALT_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x2bc) (z,8 * 6) /\
      ALL (nonoverlapping (word_sub stackpointer (word 64),64))
          [(word pc,0x2bc); (x,8 * 6); (z,8 * 6)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_sqr_p384_alt_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x] s /\
                bignum_from_memory (x,6) s = n)
           (\s. read PC s = returnaddress /\
                bignum_from_memory (z,6) s = (n EXP 2) MOD p_384)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,8 * 6);
                       memory :> bytes(word_sub stackpointer (word 64),64)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_SQR_P384_ALT_EXEC BIGNUM_SQR_P384_ALT_CORRECT
   `[X19;X20;X21;X22;X23;X24;X25]` 64);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_sqr_p384_alt" subroutine_signatures)
    BIGNUM_SQR_P384_ALT_CORRECT
    BIGNUM_SQR_P384_ALT_EXEC;;

let BIGNUM_SQR_P384_ALT_SAFE = time prove
 (`exists f_events.
       forall e z x pc.
           nonoverlapping (word pc,700) (z,8 * 6)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_sqr_p384_alt_mc /\
                    read PC s = word (pc + 16) /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 680) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc /\
                         memaccess_inbounds e2 [x,48; z,48] [z,48]))
               (MAYCHANGE
                [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                 X15; X16; X17; X19; X20; X21; X22; X23; X24; X25] ,,
                MAYCHANGE [memory :> bytes (z,8 * 6)] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_SQR_P384_ALT_EXEC);;

let BIGNUM_SQR_P384_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,700) (z,8 * 6) /\
           ALL (nonoverlapping (word_sub stackpointer (word 64),64))
           [word pc,700; x,8 * 6; z,8 * 6]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_sqr_p384_alt_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x z pc (word_sub stackpointer (word 64))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,48; z,48; word_sub stackpointer (word 64),64]
                         [z,48; word_sub stackpointer (word 64),64]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6);
                 memory :> bytes (word_sub stackpointer (word 64),64)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_SQR_P384_ALT_EXEC BIGNUM_SQR_P384_ALT_SAFE
   `[X19;X20;X21;X22;X23;X24;X25]` 64 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
