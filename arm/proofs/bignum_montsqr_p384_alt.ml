(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Montgomery squaring modulo p_384.                                         *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/p384/bignum_montsqr_p384_alt.o";;
 ****)

let bignum_montsqr_p384_alt_mc =
  define_assert_from_elf "bignum_montsqr_p384_alt_mc" "arm/p384/bignum_montsqr_p384_alt.o"
[
  0xa9bc53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &64))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9036bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa9401023;       (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411825;       (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  0xa9421c21;       (* arm_LDP X1 X7 X1 (Immediate_Offset (iword (&32))) *)
  0xb2407fe8;       (* arm_MOV X8 (rvalue (word 4294967295)) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0x9b047c6a;       (* arm_MUL X10 X3 X4 *)
  0x9b037c6b;       (* arm_MUL X11 X3 X3 *)
  0x9bc47c6c;       (* arm_UMULH X12 X3 X4 *)
  0x9bc37c6d;       (* arm_UMULH X13 X3 X3 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x9bc57c6f;       (* arm_UMULH X15 X3 X5 *)
  0xd3607d70;       (* arm_LSL X16 X11 32 *)
  0xab0c01cc;       (* arm_ADDS X12 X14 X12 *)
  0x9b067c6e;       (* arm_MUL X14 X3 X6 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9b017c6f;       (* arm_MUL X15 X3 X1 *)
  0x9bc67c71;       (* arm_UMULH X17 X3 X6 *)
  0xba1101ef;       (* arm_ADCS X15 X15 X17 *)
  0x9b077c71;       (* arm_MUL X17 X3 X7 *)
  0x9bc17c73;       (* arm_UMULH X19 X3 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9bc77c63;       (* arm_UMULH X3 X3 X7 *)
  0x9a1f0063;       (* arm_ADC X3 X3 XZR *)
  0x9b057c93;       (* arm_MUL X19 X4 X5 *)
  0xab1301ce;       (* arm_ADDS X14 X14 X19 *)
  0x9b067c93;       (* arm_MUL X19 X4 X6 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0x9b017c93;       (* arm_MUL X19 X4 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9b077c93;       (* arm_MUL X19 X4 X7 *)
  0xba130063;       (* arm_ADCS X3 X3 X19 *)
  0x9a1f03f3;       (* arm_ADC X19 XZR XZR *)
  0x9bc57c94;       (* arm_UMULH X20 X4 X5 *)
  0xab1401ef;       (* arm_ADDS X15 X15 X20 *)
  0x9bc67c94;       (* arm_UMULH X20 X4 X6 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9bc17c94;       (* arm_UMULH X20 X4 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9bc77c94;       (* arm_UMULH X20 X4 X7 *)
  0x9a140273;       (* arm_ADC X19 X19 X20 *)
  0x9b067cb4;       (* arm_MUL X20 X5 X6 *)
  0xab140231;       (* arm_ADDS X17 X17 X20 *)
  0x9b017cb4;       (* arm_MUL X20 X5 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9b077cb4;       (* arm_MUL X20 X5 X7 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc67cb5;       (* arm_UMULH X21 X5 X6 *)
  0xab150063;       (* arm_ADDS X3 X3 X21 *)
  0x9bc17cb5;       (* arm_UMULH X21 X5 X1 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9bc77cb5;       (* arm_UMULH X21 X5 X7 *)
  0x9a150294;       (* arm_ADC X20 X20 X21 *)
  0x9b017cd5;       (* arm_MUL X21 X6 X1 *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0x9b077cd5;       (* arm_MUL X21 X6 X7 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0x9bc17cd6;       (* arm_UMULH X22 X6 X1 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9bc77cd6;       (* arm_UMULH X22 X6 X7 *)
  0x9a1602b5;       (* arm_ADC X21 X21 X22 *)
  0x9b077c36;       (* arm_MUL X22 X1 X7 *)
  0xab1602b5;       (* arm_ADDS X21 X21 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0a014a;       (* arm_ADDS X10 X10 X10 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0xba0e01ce;       (* arm_ADCS X14 X14 X14 *)
  0xba0f01ef;       (* arm_ADCS X15 X15 X15 *)
  0xba110231;       (* arm_ADCS X17 X17 X17 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0xba130273;       (* arm_ADCS X19 X19 X19 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0xba1502b5;       (* arm_ADCS X21 X21 X21 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0x8b1702d6;       (* arm_ADD X22 X22 X23 *)
  0xba1602d6;       (* arm_ADCS X22 X22 X22 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9b047c98;       (* arm_MUL X24 X4 X4 *)
  0xab10016b;       (* arm_ADDS X11 X11 X16 *)
  0xd360fd79;       (* arm_LSR X25 X11 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xab0d014a;       (* arm_ADDS X10 X10 X13 *)
  0xba18018c;       (* arm_ADCS X12 X12 X24 *)
  0xba0401c4;       (* arm_ADCS X4 X14 X4 *)
  0x9b057cad;       (* arm_MUL X13 X5 X5 *)
  0xba0d01ed;       (* arm_ADCS X13 X15 X13 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0xba050225;       (* arm_ADCS X5 X17 X5 *)
  0x9b067cce;       (* arm_MUL X14 X6 X6 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xba060266;       (* arm_ADCS X6 X19 X6 *)
  0x9b017c2e;       (* arm_MUL X14 X1 X1 *)
  0xba0e028e;       (* arm_ADCS X14 X20 X14 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xba0102a1;       (* arm_ADCS X1 X21 X1 *)
  0x9b077cef;       (* arm_MUL X15 X7 X7 *)
  0xba0f02cf;       (* arm_ADCS X15 X22 X15 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x9a0702e7;       (* arm_ADC X7 X23 X7 *)
  0xcb100151;       (* arm_SUB X17 X10 X16 *)
  0x8b1a0231;       (* arm_ADD X17 X17 X26 *)
  0xeb1a0210;       (* arm_SUBS X16 X16 X26 *)
  0xda1f0333;       (* arm_SBC X19 X25 XZR *)
  0xd3607e34;       (* arm_LSL X20 X17 32 *)
  0xab0b0273;       (* arm_ADDS X19 X19 X11 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0xeb10015f;       (* arm_CMP X10 X16 *)
  0xfa13018a;       (* arm_SBCS X10 X12 X19 *)
  0xfa150084;       (* arm_SBCS X4 X4 X21 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab140230;       (* arm_ADDS X16 X17 X20 *)
  0xd360fe11;       (* arm_LSR X17 X16 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140155;       (* arm_SUB X21 X10 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab100231;       (* arm_ADDS X17 X17 X16 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13015f;       (* arm_CMP X10 X19 *)
  0xfa110084;       (* arm_SBCS X4 X4 X17 *)
  0xfa0c01aa;       (* arm_SBCS X10 X13 X12 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab1402ad;       (* arm_ADDS X13 X21 X20 *)
  0xd360fdb1;       (* arm_LSR X17 X13 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0d0231;       (* arm_ADDS X17 X17 X13 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110144;       (* arm_SBCS X4 X10 X17 *)
  0xfa0c00a5;       (* arm_SBCS X5 X5 X12 *)
  0x9a9f27ea;       (* arm_CSET X10 Condition_CC *)
  0xab1402ac;       (* arm_ADDS X12 X21 X20 *)
  0xd360fd91;       (* arm_LSR X17 X12 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0c0231;       (* arm_ADDS X17 X17 X12 *)
  0x9a1f014a;       (* arm_ADC X10 X10 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa1100a4;       (* arm_SBCS X4 X5 X17 *)
  0xfa0a0063;       (* arm_SBCS X3 X3 X10 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402aa;       (* arm_ADDS X10 X21 X20 *)
  0xd360fd51;       (* arm_LSR X17 X10 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0a0231;       (* arm_ADDS X17 X17 X10 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110063;       (* arm_SBCS X3 X3 X17 *)
  0xfa0500c4;       (* arm_SBCS X4 X6 X5 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402a6;       (* arm_ADDS X6 X21 X20 *)
  0xd360fcd1;       (* arm_LSR X17 X6 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140075;       (* arm_SUB X21 X3 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xab060231;       (* arm_ADDS X17 X17 X6 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13007f;       (* arm_CMP X3 X19 *)
  0xfa110083;       (* arm_SBCS X3 X4 X17 *)
  0xfa0501c4;       (* arm_SBCS X4 X14 X5 *)
  0xfa1f0021;       (* arm_SBCS X1 X1 XZR *)
  0xfa1f01e5;       (* arm_SBCS X5 X15 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f03ee;       (* arm_NGC X14 XZR *)
  0xab0b02ab;       (* arm_ADDS X11 X21 X11 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba0d0084;       (* arm_ADCS X4 X4 X13 *)
  0xba0c0021;       (* arm_ADCS X1 X1 X12 *)
  0xba0a00a5;       (* arm_ADCS X5 X5 X10 *)
  0xba0600e6;       (* arm_ADCS X6 X7 X6 *)
  0x9a1f01c7;       (* arm_ADC X7 X14 XZR *)
  0xeb08016a;       (* arm_SUBS X10 X11 X8 *)
  0xba080068;       (* arm_ADCS X8 X3 X8 *)
  0xba090089;       (* arm_ADCS X9 X4 X9 *)
  0xba1f002c;       (* arm_ADCS X12 X1 XZR *)
  0xba1f00ad;       (* arm_ADCS X13 X5 XZR *)
  0xba1f00ce;       (* arm_ADCS X14 X6 XZR *)
  0xfa1f00ff;       (* arm_SBCS XZR X7 XZR *)
  0x9a8a3167;       (* arm_CSEL X7 X11 X10 Condition_CC *)
  0x9a883063;       (* arm_CSEL X3 X3 X8 Condition_CC *)
  0x9a893084;       (* arm_CSEL X4 X4 X9 Condition_CC *)
  0x9a8c3021;       (* arm_CSEL X1 X1 X12 Condition_CC *)
  0x9a8d30a5;       (* arm_CSEL X5 X5 X13 Condition_CC *)
  0x9a8e30c6;       (* arm_CSEL X6 X6 X14 Condition_CC *)
  0xa9000c07;       (* arm_STP X7 X3 X0 (Immediate_Offset (iword (&0))) *)
  0xa9010404;       (* arm_STP X4 X1 X0 (Immediate_Offset (iword (&16))) *)
  0xa9021805;       (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&32))) *)
  0xa9436bf9;       (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa94263f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8c453f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&64))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_MONTSQR_P384_ALT_EXEC = ARM_MK_EXEC_RULE bignum_montsqr_p384_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_384 = new_definition `p_384 = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319`;;

(* ------------------------------------------------------------------------- *)
(* Each Montgomery reduction step takes the current bottom word t, computes  *)
(* w = t + 2^32 * t mod 2^64 (so that w * p_384 == -t (mod 2^64)) and then   *)
(* subtracts (w * (2^384 - p_384) - t) / 2^64 from the next three words      *)
(* without any multiplications, the w * 2^384 terms being added at the end.  *)
(* With l = word_shl t 32, h = word_ushr w 32 and c the carry out of t + l,  *)
(* the instruction sequence is as follows (symbolic names, not registers):   *)
(*                                                                           *)
(*   lsl  l, t, #32      sub  t', a1, l       cmp  a1, v                     *)
(*   adds w, t, l        subs v, l, h'        sbcs a2', a2, u                *)
(*   lsr  h, w, #32      sbc  r, h, xzr       sbcs a3', a3, u'               *)
(*   cinc h', h, cs      add  t', t', h'      cset d, lo                     *)
(*                       adds u, r, w                                        *)
(*                       adc  u', xzr, xzr                                   *)
(*                                                                           *)
(* where the new bottom word t' = a1 - v is computed off the borrow chain,   *)
(* and d is a borrow deferred into the next step's u'. The lemmas below      *)
(* eliminate l and h in favour of w, show that the sbc never borrows, and    *)
(* justify the use of t' for the (discarded) result of the cmp. The tactic   *)
(* P384_ALT_MONTRED_TAC applies them to every such step that it finds, which *)
(* makes it independent of both register allocation and step numbers.        *)
(* ------------------------------------------------------------------------- *)

let P384_ALT_SHL_CONG = prove
 (`!e c w t k l:num.
        e * e * c + w = t + l /\ k * (e * e) + l = e * t
        ==> (e * w == e * t) (mod (e * e))`,
  NUMBER_TAC);;

let P384_ALT_SHL_WORD = prove
 (`!(t:int64) (w:int64) c.
        2 EXP 64 * bitval c + val w = val t + val(word_shl t 32)
        ==> word_shl w 32 = word_shl t 32`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; DIMINDEX_64; GSYM CONG] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`] THEN
  DISCH_TAC THEN MATCH_MP_TAC P384_ALT_SHL_CONG THEN
  MAP_EVERY EXISTS_TAC
   [`bitval c`; `(2 EXP 32 * val(t:int64)) DIV (2 EXP 32 * 2 EXP 32)`;
    `(2 EXP 32 * val(t:int64)) MOD (2 EXP 32 * 2 EXP 32)`] THEN
  REWRITE_TAC[DIVISION_SIMP] THEN
  FIRST_X_ASSUM(MP_TAC) THEN REWRITE_TAC[MULT_ASSOC]);;

let P384_ALT_SHL_LEMMA = prove
 (`!(t:int64) (w:int64) (h:int64) (m:int64) c.
        &2 pow 64 * &(bitval c) + &(val w):real =
        &(val t) + &(val(word_shl t 32)) /\
        &2 pow 64 * &(val h) + &(val m):real = &2 pow 32 * &(val w) /\
        word_shl w 32 = m
        ==> &(val(word_shl t 32)):real =
            &(val w) - &(val t) + &2 pow 64 * &(bitval c) /\
            &(val h):real =
            (&4294967295 * &(val w) + &(val t)) / &2 pow 64 - &(bitval c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM))) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP P384_ALT_SHL_WORD o
              REWRITE_RULE[REAL_OF_NUM_CLAUSES]) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

let P384_ALT_CINC_LEMMA = prove
 (`!(h:int64) (w:int64) (t:int64) c.
        &(val h):real =
        (&4294967295 * &(val w) + &(val t)) / &2 pow 64 - &(bitval c)
        ==> &(val(if c then word_add h (word 1) else h)):real =
            &(val h) + &(bitval c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(h:int64) < 2 EXP 33` ASSUME_TAC THENL
   [MAP_EVERY (MP_TAC o C ISPEC VAL_BOUND_64) [`w:int64`; `t:int64`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN
    BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REAL_ARITH_TAC;
    BOOL_CASES_TAC `c:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES; REAL_ADD_RID] THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64; REAL_OF_NUM_ADD] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `val(h:int64) < 2 EXP 33` THEN ARITH_TAC]);;

let P384_ALT_NOBORROW_LEMMA = prove
 (`!(t:int64) (w:int64) (h:int64) (v:int64) (s:int64) c b b'.
        &(val(word_shl t 32)):real =
        &(val w) - &(val t) + &2 pow 64 * &(bitval c) /\
        --(&2 pow 64) * &(bitval b) + &(val v):real =
        &(val(word_shl t 32)) - (&(val h) + &(bitval c)) /\
        --(&2 pow 64) * &(bitval b') + &(val s):real =
        &(val h) - &0 - &(bitval b)
        ==> ~b'`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (MP_TAC o C ISPEC VAL_BOUND_64)
   [`t:int64`; `v:int64`; `s:int64`] THEN
  REWRITE_TAC[ARITH_RULE `x < 2 EXP 64 <=> x + 1 <= 2 EXP 64`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  MAP_EVERY BOOL_CASES_TAC [`b':bool`; `b:bool`; `c:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

let P384_ALT_CMP_LEMMA = prove
 (`!(a:int64) (s1:int64) (s2:int64) (v:int64) (s3:int64)
    c1 c2 b c3 (l:real) (k:real).
        --(&2 pow 64) * &(bitval b) + &(val v):real = l - k /\
        --(&2 pow 64) * &(bitval c1) + &(val s1):real = &(val a) - l /\
        &2 pow 64 * &(bitval c2) + &(val s2):real = &(val s1) + k /\
        --(&2 pow 64) * &(bitval c3) + &(val s3):real = &(val a) - &(val v)
        ==> s3 = s2`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (MP_TAC o C ISPEC VAL_BOUND_64) [`s2:int64`; `s3:int64`] THEN
  REWRITE_TAC[GSYM VAL_EQ; GSYM REAL_OF_NUM_EQ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  MAP_EVERY BOOL_CASES_TAC [`c1:bool`; `c2:bool`; `b:bool`; `c3:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

let P384_ALT_TOPWORD_LEMMA = prove
 (`!(s:int64) c b c' (l:real).
        &2 pow 64 * &(bitval c') + &(val s):real =
        &(val(word_sub (word 0) (word(bitval b):int64))) + &(bitval c) /\
        &0 <= l /\ l < &2 pow 384 /\
        &0 <= l + &2 pow 384 * (&(bitval c) - &(bitval b))
        ==> &(val s):real = &(bitval c) - &(bitval b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_SUB_LZERO; REAL_VAL_WORD_MASK; DIMINDEX_64] THEN
  MP_TAC(ISPEC `s:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  MAP_EVERY BOOL_CASES_TAC [`c:bool`; `b:bool`; `c':bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Process all the Montgomery steps in the accumulated assumptions: each is  *)
(* located by its "adds w, t, l" fact, and the other facts are found from    *)
(* that by matching. Afterwards l and h are gone, w is a free atom, and the  *)
(* remaining facts are all in standard form for DESUM_RULE.                  *)
(* ------------------------------------------------------------------------- *)

let P384_ALT_MONTRED_TAC =
  let shl_th = REWRITE_RULE[IMP_CONJ] P384_ALT_SHL_LEMMA
  and nob_th = REWRITE_RULE[IMP_CONJ] P384_ALT_NOBORROW_LEMMA
  and cmp_th = REWRITE_RULE[IMP_CONJ] P384_ALT_CMP_LEMMA
  and wpat = `&2 pow 64 * &(bitval c) + &(val(w:int64)):real =
              &(val(t:int64)) + &(val(word_shl t 32))` in
  let chain th asl = tryfind (fun (_,a) -> a,MATCH_MP th a) asl in
  let rm th = UNDISCH_THEN (concl th) (K ALL_TAC) in
  let step thw (asl,g) =
    let thl,th1 = chain (MATCH_MP shl_th thw) asl in
    let thm,th2 = chain th1 asl in
    let ldef,hdef = CONJ_PAIR th2 in
    let cth = MATCH_MP P384_ALT_CINC_LEMMA hdef in
    (rm thw THEN rm thl THEN rm thm THEN
     RULE_ASSUM_TAC(REWRITE_RULE[cth]) THEN
     W(fun (asl,g) ->
       let thv,th3 = chain (MATCH_MP nob_th ldef) asl in
       let _,nob = chain th3 asl in
       let ths,th5 = chain (MATCH_MP cmp_th thv) asl in
       let thd,th6 = chain th5 asl in
       let _,eq = chain th6 asl in
       rm ths THEN rm thd THEN
       RULE_ASSUM_TAC(REWRITE_RULE[eq; EQF_INTRO nob; BITVAL_CLAUSES]) THEN
       RULE_ASSUM_TAC(REWRITE_RULE[ldef; hdef]))) (asl,g) in
  W(fun (asl,g) ->
    let thws = filter (can (term_match [] wpat) o concl) (map snd asl) in
    MAP_EVERY step thws);;

(* ------------------------------------------------------------------------- *)
(* Show that the carries out of the given steps (adc or add instructions     *)
(* that do not set flags) are zero, using DECARRY_RULE on just the facts     *)
(* that the relevant carry depends on, the sums being treated as atoms.      *)
(* ------------------------------------------------------------------------- *)

let P384_ALT_DECARRY_TAC =
  let hiof th = try rand(lhand(lhand(concl th))) with Failure _ -> `F` in
  let isatom t =
    is_comb t && rator t = `real_of_num` && is_comb(rand t) &&
    (rator(rand t) = `bitval` ||
     (try fst(dest_const(rator(rand t))) = "val" with Failure _ -> false)) in
  let cone ths a0 =
    let rec grow facts ats =
      match ats with
        [] -> facts
      | a::rest ->
          let fs = filter (fun th -> hiof th = a &&
                                     not(exists (fun f -> concl f = concl th)
                                                facts)) ths in
          grow (fs @ facts)
               (itlist (fun th l -> find_terms isatom (rand(concl th)) @ l)
                       fs rest) in
    let fs = grow [] [a0] in
    filter (fun th -> exists (fun f -> concl f = concl th) fs) ths in
  fun ns ->
    ACCUMULATOR_ASSUM_LIST
     (fun ths ->
        let zth n =
          let a0 = mk_comb(`real_of_num`,
                     mk_comb(`bitval`,
                             mk_var("carry_s"^string_of_int n,`:bool`))) in
          find (fun th -> concl th = mk_eq(a0,`&0:real`))
               (DECARRY_RULE(cone ths a0)) in
        RULE_ASSUM_TAC(REWRITE_RULE(map zth ns)));;

(* ------------------------------------------------------------------------- *)
(* The top carry out of the squaring (the adc at step 102, which does not    *)
(* set flags) is not zero for local reasons: it is only because a^2 < 2^768  *)
(* that the topmost diagonal addition cannot overflow.                       *)
(* ------------------------------------------------------------------------- *)

let P384_ALT_SQRTOP_LEMMA = prove
 (`!c n a. 2 EXP 768 * bitval c + n = a EXP 2 ==> a < 2 EXP 384 ==> ~c`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `a EXP 2 < (2 EXP 384) EXP 2` MP_TAC THENL
   [ASM_REWRITE_TAC[EXP_MONO_LT; ARITH_EQ];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Core of the proof, shared by the "Montgomery" and "almost-Montgomery"     *)
(* versions and usable for inlined instances (just pass a different EXEC     *)
(* theorem, provided the inlined code has the same instruction sequence).    *)
(* It simulates the body up to the pre-reduced 7-word result t and proves    *)
(* 2^384 * t = a^2 + p_384 * w where w is formed from the six multipliers.   *)
(* Everything is in terms of step numbers, not registers.                    *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MONTSQR_P384_ALT_CORE_TAC execth =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** Simulate up to the end of the addition of the w * 2^384 terms ***)

  ARM_ACCSTEPS_TAC execth
   [6; 7; 10; 13; 14; 15; 16; 18; 19; 21; 23; 24; 25; 26; 27; 28; 29; 30; 31;
    34; 36; 38; 40; 41; 42; 43; 44; 45; 46; 49; 51; 53; 54; 55; 56; 57; 60;
    62; 63; 64; 66; 67; 68; 69; 70; 71; 72; 73; 74; 76; 77; 79; 80; 81; 84;
    85; 86; 87; 88; 90; 91; 92; 94; 95; 96; 98; 99; 100; 102; 103; 104; 105;
    106; 108; 110; 111; 112; 114; 115; 117; 118; 119; 120; 122; 123; 124;
    125; 126; 128; 129; 131; 132; 133; 134; 136; 137; 138; 139; 140; 142;
    143; 145; 146; 147; 148; 150; 151; 152; 153; 154; 156; 157; 159; 160;
    161; 162; 164; 165; 166; 167; 168; 170; 171; 173; 174; 175; 176; 177;
    178; 179; 180; 181; 182; 183; 184; 186; 187; 188; 189; 190; 191; 192]
   (1--192) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; COND_SWAP; GSYM WORD_BITVAL]) THEN

  (*** Analyze the Montgomery steps and the non-flag-setting carries ***)

  P384_ALT_MONTRED_TAC THEN
  P384_ALT_DECARRY_TAC [23; 40; 53; 62; 76; 123; 137; 151; 165; 178] THEN

  (*** The top carry of the squaring, using the full 12-word square ***)

  SUBGOAL_THEN
   `2 EXP 768 * bitval carry_s102 +
    bignum_of_wordlist
     [mullo_s7; sum_s84; sum_s85; sum_s86; sum_s88; sum_s90; sum_s92;
      sum_s94; sum_s96; sum_s98; sum_s100; sum_s102] =
    a EXP 2`
  MP_TAC THENL
   [EXPAND_TAC "a" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP P384_ALT_SQRTOP_LEMMA) THEN ANTS_TAC THENL
     [EXPAND_TAC "a" THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      DISCH_THEN(fun th ->
        RULE_ASSUM_TAC(REWRITE_RULE[th; BITVAL_CLAUSES]))]] THEN

  (*** The main identity, with the top word as a signed carry ***)

  SUBGOAL_THEN
   `&2 pow 384 *
    (&(bignum_of_wordlist
        [sum_s186; sum_s187; sum_s188; sum_s189; sum_s190; sum_s191]) +
     &2 pow 384 * (&(bitval carry_s191) - &(bitval carry_s184))):real =
    &a pow 2 +
    &p_384 * &(bignum_of_wordlist
                 [sum_s80; sum_s114; sum_s128; sum_s142; sum_s156; sum_s170])`
  ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** Hence the top word sum_s192 is that signed carry ***)

  SUBGOAL_THEN
   `&(val(sum_s192:int64)):real =
    &(bitval carry_s191) - &(bitval carry_s184)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P384_ALT_TOPWORD_LEMMA THEN
    MAP_EVERY EXISTS_TAC
     [`carry_s192:bool`;
      `&(bignum_of_wordlist
          [sum_s186; sum_s187; sum_s188; sum_s189; sum_s190;
           sum_s191]):real`] THEN
    ASM_REWRITE_TAC[REAL_POS] THEN CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      FIRST_X_ASSUM(MP_TAC o check
       (can (term_match [] `&2 pow 384 * x:real = y`) o concl)) THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= y ==> &2 pow 384 * x:real = y ==> &0 <= x`) THEN
      REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0]];
    ALL_TAC] THEN

  (*** So we get the key identity for the full 7-word result t ***)

  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s186; sum_s187; sum_s188; sum_s189; sum_s190; sum_s191;
          sum_s192]` THEN
  SUBGOAL_THEN
   `2 EXP 384 * t =
    a EXP 2 +
    p_384 * bignum_of_wordlist
             [sum_s80; sum_s114; sum_s128; sum_s142; sum_s156; sum_s170]`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,1);
                BIGNUM_OF_WORDLIST_SING] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&(val(sum_s192:int64)):real = x`) o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&2 pow 384 * x:real = y`) o concl)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The final correction, again shared. Given the bound on t, which is used   *)
(* only in the callers, this sets up the final state with the comparison     *)
(* flag replaced by t < p_384.                                               *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MONTSQR_P384_ALT_FINAL_TAC execth =
  ARM_ACCSTEPS_TAC execth (193--199) (193--208) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM WORD_BITVAL; COND_SWAP; REAL_BITVAL_NOT]) THEN
  SUBGOAL_THEN `carry_s199 <=> t < p_384` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
    SUBGOAL_THEN
     `&2 pow 448 * &(bitval carry_s199) + &t - &p_384:real =
      &(bignum_of_wordlist
         [sum_s193; sum_s194; sum_s195; sum_s196; sum_s197; sum_s198;
          sum_s199])`
    SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[]];
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The full proof of the Montgomery version, starting after the initial      *)
(* setup of the goal.                                                        *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MONTSQR_P384_ALT_TAC execth =

  (*** Globalize the a EXP 2 <= 2 EXP 384 * p_384  assumption ***)

  ASM_CASES_TAC `a EXP 2 <= 2 EXP 384 * p_384` THENL
   [ASM_REWRITE_TAC[]; ARM_SIM_TAC execth (1--208)] THEN

  (*** The main part and the bound on t ***)

  BIGNUM_MONTSQR_P384_ALT_CORE_TAC execth THEN
  SUBGOAL_THEN `t < 2 * p_384 /\ (2 EXP 384 * t == a EXP 2) (mod p_384)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
        `ab <= 2 EXP 384 * p
         ==> 2 EXP 384 * t < ab + 2 EXP 384 * p ==> t < 2 * p`)) THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
      REWRITE_TAC[ARITH_RULE
       `p * w < 2 EXP 384 * p <=> w * p < 2 EXP 384 * p`] THEN
      REWRITE_TAC[LT_MULT_RCANCEL; p_384; ARITH_EQ] THEN
      MATCH_MP_TAC(ARITH_RULE `x < 2 EXP (64 * 6) ==> x < 2 EXP 384`) THEN
      MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
      REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
       (NUMBER_RULE `!x y p w:num. x = y + p * w ==> (x == y) (mod p)`))];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Final correction stage ***)

  BIGNUM_MONTSQR_P384_ALT_FINAL_TAC execth THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `t MOD p_384` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == ab) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * ab) (mod p)`)) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV] THEN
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

let BIGNUM_MONTSQR_P384_ALT_CORRECT = time prove
 (`!z x a pc.
        nonoverlapping (word pc,0x364) (z,8 * 6)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_montsqr_p384_alt_mc /\
                  read PC s = word(pc + 0x10) /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,6) s = a)
             (\s. read PC s = word (pc + 0x350) /\
                  (a EXP 2 <= 2 EXP 384 * p_384
                   ==> bignum_from_memory (z,6) s =
                       (inverse_mod p_384 (2 EXP 384) * a EXP 2) MOD p_384))
             (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10;
                         X11; X12; X13; X14; X15; X16; X17; X19; X20;
                         X21; X22; X23; X24; X25; X26] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `a:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_MONTSQR_P384_ALT_TAC BIGNUM_MONTSQR_P384_ALT_EXEC);;

let BIGNUM_MONTSQR_P384_ALT_SUBROUTINE_CORRECT = time prove
 (`!z x a pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x364) (z,8 * 6) /\
      ALL (nonoverlapping (word_sub stackpointer (word 64),64))
          [(word pc,0x364); (x,8 * 6); (z,8 * 6)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_montsqr_p384_alt_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x] s /\
                bignum_from_memory (x,6) s = a)
           (\s. read PC s = returnaddress /\
                (a EXP 2 <= 2 EXP 384 * p_384
                 ==> bignum_from_memory (z,6) s =
                     (inverse_mod p_384 (2 EXP 384) * a EXP 2) MOD p_384))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,8 * 6);
                       memory :> bytes(word_sub stackpointer (word 64),64)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_MONTSQR_P384_ALT_EXEC BIGNUM_MONTSQR_P384_ALT_CORRECT
   `[X19;X20;X21;X22;X23;X24;X25;X26]` 64);;

(* ------------------------------------------------------------------------- *)
(* Show that it also works as "almost-Montgomery" if desired. That is, even  *)
(* without the further range assumption on inputs we still get a congruence. *)
(* But the output, still 384 bits, may then not be fully reduced mod p_384.  *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_AMONTSQR_P384_ALT_CORRECT = time prove
 (`!z x a pc.
        nonoverlapping (word pc,0x364) (z,8 * 6)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_montsqr_p384_alt_mc /\
                  read PC s = word(pc + 0x10) /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,6) s = a)
             (\s. read PC s = word (pc + 0x350) /\
                  (bignum_from_memory (z,6) s ==
                   inverse_mod p_384 (2 EXP 384) * a EXP 2) (mod p_384))
             (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10;
                         X11; X12; X13; X14; X15; X16; X17; X19; X20;
                         X21; X22; X23; X24; X25; X26] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `a:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** The main part and the bound on t ***)

  BIGNUM_MONTSQR_P384_ALT_CORE_TAC BIGNUM_MONTSQR_P384_ALT_EXEC THEN
  SUBGOAL_THEN
   `t < 2 EXP 384 + p_384 /\ (2 EXP 384 * t == a EXP 2) (mod p_384)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE
       `2 EXP 384 * t <= (2 EXP 384 - 1) EXP 2 + (2 EXP 384 - 1) * p
        ==> t < 2 EXP 384 + p`) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN
      REWRITE_TAC[EXP_2; bignum_of_wordlist; p_384] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
       (NUMBER_RULE `!x y p w:num. x = y + p * w ==> (x == y) (mod p)`))];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Final correction stage ***)

  BIGNUM_MONTSQR_P384_ALT_FINAL_TAC BIGNUM_MONTSQR_P384_ALT_EXEC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == ab) (mod p)
        ==> (e * i == 1) (mod p) /\ (s == t) (mod p)
            ==> (s == i * ab) (mod p)`)) THEN
  REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC(NUMBER_RULE `!b:num. x + b * p = y ==> (x == y) (mod p)`) THEN
  EXISTS_TAC `bitval(p_384 <= t)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a + b:real = c <=> c - b = a`] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN CONJ_TAC THENL
   [UNDISCH_TAC `t < 2 EXP 384 + p_384` THEN
    REWRITE_TAC[bitval; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  CONJ_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
  REWRITE_TAC[bitval; GSYM NOT_LT; COND_SWAP] THEN COND_CASES_TAC THEN
  EXPAND_TAC "t" THEN REWRITE_TAC[bignum_of_wordlist] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST (MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[BITVAL_CLAUSES; p_384] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REAL_INTEGER_TAC);;

let BIGNUM_AMONTSQR_P384_ALT_SUBROUTINE_CORRECT = time prove
 (`!z x a pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x364) (z,8 * 6) /\
      ALL (nonoverlapping (word_sub stackpointer (word 64),64))
          [(word pc,0x364); (x,8 * 6); (z,8 * 6)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_montsqr_p384_alt_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x] s /\
                bignum_from_memory (x,6) s = a)
           (\s. read PC s = returnaddress /\
                (bignum_from_memory (z,6) s ==
                 inverse_mod p_384 (2 EXP 384) * a EXP 2) (mod p_384))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,8 * 6);
                       memory :> bytes(word_sub stackpointer (word 64),64)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_MONTSQR_P384_ALT_EXEC BIGNUM_AMONTSQR_P384_ALT_CORRECT
   `[X19;X20;X21;X22;X23;X24;X25;X26]` 64);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_montsqr_p384_alt" subroutine_signatures)
    BIGNUM_MONTSQR_P384_ALT_CORRECT
    BIGNUM_MONTSQR_P384_ALT_EXEC;;

let BIGNUM_MONTSQR_P384_ALT_SAFE = time prove
 (`exists f_events.
       forall e z x pc.
           nonoverlapping (word pc,868) (z,8 * 6)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_montsqr_p384_alt_mc /\
                    read PC s = word (pc + 16) /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 848) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc /\
                         memaccess_inbounds e2 [x,48; z,48] [z,48]))
               (MAYCHANGE
                [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                 X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26] ,,
                MAYCHANGE [memory :> bytes (z,8 * 6)] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MONTSQR_P384_ALT_EXEC);;

let BIGNUM_MONTSQR_P384_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,868) (z,8 * 6) /\
           ALL (nonoverlapping (word_sub stackpointer (word 64),64))
           [word pc,868; x,8 * 6; z,8 * 6]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                    bignum_montsqr_p384_alt_mc /\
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
   BIGNUM_MONTSQR_P384_ALT_EXEC BIGNUM_MONTSQR_P384_ALT_SAFE
   `[X19;X20;X21;X22;X23;X24;X25;X26]` 64 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
