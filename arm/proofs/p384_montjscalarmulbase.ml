(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the NIST P-384 generator by a folded signed      *)
(* multi-comb ("Hamburg comb") with a 46176-byte table of affine multiples,  *)
(* using doublings and mixed additions in Montgomery-Jacobian coordinates.   *)
(* The mathematics of the comb is in common/p384_signed_comb.ml.             *)
(*                                                                           *)
(* The code reduces the scalar mod n_384, folds it, and writes the 57        *)
(* (index, mask) pairs of the comb digits to the stack. Then for positions   *)
(* i = 6 downto 0 the accumulator is doubled (if i < 6) and the comb digits  *)
(* d(7,i), d(6,i), ..., d(0,i) are added by mixed additions. Each table      *)
(* lookup is a constant-time scan of a whole table row: the first two by     *)
(* separate loops, the others interleaved with the preceding mixed addition  *)
(* (the local subroutine p384_montjmixadd_scan). The doubling is a local     *)
(* copy of p384_montjdouble. Finally -G is added, the sum being used if the  *)
(* folded scalar is even, and the result is negated if the scalar was        *)
(* folded. The table holds the Montgomery forms of the affine coordinates.   *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/p384_montjdouble.ml";;

(* p384_montjdouble.ml adds the splitting of 128-bit memory reads into two   *)
(* 64-bit ones to the early rewrites of every step tactic. The proofs below  *)
(* about the 128-bit loads and stores of table entries need these reads      *)
(* whole, so take that rule out again.                                       *)

extra_early_rewrite_rules :=
  let th = el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT) in
  filter (fun th' -> not(aconv (concl th') (concl th)))
         !extra_early_rewrite_rules;;

needs "arm/proofs/p384_montjmixadd.ml";;
needs "common/p384_signed_comb.ml";;

(* ARM-side bridging, not part of the common file: the Montgomery affine    *)
(* pair representation represents2_p384 of arm/proofs/p384_montjmixadd.ml   *)
(* in terms of the SOME(&x,&y) form of HMB_ENTRY_THM and HMB_NEG_G_THM. The *)
(* table stores the Montgomery forms (2^384 * x) MOD p_384 and              *)
(* (2^384 * y) MOD p_384 of the coordinates.                                *)

let HMB_REPRESENTS2_P384 = prove
 (`!P x y. represents2_p384 P (x,y) <=>
           x < p_384 /\ y < p_384 /\
           P = SOME(&((inverse_mod p_384 (2 EXP 384) * x) MOD p_384),
                    &((inverse_mod p_384 (2 EXP 384) * y) MOD p_384))`,
  REWRITE_TAC[represents2_p384; paired; montgomery_decode;
              INT_OF_NUM_REM] THEN
  MESON_TAC[]);;

let HMB_MONT_DECODE_ENCODE = prove
 (`!x. x < p_384
       ==> (inverse_mod p_384 (2 EXP 384) * (2 EXP 384 * x) MOD p_384)
           MOD p_384 = x`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MOD_UNIQUE] THEN
  REWRITE_TAC[CONG] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
   `(i * e == 1) (mod p) ==> (i * e * x == x) (mod p)`) THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ] THEN
  REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let HMB_REPRESENTS2_MONT = prove
 (`!P x y. x < p_384 /\ y < p_384 /\ P = SOME(&x,&y)
           ==> represents2_p384 P ((2 EXP 384 * x) MOD p_384,
                                   (2 EXP 384 * y) MOD p_384)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HMB_REPRESENTS2_P384; HMB_MONT_DECODE_ENCODE] THEN
  REWRITE_TAC[MOD_LT_EQ; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

(* From |- P = SOME(&x,&y) with numerals x, y < p_384, prove               *)
(* |- represents2_p384 P (x',y') with x', y' the Montgomery forms of x, y  *)
(* as numerals.                                                             *)

let HMB_REPRESENTS2_RULE th =
  let p,r = dest_eq(concl th) in
  let x,y = dest_pair(rand r) in
  let ltth t = EQT_ELIM((REWRITE_CONV[p_384] THENC NUM_REDUCE_CONV)
                 (mk_binop `(<):num->num->bool` (rand t) `p_384`)) in
  let th1 = MP (SPECL [p; rand x; rand y] HMB_REPRESENTS2_MONT)
               (CONJ (ltth x) (CONJ (ltth y) th)) in
  CONV_RULE(RAND_CONV(REWRITE_CONV[p_384] THENC NUM_REDUCE_CONV)) th1;;

(* |- represents2_p384 (group_zpow p384_group G_384 (hmb_entry m idx))     *)
(*      (x,y) for the table entry, and the same for -G.                     *)

let HMB_ENTRY_REPRESENTS2 m idx = HMB_REPRESENTS2_RULE (HMB_ENTRY_THM m idx);;

let HMB_NEG_G_REPRESENTS2 = HMB_REPRESENTS2_RULE HMB_NEG_G_THM;;

(* Negation in the Montgomery domain: p_384 - y represents the negation of  *)
(* a nonzero value y.                                                       *)

let HMB_MONT_NEG = prove
 (`!y. y < p_384 /\ ~((inverse_mod p_384 (2 EXP 384) * y) MOD p_384 = 0)
       ==> (inverse_mod p_384 (2 EXP 384) * (p_384 - y)) MOD p_384 =
           p_384 - (inverse_mod p_384 (2 EXP 384) * y) MOD p_384`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `i = inverse_mod p_384 (2 EXP 384)` THEN
  SUBGOAL_THEN `(i * y) MOD p_384 < p_384` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; p_384] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[MOD_UNIQUE] THEN CONJ_TAC THENL
   [DISJ2_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[num_congruent] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; GSYM INT_OF_NUM_MUL;
               GSYM INT_OF_NUM_REM] THEN
  SUBGOAL_THEN `((&i * &y) rem &p_384 == &i * &y) (mod &p_384)` MP_TAC THENL
   [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
  SPEC_TAC(`(&i * &y) rem &p_384`,`r:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* The selected, possibly negated, entry represents d(m,i) * G: the form   *)
(* consumed by the mixed addition. The negation p_384 - y needs y <> 0.    *)

let HMB_COMB_REPRESENTS2 = prove
 (`!u m i x y.
        represents2_p384
         (group_zpow p384_group G_384 (hmb_entry m (hmb_idx u m i))) (x,y)
        ==> represents2_p384
             (group_zpow p384_group G_384 (hmb_comb u m i))
             (x,if hmb_neg u m i then p_384 - y else y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HMB_REPRESENTS2_P384] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((inverse_mod p_384 (2 EXP 384) * y) MOD p_384 = 0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`&((inverse_mod p_384 (2 EXP 384) * x) MOD p_384):int`;
      `&((inverse_mod p_384 (2 EXP 384) * y) MOD p_384):int`]
     HMB_P384_Y_NONZERO) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC GROUP_ZPOW THEN
      REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384];
      REWRITE_TAC[INT_OF_NUM_EQ]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HMB_COMB_AFFINE) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[HMB_MONT_NEG] THEN
  SUBGOAL_THEN `~(y = 0)` MP_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES; MOD_0]) THEN
    ASM_MESON_TAC[];
    ASM_ARITH_TAC]);;

(**** print_literal_relocs_from_elf "arm/p384/p384_montjscalarmulbase.o";;
 ****)

let p384_montjscalarmulbase_mc,p384_montjscalarmulbase_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "p384_montjscalarmulbase_table"
      | "_p384_montjscalarmulbase_table"
        -> "p384_montjscalarmulbase_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "p384_montjscalarmulbase_mc"
    "arm/p384/p384_montjscalarmulbase.o"
(fun w BL ADR ADRP ADD_rri64 -> [
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf73fb;         (* arm_STP X27 X28 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bfd;         (* arm_STP X29 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd11443ff;         (* arm_SUB SP SP (rvalue (word 1296)) *)
  w 0xaa0003f5;         (* arm_MOV X21 X0 *)
  w 0xa9401023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  w 0xd2852e6f;         (* arm_MOV X15 (rvalue (word 10611)) *)
  w 0xf2b998af;         (* arm_MOVK X15 (word 52421) 16 *)
  w 0xf2c32d4f;         (* arm_MOVK X15 (word 6506) 32 *)
  w 0xf2fd9d8f;         (* arm_MOVK X15 (word 60652) 48 *)
  w 0xa9411825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  w 0xd294ef50;         (* arm_MOV X16 (rvalue (word 42874)) *)
  w 0xf2a91610;         (* arm_MOVK X16 (word 18608) 16 *)
  w 0xf2c1b650;         (* arm_MOVK X16 (word 3506) 32 *)
  w 0xf2eb0350;         (* arm_MOVK X16 (word 22554) 48 *)
  w 0xa9422027;         (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&32))) *)
  w 0xd285bbf1;         (* arm_MOV X17 (rvalue (word 11743)) *)
  w 0xf2be86f1;         (* arm_MOVK X17 (word 62519) 16 *)
  w 0xf2c9b031;         (* arm_MOVK X17 (word 19841) 32 *)
  w 0xf2f8ec71;         (* arm_MOVK X17 (word 51043) 48 *)
  w 0xeb0f0069;         (* arm_SUBS X9 X3 X15 *)
  w 0xfa10008a;         (* arm_SBCS X10 X4 X16 *)
  w 0xfa1100ab;         (* arm_SBCS X11 X5 X17 *)
  w 0xba1f00cc;         (* arm_ADCS X12 X6 XZR *)
  w 0xba1f00ed;         (* arm_ADCS X13 X7 XZR *)
  w 0xba1f010e;         (* arm_ADCS X14 X8 XZR *)
  w 0x9a893063;         (* arm_CSEL X3 X3 X9 Condition_CC *)
  w 0x9a8a3084;         (* arm_CSEL X4 X4 X10 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c30c6;         (* arm_CSEL X6 X6 X12 Condition_CC *)
  w 0x9a8d30e7;         (* arm_CSEL X7 X7 X13 Condition_CC *)
  w 0x9a8e3108;         (* arm_CSEL X8 X8 X14 Condition_CC *)
  w 0x92800000;         (* arm_MOVN X0 (word 0) 0 *)
  w 0xeb0301e9;         (* arm_SUBS X9 X15 X3 *)
  w 0xfa04020a;         (* arm_SBCS X10 X16 X4 *)
  w 0xfa05022b;         (* arm_SBCS X11 X17 X5 *)
  w 0xfa06000c;         (* arm_SBCS X12 X0 X6 *)
  w 0xfa07000d;         (* arm_SBCS X13 X0 X7 *)
  w 0xda08000e;         (* arm_SBC X14 X0 X8 *)
  w 0xd292972f;         (* arm_MOV X15 (rvalue (word 38073)) *)
  w 0xf2accc4f;         (* arm_MOVK X15 (word 26210) 16 *)
  w 0xf2c196af;         (* arm_MOVK X15 (word 3253) 32 *)
  w 0xf2eececf;         (* arm_MOVK X15 (word 30326) 48 *)
  w 0xd28a77b0;         (* arm_MOV X16 (rvalue (word 21437)) *)
  w 0xf2a48b10;         (* arm_MOVK X16 (word 9304) 16 *)
  w 0xf2c0db30;         (* arm_MOVK X16 (word 1753) 32 *)
  w 0xf2f581b0;         (* arm_MOVK X16 (word 44045) 48 *)
  w 0xd292ddf1;         (* arm_MOV X17 (rvalue (word 38639)) *)
  w 0xf2bf4371;         (* arm_MOVK X17 (word 64027) 16 *)
  w 0xf2d4d811;         (* arm_MOVK X17 (word 42688) 32 *)
  w 0xf2fc7631;         (* arm_MOVK X17 (word 58289) 48 *)
  w 0x92f00001;         (* arm_MOVN X1 (word 32768) 48 *)
  w 0xeb0301ff;         (* arm_CMP X15 X3 *)
  w 0xfa04021f;         (* arm_SBCS XZR X16 X4 *)
  w 0xfa05023f;         (* arm_SBCS XZR X17 X5 *)
  w 0xfa06001f;         (* arm_SBCS XZR X0 X6 *)
  w 0xfa07001f;         (* arm_SBCS XZR X0 X7 *)
  w 0xfa08003f;         (* arm_SBCS XZR X1 X8 *)
  w 0x9a9f27f9;         (* arm_CSET X25 Condition_CC *)
  w 0x9a833123;         (* arm_CSEL X3 X9 X3 Condition_CC *)
  w 0x9a843144;         (* arm_CSEL X4 X10 X4 Condition_CC *)
  w 0x9a853165;         (* arm_CSEL X5 X11 X5 Condition_CC *)
  w 0x9a863186;         (* arm_CSEL X6 X12 X6 Condition_CC *)
  w 0x9a8731a7;         (* arm_CSEL X7 X13 X7 Condition_CC *)
  w 0x9a8831c8;         (* arm_CSEL X8 X14 X8 Condition_CC *)
  w 0x92400078;         (* arm_AND X24 X3 (rvalue (word 1)) *)
  w 0xd2400318;         (* arm_EOR X24 X24 (rvalue (word 1)) *)
  w 0x93c30483;         (* arm_EXTR X3 X4 X3 1 *)
  w 0x93c404a4;         (* arm_EXTR X4 X5 X4 1 *)
  w 0x93c504c5;         (* arm_EXTR X5 X6 X5 1 *)
  w 0x93c604e6;         (* arm_EXTR X6 X7 X6 1 *)
  w 0x93c70507;         (* arm_EXTR X7 X8 X7 1 *)
  w 0xd341fd08;         (* arm_LSR X8 X8 1 *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x910603e0;         (* arm_ADD X0 SP (rvalue (word 384)) *)
  w 0xd288102d;         (* arm_MOV X13 (rvalue (word 16513)) *)
  w 0xf2a2040d;         (* arm_MOVK X13 (word 4128) 16 *)
  w 0xf2c0010d;         (* arm_MOVK X13 (word 8) 32 *)
  w 0xf2e0000d;         (* arm_MOVK X13 (word 0) 48 *)
  w 0x93c8752a;         (* arm_EXTR X10 X9 X8 29 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd3638d4c;         (* arm_UBFM X12 X10 35 35 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240116b;         (* arm_AND X11 X11 (rvalue (word 31)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7b10a;         (* arm_EXTR X10 X8 X7 44 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c6ecea;         (* arm_EXTR X10 X7 X6 59 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c628ea;         (* arm_EXTR X10 X7 X6 10 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c564ca;         (* arm_EXTR X10 X6 X5 25 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c4a0aa;         (* arm_EXTR X10 X5 X4 40 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3dc8a;         (* arm_EXTR X10 X4 X3 55 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3188a;         (* arm_EXTR X10 X4 X3 6 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c8712a;         (* arm_EXTR X10 X9 X8 28 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd3638d4c;         (* arm_UBFM X12 X10 35 35 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240116b;         (* arm_AND X11 X11 (rvalue (word 31)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7ad0a;         (* arm_EXTR X10 X8 X7 43 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c6e8ea;         (* arm_EXTR X10 X7 X6 58 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c624ea;         (* arm_EXTR X10 X7 X6 9 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c560ca;         (* arm_EXTR X10 X6 X5 24 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c49caa;         (* arm_EXTR X10 X5 X4 39 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3d88a;         (* arm_EXTR X10 X4 X3 54 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3148a;         (* arm_EXTR X10 X4 X3 5 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c86d2a;         (* arm_EXTR X10 X9 X8 27 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd3638d4c;         (* arm_UBFM X12 X10 35 35 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240116b;         (* arm_AND X11 X11 (rvalue (word 31)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7a90a;         (* arm_EXTR X10 X8 X7 42 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c6e4ea;         (* arm_EXTR X10 X7 X6 57 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c620ea;         (* arm_EXTR X10 X7 X6 8 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c55cca;         (* arm_EXTR X10 X6 X5 23 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c498aa;         (* arm_EXTR X10 X5 X4 38 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3d48a;         (* arm_EXTR X10 X4 X3 53 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3108a;         (* arm_EXTR X10 X4 X3 4 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c8692a;         (* arm_EXTR X10 X9 X8 26 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd3638d4c;         (* arm_UBFM X12 X10 35 35 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240116b;         (* arm_AND X11 X11 (rvalue (word 31)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7a50a;         (* arm_EXTR X10 X8 X7 41 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c6e0ea;         (* arm_EXTR X10 X7 X6 56 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c61cea;         (* arm_EXTR X10 X7 X6 7 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c558ca;         (* arm_EXTR X10 X6 X5 22 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c494aa;         (* arm_EXTR X10 X5 X4 37 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3d08a;         (* arm_EXTR X10 X4 X3 52 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c30c8a;         (* arm_EXTR X10 X4 X3 3 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c8652a;         (* arm_EXTR X10 X9 X8 25 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd3638d4c;         (* arm_UBFM X12 X10 35 35 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240116b;         (* arm_AND X11 X11 (rvalue (word 31)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7a10a;         (* arm_EXTR X10 X8 X7 40 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c6dcea;         (* arm_EXTR X10 X7 X6 55 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c618ea;         (* arm_EXTR X10 X7 X6 6 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c554ca;         (* arm_EXTR X10 X6 X5 21 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c490aa;         (* arm_EXTR X10 X5 X4 36 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3cc8a;         (* arm_EXTR X10 X4 X3 51 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3088a;         (* arm_EXTR X10 X4 X3 2 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c8612a;         (* arm_EXTR X10 X9 X8 24 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd3638d4c;         (* arm_UBFM X12 X10 35 35 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240116b;         (* arm_AND X11 X11 (rvalue (word 31)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c79d0a;         (* arm_EXTR X10 X8 X7 39 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c6d8ea;         (* arm_EXTR X10 X7 X6 54 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c614ea;         (* arm_EXTR X10 X7 X6 5 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c550ca;         (* arm_EXTR X10 X6 X5 20 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c48caa;         (* arm_EXTR X10 X5 X4 35 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3c88a;         (* arm_EXTR X10 X4 X3 50 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3048a;         (* arm_EXTR X10 X4 X3 1 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c85d2a;         (* arm_EXTR X10 X9 X8 23 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd3638d4c;         (* arm_UBFM X12 X10 35 35 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240116b;         (* arm_AND X11 X11 (rvalue (word 31)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7990a;         (* arm_EXTR X10 X8 X7 38 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c6d4ea;         (* arm_EXTR X10 X7 X6 53 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c610ea;         (* arm_EXTR X10 X7 X6 4 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c54cca;         (* arm_EXTR X10 X6 X5 19 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c488aa;         (* arm_EXTR X10 X5 X4 34 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3c48a;         (* arm_EXTR X10 X4 X3 49 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3008a;         (* arm_EXTR X10 X4 X3 0 *)
  w 0x8a0d014b;         (* arm_AND X11 X10 X13 *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xaa4b616b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 24) *)
  w 0xd36aa94c;         (* arm_UBFM X12 X10 42 42 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0xd280002b;         (* arm_MOV X11 (rvalue (word 1)) *)
  w 0xa9007c0b;         (* arm_STP X11 XZR X0 (Immediate_Offset (iword (&0))) *)
  ADRP (mk_var("p384_montjscalarmulbase_table_data",`:num`),0,2800,19);
  ADD_rri64 (mk_var("p384_montjscalarmulbase_table_data",`:num`),0,19,19);
  w 0x910603f6;         (* arm_ADD X22 SP (rvalue (word 384)) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0x4e080c19;         (* arm_DUP_GEN Q25 X0 64 128 *)
  w 0xa8c10ac1;         (* arm_LDP X1 X2 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0xaa1303e0;         (* arm_MOV X0 X19 *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4f00e417;         (* arm_MOVI Q23 (word 0) *)
  w 0x4f00e400;         (* arm_MOVI Q0 (word 0) *)
  w 0x4f00e401;         (* arm_MOVI Q1 (word 0) *)
  w 0x4f00e402;         (* arm_MOVI Q2 (word 0) *)
  w 0x4f00e403;         (* arm_MOVI Q3 (word 0) *)
  w 0x4f00e404;         (* arm_MOVI Q4 (word 0) *)
  w 0x4f00e405;         (* arm_MOVI Q5 (word 0) *)
  w 0xd2800403;         (* arm_MOV X3 (rvalue (word 32)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xad404410;         (* arm_LDP Q16 Q17 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad414c12;         (* arm_LDP Q18 Q19 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad425414;         (* arm_LDP Q20 Q21 X0 (Immediate_Offset (iword (&64))) *)
  w 0x91018000;         (* arm_ADD X0 X0 (rvalue (word 96)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xf1000463;         (* arm_SUBS X3 X3 (rvalue (word 1)) *)
  w 0x54fffe61;         (* arm_BNE (word 2097100) *)
  w 0xad0007e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&0))) *)
  w 0xad010fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&32))) *)
  w 0xad0217e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9431fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94427e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9452fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xb2407fe0;         (* arm_MOV X0 (rvalue (word 4294967295)) *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0x92800023;         (* arm_MOVN X3 (word 1) 0 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x92800004;         (* arm_MOVN X4 (word 0) 0 *)
  w 0xfa090085;         (* arm_SBCS X5 X4 X9 *)
  w 0xfa0a008c;         (* arm_SBCS X12 X4 X10 *)
  w 0xda0b008d;         (* arm_SBC X13 X4 X11 *)
  w 0xeb1f005f;         (* arm_CMP X2 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a8910a9;         (* arm_CSEL X9 X5 X9 Condition_NE *)
  w 0x9a8a118a;         (* arm_CSEL X10 X12 X10 Condition_NE *)
  w 0x9a8b11ab;         (* arm_CSEL X11 X13 X11 Condition_NE *)
  w 0xa9031fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90427e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9052fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xb26083e0;         (* arm_MOV X0 (rvalue (word 18446744069414584321)) *)
  w 0xb2407fe1;         (* arm_MOV X1 (rvalue (word 4294967295)) *)
  w 0xa90607e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0xa9077fe0;         (* arm_STP X0 XZR SP (Immediate_Offset (iword (&112))) *)
  w 0xa9087fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&128))) *)
  w 0xa8c10ac1;         (* arm_LDP X1 X2 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x91300260;         (* arm_ADD X0 X19 (rvalue (word 3072)) *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4f00e417;         (* arm_MOVI Q23 (word 0) *)
  w 0x4f00e400;         (* arm_MOVI Q0 (word 0) *)
  w 0x4f00e401;         (* arm_MOVI Q1 (word 0) *)
  w 0x4f00e402;         (* arm_MOVI Q2 (word 0) *)
  w 0x4f00e403;         (* arm_MOVI Q3 (word 0) *)
  w 0x4f00e404;         (* arm_MOVI Q4 (word 0) *)
  w 0x4f00e405;         (* arm_MOVI Q5 (word 0) *)
  w 0xd2800803;         (* arm_MOV X3 (rvalue (word 64)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xad404410;         (* arm_LDP Q16 Q17 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad414c12;         (* arm_LDP Q18 Q19 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad425414;         (* arm_LDP Q20 Q21 X0 (Immediate_Offset (iword (&64))) *)
  w 0x91018000;         (* arm_ADD X0 X0 (rvalue (word 96)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xf1000463;         (* arm_SUBS X3 X3 (rvalue (word 1)) *)
  w 0x54fffe61;         (* arm_BNE (word 2097100) *)
  w 0xad0487e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&144))) *)
  w 0xad058fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&176))) *)
  w 0xad0697e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xb2407fe0;         (* arm_MOV X0 (rvalue (word 4294967295)) *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0x92800023;         (* arm_MOVN X3 (word 1) 0 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x92800004;         (* arm_MOVN X4 (word 0) 0 *)
  w 0xfa090085;         (* arm_SBCS X5 X4 X9 *)
  w 0xfa0a008c;         (* arm_SBCS X12 X4 X10 *)
  w 0xda0b008d;         (* arm_SBC X13 X4 X11 *)
  w 0xeb1f005f;         (* arm_CMP X2 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a8910a9;         (* arm_CSEL X9 X5 X9 Condition_NE *)
  w 0x9a8a118a;         (* arm_CSEL X10 X12 X10 Condition_NE *)
  w 0x9a8b11ab;         (* arm_CSEL X11 X13 X11 Condition_NE *)
  w 0xa90c1fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0x9130027c;         (* arm_ADD X28 X19 (rvalue (word 3072)) *)
  w 0xd28000f4;         (* arm_MOV X20 (rvalue (word 7)) *)
  w 0x14000042;         (* arm_B (word 264) *)
  w 0xad0487e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&144))) *)
  w 0xad058fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&176))) *)
  w 0xad0697e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xb2407fe0;         (* arm_MOV X0 (rvalue (word 4294967295)) *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0x92800023;         (* arm_MOVN X3 (word 1) 0 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x92800004;         (* arm_MOVN X4 (word 0) 0 *)
  w 0xfa090085;         (* arm_SBCS X5 X4 X9 *)
  w 0xfa0a008c;         (* arm_SBCS X12 X4 X10 *)
  w 0xda0b008d;         (* arm_SBC X13 X4 X11 *)
  w 0xeb1f03bf;         (* arm_CMP X29 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a8910a9;         (* arm_CSEL X9 X5 X9 Condition_NE *)
  w 0x9a8a118a;         (* arm_CSEL X10 X12 X10 Condition_NE *)
  w 0x9a8b11ab;         (* arm_CSEL X11 X13 X11 Condition_NE *)
  w 0xa90c1fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x940013f0;         (* arm_BL (word 20416) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0x4e080c19;         (* arm_DUP_GEN Q25 X0 64 128 *)
  w 0x9130027c;         (* arm_ADD X28 X19 (rvalue (word 3072)) *)
  w 0xa8c176c1;         (* arm_LDP X1 X29 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000099;         (* arm_BL (word 612) *)
  w 0xad0487e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&144))) *)
  w 0xad058fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&176))) *)
  w 0xad0697e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xb2407fe0;         (* arm_MOV X0 (rvalue (word 4294967295)) *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0x92800023;         (* arm_MOVN X3 (word 1) 0 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x92800004;         (* arm_MOVN X4 (word 0) 0 *)
  w 0xfa090085;         (* arm_SBCS X5 X4 X9 *)
  w 0xfa0a008c;         (* arm_SBCS X12 X4 X10 *)
  w 0xda0b008d;         (* arm_SBC X13 X4 X11 *)
  w 0xeb1f03bf;         (* arm_CMP X29 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a8910a9;         (* arm_CSEL X9 X5 X9 Condition_NE *)
  w 0x9a8a118a;         (* arm_CSEL X10 X12 X10 Condition_NE *)
  w 0x9a8b11ab;         (* arm_CSEL X11 X13 X11 Condition_NE *)
  w 0xa90c1fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xd28000d7;         (* arm_MOV X23 (rvalue (word 6)) *)
  w 0x9140079c;         (* arm_ADD X28 X28 (rvalue (word 4096)) *)
  w 0x9120039c;         (* arm_ADD X28 X28 (rvalue (word 2048)) *)
  w 0xa8c176c1;         (* arm_LDP X1 X29 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000075;         (* arm_BL (word 468) *)
  w 0xad0487e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&144))) *)
  w 0xad058fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&176))) *)
  w 0xad0697e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xb2407fe0;         (* arm_MOV X0 (rvalue (word 4294967295)) *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0x92800023;         (* arm_MOVN X3 (word 1) 0 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x92800004;         (* arm_MOVN X4 (word 0) 0 *)
  w 0xfa090085;         (* arm_SBCS X5 X4 X9 *)
  w 0xfa0a008c;         (* arm_SBCS X12 X4 X10 *)
  w 0xda0b008d;         (* arm_SBC X13 X4 X11 *)
  w 0xeb1f03bf;         (* arm_CMP X29 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a8910a9;         (* arm_CSEL X9 X5 X9 Condition_NE *)
  w 0x9a8a118a;         (* arm_CSEL X10 X12 X10 Condition_NE *)
  w 0x9a8b11ab;         (* arm_CSEL X11 X13 X11 Condition_NE *)
  w 0xa90c1fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xf10006f7;         (* arm_SUBS X23 X23 (rvalue (word 1)) *)
  w 0x54fffb81;         (* arm_BNE (word 2097008) *)
  w 0xaa1303fc;         (* arm_MOV X28 X19 *)
  w 0xa8c176c1;         (* arm_LDP X1 X29 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000051;         (* arm_BL (word 324) *)
  w 0xf1000694;         (* arm_SUBS X20 X20 (rvalue (word 1)) *)
  w 0x54fff201;         (* arm_BNE (word 2096704) *)
  w 0x4eb91f38;         (* arm_MOV_VEC Q24 Q25 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0x9103c3e0;         (* arm_ADD X0 SP (rvalue (word 240)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x91402e62;         (* arm_ADD X2 X19 (rvalue (word 45056)) *)
  w 0x91100042;         (* arm_ADD X2 X2 (rvalue (word 1024)) *)
  w 0x94000048;         (* arm_BL (word 288) *)
  w 0xeb1f031f;         (* arm_CMP X24 XZR *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94f0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90006a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&0))) *)
  w 0xa94107e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9500fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&256))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90106a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&16))) *)
  w 0xa94207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9510fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&272))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90206a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&32))) *)
  w 0xa94607e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9550fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&336))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90606a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&96))) *)
  w 0xa94707e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9560fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&352))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90706a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&112))) *)
  w 0xa94807e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9570fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&368))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90806a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&128))) *)
  w 0xa94317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94527e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9522fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&288))) *)
  w 0xa95337ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9543fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&320))) *)
  w 0x9a841144;         (* arm_CSEL X4 X10 X4 Condition_NE *)
  w 0x9a851165;         (* arm_CSEL X5 X11 X5 Condition_NE *)
  w 0x9a861186;         (* arm_CSEL X6 X12 X6 Condition_NE *)
  w 0x9a8711a7;         (* arm_CSEL X7 X13 X7 Condition_NE *)
  w 0x9a8811c8;         (* arm_CSEL X8 X14 X8 Condition_NE *)
  w 0x9a8911e9;         (* arm_CSEL X9 X15 X9 Condition_NE *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0xeb04014a;         (* arm_SUBS X10 X10 X4 *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0xfa05016b;         (* arm_SBCS X11 X11 X5 *)
  w 0x9280002c;         (* arm_MOVN X12 (word 1) 0 *)
  w 0xfa06018c;         (* arm_SBCS X12 X12 X6 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0701ae;         (* arm_SBCS X14 X13 X7 *)
  w 0xfa0801af;         (* arm_SBCS X15 X13 X8 *)
  w 0xda0901b0;         (* arm_SBC X16 X13 X9 *)
  w 0xeb1f033f;         (* arm_CMP X25 XZR *)
  w 0x9a841144;         (* arm_CSEL X4 X10 X4 Condition_NE *)
  w 0x9a851165;         (* arm_CSEL X5 X11 X5 Condition_NE *)
  w 0x9a861186;         (* arm_CSEL X6 X12 X6 Condition_NE *)
  w 0x9a8711c7;         (* arm_CSEL X7 X14 X7 Condition_NE *)
  w 0x9a8811e8;         (* arm_CSEL X8 X15 X8 Condition_NE *)
  w 0x9a891209;         (* arm_CSEL X9 X16 X9 Condition_NE *)
  w 0xa90316a4;         (* arm_STP X4 X5 X21 (Immediate_Offset (iword (&48))) *)
  w 0xa9041ea6;         (* arm_STP X6 X7 X21 (Immediate_Offset (iword (&64))) *)
  w 0xa90526a8;         (* arm_STP X8 X9 X21 (Immediate_Offset (iword (&80))) *)
  w 0x911443ff;         (* arm_ADD SP SP (rvalue (word 1296)) *)
  w 0xa8c17bfd;         (* arm_LDP X29 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c173fb;         (* arm_LDP X27 X28 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10483ff;         (* arm_SUB SP SP (rvalue (word 288)) *)
  w 0xaa0003f8;         (* arm_MOV X24 X0 *)
  w 0xaa0103f9;         (* arm_MOV X25 X1 *)
  w 0xaa0203fa;         (* arm_MOV X26 X2 *)
  w 0x3dc00380;         (* arm_LDR Q0 X28 (Immediate_Offset (word 0)) *)
  w 0xa9460f22;         (* arm_LDP X2 X3 X25 (Immediate_Offset (iword (&96))) *)
  w 0xa9471724;         (* arm_LDP X4 X5 X25 (Immediate_Offset (iword (&112))) *)
  w 0xa9481f26;         (* arm_LDP X6 X7 X25 (Immediate_Offset (iword (&128))) *)
  w 0x9b037c4e;         (* arm_MUL X14 X2 X3 *)
  w 0x3dc00781;         (* arm_LDR Q1 X28 (Immediate_Offset (word 16)) *)
  w 0x9b047c4f;         (* arm_MUL X15 X2 X4 *)
  w 0x9b047c70;         (* arm_MUL X16 X3 X4 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0x9b037c6a;         (* arm_MUL X10 X3 X3 *)
  w 0x9b047c8c;         (* arm_MUL X12 X4 X4 *)
  w 0x3dc00b82;         (* arm_LDR Q2 X28 (Immediate_Offset (word 32)) *)
  w 0x9bc37c51;         (* arm_UMULH X17 X2 X3 *)
  w 0xab1101ef;         (* arm_ADDS X15 X15 X17 *)
  w 0x9bc47c51;         (* arm_UMULH X17 X2 X4 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0x3dc00f83;         (* arm_LDR Q3 X28 (Immediate_Offset (word 48)) *)
  w 0x9bc47c71;         (* arm_UMULH X17 X3 X4 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0x9bc27c49;         (* arm_UMULH X9 X2 X2 *)
  w 0x9bc37c6b;         (* arm_UMULH X11 X3 X3 *)
  w 0x9bc47c8d;         (* arm_UMULH X13 X4 X4 *)
  w 0x3dc01384;         (* arm_LDR Q4 X28 (Immediate_Offset (word 64)) *)
  w 0xab0e01ce;         (* arm_ADDS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0x3dc01785;         (* arm_LDR Q5 X28 (Immediate_Offset (word 80)) *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xab0e0129;         (* arm_ADDS X9 X9 X14 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x3dc01b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 96)) *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607d10;         (* arm_LSL X16 X8 32 *)
  w 0x8b080208;         (* arm_ADD X8 X16 X8 *)
  w 0xd360fd10;         (* arm_LSR X16 X8 32 *)
  w 0x3dc01f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 112)) *)
  w 0xeb080210;         (* arm_SUBS X16 X16 X8 *)
  w 0xda1f010f;         (* arm_SBC X15 X8 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0801ef;         (* arm_ADDS X15 X15 X8 *)
  w 0x3dc02392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 128)) *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb100129;         (* arm_SUBS X9 X9 X16 *)
  w 0xfa0f014a;         (* arm_SBCS X10 X10 X15 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0x3dc02793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 144)) *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d30;         (* arm_LSL X16 X9 32 *)
  w 0x8b090209;         (* arm_ADD X9 X16 X9 *)
  w 0x3dc02b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 160)) *)
  w 0xd360fd30;         (* arm_LSR X16 X9 32 *)
  w 0xeb090210;         (* arm_SUBS X16 X16 X9 *)
  w 0xda1f012f;         (* arm_SBC X15 X9 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x3dc02f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 176)) *)
  w 0xab0901ef;         (* arm_ADDS X15 X15 X9 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10014a;         (* arm_SUBS X10 X10 X16 *)
  w 0xfa0f016b;         (* arm_SBCS X11 X11 X15 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0e018c;         (* arm_SBCS X12 X12 X14 *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d50;         (* arm_LSL X16 X10 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8b0a020a;         (* arm_ADD X10 X16 X10 *)
  w 0xd360fd50;         (* arm_LSR X16 X10 32 *)
  w 0xeb0a0210;         (* arm_SUBS X16 X16 X10 *)
  w 0xda1f014f;         (* arm_SBC X15 X10 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10016b;         (* arm_SUBS X11 X11 X16 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0f018c;         (* arm_SBCS X12 X12 X15 *)
  w 0xfa0e01ad;         (* arm_SBCS X13 X13 X14 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0xa90033eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123ed;         (* arm_STP X13 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b057c48;         (* arm_MUL X8 X2 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc57c50;         (* arm_UMULH X16 X2 X5 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc77c81;         (* arm_UMULH X1 X4 X7 *)
  w 0xab0e0210;         (* arm_ADDS X16 X16 X14 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab080209;         (* arm_ADDS X9 X16 X8 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba10022a;         (* arm_ADCS X10 X17 X16 *)
  w 0xba11002b;         (* arm_ADCS X11 X1 X17 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xab08014a;         (* arm_ADDS X10 X10 X8 *)
  w 0x3dc03390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 192)) *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x9a1f002d;         (* arm_ADC X13 X1 XZR *)
  w 0xeb030051;         (* arm_SUBS X17 X2 X3 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0x3dc03791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 208)) *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0500cf;         (* arm_SUBS X15 X6 X5 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0x3dc03b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 224)) *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0x3dc03f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 240)) *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0x3dc04394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 256)) *)
  w 0xeb040051;         (* arm_SUBS X17 X2 X4 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0500ef;         (* arm_SUBS X15 X7 X5 *)
  w 0x3dc04795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 272)) *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xeb040071;         (* arm_SUBS X17 X3 X4 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0600ef;         (* arm_SUBS X15 X7 X6 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xab080108;         (* arm_ADDS X8 X8 X8 *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa9400fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xab020108;         (* arm_ADDS X8 X8 X2 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba03016b;         (* arm_ADCS X11 X11 X3 *)
  w 0xa9420fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xba02018c;         (* arm_ADCS X12 X12 X2 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x3dc04b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 288)) *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0x8b080088;         (* arm_ADD X8 X4 X8 *)
  w 0xd360fd04;         (* arm_LSR X4 X8 32 *)
  w 0xeb080084;         (* arm_SUBS X4 X4 X8 *)
  w 0x3dc04f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 304)) *)
  w 0xda1f0103;         (* arm_SBC X3 X8 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x3dc05392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 320)) *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb040129;         (* arm_SUBS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa02016b;         (* arm_SBCS X11 X11 X2 *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0x3dc05793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 336)) *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x8b090089;         (* arm_ADD X9 X4 X9 *)
  w 0x3dc05b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 352)) *)
  w 0xd360fd24;         (* arm_LSR X4 X9 32 *)
  w 0xeb090084;         (* arm_SUBS X4 X4 X9 *)
  w 0xda1f0123;         (* arm_SBC X3 X9 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0x3dc05f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 368)) *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04014a;         (* arm_SUBS X10 X10 X4 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa02018c;         (* arm_SBCS X12 X12 X2 *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8b0a008a;         (* arm_ADD X10 X4 X10 *)
  w 0xd360fd44;         (* arm_LSR X4 X10 32 *)
  w 0xeb0a0084;         (* arm_SUBS X4 X4 X10 *)
  w 0xda1f0143;         (* arm_SBC X3 X10 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab0a0063;         (* arm_ADDS X3 X3 X10 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04016b;         (* arm_SUBS X11 X11 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xfa0201ad;         (* arm_SBCS X13 X13 X2 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab080231;         (* arm_ADDS X17 X17 X8 *)
  w 0xba1f0128;         (* arm_ADCS X8 X9 XZR *)
  w 0xba1f0149;         (* arm_ADCS X9 X10 XZR *)
  w 0xba1f03ea;         (* arm_ADCS X10 XZR XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b057ca1;         (* arm_MUL X1 X5 X5 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0x9bc57ca1;         (* arm_UMULH X1 X5 X5 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0x9bc67cc1;         (* arm_UMULH X1 X6 X6 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0xba010231;         (* arm_ADCS X17 X17 X1 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc77ce1;         (* arm_UMULH X1 X7 X7 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x9b067ca1;         (* arm_MUL X1 X5 X6 *)
  w 0x3dc06390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 384)) *)
  w 0x9b077cae;         (* arm_MUL X14 X5 X7 *)
  w 0x9b077ccf;         (* arm_MUL X15 X6 X7 *)
  w 0x9bc67cb0;         (* arm_UMULH X16 X5 X6 *)
  w 0xab1001ce;         (* arm_ADDS X14 X14 X16 *)
  w 0x3dc06791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 400)) *)
  w 0x9bc77cb0;         (* arm_UMULH X16 X5 X7 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x9bc77cd0;         (* arm_UMULH X16 X6 X7 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0xab010021;         (* arm_ADDS X1 X1 X1 *)
  w 0x3dc06b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 416)) *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0x9a1f03e5;         (* arm_ADC X5 XZR XZR *)
  w 0x3dc06f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 432)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba050129;         (* arm_ADCS X9 X9 X5 *)
  w 0x3dc07394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 448)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb26083e1;         (* arm_MOV X1 (rvalue (word 18446744069414584321)) *)
  w 0xb2407fee;         (* arm_MOV X14 (rvalue (word 4294967295)) *)
  w 0xd280002f;         (* arm_MOV X15 (rvalue (word 1)) *)
  w 0xab01017f;         (* arm_CMN X11 X1 *)
  w 0x3dc07795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 464)) *)
  w 0xba0e019f;         (* arm_ADCS XZR X12 X14 *)
  w 0xba0f01bf;         (* arm_ADCS XZR X13 X15 *)
  w 0xba1f023f;         (* arm_ADCS XZR X17 XZR *)
  w 0xba1f011f;         (* arm_ADCS XZR X8 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f013f;         (* arm_ADCS XZR X9 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0a03ea;         (* arm_NEG X10 X10 *)
  w 0x8a0a0021;         (* arm_AND X1 X1 X10 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8a0a01ce;         (* arm_AND X14 X14 X10 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xa90033eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90147ed;         (* arm_STP X13 X17 SP (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90227e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9461323;         (* arm_LDP X3 X4 X25 (Immediate_Offset (iword (&96))) *)
  w 0xa9471b25;         (* arm_LDP X5 X6 X25 (Immediate_Offset (iword (&112))) *)
  w 0xa9482327;         (* arm_LDP X7 X8 X25 (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9432b49;         (* arm_LDP X9 X10 X26 (Immediate_Offset (iword (&48))) *)
  w 0xa944334b;         (* arm_LDP X11 X12 X26 (Immediate_Offset (iword (&64))) *)
  w 0xa9453b4d;         (* arm_LDP X13 X14 X26 (Immediate_Offset (iword (&80))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x3dc07b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 480)) *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x3dc07f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 496)) *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x3dc08392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 512)) *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0x3dc08793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 528)) *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0x3dc08b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 544)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x3dc08f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 560)) *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0x3dc09390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 576)) *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0x3dc09791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 592)) *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0x3dc09b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 608)) *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x3dc09f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 624)) *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x3dc0a394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 640)) *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0x3dc0a795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 656)) *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90353f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9043fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90547f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x3dc0ab90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 672)) *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0x3dc0af91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 688)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x3dc0b392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 704)) *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc0b793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 720)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x3dc0bb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 736)) *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x3dc0bf95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 752)) *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa9435bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&48))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa9445bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&64))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa9455bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&80))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90343ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9044ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc0c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 768)) *)
  w 0xa90507f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x3dc0c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 784)) *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x3dc0cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 800)) *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x3dc0cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 816)) *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc0d394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 832)) *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0x3dc0d795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 848)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x3dc0db90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 864)) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0x3dc0df91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 880)) *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0x3dc0e392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 896)) *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0x3dc0e793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 912)) *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0x3dc0eb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 928)) *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0x3dc0ef95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 944)) *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0x3dc0f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 960)) *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0x3dc0f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 976)) *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0x3dc0fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 992)) *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0x3dc0ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1008)) *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x3dc10394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1024)) *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0x3dc10795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1040)) *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90353f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90427e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9052fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9402b49;         (* arm_LDP X9 X10 X26 (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa941334b;         (* arm_LDP X11 X12 X26 (Immediate_Offset (iword (&16))) *)
  w 0xa9423b4d;         (* arm_LDP X13 X14 X26 (Immediate_Offset (iword (&32))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0x3dc10b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1056)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x3dc10f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1072)) *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x3dc11392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1088)) *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0x3dc11793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1104)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x3dc11b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1120)) *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x3dc11f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1136)) *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0x3dc12390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1152)) *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0x3dc12791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1168)) *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x3dc12b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1184)) *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc12f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1200)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0x3dc13394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1216)) *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0x3dc13795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1232)) *)
  w 0xa90653f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9073fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&112))) *)
  w 0xa90847f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x3dc13b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1248)) *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x3dc13f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1264)) *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc14392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1280)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0x3dc14793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1296)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x3dc14b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1312)) *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x3dc14f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1328)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa9465bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&96))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9475bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&112))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa9485bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&128))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90643ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9074ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&112))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa90807f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x3dc15390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1344)) *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x3dc15791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1360)) *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0x3dc15b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1376)) *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc15f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1392)) *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x3dc16394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1408)) *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x3dc16795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1424)) *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0x3dc16b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1440)) *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0x3dc16f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1456)) *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0x3dc17392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1472)) *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x3dc17793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1488)) *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0x3dc17b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1504)) *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x3dc17f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1520)) *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0x3dc18390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1536)) *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x3dc18791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1552)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0x3dc18b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1568)) *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x3dc18f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1584)) *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0x3dc19394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1600)) *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc19795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1616)) *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90653f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90727e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9082fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9432be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94433eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9453bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x3dc19b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1632)) *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x3dc19f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1648)) *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc1a392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1664)) *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x3dc1a793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1680)) *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x3dc1ab94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1696)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x3dc1af95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1712)) *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0x3dc1b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1728)) *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0x3dc1b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1744)) *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc1bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1760)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0x3dc1bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1776)) *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90353f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&48))) *)
  w 0x3dc1c394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1792)) *)
  w 0xa9043fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90547f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x3dc1c795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1808)) *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x3dc1cb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1824)) *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x3dc1cf91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1840)) *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0x3dc1d392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1856)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x3dc1d793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1872)) *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x3dc1db94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1888)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0x3dc1df95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1904)) *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa9435bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&48))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9445bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&64))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa9455bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&80))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90343ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9044ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90507f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc1e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1920)) *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0x3dc1e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1936)) *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0x3dc1eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1952)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x3dc1ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1968)) *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x3dc1f394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1984)) *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x3dc1f795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2000)) *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0x3dc1fb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2016)) *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0x3dc1ff91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2032)) *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x3dc20392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2048)) *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0x3dc20793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2064)) *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0x3dc20b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2080)) *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc20f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2096)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x3dc21390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2112)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0x3dc21791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2128)) *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x3dc21b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2144)) *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x3dc21f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2160)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc22394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2176)) *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x3dc22795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2192)) *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90353f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90427e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9052fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9400f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9410f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9420f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9431be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa9430f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&48))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa9440f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&64))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9450f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&80))) *)
  w 0x3dc22b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2208)) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x3dc22f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2224)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x3dc23392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2240)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x3dc23793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2256)) *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9031be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9052be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94f0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0x3dc23b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2272)) *)
  w 0xa95017e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9511fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b037c4e;         (* arm_MUL X14 X2 X3 *)
  w 0x9b047c4f;         (* arm_MUL X15 X2 X4 *)
  w 0x3dc23f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2288)) *)
  w 0x9b047c70;         (* arm_MUL X16 X3 X4 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0x9b037c6a;         (* arm_MUL X10 X3 X3 *)
  w 0x9b047c8c;         (* arm_MUL X12 X4 X4 *)
  w 0x9bc37c51;         (* arm_UMULH X17 X2 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab1101ef;         (* arm_ADDS X15 X15 X17 *)
  w 0x9bc47c51;         (* arm_UMULH X17 X2 X4 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0x9bc47c71;         (* arm_UMULH X17 X3 X4 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc27c49;         (* arm_UMULH X9 X2 X2 *)
  w 0x9bc37c6b;         (* arm_UMULH X11 X3 X3 *)
  w 0x9bc47c8d;         (* arm_UMULH X13 X4 X4 *)
  w 0xab0e01ce;         (* arm_ADDS X14 X14 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xab0e0129;         (* arm_ADDS X9 X9 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607d10;         (* arm_LSL X16 X8 32 *)
  w 0x8b080208;         (* arm_ADD X8 X16 X8 *)
  w 0xd360fd10;         (* arm_LSR X16 X8 32 *)
  w 0xeb080210;         (* arm_SUBS X16 X16 X8 *)
  w 0xda1f010f;         (* arm_SBC X15 X8 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0801ef;         (* arm_ADDS X15 X15 X8 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb100129;         (* arm_SUBS X9 X9 X16 *)
  w 0xfa0f014a;         (* arm_SBCS X10 X10 X15 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d30;         (* arm_LSL X16 X9 32 *)
  w 0x8b090209;         (* arm_ADD X9 X16 X9 *)
  w 0xd360fd30;         (* arm_LSR X16 X9 32 *)
  w 0x3dc24390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2304)) *)
  w 0xeb090210;         (* arm_SUBS X16 X16 X9 *)
  w 0xda1f012f;         (* arm_SBC X15 X9 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0901ef;         (* arm_ADDS X15 X15 X9 *)
  w 0x3dc24791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2320)) *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10014a;         (* arm_SUBS X10 X10 X16 *)
  w 0xfa0f016b;         (* arm_SBCS X11 X11 X15 *)
  w 0xfa0e018c;         (* arm_SBCS X12 X12 X14 *)
  w 0x3dc24b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2336)) *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d50;         (* arm_LSL X16 X10 32 *)
  w 0x8b0a020a;         (* arm_ADD X10 X16 X10 *)
  w 0x3dc24f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2352)) *)
  w 0xd360fd50;         (* arm_LSR X16 X10 32 *)
  w 0xeb0a0210;         (* arm_SUBS X16 X16 X10 *)
  w 0xda1f014f;         (* arm_SBC X15 X10 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x3dc25394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2368)) *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10016b;         (* arm_SUBS X11 X11 X16 *)
  w 0xfa0f018c;         (* arm_SBCS X12 X12 X15 *)
  w 0x3dc25795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2384)) *)
  w 0xfa0e01ad;         (* arm_SBCS X13 X13 X14 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0xa90933eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90a23ed;         (* arm_STP X13 X8 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0x9b057c48;         (* arm_MUL X8 X2 X5 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc57c50;         (* arm_UMULH X16 X2 X5 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0x9bc77c81;         (* arm_UMULH X1 X4 X7 *)
  w 0xab0e0210;         (* arm_ADDS X16 X16 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab080209;         (* arm_ADDS X9 X16 X8 *)
  w 0xba10022a;         (* arm_ADCS X10 X17 X16 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba11002b;         (* arm_ADCS X11 X1 X17 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xab08014a;         (* arm_ADDS X10 X10 X8 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f002d;         (* arm_ADC X13 X1 XZR *)
  w 0xeb030051;         (* arm_SUBS X17 X2 X3 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0500cf;         (* arm_SUBS X15 X6 X5 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xeb040051;         (* arm_SUBS X17 X2 X4 *)
  w 0x3dc25b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2400)) *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0500ef;         (* arm_SUBS X15 X7 X5 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x3dc25f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2416)) *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0x3dc26392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2432)) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0x3dc26793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2448)) *)
  w 0xeb040071;         (* arm_SUBS X17 X3 X4 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0600ef;         (* arm_SUBS X15 X7 X6 *)
  w 0x3dc26b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2464)) *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0x3dc26f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2480)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xab080108;         (* arm_ADDS X8 X8 X8 *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0xa9490fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab020108;         (* arm_ADDS X8 X8 X2 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0xa94a0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0xba03016b;         (* arm_ADCS X11 X11 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa94b0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xba02018c;         (* arm_ADCS X12 X12 X2 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x8b080088;         (* arm_ADD X8 X4 X8 *)
  w 0xd360fd04;         (* arm_LSR X4 X8 32 *)
  w 0xeb080084;         (* arm_SUBS X4 X4 X8 *)
  w 0xda1f0103;         (* arm_SBC X3 X8 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb040129;         (* arm_SUBS X9 X9 X4 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa02016b;         (* arm_SBCS X11 X11 X2 *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x8b090089;         (* arm_ADD X9 X4 X9 *)
  w 0xd360fd24;         (* arm_LSR X4 X9 32 *)
  w 0xeb090084;         (* arm_SUBS X4 X4 X9 *)
  w 0x3dc27390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2496)) *)
  w 0xda1f0123;         (* arm_SBC X3 X9 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0x3dc27791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2512)) *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04014a;         (* arm_SUBS X10 X10 X4 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa02018c;         (* arm_SBCS X12 X12 X2 *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x3dc27b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2528)) *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0x8b0a008a;         (* arm_ADD X10 X4 X10 *)
  w 0x3dc27f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2544)) *)
  w 0xd360fd44;         (* arm_LSR X4 X10 32 *)
  w 0xeb0a0084;         (* arm_SUBS X4 X4 X10 *)
  w 0xda1f0143;         (* arm_SBC X3 X10 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0x3dc28394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2560)) *)
  w 0xab0a0063;         (* arm_ADDS X3 X3 X10 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04016b;         (* arm_SUBS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0x3dc28795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2576)) *)
  w 0xfa0201ad;         (* arm_SBCS X13 X13 X2 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0xab080231;         (* arm_ADDS X17 X17 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f0128;         (* arm_ADCS X8 X9 XZR *)
  w 0xba1f0149;         (* arm_ADCS X9 X10 XZR *)
  w 0xba1f03ea;         (* arm_ADCS X10 XZR XZR *)
  w 0x9b057ca1;         (* arm_MUL X1 X5 X5 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0x9bc57ca1;         (* arm_UMULH X1 X5 X5 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc67cc1;         (* arm_UMULH X1 X6 X6 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0xba010231;         (* arm_ADCS X17 X17 X1 *)
  w 0x9bc77ce1;         (* arm_UMULH X1 X7 X7 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x9b067ca1;         (* arm_MUL X1 X5 X6 *)
  w 0x9b077cae;         (* arm_MUL X14 X5 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b077ccf;         (* arm_MUL X15 X6 X7 *)
  w 0x9bc67cb0;         (* arm_UMULH X16 X5 X6 *)
  w 0xab1001ce;         (* arm_ADDS X14 X14 X16 *)
  w 0x9bc77cb0;         (* arm_UMULH X16 X5 X7 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc77cd0;         (* arm_UMULH X16 X6 X7 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0xab010021;         (* arm_ADDS X1 X1 X1 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0x9a1f03e5;         (* arm_ADC X5 XZR XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba050129;         (* arm_ADCS X9 X9 X5 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc28b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2592)) *)
  w 0xb26083e1;         (* arm_MOV X1 (rvalue (word 18446744069414584321)) *)
  w 0xb2407fee;         (* arm_MOV X14 (rvalue (word 4294967295)) *)
  w 0xd280002f;         (* arm_MOV X15 (rvalue (word 1)) *)
  w 0xab01017f;         (* arm_CMN X11 X1 *)
  w 0xba0e019f;         (* arm_ADCS XZR X12 X14 *)
  w 0x3dc28f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2608)) *)
  w 0xba0f01bf;         (* arm_ADCS XZR X13 X15 *)
  w 0xba1f023f;         (* arm_ADCS XZR X17 XZR *)
  w 0xba1f011f;         (* arm_ADCS XZR X8 XZR *)
  w 0xba1f013f;         (* arm_ADCS XZR X9 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc29392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2624)) *)
  w 0xcb0a03ea;         (* arm_NEG X10 X10 *)
  w 0x8a0a0021;         (* arm_AND X1 X1 X10 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x8a0a01ce;         (* arm_AND X14 X14 X10 *)
  w 0x3dc29793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2640)) *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x3dc29b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2656)) *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xa90933eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a47ed;         (* arm_STP X13 X17 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&176))) *)
  w 0x3dc29f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2672)) *)
  w 0xa9430fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94417e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9451fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b037c4e;         (* arm_MUL X14 X2 X3 *)
  w 0x9b047c4f;         (* arm_MUL X15 X2 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b047c70;         (* arm_MUL X16 X3 X4 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0x9b037c6a;         (* arm_MUL X10 X3 X3 *)
  w 0x9b047c8c;         (* arm_MUL X12 X4 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc37c51;         (* arm_UMULH X17 X2 X3 *)
  w 0xab1101ef;         (* arm_ADDS X15 X15 X17 *)
  w 0x9bc47c51;         (* arm_UMULH X17 X2 X4 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0x9bc47c71;         (* arm_UMULH X17 X3 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0x9bc27c49;         (* arm_UMULH X9 X2 X2 *)
  w 0x9bc37c6b;         (* arm_UMULH X11 X3 X3 *)
  w 0x9bc47c8d;         (* arm_UMULH X13 X4 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0e01ce;         (* arm_ADDS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0e0129;         (* arm_ADDS X9 X9 X14 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607d10;         (* arm_LSL X16 X8 32 *)
  w 0x8b080208;         (* arm_ADD X8 X16 X8 *)
  w 0xd360fd10;         (* arm_LSR X16 X8 32 *)
  w 0xeb080210;         (* arm_SUBS X16 X16 X8 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xda1f010f;         (* arm_SBC X15 X8 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0801ef;         (* arm_ADDS X15 X15 X8 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb100129;         (* arm_SUBS X9 X9 X16 *)
  w 0xfa0f014a;         (* arm_SBCS X10 X10 X15 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0x3dc2a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2688)) *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d30;         (* arm_LSL X16 X9 32 *)
  w 0x8b090209;         (* arm_ADD X9 X16 X9 *)
  w 0xd360fd30;         (* arm_LSR X16 X9 32 *)
  w 0x3dc2a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2704)) *)
  w 0xeb090210;         (* arm_SUBS X16 X16 X9 *)
  w 0xda1f012f;         (* arm_SBC X15 X9 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x3dc2ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2720)) *)
  w 0xab0901ef;         (* arm_ADDS X15 X15 X9 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10014a;         (* arm_SUBS X10 X10 X16 *)
  w 0xfa0f016b;         (* arm_SBCS X11 X11 X15 *)
  w 0xfa0e018c;         (* arm_SBCS X12 X12 X14 *)
  w 0x3dc2af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2736)) *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d50;         (* arm_LSL X16 X10 32 *)
  w 0x3dc2b394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2752)) *)
  w 0x8b0a020a;         (* arm_ADD X10 X16 X10 *)
  w 0xd360fd50;         (* arm_LSR X16 X10 32 *)
  w 0xeb0a0210;         (* arm_SUBS X16 X16 X10 *)
  w 0xda1f014f;         (* arm_SBC X15 X10 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0x3dc2b795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2768)) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10016b;         (* arm_SUBS X11 X11 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0f018c;         (* arm_SBCS X12 X12 X15 *)
  w 0xfa0e01ad;         (* arm_SBCS X13 X13 X14 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa90033eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123ed;         (* arm_STP X13 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b057c48;         (* arm_MUL X8 X2 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc57c50;         (* arm_UMULH X16 X2 X5 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0x9bc77c81;         (* arm_UMULH X1 X4 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0e0210;         (* arm_ADDS X16 X16 X14 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab080209;         (* arm_ADDS X9 X16 X8 *)
  w 0xba10022a;         (* arm_ADCS X10 X17 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba11002b;         (* arm_ADCS X11 X1 X17 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xab08014a;         (* arm_ADDS X10 X10 X8 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x9a1f002d;         (* arm_ADC X13 X1 XZR *)
  w 0xeb030051;         (* arm_SUBS X17 X2 X3 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb0500cf;         (* arm_SUBS X15 X6 X5 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x3dc2bb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2784)) *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0x3dc2bf91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2800)) *)
  w 0xeb040051;         (* arm_SUBS X17 X2 X4 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0500ef;         (* arm_SUBS X15 X7 X5 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x3dc2c392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2816)) *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0x3dc2c793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2832)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x3dc2cb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2848)) *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xeb040071;         (* arm_SUBS X17 X3 X4 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0600ef;         (* arm_SUBS X15 X7 X6 *)
  w 0x3dc2cf95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2864)) *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xab080108;         (* arm_ADDS X8 X8 X8 *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0xa9400fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab020108;         (* arm_ADDS X8 X8 X2 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba03016b;         (* arm_ADCS X11 X11 X3 *)
  w 0xa9420fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xba02018c;         (* arm_ADCS X12 X12 X2 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0x8b080088;         (* arm_ADD X8 X4 X8 *)
  w 0xd360fd04;         (* arm_LSR X4 X8 32 *)
  w 0xeb080084;         (* arm_SUBS X4 X4 X8 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xda1f0103;         (* arm_SBC X3 X8 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb040129;         (* arm_SUBS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa02016b;         (* arm_SBCS X11 X11 X2 *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0x3dc2d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2880)) *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x8b090089;         (* arm_ADD X9 X4 X9 *)
  w 0xd360fd24;         (* arm_LSR X4 X9 32 *)
  w 0x3dc2d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2896)) *)
  w 0xeb090084;         (* arm_SUBS X4 X4 X9 *)
  w 0xda1f0123;         (* arm_SBC X3 X9 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0x3dc2db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2912)) *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04014a;         (* arm_SUBS X10 X10 X4 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa02018c;         (* arm_SBCS X12 X12 X2 *)
  w 0x3dc2df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2928)) *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0x8b0a008a;         (* arm_ADD X10 X4 X10 *)
  w 0x3dc2e394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2944)) *)
  w 0xd360fd44;         (* arm_LSR X4 X10 32 *)
  w 0xeb0a0084;         (* arm_SUBS X4 X4 X10 *)
  w 0xda1f0143;         (* arm_SBC X3 X10 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0x3dc2e795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2960)) *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab0a0063;         (* arm_ADDS X3 X3 X10 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04016b;         (* arm_SUBS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0201ad;         (* arm_SBCS X13 X13 X2 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab080231;         (* arm_ADDS X17 X17 X8 *)
  w 0xba1f0128;         (* arm_ADCS X8 X9 XZR *)
  w 0xba1f0149;         (* arm_ADCS X9 X10 XZR *)
  w 0xba1f03ea;         (* arm_ADCS X10 XZR XZR *)
  w 0x9b057ca1;         (* arm_MUL X1 X5 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0x9bc57ca1;         (* arm_UMULH X1 X5 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0x9bc67cc1;         (* arm_UMULH X1 X6 X6 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0xba010231;         (* arm_ADCS X17 X17 X1 *)
  w 0x9bc77ce1;         (* arm_UMULH X1 X7 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x9b067ca1;         (* arm_MUL X1 X5 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b077cae;         (* arm_MUL X14 X5 X7 *)
  w 0x9b077ccf;         (* arm_MUL X15 X6 X7 *)
  w 0x9bc67cb0;         (* arm_UMULH X16 X5 X6 *)
  w 0xab1001ce;         (* arm_ADDS X14 X14 X16 *)
  w 0x9bc77cb0;         (* arm_UMULH X16 X5 X7 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x9bc77cd0;         (* arm_UMULH X16 X6 X7 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0xab010021;         (* arm_ADDS X1 X1 X1 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0x9a1f03e5;         (* arm_ADC X5 XZR XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x3dc2eb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2976)) *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba050129;         (* arm_ADCS X9 X9 X5 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc2ef91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2992)) *)
  w 0xb26083e1;         (* arm_MOV X1 (rvalue (word 18446744069414584321)) *)
  w 0xb2407fee;         (* arm_MOV X14 (rvalue (word 4294967295)) *)
  w 0xd280002f;         (* arm_MOV X15 (rvalue (word 1)) *)
  w 0xab01017f;         (* arm_CMN X11 X1 *)
  w 0x3dc2f392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3008)) *)
  w 0xba0e019f;         (* arm_ADCS XZR X12 X14 *)
  w 0xba0f01bf;         (* arm_ADCS XZR X13 X15 *)
  w 0xba1f023f;         (* arm_ADCS XZR X17 XZR *)
  w 0xba1f011f;         (* arm_ADCS XZR X8 XZR *)
  w 0xba1f013f;         (* arm_ADCS XZR X9 XZR *)
  w 0x3dc2f793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3024)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0a03ea;         (* arm_NEG X10 X10 *)
  w 0x8a0a0021;         (* arm_AND X1 X1 X10 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x3dc2fb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3040)) *)
  w 0x8a0a01ce;         (* arm_AND X14 X14 X10 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0x3dc2ff95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3056)) *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xa90033eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90147ed;         (* arm_STP X13 X17 SP (Immediate_Offset (iword (&16))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90227e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9402b29;         (* arm_LDP X9 X10 X25 (Immediate_Offset (iword (&0))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa941332b;         (* arm_LDP X11 X12 X25 (Immediate_Offset (iword (&16))) *)
  w 0xa9423b2d;         (* arm_LDP X13 X14 X25 (Immediate_Offset (iword (&32))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x3dc30390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3072)) *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0x3dc30791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3088)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x3dc30b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3104)) *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x3dc30f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3120)) *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x3dc31394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3136)) *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x3dc31795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3152)) *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x3dc31b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3168)) *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc31f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3184)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0x3dc32392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3200)) *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0x3dc32793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3216)) *)
  w 0xa90c53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d3fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e47f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x3dc32b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3232)) *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0x3dc32f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3248)) *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc33390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3264)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0x3dc33791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3280)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x3dc33b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3296)) *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x3dc33f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3312)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0x3dc34394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3328)) *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0x3dc34795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3344)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa94c5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&192))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa94d5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&208))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa94e5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&224))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90c43ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d4ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&208))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa90e07f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0x3dc34b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3360)) *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc34f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3376)) *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x3dc35392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3392)) *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x3dc35793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3408)) *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x3dc35b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3424)) *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x3dc35f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3440)) *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&224))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0x3dc36390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3456)) *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x3dc36791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3472)) *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0x3dc36b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3488)) *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x3dc36f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3504)) *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc37394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3520)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0x3dc37795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3536)) *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0x3dc37b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3552)) *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x3dc37f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3568)) *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0x3dc38392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3584)) *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc38793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3600)) *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0x3dc38b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3616)) *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90c53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d27e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0x3dc38f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3632)) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9462be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&96))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa94733eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9483bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc39390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3648)) *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x3dc39791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3664)) *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x3dc39b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3680)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0x3dc39f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3696)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x3dc3a394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3712)) *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x3dc3a795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3728)) *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0x3dc3ab90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3744)) *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0x3dc3af91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3760)) *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90653f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc3b392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3776)) *)
  w 0xa9073fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&112))) *)
  w 0xa90847f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x3dc3b793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3792)) *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0x3dc3bb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3808)) *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0x3dc3bf95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3824)) *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0x3dc3c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3840)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x3dc3c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3856)) *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x3dc3cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3872)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0x3dc3cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3888)) *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0x3dc3d394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3904)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0x3dc3d795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3920)) *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa9465bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&96))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa9475bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&112))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa9485bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&128))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90643ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9074ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&112))) *)
  w 0xa90807f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0x3dc3db90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3936)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x3dc3df91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3952)) *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x3dc3e392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3968)) *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc3e793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3984)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x3dc3eb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4000)) *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x3dc3ef95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4016)) *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0x3dc3f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4032)) *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0x3dc3f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4048)) *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0x3dc3fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4064)) *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc3ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4080)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0x3dc40394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4096)) *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0x3dc40795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4112)) *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x3dc40b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4128)) *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x3dc40f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4144)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc41392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4160)) *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x3dc41793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4176)) *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90653f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90727e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9082fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc41b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4192)) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc41f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4208)) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x3dc42390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4224)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x3dc42791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4240)) *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9091be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0x3dc42b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4256)) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9462b29;         (* arm_LDP X9 X10 X25 (Immediate_Offset (iword (&96))) *)
  w 0xa947332b;         (* arm_LDP X11 X12 X25 (Immediate_Offset (iword (&112))) *)
  w 0xa9483b2d;         (* arm_LDP X13 X14 X25 (Immediate_Offset (iword (&128))) *)
  w 0x3dc42f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4272)) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x3dc43394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4288)) *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc43795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4304)) *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc43b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4320)) *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x3dc43f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4336)) *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x3dc44392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4352)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x3dc44793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4368)) *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc44b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4384)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0x3dc44f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4400)) *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90f53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9103fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&256))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa91147f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x3dc45390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4416)) *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x3dc45791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4432)) *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x3dc45b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4448)) *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc45f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4464)) *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0x3dc46394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4480)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x3dc46795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4496)) *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0x3dc46b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4512)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x3dc46f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4528)) *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0x3dc47392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4544)) *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0x3dc47793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4560)) *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0x3dc47b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4576)) *)
  w 0xa94f5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&240))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa9505bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&256))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x3dc47f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4592)) *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa9515bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&272))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90f43ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9104ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91107f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x3dc48390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4608)) *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0x3dc48791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4624)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x3dc48b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4640)) *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x3dc48f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4656)) *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x3dc49394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4672)) *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0x3dc49795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4688)) *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa95123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0x3dc49b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4704)) *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0x3dc49f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4720)) *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x3dc4a392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4736)) *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc4a793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4752)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0x3dc4ab94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4768)) *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0x3dc4af95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4784)) *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0x3dc4b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4800)) *)
  w 0xa90f53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91027e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc4b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4816)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc4bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4832)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0x3dc4bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4848)) *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc4c394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4864)) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc4c795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4880)) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9432b29;         (* arm_LDP X9 X10 X25 (Immediate_Offset (iword (&48))) *)
  w 0xa944332b;         (* arm_LDP X11 X12 X25 (Immediate_Offset (iword (&64))) *)
  w 0xa9453b2d;         (* arm_LDP X13 X14 X25 (Immediate_Offset (iword (&80))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x3dc4cb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4896)) *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x3dc4cf91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4912)) *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0x3dc4d392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4928)) *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0x3dc4d793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4944)) *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc4db94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4960)) *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x3dc4df95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4976)) *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0x3dc4e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4992)) *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0x3dc4e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5008)) *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0x3dc4eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5024)) *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x3dc4ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5040)) *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc4f394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5056)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0x3dc4f795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5072)) *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90953f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a3fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b47f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0x3dc4fb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5088)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x3dc4ff91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5104)) *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x3dc50392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5120)) *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc50793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5136)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x3dc50b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5152)) *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x3dc50f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5168)) *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x3dc51390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5184)) *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa9495bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc51791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5200)) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa94a5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&160))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x3dc51b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5216)) *)
  w 0xa94b5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&176))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x3dc51f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5232)) *)
  w 0xa90943ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a4ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b07f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&176))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x3dc52394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5248)) *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0x3dc52795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5264)) *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc52b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5280)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0x3dc52f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5296)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x3dc53392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5312)) *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x3dc53793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5328)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0x3dc53b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5344)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0x3dc53f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5360)) *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0x3dc54390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5376)) *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0x3dc54791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5392)) *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x3dc54b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5408)) *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc54f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5424)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0x3dc55394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5440)) *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0x3dc55795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5456)) *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90953f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa90a27e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa94c2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0x3dc55b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5472)) *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0x3dc55f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5488)) *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x3dc56392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5504)) *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc56793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5520)) *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0x3dc56b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5536)) *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x3dc56f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5552)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0x3dc57390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5568)) *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0x3dc57791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5584)) *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0x3dc57b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5600)) *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc57f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5616)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0x3dc58394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5632)) *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0x3dc58795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5648)) *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90c53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d3fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e47f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&224))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x3dc58b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5664)) *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x3dc58f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5680)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc59392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5696)) *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0x3dc59793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5712)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x3dc59b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5728)) *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x3dc59f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5744)) *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa94c5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&192))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0x3dc5a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5760)) *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa94d5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&208))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x3dc5a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5776)) *)
  w 0xa94e5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&224))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90c43ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&192))) *)
  w 0x3dc5ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5792)) *)
  w 0xa90d4ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e07f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x3dc5af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5808)) *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0x3dc5b394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5824)) *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x3dc5b795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5840)) *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0x3dc5bb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5856)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0x3dc5bf91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5872)) *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0x3dc5c392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5888)) *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&224))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0x3dc5c793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5904)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0x3dc5cb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5920)) *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0x3dc5cf95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5936)) *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0x3dc5d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5952)) *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0x3dc5d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5968)) *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0x3dc5db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5984)) *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0x3dc5df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6000)) *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0x3dc5e394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 6016)) *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0x3dc5e795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 6032)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90c53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d27e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90e2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94a0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94b0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0x3dc5eb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6048)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0x3dc5ef91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6064)) *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0x3dc5f392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6080)) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9460720;         (* arm_LDP X0 X1 X25 (Immediate_Offset (iword (&96))) *)
  w 0xa9470f22;         (* arm_LDP X2 X3 X25 (Immediate_Offset (iword (&112))) *)
  w 0xa9481724;         (* arm_LDP X4 X5 X25 (Immediate_Offset (iword (&128))) *)
  w 0x3dc5f793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6096)) *)
  w 0xaa010006;         (* arm_ORR X6 X0 X1 *)
  w 0xaa030047;         (* arm_ORR X7 X2 X3 *)
  w 0xaa050088;         (* arm_ORR X8 X4 X5 *)
  w 0xaa0700c6;         (* arm_ORR X6 X6 X7 *)
  w 0xaa0800c6;         (* arm_ORR X6 X6 X8 *)
  w 0x3dc5fb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 6112)) *)
  w 0xeb1f00df;         (* arm_CMP X6 XZR *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9405353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&0))) *)
  w 0x9a931000;         (* arm_CSEL X0 X0 X19 Condition_NE *)
  w 0x9a941021;         (* arm_CSEL X1 X1 X20 Condition_NE *)
  w 0x3dc5ff95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 6128)) *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9415353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&16))) *)
  w 0x9a931042;         (* arm_CSEL X2 X2 X19 Condition_NE *)
  w 0x9a941063;         (* arm_CSEL X3 X3 X20 Condition_NE *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa94217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9425353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&32))) *)
  w 0x9a931084;         (* arm_CSEL X4 X4 X19 Condition_NE *)
  w 0x9a9410a5;         (* arm_CSEL X5 X5 X20 Condition_NE *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9435353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&48))) *)
  w 0x9a9310c6;         (* arm_CSEL X6 X6 X19 Condition_NE *)
  w 0x9a9410e7;         (* arm_CSEL X7 X7 X20 Condition_NE *)
  w 0xa94d27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9445353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&64))) *)
  w 0x9a931108;         (* arm_CSEL X8 X8 X19 Condition_NE *)
  w 0x9a941129;         (* arm_CSEL X9 X9 X20 Condition_NE *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9455353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a93114a;         (* arm_CSEL X10 X10 X19 Condition_NE *)
  w 0x9a94116b;         (* arm_CSEL X11 X11 X20 Condition_NE *)
  w 0xa94f37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
  w 0xb26083f3;         (* arm_MOV X19 (rvalue (word 18446744069414584321)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb2407ff4;         (* arm_MOV X20 (rvalue (word 4294967295)) *)
  w 0x9a93118c;         (* arm_CSEL X12 X12 X19 Condition_NE *)
  w 0x9a9411ad;         (* arm_CSEL X13 X13 X20 Condition_NE *)
  w 0xa9503fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&256))) *)
  w 0xd2800033;         (* arm_MOV X19 (rvalue (word 1)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a9311ce;         (* arm_CSEL X14 X14 X19 Condition_NE *)
  w 0x9a9f11ef;         (* arm_CSEL X15 X15 XZR Condition_NE *)
  w 0xa95147f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&272))) *)
  w 0x9a9f1210;         (* arm_CSEL X16 X16 XZR Condition_NE *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a9f1231;         (* arm_CSEL X17 X17 XZR Condition_NE *)
  w 0xa9000700;         (* arm_STP X0 X1 X24 (Immediate_Offset (iword (&0))) *)
  w 0xa9010f02;         (* arm_STP X2 X3 X24 (Immediate_Offset (iword (&16))) *)
  w 0xa9021704;         (* arm_STP X4 X5 X24 (Immediate_Offset (iword (&32))) *)
  w 0xa9031f06;         (* arm_STP X6 X7 X24 (Immediate_Offset (iword (&48))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa9042708;         (* arm_STP X8 X9 X24 (Immediate_Offset (iword (&64))) *)
  w 0xa9052f0a;         (* arm_STP X10 X11 X24 (Immediate_Offset (iword (&80))) *)
  w 0xa906370c;         (* arm_STP X12 X13 X24 (Immediate_Offset (iword (&96))) *)
  w 0xa9073f0e;         (* arm_STP X14 X15 X24 (Immediate_Offset (iword (&112))) *)
  w 0xa9084710;         (* arm_STP X16 X17 X24 (Immediate_Offset (iword (&128))) *)
  w 0x910483ff;         (* arm_ADD SP SP (rvalue (word 288)) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd10683ff;         (* arm_SUB SP SP (rvalue (word 416)) *)
  w 0xa91553f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9165bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91763f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9186bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9197ffb;         (* arm_STP X27 XZR SP (Immediate_Offset (iword (&400))) *)
  w 0xaa0003f9;         (* arm_MOV X25 X0 *)
  w 0xaa0103fa;         (* arm_MOV X26 X1 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x3dc01b41;         (* arm_LDR Q1 X26 (Immediate_Offset (word 96)) *)
  w 0xa9460b49;         (* arm_LDP X9 X2 X26 (Immediate_Offset (iword (&96))) *)
  w 0x3dc01b40;         (* arm_LDR Q0 X26 (Immediate_Offset (word 96)) *)
  w 0xa9471b44;         (* arm_LDP X4 X6 X26 (Immediate_Offset (iword (&112))) *)
  w 0x4ea00835;         (* arm_REV64_VEC Q21 Q1 32 *)
  w 0x4e81583c;         (* arm_UZP2 Q28 Q1 Q1 32 *)
  w 0x9bc27d27;         (* arm_UMULH X7 X9 X2 *)
  w 0x0ea12831;         (* arm_XTN Q17 Q1 32 *)
  w 0x4ea09ebb;         (* arm_MUL_VEC Q27 Q21 Q0 32 128 *)
  w 0x3dc02354;         (* arm_LDR Q20 X26 (Immediate_Offset (word 128)) *)
  w 0x0ea1281e;         (* arm_XTN Q30 Q0 32 *)
  w 0x3dc02341;         (* arm_LDR Q1 X26 (Immediate_Offset (word 128)) *)
  w 0x4e80581f;         (* arm_UZP2 Q31 Q0 Q0 32 *)
  w 0xa9482b45;         (* arm_LDP X5 X10 X26 (Immediate_Offset (iword (&128))) *)
  w 0x9bc47d28;         (* arm_UMULH X8 X9 X4 *)
  w 0x6ea02b63;         (* arm_UADDLP Q3 Q27 32 *)
  w 0x2eb1c3d0;         (* arm_UMULL_VEC Q16 Q30 Q17 32 *)
  w 0x9b047d30;         (* arm_MUL X16 X9 X4 *)
  w 0x2ebcc3db;         (* arm_UMULL_VEC Q27 Q30 Q28 32 *)
  w 0x0f208680;         (* arm_SHRN Q0 Q20 32 32 *)
  w 0x0ea12a87;         (* arm_XTN Q7 Q20 32 *)
  w 0x4f605474;         (* arm_SHL_VEC Q20 Q3 32 64 128 *)
  w 0x2ebcc3e3;         (* arm_UMULL_VEC Q3 Q31 Q28 32 *)
  w 0x9b047c43;         (* arm_MUL X3 X2 X4 *)
  w 0x2eb183d4;         (* arm_UMLAL_VEC Q20 Q30 Q17 32 *)
  w 0x2ea0c0f6;         (* arm_UMULL_VEC Q22 Q7 Q0 32 *)
  w 0x6f60161b;         (* arm_USRA_VEC Q27 Q16 32 64 128 *)
  w 0x9bc47c4b;         (* arm_UMULH X11 X2 X4 *)
  w 0x6f00e5f5;         (* arm_MOVI Q21 (word 4294967295) *)
  w 0x4e81583c;         (* arm_UZP2 Q28 Q1 Q1 32 *)
  w 0xab07020f;         (* arm_ADDS X15 X16 X7 *)
  w 0x4e351f65;         (* arm_AND_VEC Q5 Q27 Q21 128 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x6f601763;         (* arm_USRA_VEC Q3 Q27 32 64 128 *)
  w 0x4e080cdd;         (* arm_DUP_GEN Q29 X6 64 128 *)
  w 0xba1f0170;         (* arm_ADCS X16 X11 XZR *)
  w 0x4e083e8e;         (* arm_UMOV X14 Q20 0 8 *)
  w 0x2eb183e5;         (* arm_UMLAL_VEC Q5 Q31 Q17 32 *)
  w 0x9b027d28;         (* arm_MUL X8 X9 X2 *)
  w 0x4e183e87;         (* arm_UMOV X7 Q20 1 8 *)
  w 0x4f6156d3;         (* arm_SHL_VEC Q19 Q22 33 64 128 *)
  w 0x0ea12bb9;         (* arm_XTN Q25 Q29 32 *)
  w 0x4ea0083f;         (* arm_REV64_VEC Q31 Q1 32 *)
  w 0xd3607dcd;         (* arm_LSL X13 X14 32 *)
  w 0x4e9d5ba6;         (* arm_UZP2 Q6 Q29 Q29 32 *)
  w 0x2ea780f3;         (* arm_UMLAL_VEC Q19 Q7 Q7 32 *)
  w 0x6f6014a3;         (* arm_USRA_VEC Q3 Q5 32 64 128 *)
  w 0xab080101;         (* arm_ADDS X1 X8 X8 *)
  w 0x9bc47c88;         (* arm_UMULH X8 X4 X4 *)
  w 0x8b0e01ac;         (* arm_ADD X12 X13 X14 *)
  w 0x4ebd9ff1;         (* arm_MUL_VEC Q17 Q31 Q29 32 128 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0xba0f01ee;         (* arm_ADCS X14 X15 X15 *)
  w 0xd360fd8d;         (* arm_LSR X13 X12 32 *)
  w 0xba03006f;         (* arm_ADCS X15 X3 X3 *)
  w 0x2ebcc33f;         (* arm_UMULL_VEC Q31 Q25 Q28 32 *)
  w 0xba10020b;         (* arm_ADCS X11 X16 X16 *)
  w 0x2ea4c335;         (* arm_UMULL_VEC Q21 Q25 Q4 32 *)
  w 0x4e083c71;         (* arm_UMOV X17 Q3 0 8 *)
  w 0x2ebcc0d2;         (* arm_UMULL_VEC Q18 Q6 Q28 32 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0x6ea02a30;         (* arm_UADDLP Q16 Q17 32 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xeb0c01ad;         (* arm_SUBS X13 X13 X12 *)
  w 0x6f6016bf;         (* arm_USRA_VEC Q31 Q21 32 64 128 *)
  w 0xda1f0188;         (* arm_SBC X8 X12 XZR *)
  w 0xab010231;         (* arm_ADDS X17 X17 X1 *)
  w 0x9b047c81;         (* arm_MUL X1 X4 X4 *)
  w 0x4f60561c;         (* arm_SHL_VEC Q28 Q16 32 64 128 *)
  w 0x4e183c63;         (* arm_UMOV X3 Q3 1 8 *)
  w 0xba0e00ee;         (* arm_ADCS X14 X7 X14 *)
  w 0x93cd8107;         (* arm_EXTR X7 X8 X13 32 *)
  w 0xba0f006d;         (* arm_ADCS X13 X3 X15 *)
  w 0x4e211fe3;         (* arm_AND_VEC Q3 Q31 Q1 128 *)
  w 0xba0b002b;         (* arm_ADCS X11 X1 X11 *)
  w 0xd360fd01;         (* arm_LSR X1 X8 32 *)
  w 0x2ea480c3;         (* arm_UMLAL_VEC Q3 Q6 Q4 32 *)
  w 0x6f6017f2;         (* arm_USRA_VEC Q18 Q31 32 64 128 *)
  w 0x9a1f0203;         (* arm_ADC X3 X16 XZR *)
  w 0xab0c0021;         (* arm_ADDS X1 X1 X12 *)
  w 0x2ea4833c;         (* arm_UMLAL_VEC Q28 Q25 Q4 32 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xeb07022f;         (* arm_SUBS X15 X17 X7 *)
  w 0xfa0101c7;         (* arm_SBCS X7 X14 X1 *)
  w 0xd3607de1;         (* arm_LSL X1 X15 32 *)
  w 0xfa1001b0;         (* arm_SBCS X16 X13 X16 *)
  w 0x8b0f0028;         (* arm_ADD X8 X1 X15 *)
  w 0x6f601472;         (* arm_USRA_VEC Q18 Q3 32 64 128 *)
  w 0xfa1f016e;         (* arm_SBCS X14 X11 XZR *)
  w 0xd360fd01;         (* arm_LSR X1 X8 32 *)
  w 0xfa1f0071;         (* arm_SBCS X17 X3 XZR *)
  w 0xda1f018b;         (* arm_SBC X11 X12 XZR *)
  w 0xeb08002d;         (* arm_SUBS X13 X1 X8 *)
  w 0x9bca7c8c;         (* arm_UMULH X12 X4 X10 *)
  w 0xda1f0101;         (* arm_SBC X1 X8 XZR *)
  w 0x93cd802d;         (* arm_EXTR X13 X1 X13 32 *)
  w 0xd360fc21;         (* arm_LSR X1 X1 32 *)
  w 0xab08002f;         (* arm_ADDS X15 X1 X8 *)
  w 0x9a1f03e1;         (* arm_ADC X1 XZR XZR *)
  w 0xeb0d00e7;         (* arm_SUBS X7 X7 X13 *)
  w 0xfa0f020d;         (* arm_SBCS X13 X16 X15 *)
  w 0xd3607ce3;         (* arm_LSL X3 X7 32 *)
  w 0x9bc57c50;         (* arm_UMULH X16 X2 X5 *)
  w 0xfa0101cf;         (* arm_SBCS X15 X14 X1 *)
  w 0x8b070067;         (* arm_ADD X7 X3 X7 *)
  w 0xfa1f0223;         (* arm_SBCS X3 X17 XZR *)
  w 0xd360fce1;         (* arm_LSR X1 X7 32 *)
  w 0xfa1f016e;         (* arm_SBCS X14 X11 XZR *)
  w 0xda1f010b;         (* arm_SBC X11 X8 XZR *)
  w 0xeb070028;         (* arm_SUBS X8 X1 X7 *)
  w 0xda1f00e1;         (* arm_SBC X1 X7 XZR *)
  w 0x93c88028;         (* arm_EXTR X8 X1 X8 32 *)
  w 0xd360fc21;         (* arm_LSR X1 X1 32 *)
  w 0xab070021;         (* arm_ADDS X1 X1 X7 *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x9bc67d28;         (* arm_UMULH X8 X9 X6 *)
  w 0xfa0101e1;         (* arm_SBCS X1 X15 X1 *)
  w 0xfa11006f;         (* arm_SBCS X15 X3 X17 *)
  w 0xfa1f01c3;         (* arm_SBCS X3 X14 XZR *)
  w 0x9b057c51;         (* arm_MUL X17 X2 X5 *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xa900040d;         (* arm_STP X13 X1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xda1f00ee;         (* arm_SBC X14 X7 XZR *)
  w 0x9b0a7c87;         (* arm_MUL X7 X4 X10 *)
  w 0xeb020121;         (* arm_SUBS X1 X9 X2 *)
  w 0xa9010c0f;         (* arm_STP X15 X3 X0 (Immediate_Offset (iword (&16))) *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xa902380b;         (* arm_STP X11 X14 X0 (Immediate_Offset (iword (&32))) *)
  w 0x9b067d2e;         (* arm_MUL X14 X9 X6 *)
  w 0xab110111;         (* arm_ADDS X17 X8 X17 *)
  w 0xba070207;         (* arm_ADCS X7 X16 X7 *)
  w 0x9a1f018d;         (* arm_ADC X13 X12 XZR *)
  w 0xeb0600ac;         (* arm_SUBS X12 X5 X6 *)
  w 0xda8c2583;         (* arm_CNEG X3 X12 Condition_CC *)
  w 0xda8f21f0;         (* arm_CINV X16 X15 Condition_CC *)
  w 0x9b037c28;         (* arm_MUL X8 X1 X3 *)
  w 0x9bc37c21;         (* arm_UMULH X1 X1 X3 *)
  w 0xca10010c;         (* arm_EOR X12 X8 X16 *)
  w 0xab0e022b;         (* arm_ADDS X11 X17 X14 *)
  w 0xba1100e3;         (* arm_ADCS X3 X7 X17 *)
  w 0xba0701af;         (* arm_ADCS X15 X13 X7 *)
  w 0x9a1f01a8;         (* arm_ADC X8 X13 XZR *)
  w 0xab0e0063;         (* arm_ADDS X3 X3 X14 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0xba070111;         (* arm_ADCS X17 X8 X7 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xeb040129;         (* arm_SUBS X9 X9 X4 *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0xda892529;         (* arm_CNEG X9 X9 Condition_CC *)
  w 0xeb040044;         (* arm_SUBS X4 X2 X4 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xeb060142;         (* arm_SUBS X2 X10 X6 *)
  w 0xda882108;         (* arm_CINV X8 X8 Condition_CC *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xba0c016b;         (* arm_ADCS X11 X11 X12 *)
  w 0x9b027d2c;         (* arm_MUL X12 X9 X2 *)
  w 0xba010063;         (* arm_ADCS X3 X3 X1 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x9bc27d29;         (* arm_UMULH X9 X9 X2 *)
  w 0xba100231;         (* arm_ADCS X17 X17 X16 *)
  w 0x9a1001ad;         (* arm_ADC X13 X13 X16 *)
  w 0xeb050141;         (* arm_SUBS X1 X10 X5 *)
  w 0xda8720e2;         (* arm_CINV X2 X7 Condition_CC *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xca080129;         (* arm_EOR X9 X9 X8 *)
  w 0xb100051f;         (* arm_CMN X8 (rvalue (word 1)) *)
  w 0xca080187;         (* arm_EOR X7 X12 X8 *)
  w 0x9b017c8c;         (* arm_MUL X12 X4 X1 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0xba0901e7;         (* arm_ADCS X7 X15 X9 *)
  w 0xba08022f;         (* arm_ADCS X15 X17 X8 *)
  w 0xa9414409;         (* arm_LDP X9 X17 X0 (Immediate_Offset (iword (&16))) *)
  w 0x9bc17c84;         (* arm_UMULH X4 X4 X1 *)
  w 0x9a0801a8;         (* arm_ADC X8 X13 X8 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xca020181;         (* arm_EOR X1 X12 X2 *)
  w 0xba0100e1;         (* arm_ADCS X1 X7 X1 *)
  w 0xa9404007;         (* arm_LDP X7 X16 X0 (Immediate_Offset (iword (&0))) *)
  w 0xca02008c;         (* arm_EOR X12 X4 X2 *)
  w 0xba0c01e4;         (* arm_ADCS X4 X15 X12 *)
  w 0xa942300f;         (* arm_LDP X15 X12 X0 (Immediate_Offset (iword (&32))) *)
  w 0x9a020108;         (* arm_ADC X8 X8 X2 *)
  w 0xab0e01cd;         (* arm_ADDS X13 X14 X14 *)
  w 0x9bca7cae;         (* arm_UMULH X14 X5 X10 *)
  w 0xba0b0162;         (* arm_ADCS X2 X11 X11 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba010021;         (* arm_ADCS X1 X1 X1 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0xba08010b;         (* arm_ADCS X11 X8 X8 *)
  w 0x9a1f03e8;         (* arm_ADC X8 XZR XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9b0a7cb0;         (* arm_MUL X16 X5 X10 *)
  w 0xba090063;         (* arm_ADCS X3 X3 X9 *)
  w 0xba110021;         (* arm_ADCS X1 X1 X17 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xd3607da9;         (* arm_LSL X9 X13 32 *)
  w 0x8b0d0129;         (* arm_ADD X9 X9 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x4e183f8d;         (* arm_UMOV X13 Q28 1 8 *)
  w 0xba0c016f;         (* arm_ADCS X15 X11 X12 *)
  w 0xd360fd27;         (* arm_LSR X7 X9 32 *)
  w 0x9a1f010b;         (* arm_ADC X11 X8 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0xda1f0131;         (* arm_SBC X17 X9 XZR *)
  w 0x93c78227;         (* arm_EXTR X7 X17 X7 32 *)
  w 0xd360fe31;         (* arm_LSR X17 X17 32 *)
  w 0xab090231;         (* arm_ADDS X17 X17 X9 *)
  w 0x9a1f03ec;         (* arm_ADC X12 XZR XZR *)
  w 0xeb070048;         (* arm_SUBS X8 X2 X7 *)
  w 0xfa110071;         (* arm_SBCS X17 X3 X17 *)
  w 0xd3607d07;         (* arm_LSL X7 X8 32 *)
  w 0xfa0c0022;         (* arm_SBCS X2 X1 X12 *)
  w 0x8b0800e3;         (* arm_ADD X3 X7 X8 *)
  w 0xfa1f008c;         (* arm_SBCS X12 X4 XZR *)
  w 0xd360fc61;         (* arm_LSR X1 X3 32 *)
  w 0xfa1f01e7;         (* arm_SBCS X7 X15 XZR *)
  w 0xda1f012f;         (* arm_SBC X15 X9 XZR *)
  w 0xeb030021;         (* arm_SUBS X1 X1 X3 *)
  w 0xda1f0064;         (* arm_SBC X4 X3 XZR *)
  w 0xd360fc89;         (* arm_LSR X9 X4 32 *)
  w 0x93c18088;         (* arm_EXTR X8 X4 X1 32 *)
  w 0xab030129;         (* arm_ADDS X9 X9 X3 *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb080221;         (* arm_SUBS X1 X17 X8 *)
  w 0xd3607c31;         (* arm_LSL X17 X1 32 *)
  w 0xfa090048;         (* arm_SBCS X8 X2 X9 *)
  w 0xfa040189;         (* arm_SBCS X9 X12 X4 *)
  w 0x8b010231;         (* arm_ADD X17 X17 X1 *)
  w 0x4e183e41;         (* arm_UMOV X1 Q18 1 8 *)
  w 0xd360fe22;         (* arm_LSR X2 X17 32 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x4e083e4c;         (* arm_UMOV X12 Q18 0 8 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0063;         (* arm_SBC X3 X3 XZR *)
  w 0xeb110044;         (* arm_SUBS X4 X2 X17 *)
  w 0xda1f0222;         (* arm_SBC X2 X17 XZR *)
  w 0xab0c01ac;         (* arm_ADDS X12 X13 X12 *)
  w 0xba010210;         (* arm_ADCS X16 X16 X1 *)
  w 0xd360fc4d;         (* arm_LSR X13 X2 32 *)
  w 0x93c48041;         (* arm_EXTR X1 X2 X4 32 *)
  w 0x9a1f01c2;         (* arm_ADC X2 X14 XZR *)
  w 0xab1101a4;         (* arm_ADDS X4 X13 X17 *)
  w 0x9b067ccd;         (* arm_MUL X13 X6 X6 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb010101;         (* arm_SUBS X1 X8 X1 *)
  w 0xfa040124;         (* arm_SBCS X4 X9 X4 *)
  w 0x4e083f89;         (* arm_UMOV X9 Q28 0 8 *)
  w 0xfa0e00e7;         (* arm_SBCS X7 X7 X14 *)
  w 0xfa1f01e8;         (* arm_SBCS X8 X15 XZR *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xda1f022e;         (* arm_SBC X14 X17 XZR *)
  w 0xab090131;         (* arm_ADDS X17 X9 X9 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x4e083e6f;         (* arm_UMOV X15 Q19 0 8 *)
  w 0xba100209;         (* arm_ADCS X9 X16 X16 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba020050;         (* arm_ADCS X16 X2 X2 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xab08016b;         (* arm_ADDS X11 X11 X8 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xba1f03e8;         (* arm_ADCS X8 XZR XZR *)
  w 0xab0d002d;         (* arm_ADDS X13 X1 X13 *)
  w 0x4e183e61;         (* arm_UMOV X1 Q19 1 8 *)
  w 0xba060086;         (* arm_ADCS X6 X4 X6 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xba0f00ef;         (* arm_ADCS X15 X7 X15 *)
  w 0xba050167;         (* arm_ADCS X7 X11 X5 *)
  w 0xba010061;         (* arm_ADCS X1 X3 X1 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0x9a1f010b;         (* arm_ADC X11 X8 XZR *)
  w 0xab1100c6;         (* arm_ADDS X6 X6 X17 *)
  w 0xba0c01e8;         (* arm_ADCS X8 X15 X12 *)
  w 0xba0900e3;         (* arm_ADCS X3 X7 X9 *)
  w 0xba10002f;         (* arm_ADCS X15 X1 X16 *)
  w 0xb26083f0;         (* arm_MOV X16 (rvalue (word 18446744069414584321)) *)
  w 0xba0201ce;         (* arm_ADCS X14 X14 X2 *)
  w 0xd2800022;         (* arm_MOV X2 (rvalue (word 1)) *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab1001bf;         (* arm_CMN X13 X16 *)
  w 0xba0400df;         (* arm_ADCS XZR X6 X4 *)
  w 0xba02011f;         (* arm_ADCS XZR X8 X2 *)
  w 0xba1f007f;         (* arm_ADCS XZR X3 XZR *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f01df;         (* arm_ADCS XZR X14 XZR *)
  w 0x9a1f0221;         (* arm_ADC X1 X17 XZR *)
  w 0xcb0103e9;         (* arm_NEG X9 X1 *)
  w 0x8a090201;         (* arm_AND X1 X16 X9 *)
  w 0xab0101ab;         (* arm_ADDS X11 X13 X1 *)
  w 0x8a09008d;         (* arm_AND X13 X4 X9 *)
  w 0xba0d00c5;         (* arm_ADCS X5 X6 X13 *)
  w 0x8a090041;         (* arm_AND X1 X2 X9 *)
  w 0xba010107;         (* arm_ADCS X7 X8 X1 *)
  w 0xa900140b;         (* arm_STP X11 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba1f006b;         (* arm_ADCS X11 X3 XZR *)
  w 0xba1f01e2;         (* arm_ADCS X2 X15 XZR *)
  w 0xa9012c07;         (* arm_STP X7 X11 X0 (Immediate_Offset (iword (&16))) *)
  w 0x9a1f01d1;         (* arm_ADC X17 X14 XZR *)
  w 0xa9024402;         (* arm_STP X2 X17 X0 (Immediate_Offset (iword (&32))) *)
  w 0x3dc00f41;         (* arm_LDR Q1 X26 (Immediate_Offset (word 48)) *)
  w 0xa9430b49;         (* arm_LDP X9 X2 X26 (Immediate_Offset (iword (&48))) *)
  w 0x3dc00f40;         (* arm_LDR Q0 X26 (Immediate_Offset (word 48)) *)
  w 0xa9441b44;         (* arm_LDP X4 X6 X26 (Immediate_Offset (iword (&64))) *)
  w 0x4ea00835;         (* arm_REV64_VEC Q21 Q1 32 *)
  w 0x4e81583c;         (* arm_UZP2 Q28 Q1 Q1 32 *)
  w 0x9bc27d27;         (* arm_UMULH X7 X9 X2 *)
  w 0x0ea12831;         (* arm_XTN Q17 Q1 32 *)
  w 0x4ea09ebb;         (* arm_MUL_VEC Q27 Q21 Q0 32 128 *)
  w 0x3dc01754;         (* arm_LDR Q20 X26 (Immediate_Offset (word 80)) *)
  w 0x0ea1281e;         (* arm_XTN Q30 Q0 32 *)
  w 0x3dc01741;         (* arm_LDR Q1 X26 (Immediate_Offset (word 80)) *)
  w 0x4e80581f;         (* arm_UZP2 Q31 Q0 Q0 32 *)
  w 0xa9452b45;         (* arm_LDP X5 X10 X26 (Immediate_Offset (iword (&80))) *)
  w 0x9bc47d28;         (* arm_UMULH X8 X9 X4 *)
  w 0x6ea02b63;         (* arm_UADDLP Q3 Q27 32 *)
  w 0x2eb1c3d0;         (* arm_UMULL_VEC Q16 Q30 Q17 32 *)
  w 0x9b047d30;         (* arm_MUL X16 X9 X4 *)
  w 0x2ebcc3db;         (* arm_UMULL_VEC Q27 Q30 Q28 32 *)
  w 0x0f208680;         (* arm_SHRN Q0 Q20 32 32 *)
  w 0x0ea12a87;         (* arm_XTN Q7 Q20 32 *)
  w 0x4f605474;         (* arm_SHL_VEC Q20 Q3 32 64 128 *)
  w 0x2ebcc3e3;         (* arm_UMULL_VEC Q3 Q31 Q28 32 *)
  w 0x9b047c43;         (* arm_MUL X3 X2 X4 *)
  w 0x2eb183d4;         (* arm_UMLAL_VEC Q20 Q30 Q17 32 *)
  w 0x2ea0c0f6;         (* arm_UMULL_VEC Q22 Q7 Q0 32 *)
  w 0x6f60161b;         (* arm_USRA_VEC Q27 Q16 32 64 128 *)
  w 0x9bc47c4b;         (* arm_UMULH X11 X2 X4 *)
  w 0x6f00e5f5;         (* arm_MOVI Q21 (word 4294967295) *)
  w 0x4e81583c;         (* arm_UZP2 Q28 Q1 Q1 32 *)
  w 0xab07020f;         (* arm_ADDS X15 X16 X7 *)
  w 0x4e351f65;         (* arm_AND_VEC Q5 Q27 Q21 128 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x6f601763;         (* arm_USRA_VEC Q3 Q27 32 64 128 *)
  w 0x4e080cdd;         (* arm_DUP_GEN Q29 X6 64 128 *)
  w 0xba1f0170;         (* arm_ADCS X16 X11 XZR *)
  w 0x4e083e8e;         (* arm_UMOV X14 Q20 0 8 *)
  w 0x2eb183e5;         (* arm_UMLAL_VEC Q5 Q31 Q17 32 *)
  w 0x9b027d28;         (* arm_MUL X8 X9 X2 *)
  w 0x4e183e87;         (* arm_UMOV X7 Q20 1 8 *)
  w 0x4f6156d3;         (* arm_SHL_VEC Q19 Q22 33 64 128 *)
  w 0x0ea12bb9;         (* arm_XTN Q25 Q29 32 *)
  w 0x4ea0083f;         (* arm_REV64_VEC Q31 Q1 32 *)
  w 0xd3607dcd;         (* arm_LSL X13 X14 32 *)
  w 0x4e9d5ba6;         (* arm_UZP2 Q6 Q29 Q29 32 *)
  w 0x2ea780f3;         (* arm_UMLAL_VEC Q19 Q7 Q7 32 *)
  w 0x6f6014a3;         (* arm_USRA_VEC Q3 Q5 32 64 128 *)
  w 0xab080101;         (* arm_ADDS X1 X8 X8 *)
  w 0x9bc47c88;         (* arm_UMULH X8 X4 X4 *)
  w 0x8b0e01ac;         (* arm_ADD X12 X13 X14 *)
  w 0x4ebd9ff1;         (* arm_MUL_VEC Q17 Q31 Q29 32 128 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0xba0f01ee;         (* arm_ADCS X14 X15 X15 *)
  w 0xd360fd8d;         (* arm_LSR X13 X12 32 *)
  w 0xba03006f;         (* arm_ADCS X15 X3 X3 *)
  w 0x2ebcc33f;         (* arm_UMULL_VEC Q31 Q25 Q28 32 *)
  w 0xba10020b;         (* arm_ADCS X11 X16 X16 *)
  w 0x2ea4c335;         (* arm_UMULL_VEC Q21 Q25 Q4 32 *)
  w 0x4e083c71;         (* arm_UMOV X17 Q3 0 8 *)
  w 0x2ebcc0d2;         (* arm_UMULL_VEC Q18 Q6 Q28 32 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0x6ea02a30;         (* arm_UADDLP Q16 Q17 32 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xeb0c01ad;         (* arm_SUBS X13 X13 X12 *)
  w 0x6f6016bf;         (* arm_USRA_VEC Q31 Q21 32 64 128 *)
  w 0xda1f0188;         (* arm_SBC X8 X12 XZR *)
  w 0xab010231;         (* arm_ADDS X17 X17 X1 *)
  w 0x9b047c81;         (* arm_MUL X1 X4 X4 *)
  w 0x4f60561c;         (* arm_SHL_VEC Q28 Q16 32 64 128 *)
  w 0x4e183c63;         (* arm_UMOV X3 Q3 1 8 *)
  w 0xba0e00ee;         (* arm_ADCS X14 X7 X14 *)
  w 0x93cd8107;         (* arm_EXTR X7 X8 X13 32 *)
  w 0xba0f006d;         (* arm_ADCS X13 X3 X15 *)
  w 0x4e211fe3;         (* arm_AND_VEC Q3 Q31 Q1 128 *)
  w 0xba0b002b;         (* arm_ADCS X11 X1 X11 *)
  w 0xd360fd01;         (* arm_LSR X1 X8 32 *)
  w 0x2ea480c3;         (* arm_UMLAL_VEC Q3 Q6 Q4 32 *)
  w 0x6f6017f2;         (* arm_USRA_VEC Q18 Q31 32 64 128 *)
  w 0x9a1f0203;         (* arm_ADC X3 X16 XZR *)
  w 0xab0c0021;         (* arm_ADDS X1 X1 X12 *)
  w 0x2ea4833c;         (* arm_UMLAL_VEC Q28 Q25 Q4 32 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xeb07022f;         (* arm_SUBS X15 X17 X7 *)
  w 0xfa0101c7;         (* arm_SBCS X7 X14 X1 *)
  w 0xd3607de1;         (* arm_LSL X1 X15 32 *)
  w 0xfa1001b0;         (* arm_SBCS X16 X13 X16 *)
  w 0x8b0f0028;         (* arm_ADD X8 X1 X15 *)
  w 0x6f601472;         (* arm_USRA_VEC Q18 Q3 32 64 128 *)
  w 0xfa1f016e;         (* arm_SBCS X14 X11 XZR *)
  w 0xd360fd01;         (* arm_LSR X1 X8 32 *)
  w 0xfa1f0071;         (* arm_SBCS X17 X3 XZR *)
  w 0xda1f018b;         (* arm_SBC X11 X12 XZR *)
  w 0xeb08002d;         (* arm_SUBS X13 X1 X8 *)
  w 0x9bca7c8c;         (* arm_UMULH X12 X4 X10 *)
  w 0xda1f0101;         (* arm_SBC X1 X8 XZR *)
  w 0x93cd802d;         (* arm_EXTR X13 X1 X13 32 *)
  w 0xd360fc21;         (* arm_LSR X1 X1 32 *)
  w 0xab08002f;         (* arm_ADDS X15 X1 X8 *)
  w 0x9a1f03e1;         (* arm_ADC X1 XZR XZR *)
  w 0xeb0d00e7;         (* arm_SUBS X7 X7 X13 *)
  w 0xfa0f020d;         (* arm_SBCS X13 X16 X15 *)
  w 0xd3607ce3;         (* arm_LSL X3 X7 32 *)
  w 0x9bc57c50;         (* arm_UMULH X16 X2 X5 *)
  w 0xfa0101cf;         (* arm_SBCS X15 X14 X1 *)
  w 0x8b070067;         (* arm_ADD X7 X3 X7 *)
  w 0xfa1f0223;         (* arm_SBCS X3 X17 XZR *)
  w 0xd360fce1;         (* arm_LSR X1 X7 32 *)
  w 0xfa1f016e;         (* arm_SBCS X14 X11 XZR *)
  w 0xda1f010b;         (* arm_SBC X11 X8 XZR *)
  w 0xeb070028;         (* arm_SUBS X8 X1 X7 *)
  w 0xda1f00e1;         (* arm_SBC X1 X7 XZR *)
  w 0x93c88028;         (* arm_EXTR X8 X1 X8 32 *)
  w 0xd360fc21;         (* arm_LSR X1 X1 32 *)
  w 0xab070021;         (* arm_ADDS X1 X1 X7 *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x9bc67d28;         (* arm_UMULH X8 X9 X6 *)
  w 0xfa0101e1;         (* arm_SBCS X1 X15 X1 *)
  w 0xfa11006f;         (* arm_SBCS X15 X3 X17 *)
  w 0xfa1f01c3;         (* arm_SBCS X3 X14 XZR *)
  w 0x9b057c51;         (* arm_MUL X17 X2 X5 *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xa90307ed;         (* arm_STP X13 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xda1f00ee;         (* arm_SBC X14 X7 XZR *)
  w 0x9b0a7c87;         (* arm_MUL X7 X4 X10 *)
  w 0xeb020121;         (* arm_SUBS X1 X9 X2 *)
  w 0xa9040fef;         (* arm_STP X15 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xa9053beb;         (* arm_STP X11 X14 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b067d2e;         (* arm_MUL X14 X9 X6 *)
  w 0xab110111;         (* arm_ADDS X17 X8 X17 *)
  w 0xba070207;         (* arm_ADCS X7 X16 X7 *)
  w 0x9a1f018d;         (* arm_ADC X13 X12 XZR *)
  w 0xeb0600ac;         (* arm_SUBS X12 X5 X6 *)
  w 0xda8c2583;         (* arm_CNEG X3 X12 Condition_CC *)
  w 0xda8f21f0;         (* arm_CINV X16 X15 Condition_CC *)
  w 0x9b037c28;         (* arm_MUL X8 X1 X3 *)
  w 0x9bc37c21;         (* arm_UMULH X1 X1 X3 *)
  w 0xca10010c;         (* arm_EOR X12 X8 X16 *)
  w 0xab0e022b;         (* arm_ADDS X11 X17 X14 *)
  w 0xba1100e3;         (* arm_ADCS X3 X7 X17 *)
  w 0xba0701af;         (* arm_ADCS X15 X13 X7 *)
  w 0x9a1f01a8;         (* arm_ADC X8 X13 XZR *)
  w 0xab0e0063;         (* arm_ADDS X3 X3 X14 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0xba070111;         (* arm_ADCS X17 X8 X7 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xeb040129;         (* arm_SUBS X9 X9 X4 *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0xda892529;         (* arm_CNEG X9 X9 Condition_CC *)
  w 0xeb040044;         (* arm_SUBS X4 X2 X4 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xeb060142;         (* arm_SUBS X2 X10 X6 *)
  w 0xda882108;         (* arm_CINV X8 X8 Condition_CC *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xba0c016b;         (* arm_ADCS X11 X11 X12 *)
  w 0x9b027d2c;         (* arm_MUL X12 X9 X2 *)
  w 0xba010063;         (* arm_ADCS X3 X3 X1 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x9bc27d29;         (* arm_UMULH X9 X9 X2 *)
  w 0xba100231;         (* arm_ADCS X17 X17 X16 *)
  w 0x9a1001ad;         (* arm_ADC X13 X13 X16 *)
  w 0xeb050141;         (* arm_SUBS X1 X10 X5 *)
  w 0xda8720e2;         (* arm_CINV X2 X7 Condition_CC *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xca080129;         (* arm_EOR X9 X9 X8 *)
  w 0xb100051f;         (* arm_CMN X8 (rvalue (word 1)) *)
  w 0xca080187;         (* arm_EOR X7 X12 X8 *)
  w 0x9b017c8c;         (* arm_MUL X12 X4 X1 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0xba0901e7;         (* arm_ADCS X7 X15 X9 *)
  w 0xba08022f;         (* arm_ADCS X15 X17 X8 *)
  w 0xa94447e9;         (* arm_LDP X9 X17 SP (Immediate_Offset (iword (&64))) *)
  w 0x9bc17c84;         (* arm_UMULH X4 X4 X1 *)
  w 0x9a0801a8;         (* arm_ADC X8 X13 X8 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xca020181;         (* arm_EOR X1 X12 X2 *)
  w 0xba0100e1;         (* arm_ADCS X1 X7 X1 *)
  w 0xa94343e7;         (* arm_LDP X7 X16 SP (Immediate_Offset (iword (&48))) *)
  w 0xca02008c;         (* arm_EOR X12 X4 X2 *)
  w 0xba0c01e4;         (* arm_ADCS X4 X15 X12 *)
  w 0xa94533ef;         (* arm_LDP X15 X12 SP (Immediate_Offset (iword (&80))) *)
  w 0x9a020108;         (* arm_ADC X8 X8 X2 *)
  w 0xab0e01cd;         (* arm_ADDS X13 X14 X14 *)
  w 0x9bca7cae;         (* arm_UMULH X14 X5 X10 *)
  w 0xba0b0162;         (* arm_ADCS X2 X11 X11 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba010021;         (* arm_ADCS X1 X1 X1 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0xba08010b;         (* arm_ADCS X11 X8 X8 *)
  w 0x9a1f03e8;         (* arm_ADC X8 XZR XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9b0a7cb0;         (* arm_MUL X16 X5 X10 *)
  w 0xba090063;         (* arm_ADCS X3 X3 X9 *)
  w 0xba110021;         (* arm_ADCS X1 X1 X17 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xd3607da9;         (* arm_LSL X9 X13 32 *)
  w 0x8b0d0129;         (* arm_ADD X9 X9 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x4e183f8d;         (* arm_UMOV X13 Q28 1 8 *)
  w 0xba0c016f;         (* arm_ADCS X15 X11 X12 *)
  w 0xd360fd27;         (* arm_LSR X7 X9 32 *)
  w 0x9a1f010b;         (* arm_ADC X11 X8 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0xda1f0131;         (* arm_SBC X17 X9 XZR *)
  w 0x93c78227;         (* arm_EXTR X7 X17 X7 32 *)
  w 0xd360fe31;         (* arm_LSR X17 X17 32 *)
  w 0xab090231;         (* arm_ADDS X17 X17 X9 *)
  w 0x9a1f03ec;         (* arm_ADC X12 XZR XZR *)
  w 0xeb070048;         (* arm_SUBS X8 X2 X7 *)
  w 0xfa110071;         (* arm_SBCS X17 X3 X17 *)
  w 0xd3607d07;         (* arm_LSL X7 X8 32 *)
  w 0xfa0c0022;         (* arm_SBCS X2 X1 X12 *)
  w 0x8b0800e3;         (* arm_ADD X3 X7 X8 *)
  w 0xfa1f008c;         (* arm_SBCS X12 X4 XZR *)
  w 0xd360fc61;         (* arm_LSR X1 X3 32 *)
  w 0xfa1f01e7;         (* arm_SBCS X7 X15 XZR *)
  w 0xda1f012f;         (* arm_SBC X15 X9 XZR *)
  w 0xeb030021;         (* arm_SUBS X1 X1 X3 *)
  w 0xda1f0064;         (* arm_SBC X4 X3 XZR *)
  w 0xd360fc89;         (* arm_LSR X9 X4 32 *)
  w 0x93c18088;         (* arm_EXTR X8 X4 X1 32 *)
  w 0xab030129;         (* arm_ADDS X9 X9 X3 *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb080221;         (* arm_SUBS X1 X17 X8 *)
  w 0xd3607c31;         (* arm_LSL X17 X1 32 *)
  w 0xfa090048;         (* arm_SBCS X8 X2 X9 *)
  w 0xfa040189;         (* arm_SBCS X9 X12 X4 *)
  w 0x8b010231;         (* arm_ADD X17 X17 X1 *)
  w 0x4e183e41;         (* arm_UMOV X1 Q18 1 8 *)
  w 0xd360fe22;         (* arm_LSR X2 X17 32 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x4e083e4c;         (* arm_UMOV X12 Q18 0 8 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0063;         (* arm_SBC X3 X3 XZR *)
  w 0xeb110044;         (* arm_SUBS X4 X2 X17 *)
  w 0xda1f0222;         (* arm_SBC X2 X17 XZR *)
  w 0xab0c01ac;         (* arm_ADDS X12 X13 X12 *)
  w 0xba010210;         (* arm_ADCS X16 X16 X1 *)
  w 0xd360fc4d;         (* arm_LSR X13 X2 32 *)
  w 0x93c48041;         (* arm_EXTR X1 X2 X4 32 *)
  w 0x9a1f01c2;         (* arm_ADC X2 X14 XZR *)
  w 0xab1101a4;         (* arm_ADDS X4 X13 X17 *)
  w 0x9b067ccd;         (* arm_MUL X13 X6 X6 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb010101;         (* arm_SUBS X1 X8 X1 *)
  w 0xfa040124;         (* arm_SBCS X4 X9 X4 *)
  w 0x4e083f89;         (* arm_UMOV X9 Q28 0 8 *)
  w 0xfa0e00e7;         (* arm_SBCS X7 X7 X14 *)
  w 0xfa1f01e8;         (* arm_SBCS X8 X15 XZR *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xda1f022e;         (* arm_SBC X14 X17 XZR *)
  w 0xab090131;         (* arm_ADDS X17 X9 X9 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x4e083e6f;         (* arm_UMOV X15 Q19 0 8 *)
  w 0xba100209;         (* arm_ADCS X9 X16 X16 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba020050;         (* arm_ADCS X16 X2 X2 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xab08016b;         (* arm_ADDS X11 X11 X8 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xba1f03e8;         (* arm_ADCS X8 XZR XZR *)
  w 0xab0d002d;         (* arm_ADDS X13 X1 X13 *)
  w 0x4e183e61;         (* arm_UMOV X1 Q19 1 8 *)
  w 0xba060086;         (* arm_ADCS X6 X4 X6 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xba0f00ef;         (* arm_ADCS X15 X7 X15 *)
  w 0xba050167;         (* arm_ADCS X7 X11 X5 *)
  w 0xba010061;         (* arm_ADCS X1 X3 X1 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0x9a1f010b;         (* arm_ADC X11 X8 XZR *)
  w 0xab1100c6;         (* arm_ADDS X6 X6 X17 *)
  w 0xba0c01e8;         (* arm_ADCS X8 X15 X12 *)
  w 0xba0900e3;         (* arm_ADCS X3 X7 X9 *)
  w 0xba10002f;         (* arm_ADCS X15 X1 X16 *)
  w 0xb26083f0;         (* arm_MOV X16 (rvalue (word 18446744069414584321)) *)
  w 0xba0201ce;         (* arm_ADCS X14 X14 X2 *)
  w 0xd2800022;         (* arm_MOV X2 (rvalue (word 1)) *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab1001bf;         (* arm_CMN X13 X16 *)
  w 0xba0400df;         (* arm_ADCS XZR X6 X4 *)
  w 0xba02011f;         (* arm_ADCS XZR X8 X2 *)
  w 0xba1f007f;         (* arm_ADCS XZR X3 XZR *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f01df;         (* arm_ADCS XZR X14 XZR *)
  w 0x9a1f0221;         (* arm_ADC X1 X17 XZR *)
  w 0xcb0103e9;         (* arm_NEG X9 X1 *)
  w 0x8a090201;         (* arm_AND X1 X16 X9 *)
  w 0xab0101ab;         (* arm_ADDS X11 X13 X1 *)
  w 0x8a09008d;         (* arm_AND X13 X4 X9 *)
  w 0xba0d00c5;         (* arm_ADCS X5 X6 X13 *)
  w 0x8a090041;         (* arm_AND X1 X2 X9 *)
  w 0xba010107;         (* arm_ADCS X7 X8 X1 *)
  w 0xa90317eb;         (* arm_STP X11 X5 SP (Immediate_Offset (iword (&48))) *)
  w 0xba1f006b;         (* arm_ADCS X11 X3 XZR *)
  w 0xba1f01e2;         (* arm_ADCS X2 X15 XZR *)
  w 0xa9042fe7;         (* arm_STP X7 X11 SP (Immediate_Offset (iword (&64))) *)
  w 0x9a1f01d1;         (* arm_ADC X17 X14 XZR *)
  w 0xa90547e2;         (* arm_STP X2 X17 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9401b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9412347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa9422b49;         (* arm_LDP X9 X10 X26 (Immediate_Offset (iword (&32))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xba040129;         (* arm_ADCS X9 X9 X4 *)
  w 0xba03014a;         (* arm_ADCS X10 X10 X3 *)
  w 0xda9f33e3;         (* arm_CSETM X3 Condition_CS *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0xda03014a;         (* arm_SBC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0x910003e2;         (* arm_ADD X2 SP (rvalue (word 0)) *)
  w 0xa9401b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&0))) *)
  w 0xa9400c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&16))) *)
  w 0xa9410c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422b49;         (* arm_LDP X9 X10 X26 (Immediate_Offset (iword (&32))) *)
  w 0xa9420c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400ad;         (* arm_ADDS X13 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400d7;         (* arm_ADCS X23 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c5fed;         (* arm_STP X13 X23 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0x3dc03fe3;         (* arm_LDR Q3 SP (Immediate_Offset (word 240)) *)
  w 0x3dc033f9;         (* arm_LDR Q25 SP (Immediate_Offset (word 192)) *)
  w 0xa94f57e3;         (* arm_LDP X3 X21 SP (Immediate_Offset (iword (&240))) *)
  w 0x4ea00b37;         (* arm_REV64_VEC Q23 Q25 32 *)
  w 0x4e831b31;         (* arm_UZP1 Q17 Q25 Q3 32 *)
  w 0x9bcd7c6f;         (* arm_UMULH X15 X3 X13 *)
  w 0x4ea39ee6;         (* arm_MUL_VEC Q6 Q23 Q3 32 128 *)
  w 0x4e831863;         (* arm_UZP1 Q3 Q3 Q3 32 *)
  w 0x3dc03bfb;         (* arm_LDR Q27 SP (Immediate_Offset (word 224)) *)
  w 0xa95063e8;         (* arm_LDP X8 X24 SP (Immediate_Offset (iword (&256))) *)
  w 0xeb150066;         (* arm_SUBS X6 X3 X21 *)
  w 0x3dc047e0;         (* arm_LDR Q0 SP (Immediate_Offset (word 272)) *)
  w 0x6f00e5f7;         (* arm_MOVI Q23 (word 4294967295) *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0x9bd77eb3;         (* arm_UMULH X19 X21 X23 *)
  w 0x4ea00b64;         (* arm_REV64_VEC Q4 Q27 32 *)
  w 0x4e9b5b79;         (* arm_UZP2 Q25 Q27 Q27 32 *)
  w 0xda8624c4;         (* arm_CNEG X4 X6 Condition_CC *)
  w 0xeb0d02e7;         (* arm_SUBS X7 X23 X13 *)
  w 0x0ea12816;         (* arm_XTN Q22 Q0 32 *)
  w 0x0ea12b78;         (* arm_XTN Q24 Q27 32 *)
  w 0xda8724f4;         (* arm_CNEG X20 X7 Condition_CC *)
  w 0xa94d3be6;         (* arm_LDP X6 X14 SP (Immediate_Offset (iword (&208))) *)
  w 0x4ea09c9b;         (* arm_MUL_VEC Q27 Q4 Q0 32 128 *)
  w 0x6ea028d4;         (* arm_UADDLP Q20 Q6 32 *)
  w 0xda8a2145;         (* arm_CINV X5 X10 Condition_CC *)
  w 0x9b147c90;         (* arm_MUL X16 X4 X20 *)
  w 0x4e805806;         (* arm_UZP2 Q6 Q0 Q0 32 *)
  w 0x2eb9c2d5;         (* arm_UMULL_VEC Q21 Q22 Q25 32 *)
  w 0x4f605680;         (* arm_SHL_VEC Q0 Q20 32 64 128 *)
  w 0x2eb18060;         (* arm_UMLAL_VEC Q0 Q3 Q17 32 *)
  w 0x9b067d16;         (* arm_MUL X22 X8 X6 *)
  w 0x2eb9c0c1;         (* arm_UMULL_VEC Q1 Q6 Q25 32 *)
  w 0xeb08006c;         (* arm_SUBS X12 X3 X8 *)
  w 0x2eb8c2d4;         (* arm_UMULL_VEC Q20 Q22 Q24 32 *)
  w 0xda8c2591;         (* arm_CNEG X17 X12 Condition_CC *)
  w 0x9bc67d09;         (* arm_UMULH X9 X8 X6 *)
  w 0x4e183c0c;         (* arm_UMOV X12 Q0 1 8 *)
  w 0xca05020b;         (* arm_EOR X11 X16 X5 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0x6f601695;         (* arm_USRA_VEC Q21 Q20 32 64 128 *)
  w 0xab0c01ef;         (* arm_ADDS X15 X15 X12 *)
  w 0xba16026c;         (* arm_ADCS X12 X19 X22 *)
  w 0x9bd47c94;         (* arm_UMULH X20 X4 X20 *)
  w 0x9a1f0133;         (* arm_ADC X19 X9 XZR *)
  w 0x6f6016a1;         (* arm_USRA_VEC Q1 Q21 32 64 128 *)
  w 0xab0701f6;         (* arm_ADDS X22 X15 X7 *)
  w 0x4e371eba;         (* arm_AND_VEC Q26 Q21 Q23 128 *)
  w 0xba0f0190;         (* arm_ADCS X16 X12 X15 *)
  w 0x6ea02b79;         (* arm_UADDLP Q25 Q27 32 *)
  w 0xba0c0269;         (* arm_ADCS X9 X19 X12 *)
  w 0x2eb880da;         (* arm_UMLAL_VEC Q26 Q6 Q24 32 *)
  w 0x9a1f0264;         (* arm_ADC X4 X19 XZR *)
  w 0xab070210;         (* arm_ADDS X16 X16 X7 *)
  w 0x4f60573b;         (* arm_SHL_VEC Q27 Q25 32 64 128 *)
  w 0xba0f0129;         (* arm_ADCS X9 X9 X15 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0xca05028c;         (* arm_EOR X12 X20 X5 *)
  w 0x9a1f026f;         (* arm_ADC X15 X19 XZR *)
  w 0xeb0d00d4;         (* arm_SUBS X20 X6 X13 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0xda8a214a;         (* arm_CINV X10 X10 Condition_CC *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x9b147e33;         (* arm_MUL X19 X17 X20 *)
  w 0xba0b02cb;         (* arm_ADCS X11 X22 X11 *)
  w 0xba0c020c;         (* arm_ADCS X12 X16 X12 *)
  w 0xba050129;         (* arm_ADCS X9 X9 X5 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xba050096;         (* arm_ADCS X22 X4 X5 *)
  w 0x9a0501e5;         (* arm_ADC X5 X15 X5 *)
  w 0xeb0802b0;         (* arm_SUBS X16 X21 X8 *)
  w 0xda902614;         (* arm_CNEG X20 X16 Condition_CC *)
  w 0xca0a0273;         (* arm_EOR X19 X19 X10 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb1700d0;         (* arm_SUBS X16 X6 X23 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2eb882db;         (* arm_UMLAL_VEC Q27 Q22 Q24 32 *)
  w 0x9b107e8f;         (* arm_MUL X15 X20 X16 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x6f601741;         (* arm_USRA_VEC Q1 Q26 32 64 128 *)
  w 0xba130193;         (* arm_ADCS X19 X12 X19 *)
  w 0xca0a0231;         (* arm_EOR X17 X17 X10 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba0a02d6;         (* arm_ADCS X22 X22 X10 *)
  w 0xd3607cec;         (* arm_LSL X12 X7 32 *)
  w 0x9bd07e94;         (* arm_UMULH X20 X20 X16 *)
  w 0xca0401f0;         (* arm_EOR X16 X15 X4 *)
  w 0xa94e47ef;         (* arm_LDP X15 X17 SP (Immediate_Offset (iword (&224))) *)
  w 0x8b070182;         (* arm_ADD X2 X12 X7 *)
  w 0x9a0a00a7;         (* arm_ADC X7 X5 X10 *)
  w 0xa9512be5;         (* arm_LDP X5 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xd360fc41;         (* arm_LSR X1 X2 32 *)
  w 0xca04028c;         (* arm_EOR X12 X20 X4 *)
  w 0xeb020021;         (* arm_SUBS X1 X1 X2 *)
  w 0xda1f0054;         (* arm_SBC X20 X2 XZR *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x93c18281;         (* arm_EXTR X1 X20 X1 32 *)
  w 0xd360fe94;         (* arm_LSR X20 X20 32 *)
  w 0xba0c02d6;         (* arm_ADCS X22 X22 X12 *)
  w 0x9a0400f0;         (* arm_ADC X16 X7 X4 *)
  w 0xab02028c;         (* arm_ADDS X12 X20 X2 *)
  w 0x9bce7f07;         (* arm_UMULH X7 X24 X14 *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb010161;         (* arm_SUBS X1 X11 X1 *)
  w 0xfa0c0274;         (* arm_SBCS X20 X19 X12 *)
  w 0xfa04012c;         (* arm_SBCS X12 X9 X4 *)
  w 0xd3607c29;         (* arm_LSL X9 X1 32 *)
  w 0x8b010121;         (* arm_ADD X1 X9 X1 *)
  w 0xfa1f02c9;         (* arm_SBCS X9 X22 XZR *)
  w 0x9b0e7f16;         (* arm_MUL X22 X24 X14 *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xd360fc24;         (* arm_LSR X4 X1 32 *)
  w 0xda1f0053;         (* arm_SBC X19 X2 XZR *)
  w 0xeb010084;         (* arm_SUBS X4 X4 X1 *)
  w 0xda1f002b;         (* arm_SBC X11 X1 XZR *)
  w 0x93c48162;         (* arm_EXTR X2 X11 X4 32 *)
  w 0xd360fd64;         (* arm_LSR X4 X11 32 *)
  w 0xab010084;         (* arm_ADDS X4 X4 X1 *)
  w 0x9a1f03eb;         (* arm_ADC X11 XZR XZR *)
  w 0xeb020282;         (* arm_SUBS X2 X20 X2 *)
  w 0xfa040184;         (* arm_SBCS X4 X12 X4 *)
  w 0xfa0b0134;         (* arm_SBCS X20 X9 X11 *)
  w 0xd3607c4c;         (* arm_LSL X12 X2 32 *)
  w 0x8b020182;         (* arm_ADD X2 X12 X2 *)
  w 0xfa1f0209;         (* arm_SBCS X9 X16 XZR *)
  w 0xd360fc4b;         (* arm_LSR X11 X2 32 *)
  w 0xfa1f0273;         (* arm_SBCS X19 X19 XZR *)
  w 0xda1f0021;         (* arm_SBC X1 X1 XZR *)
  w 0xeb020170;         (* arm_SUBS X16 X11 X2 *)
  w 0xda1f004c;         (* arm_SBC X12 X2 XZR *)
  w 0x93d08190;         (* arm_EXTR X16 X12 X16 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0xab02018b;         (* arm_ADDS X11 X12 X2 *)
  w 0x9a1f03ec;         (* arm_ADC X12 XZR XZR *)
  w 0xeb100090;         (* arm_SUBS X16 X4 X16 *)
  w 0x4e083f64;         (* arm_UMOV X4 Q27 0 8 *)
  w 0xfa0b028b;         (* arm_SBCS X11 X20 X11 *)
  w 0xfa0c0134;         (* arm_SBCS X20 X9 X12 *)
  w 0xa9062ff0;         (* arm_STP X16 X11 SP (Immediate_Offset (iword (&96))) *)
  w 0xfa1f026b;         (* arm_SBCS X11 X19 XZR *)
  w 0xfa1f0029;         (* arm_SBCS X9 X1 XZR *)
  w 0xa9072ff4;         (* arm_STP X20 X11 SP (Immediate_Offset (iword (&112))) *)
  w 0x4e083c21;         (* arm_UMOV X1 Q1 0 8 *)
  w 0xda1f0054;         (* arm_SBC X20 X2 XZR *)
  w 0xeb05030c;         (* arm_SUBS X12 X24 X5 *)
  w 0x4e183f6b;         (* arm_UMOV X11 Q27 1 8 *)
  w 0xda8c2590;         (* arm_CNEG X16 X12 Condition_CC *)
  w 0xda9f23e2;         (* arm_CSETM X2 Condition_CC *)
  w 0xeb0e01f3;         (* arm_SUBS X19 X15 X14 *)
  w 0x4e183c2c;         (* arm_UMOV X12 Q1 1 8 *)
  w 0xda822042;         (* arm_CINV X2 X2 Condition_CC *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0xa90853e9;         (* arm_STP X9 X20 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b137e09;         (* arm_MUL X9 X16 X19 *)
  w 0xab0400e4;         (* arm_ADDS X4 X7 X4 *)
  w 0xba0b002b;         (* arm_ADCS X11 X1 X11 *)
  w 0x9a1f0181;         (* arm_ADC X1 X12 XZR *)
  w 0xab160094;         (* arm_ADDS X20 X4 X22 *)
  w 0x9bd37e13;         (* arm_UMULH X19 X16 X19 *)
  w 0xba040167;         (* arm_ADCS X7 X11 X4 *)
  w 0xca020130;         (* arm_EOR X16 X9 X2 *)
  w 0xba0b0029;         (* arm_ADCS X9 X1 X11 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xab1600e7;         (* arm_ADDS X7 X7 X22 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba0b0189;         (* arm_ADCS X9 X12 X11 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xca020261;         (* arm_EOR X1 X19 X2 *)
  w 0xba10028b;         (* arm_ADCS X11 X20 X16 *)
  w 0xba0100f3;         (* arm_ADCS X19 X7 X1 *)
  w 0xba020081;         (* arm_ADCS X1 X4 X2 *)
  w 0xba020134;         (* arm_ADCS X20 X9 X2 *)
  w 0x9a020182;         (* arm_ADC X2 X12 X2 *)
  w 0xeb0a030c;         (* arm_SUBS X12 X24 X10 *)
  w 0xda8c2590;         (* arm_CNEG X16 X12 Condition_CC *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0xeb0e0229;         (* arm_SUBS X9 X17 X14 *)
  w 0xda8c218c;         (* arm_CINV X12 X12 Condition_CC *)
  w 0xda892529;         (* arm_CNEG X9 X9 Condition_CC *)
  w 0xeb030303;         (* arm_SUBS X3 X24 X3 *)
  w 0xfa1500b5;         (* arm_SBCS X21 X5 X21 *)
  w 0x9b097e18;         (* arm_MUL X24 X16 X9 *)
  w 0xfa080144;         (* arm_SBCS X4 X10 X8 *)
  w 0xda1f03e8;         (* arm_NGC X8 XZR *)
  w 0xeb0a00aa;         (* arm_SUBS X10 X5 X10 *)
  w 0xca0c0305;         (* arm_EOR X5 X24 X12 *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xda8a2558;         (* arm_CNEG X24 X10 Condition_CC *)
  w 0xeb0f022a;         (* arm_SUBS X10 X17 X15 *)
  w 0xda8720e7;         (* arm_CINV X7 X7 Condition_CC *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0xeb0e01ae;         (* arm_SUBS X14 X13 X14 *)
  w 0xfa0f02ef;         (* arm_SBCS X15 X23 X15 *)
  w 0xca0802ad;         (* arm_EOR X13 X21 X8 *)
  w 0x9b0a7f17;         (* arm_MUL X23 X24 X10 *)
  w 0xfa1100d1;         (* arm_SBCS X17 X6 X17 *)
  w 0xca080066;         (* arm_EOR X6 X3 X8 *)
  w 0xda1f03f5;         (* arm_NGC X21 XZR *)
  w 0x9bc97e09;         (* arm_UMULH X9 X16 X9 *)
  w 0xb100051f;         (* arm_CMN X8 (rvalue (word 1)) *)
  w 0xca0702e3;         (* arm_EOR X3 X23 X7 *)
  w 0xba1f00d7;         (* arm_ADCS X23 X6 XZR *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0xca080090;         (* arm_EOR X16 X4 X8 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0xca150224;         (* arm_EOR X4 X17 X21 *)
  w 0x9bca7f11;         (* arm_UMULH X17 X24 X10 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1501d8;         (* arm_EOR X24 X14 X21 *)
  w 0xca1501e6;         (* arm_EOR X6 X15 X21 *)
  w 0xba1f030f;         (* arm_ADCS X15 X24 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0x9a1f0086;         (* arm_ADC X6 X4 XZR *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0xca0c0124;         (* arm_EOR X4 X9 X12 *)
  w 0xba050273;         (* arm_ADCS X19 X19 X5 *)
  w 0x9bcf7ee5;         (* arm_UMULH X5 X23 X15 *)
  w 0xba040021;         (* arm_ADCS X1 X1 X4 *)
  w 0xba0c028a;         (* arm_ADCS X10 X20 X12 *)
  w 0xca070224;         (* arm_EOR X4 X17 X7 *)
  w 0xa94627f4;         (* arm_LDP X20 X9 SP (Immediate_Offset (iword (&96))) *)
  w 0x9a0c0042;         (* arm_ADC X2 X2 X12 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0xba03002c;         (* arm_ADCS X12 X1 X3 *)
  w 0xa94763f1;         (* arm_LDP X17 X24 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b067e01;         (* arm_MUL X1 X16 X6 *)
  w 0xba040143;         (* arm_ADCS X3 X10 X4 *)
  w 0x9a070042;         (* arm_ADC X2 X2 X7 *)
  w 0xa94813e7;         (* arm_LDP X7 X4 SP (Immediate_Offset (iword (&128))) *)
  w 0xab1402d4;         (* arm_ADDS X20 X22 X20 *)
  w 0x9b0e7daa;         (* arm_MUL X10 X13 X14 *)
  w 0xba09016b;         (* arm_ADCS X11 X11 X9 *)
  w 0xca150109;         (* arm_EOR X9 X8 X21 *)
  w 0xba110275;         (* arm_ADCS X21 X19 X17 *)
  w 0xa9062ff4;         (* arm_STP X20 X11 SP (Immediate_Offset (iword (&96))) *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0x9b0f7ee8;         (* arm_MUL X8 X23 X15 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0xa90733f5;         (* arm_STP X21 X12 SP (Immediate_Offset (iword (&112))) *)
  w 0xba04004c;         (* arm_ADCS X12 X2 X4 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0xeb1002f5;         (* arm_SUBS X21 X23 X16 *)
  w 0x9bc67e02;         (* arm_UMULH X2 X16 X6 *)
  w 0xa90833e3;         (* arm_STP X3 X12 SP (Immediate_Offset (iword (&128))) *)
  w 0xda9526a3;         (* arm_CNEG X3 X21 Condition_CC *)
  w 0xda9f23f8;         (* arm_CSETM X24 Condition_CC *)
  w 0x9bce7dab;         (* arm_UMULH X11 X13 X14 *)
  w 0xeb1001b5;         (* arm_SUBS X21 X13 X16 *)
  w 0xca090107;         (* arm_EOR X7 X8 X9 *)
  w 0xda9526b1;         (* arm_CNEG X17 X21 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xeb0f00d5;         (* arm_SUBS X21 X6 X15 *)
  w 0xda9526b6;         (* arm_CNEG X22 X21 Condition_CC *)
  w 0xda982315;         (* arm_CINV X21 X24 Condition_CC *)
  w 0xeb0d02f4;         (* arm_SUBS X20 X23 X13 *)
  w 0x9bd67c6c;         (* arm_UMULH X12 X3 X22 *)
  w 0xda942697;         (* arm_CNEG X23 X20 Condition_CC *)
  w 0xda9f23f8;         (* arm_CSETM X24 Condition_CC *)
  w 0xeb0f01d4;         (* arm_SUBS X20 X14 X15 *)
  w 0xda982318;         (* arm_CINV X24 X24 Condition_CC *)
  w 0x9b167c76;         (* arm_MUL X22 X3 X22 *)
  w 0xda942683;         (* arm_CNEG X3 X20 Condition_CC *)
  w 0xeb0e00cd;         (* arm_SUBS X13 X6 X14 *)
  w 0xda8d25b4;         (* arm_CNEG X20 X13 Condition_CC *)
  w 0xda90220f;         (* arm_CINV X15 X16 Condition_CC *)
  w 0xab0a00ad;         (* arm_ADDS X13 X5 X10 *)
  w 0x9b037ee4;         (* arm_MUL X4 X23 X3 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f004e;         (* arm_ADC X14 X2 XZR *)
  w 0xab0801a5;         (* arm_ADDS X5 X13 X8 *)
  w 0xba0d0170;         (* arm_ADCS X16 X11 X13 *)
  w 0x9bc37ef7;         (* arm_UMULH X23 X23 X3 *)
  w 0xba0b01c3;         (* arm_ADCS X3 X14 X11 *)
  w 0x9a1f01c1;         (* arm_ADC X1 X14 XZR *)
  w 0xab08020a;         (* arm_ADDS X10 X16 X8 *)
  w 0xba0d0066;         (* arm_ADCS X6 X3 X13 *)
  w 0xba0b0028;         (* arm_ADCS X8 X1 X11 *)
  w 0x9bd47e2d;         (* arm_UMULH X13 X17 X20 *)
  w 0xca180081;         (* arm_EOR X1 X4 X24 *)
  w 0x9a1f01c4;         (* arm_ADC X4 X14 XZR *)
  w 0xb100071f;         (* arm_CMN X24 (rvalue (word 1)) *)
  w 0xba0100a1;         (* arm_ADCS X1 X5 X1 *)
  w 0xca1802f0;         (* arm_EOR X16 X23 X24 *)
  w 0xca09002b;         (* arm_EOR X11 X1 X9 *)
  w 0xba100157;         (* arm_ADCS X23 X10 X16 *)
  w 0xca1502c2;         (* arm_EOR X2 X22 X21 *)
  w 0xba1800c3;         (* arm_ADCS X3 X6 X24 *)
  w 0x9b147e2e;         (* arm_MUL X14 X17 X20 *)
  w 0xca0f01b1;         (* arm_EOR X17 X13 X15 *)
  w 0xba18010d;         (* arm_ADCS X13 X8 X24 *)
  w 0x9a180088;         (* arm_ADC X8 X4 X24 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xba0202e6;         (* arm_ADCS X6 X23 X2 *)
  w 0x92800030;         (* arm_MOVN X16 (word 1) 0 *)
  w 0xca150194;         (* arm_EOR X20 X12 X21 *)
  w 0xba140074;         (* arm_ADCS X20 X3 X20 *)
  w 0xca0f01d7;         (* arm_EOR X23 X14 X15 *)
  w 0xba1501a2;         (* arm_ADCS X2 X13 X21 *)
  w 0x9a150108;         (* arm_ADC X8 X8 X21 *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xa94613e5;         (* arm_LDP X5 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94733f5;         (* arm_LDP X21 X12 SP (Immediate_Offset (iword (&112))) *)
  w 0xba170296;         (* arm_ADCS X22 X20 X23 *)
  w 0xca0902d7;         (* arm_EOR X23 X22 X9 *)
  w 0xba110051;         (* arm_ADCS X17 X2 X17 *)
  w 0x9a0f0116;         (* arm_ADC X22 X8 X15 *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xba0500ef;         (* arm_ADCS X15 X7 X5 *)
  w 0xa9483bea;         (* arm_LDP X10 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0xca0900c1;         (* arm_EOR X1 X6 X9 *)
  w 0xd3607de2;         (* arm_LSL X2 X15 32 *)
  w 0xba040168;         (* arm_ADCS X8 X11 X4 *)
  w 0xba15002d;         (* arm_ADCS X13 X1 X21 *)
  w 0xca0902c1;         (* arm_EOR X1 X22 X9 *)
  w 0xba0c02f8;         (* arm_ADCS X24 X23 X12 *)
  w 0xca09022b;         (* arm_EOR X11 X17 X9 *)
  w 0xba0a0177;         (* arm_ADCS X23 X11 X10 *)
  w 0xba0e0027;         (* arm_ADCS X7 X1 X14 *)
  w 0xba130131;         (* arm_ADCS X17 X9 X19 *)
  w 0xba1f0134;         (* arm_ADCS X20 X9 XZR *)
  w 0x8b0f0041;         (* arm_ADD X1 X2 X15 *)
  w 0xd360fc23;         (* arm_LSR X3 X1 32 *)
  w 0xba1f012b;         (* arm_ADCS X11 X9 XZR *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xeb010063;         (* arm_SUBS X3 X3 X1 *)
  w 0xda1f0026;         (* arm_SBC X6 X1 XZR *)
  w 0xab050318;         (* arm_ADDS X24 X24 X5 *)
  w 0xba0402e4;         (* arm_ADCS X4 X23 X4 *)
  w 0x93c380c3;         (* arm_EXTR X3 X6 X3 32 *)
  w 0xd360fcc6;         (* arm_LSR X6 X6 32 *)
  w 0xba1500f5;         (* arm_ADCS X21 X7 X21 *)
  w 0xba0c022f;         (* arm_ADCS X15 X17 X12 *)
  w 0xba0a0287;         (* arm_ADCS X7 X20 X10 *)
  w 0xba0e0174;         (* arm_ADCS X20 X11 X14 *)
  w 0xb2407fee;         (* arm_MOV X14 (rvalue (word 4294967295)) *)
  w 0x9a130136;         (* arm_ADC X22 X9 X19 *)
  w 0xab0100cc;         (* arm_ADDS X12 X6 X1 *)
  w 0x9a1f03ea;         (* arm_ADC X10 XZR XZR *)
  w 0xeb030103;         (* arm_SUBS X3 X8 X3 *)
  w 0xfa0c01ac;         (* arm_SBCS X12 X13 X12 *)
  w 0xd3607c69;         (* arm_LSL X9 X3 32 *)
  w 0x8b030123;         (* arm_ADD X3 X9 X3 *)
  w 0xfa0a030a;         (* arm_SBCS X10 X24 X10 *)
  w 0xfa1f0098;         (* arm_SBCS X24 X4 XZR *)
  w 0xd360fc69;         (* arm_LSR X9 X3 32 *)
  w 0xfa1f02b5;         (* arm_SBCS X21 X21 XZR *)
  w 0xda1f0021;         (* arm_SBC X1 X1 XZR *)
  w 0xeb030129;         (* arm_SUBS X9 X9 X3 *)
  w 0xda1f006d;         (* arm_SBC X13 X3 XZR *)
  w 0x93c981a9;         (* arm_EXTR X9 X13 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0xab0301ad;         (* arm_ADDS X13 X13 X3 *)
  w 0x9a1f03e6;         (* arm_ADC X6 XZR XZR *)
  w 0xeb09018c;         (* arm_SUBS X12 X12 X9 *)
  w 0xfa0d0151;         (* arm_SBCS X17 X10 X13 *)
  w 0xd3607d82;         (* arm_LSL X2 X12 32 *)
  w 0xfa06030a;         (* arm_SBCS X10 X24 X6 *)
  w 0x8b0c0049;         (* arm_ADD X9 X2 X12 *)
  w 0xfa1f02a6;         (* arm_SBCS X6 X21 XZR *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xfa1f0035;         (* arm_SBCS X21 X1 XZR *)
  w 0xda1f006d;         (* arm_SBC X13 X3 XZR *)
  w 0xeb0900a8;         (* arm_SUBS X8 X5 X9 *)
  w 0xda1f0133;         (* arm_SBC X19 X9 XZR *)
  w 0xd360fe6c;         (* arm_LSR X12 X19 32 *)
  w 0x93c88263;         (* arm_EXTR X3 X19 X8 32 *)
  w 0xab090188;         (* arm_ADDS X8 X12 X9 *)
  w 0x9a1f03e1;         (* arm_ADC X1 XZR XZR *)
  w 0xeb030222;         (* arm_SUBS X2 X17 X3 *)
  w 0xfa08014c;         (* arm_SBCS X12 X10 X8 *)
  w 0xfa0100c5;         (* arm_SBCS X5 X6 X1 *)
  w 0xfa1f02a3;         (* arm_SBCS X3 X21 XZR *)
  w 0xfa1f01b3;         (* arm_SBCS X19 X13 XZR *)
  w 0xda1f0138;         (* arm_SBC X24 X9 XZR *)
  w 0xab0301f7;         (* arm_ADDS X23 X15 X3 *)
  w 0xba1300e8;         (* arm_ADCS X8 X7 X19 *)
  w 0xba18028b;         (* arm_ADCS X11 X20 X24 *)
  w 0x9a1f02c9;         (* arm_ADC X9 X22 XZR *)
  w 0x91000538;         (* arm_ADD X24 X9 (rvalue (word 1)) *)
  w 0xd3607f07;         (* arm_LSL X7 X24 32 *)
  w 0xeb070315;         (* arm_SUBS X21 X24 X7 *)
  w 0xda1f00ea;         (* arm_SBC X10 X7 XZR *)
  w 0xab150046;         (* arm_ADDS X6 X2 X21 *)
  w 0xba0a0187;         (* arm_ADCS X7 X12 X10 *)
  w 0xba1800b8;         (* arm_ADCS X24 X5 X24 *)
  w 0xba1f02ed;         (* arm_ADCS X13 X23 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f016f;         (* arm_ADCS X15 X11 XZR *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x8a17020b;         (* arm_AND X11 X16 X23 *)
  w 0x8a1701d4;         (* arm_AND X20 X14 X23 *)
  w 0xab1400d6;         (* arm_ADDS X22 X6 X20 *)
  w 0xca170283;         (* arm_EOR X3 X20 X23 *)
  w 0xba0300e5;         (* arm_ADCS X5 X7 X3 *)
  w 0xba0b030e;         (* arm_ADCS X14 X24 X11 *)
  w 0xa90617f6;         (* arm_STP X22 X5 SP (Immediate_Offset (iword (&96))) *)
  w 0xba1701a5;         (* arm_ADCS X5 X13 X23 *)
  w 0xba170115;         (* arm_ADCS X21 X8 X23 *)
  w 0xa90717ee;         (* arm_STP X14 X5 SP (Immediate_Offset (iword (&112))) *)
  w 0x9a1701ec;         (* arm_ADC X12 X15 X23 *)
  w 0xa90833f5;         (* arm_STP X21 X12 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9431b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&48))) *)
  w 0xa9460f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&96))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9442347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&64))) *)
  w 0xa9470f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&112))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa9452b49;         (* arm_LDP X9 X10 X26 (Immediate_Offset (iword (&80))) *)
  w 0xa9480f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&128))) *)
  w 0xba040129;         (* arm_ADCS X9 X9 X4 *)
  w 0xba03014a;         (* arm_ADCS X10 X10 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xeb0400bf;         (* arm_CMP X5 X4 *)
  w 0xb2607fe4;         (* arm_MOV X4 (rvalue (word 18446744069414584320)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0xfa0400ff;         (* arm_SBCS XZR X7 X4 *)
  w 0xba1f011f;         (* arm_ADCS XZR X8 XZR *)
  w 0xba1f013f;         (* arm_ADCS XZR X9 XZR *)
  w 0xba1f015f;         (* arm_ADCS XZR X10 XZR *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0xda03014a;         (* arm_SBC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0x3dc01be1;         (* arm_LDR Q1 SP (Immediate_Offset (word 96)) *)
  w 0xa9460be9;         (* arm_LDP X9 X2 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc01be0;         (* arm_LDR Q0 SP (Immediate_Offset (word 96)) *)
  w 0xa9471be4;         (* arm_LDP X4 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x4ea00835;         (* arm_REV64_VEC Q21 Q1 32 *)
  w 0x4e81583c;         (* arm_UZP2 Q28 Q1 Q1 32 *)
  w 0x9bc27d27;         (* arm_UMULH X7 X9 X2 *)
  w 0x0ea12831;         (* arm_XTN Q17 Q1 32 *)
  w 0x4ea09ebb;         (* arm_MUL_VEC Q27 Q21 Q0 32 128 *)
  w 0x3dc023f4;         (* arm_LDR Q20 SP (Immediate_Offset (word 128)) *)
  w 0x0ea1281e;         (* arm_XTN Q30 Q0 32 *)
  w 0x3dc023e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 128)) *)
  w 0x4e80581f;         (* arm_UZP2 Q31 Q0 Q0 32 *)
  w 0xa9482be5;         (* arm_LDP X5 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0x9bc47d28;         (* arm_UMULH X8 X9 X4 *)
  w 0x6ea02b63;         (* arm_UADDLP Q3 Q27 32 *)
  w 0x2eb1c3d0;         (* arm_UMULL_VEC Q16 Q30 Q17 32 *)
  w 0x9b047d30;         (* arm_MUL X16 X9 X4 *)
  w 0x2ebcc3db;         (* arm_UMULL_VEC Q27 Q30 Q28 32 *)
  w 0x0f208680;         (* arm_SHRN Q0 Q20 32 32 *)
  w 0x0ea12a87;         (* arm_XTN Q7 Q20 32 *)
  w 0x4f605474;         (* arm_SHL_VEC Q20 Q3 32 64 128 *)
  w 0x2ebcc3e3;         (* arm_UMULL_VEC Q3 Q31 Q28 32 *)
  w 0x9b047c43;         (* arm_MUL X3 X2 X4 *)
  w 0x2eb183d4;         (* arm_UMLAL_VEC Q20 Q30 Q17 32 *)
  w 0x2ea0c0f6;         (* arm_UMULL_VEC Q22 Q7 Q0 32 *)
  w 0x6f60161b;         (* arm_USRA_VEC Q27 Q16 32 64 128 *)
  w 0x9bc47c4b;         (* arm_UMULH X11 X2 X4 *)
  w 0x6f00e5f5;         (* arm_MOVI Q21 (word 4294967295) *)
  w 0x4e81583c;         (* arm_UZP2 Q28 Q1 Q1 32 *)
  w 0xab07020f;         (* arm_ADDS X15 X16 X7 *)
  w 0x4e351f65;         (* arm_AND_VEC Q5 Q27 Q21 128 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x6f601763;         (* arm_USRA_VEC Q3 Q27 32 64 128 *)
  w 0x4e080cdd;         (* arm_DUP_GEN Q29 X6 64 128 *)
  w 0xba1f0170;         (* arm_ADCS X16 X11 XZR *)
  w 0x4e083e8e;         (* arm_UMOV X14 Q20 0 8 *)
  w 0x2eb183e5;         (* arm_UMLAL_VEC Q5 Q31 Q17 32 *)
  w 0x9b027d28;         (* arm_MUL X8 X9 X2 *)
  w 0x4e183e87;         (* arm_UMOV X7 Q20 1 8 *)
  w 0x4f6156d3;         (* arm_SHL_VEC Q19 Q22 33 64 128 *)
  w 0x0ea12bb9;         (* arm_XTN Q25 Q29 32 *)
  w 0x4ea0083f;         (* arm_REV64_VEC Q31 Q1 32 *)
  w 0xd3607dcd;         (* arm_LSL X13 X14 32 *)
  w 0x4e9d5ba6;         (* arm_UZP2 Q6 Q29 Q29 32 *)
  w 0x2ea780f3;         (* arm_UMLAL_VEC Q19 Q7 Q7 32 *)
  w 0x6f6014a3;         (* arm_USRA_VEC Q3 Q5 32 64 128 *)
  w 0xab080101;         (* arm_ADDS X1 X8 X8 *)
  w 0x9bc47c88;         (* arm_UMULH X8 X4 X4 *)
  w 0x8b0e01ac;         (* arm_ADD X12 X13 X14 *)
  w 0x4ebd9ff1;         (* arm_MUL_VEC Q17 Q31 Q29 32 128 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0xba0f01ee;         (* arm_ADCS X14 X15 X15 *)
  w 0xd360fd8d;         (* arm_LSR X13 X12 32 *)
  w 0xba03006f;         (* arm_ADCS X15 X3 X3 *)
  w 0x2ebcc33f;         (* arm_UMULL_VEC Q31 Q25 Q28 32 *)
  w 0xba10020b;         (* arm_ADCS X11 X16 X16 *)
  w 0x2ea4c335;         (* arm_UMULL_VEC Q21 Q25 Q4 32 *)
  w 0x4e083c71;         (* arm_UMOV X17 Q3 0 8 *)
  w 0x2ebcc0d2;         (* arm_UMULL_VEC Q18 Q6 Q28 32 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0x6ea02a30;         (* arm_UADDLP Q16 Q17 32 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xeb0c01ad;         (* arm_SUBS X13 X13 X12 *)
  w 0x6f6016bf;         (* arm_USRA_VEC Q31 Q21 32 64 128 *)
  w 0xda1f0188;         (* arm_SBC X8 X12 XZR *)
  w 0xab010231;         (* arm_ADDS X17 X17 X1 *)
  w 0x9b047c81;         (* arm_MUL X1 X4 X4 *)
  w 0x4f60561c;         (* arm_SHL_VEC Q28 Q16 32 64 128 *)
  w 0x4e183c63;         (* arm_UMOV X3 Q3 1 8 *)
  w 0xba0e00ee;         (* arm_ADCS X14 X7 X14 *)
  w 0x93cd8107;         (* arm_EXTR X7 X8 X13 32 *)
  w 0xba0f006d;         (* arm_ADCS X13 X3 X15 *)
  w 0x4e211fe3;         (* arm_AND_VEC Q3 Q31 Q1 128 *)
  w 0xba0b002b;         (* arm_ADCS X11 X1 X11 *)
  w 0xd360fd01;         (* arm_LSR X1 X8 32 *)
  w 0x2ea480c3;         (* arm_UMLAL_VEC Q3 Q6 Q4 32 *)
  w 0x6f6017f2;         (* arm_USRA_VEC Q18 Q31 32 64 128 *)
  w 0x9a1f0203;         (* arm_ADC X3 X16 XZR *)
  w 0xab0c0021;         (* arm_ADDS X1 X1 X12 *)
  w 0x2ea4833c;         (* arm_UMLAL_VEC Q28 Q25 Q4 32 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xeb07022f;         (* arm_SUBS X15 X17 X7 *)
  w 0xfa0101c7;         (* arm_SBCS X7 X14 X1 *)
  w 0xd3607de1;         (* arm_LSL X1 X15 32 *)
  w 0xfa1001b0;         (* arm_SBCS X16 X13 X16 *)
  w 0x8b0f0028;         (* arm_ADD X8 X1 X15 *)
  w 0x6f601472;         (* arm_USRA_VEC Q18 Q3 32 64 128 *)
  w 0xfa1f016e;         (* arm_SBCS X14 X11 XZR *)
  w 0xd360fd01;         (* arm_LSR X1 X8 32 *)
  w 0xfa1f0071;         (* arm_SBCS X17 X3 XZR *)
  w 0xda1f018b;         (* arm_SBC X11 X12 XZR *)
  w 0xeb08002d;         (* arm_SUBS X13 X1 X8 *)
  w 0x9bca7c8c;         (* arm_UMULH X12 X4 X10 *)
  w 0xda1f0101;         (* arm_SBC X1 X8 XZR *)
  w 0x93cd802d;         (* arm_EXTR X13 X1 X13 32 *)
  w 0xd360fc21;         (* arm_LSR X1 X1 32 *)
  w 0xab08002f;         (* arm_ADDS X15 X1 X8 *)
  w 0x9a1f03e1;         (* arm_ADC X1 XZR XZR *)
  w 0xeb0d00e7;         (* arm_SUBS X7 X7 X13 *)
  w 0xfa0f020d;         (* arm_SBCS X13 X16 X15 *)
  w 0xd3607ce3;         (* arm_LSL X3 X7 32 *)
  w 0x9bc57c50;         (* arm_UMULH X16 X2 X5 *)
  w 0xfa0101cf;         (* arm_SBCS X15 X14 X1 *)
  w 0x8b070067;         (* arm_ADD X7 X3 X7 *)
  w 0xfa1f0223;         (* arm_SBCS X3 X17 XZR *)
  w 0xd360fce1;         (* arm_LSR X1 X7 32 *)
  w 0xfa1f016e;         (* arm_SBCS X14 X11 XZR *)
  w 0xda1f010b;         (* arm_SBC X11 X8 XZR *)
  w 0xeb070028;         (* arm_SUBS X8 X1 X7 *)
  w 0xda1f00e1;         (* arm_SBC X1 X7 XZR *)
  w 0x93c88028;         (* arm_EXTR X8 X1 X8 32 *)
  w 0xd360fc21;         (* arm_LSR X1 X1 32 *)
  w 0xab070021;         (* arm_ADDS X1 X1 X7 *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x9bc67d28;         (* arm_UMULH X8 X9 X6 *)
  w 0xfa0101e1;         (* arm_SBCS X1 X15 X1 *)
  w 0xfa11006f;         (* arm_SBCS X15 X3 X17 *)
  w 0xfa1f01c3;         (* arm_SBCS X3 X14 XZR *)
  w 0x9b057c51;         (* arm_MUL X17 X2 X5 *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xa91207ed;         (* arm_STP X13 X1 SP (Immediate_Offset (iword (&288))) *)
  w 0xda1f00ee;         (* arm_SBC X14 X7 XZR *)
  w 0x9b0a7c87;         (* arm_MUL X7 X4 X10 *)
  w 0xeb020121;         (* arm_SUBS X1 X9 X2 *)
  w 0xa9130fef;         (* arm_STP X15 X3 SP (Immediate_Offset (iword (&304))) *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xa9143beb;         (* arm_STP X11 X14 SP (Immediate_Offset (iword (&320))) *)
  w 0x9b067d2e;         (* arm_MUL X14 X9 X6 *)
  w 0xab110111;         (* arm_ADDS X17 X8 X17 *)
  w 0xba070207;         (* arm_ADCS X7 X16 X7 *)
  w 0x9a1f018d;         (* arm_ADC X13 X12 XZR *)
  w 0xeb0600ac;         (* arm_SUBS X12 X5 X6 *)
  w 0xda8c2583;         (* arm_CNEG X3 X12 Condition_CC *)
  w 0xda8f21f0;         (* arm_CINV X16 X15 Condition_CC *)
  w 0x9b037c28;         (* arm_MUL X8 X1 X3 *)
  w 0x9bc37c21;         (* arm_UMULH X1 X1 X3 *)
  w 0xca10010c;         (* arm_EOR X12 X8 X16 *)
  w 0xab0e022b;         (* arm_ADDS X11 X17 X14 *)
  w 0xba1100e3;         (* arm_ADCS X3 X7 X17 *)
  w 0xba0701af;         (* arm_ADCS X15 X13 X7 *)
  w 0x9a1f01a8;         (* arm_ADC X8 X13 XZR *)
  w 0xab0e0063;         (* arm_ADDS X3 X3 X14 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0xba070111;         (* arm_ADCS X17 X8 X7 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xeb040129;         (* arm_SUBS X9 X9 X4 *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0xda892529;         (* arm_CNEG X9 X9 Condition_CC *)
  w 0xeb040044;         (* arm_SUBS X4 X2 X4 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xeb060142;         (* arm_SUBS X2 X10 X6 *)
  w 0xda882108;         (* arm_CINV X8 X8 Condition_CC *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xba0c016b;         (* arm_ADCS X11 X11 X12 *)
  w 0x9b027d2c;         (* arm_MUL X12 X9 X2 *)
  w 0xba010063;         (* arm_ADCS X3 X3 X1 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x9bc27d29;         (* arm_UMULH X9 X9 X2 *)
  w 0xba100231;         (* arm_ADCS X17 X17 X16 *)
  w 0x9a1001ad;         (* arm_ADC X13 X13 X16 *)
  w 0xeb050141;         (* arm_SUBS X1 X10 X5 *)
  w 0xda8720e2;         (* arm_CINV X2 X7 Condition_CC *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xca080129;         (* arm_EOR X9 X9 X8 *)
  w 0xb100051f;         (* arm_CMN X8 (rvalue (word 1)) *)
  w 0xca080187;         (* arm_EOR X7 X12 X8 *)
  w 0x9b017c8c;         (* arm_MUL X12 X4 X1 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0xba0901e7;         (* arm_ADCS X7 X15 X9 *)
  w 0xba08022f;         (* arm_ADCS X15 X17 X8 *)
  w 0xa95347e9;         (* arm_LDP X9 X17 SP (Immediate_Offset (iword (&304))) *)
  w 0x9bc17c84;         (* arm_UMULH X4 X4 X1 *)
  w 0x9a0801a8;         (* arm_ADC X8 X13 X8 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xca020181;         (* arm_EOR X1 X12 X2 *)
  w 0xba0100e1;         (* arm_ADCS X1 X7 X1 *)
  w 0xa95243e7;         (* arm_LDP X7 X16 SP (Immediate_Offset (iword (&288))) *)
  w 0xca02008c;         (* arm_EOR X12 X4 X2 *)
  w 0xba0c01e4;         (* arm_ADCS X4 X15 X12 *)
  w 0xa95433ef;         (* arm_LDP X15 X12 SP (Immediate_Offset (iword (&320))) *)
  w 0x9a020108;         (* arm_ADC X8 X8 X2 *)
  w 0xab0e01cd;         (* arm_ADDS X13 X14 X14 *)
  w 0x9bca7cae;         (* arm_UMULH X14 X5 X10 *)
  w 0xba0b0162;         (* arm_ADCS X2 X11 X11 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba010021;         (* arm_ADCS X1 X1 X1 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0xba08010b;         (* arm_ADCS X11 X8 X8 *)
  w 0x9a1f03e8;         (* arm_ADC X8 XZR XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9b0a7cb0;         (* arm_MUL X16 X5 X10 *)
  w 0xba090063;         (* arm_ADCS X3 X3 X9 *)
  w 0xba110021;         (* arm_ADCS X1 X1 X17 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xd3607da9;         (* arm_LSL X9 X13 32 *)
  w 0x8b0d0129;         (* arm_ADD X9 X9 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x4e183f8d;         (* arm_UMOV X13 Q28 1 8 *)
  w 0xba0c016f;         (* arm_ADCS X15 X11 X12 *)
  w 0xd360fd27;         (* arm_LSR X7 X9 32 *)
  w 0x9a1f010b;         (* arm_ADC X11 X8 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0xda1f0131;         (* arm_SBC X17 X9 XZR *)
  w 0x93c78227;         (* arm_EXTR X7 X17 X7 32 *)
  w 0xd360fe31;         (* arm_LSR X17 X17 32 *)
  w 0xab090231;         (* arm_ADDS X17 X17 X9 *)
  w 0x9a1f03ec;         (* arm_ADC X12 XZR XZR *)
  w 0xeb070048;         (* arm_SUBS X8 X2 X7 *)
  w 0xfa110071;         (* arm_SBCS X17 X3 X17 *)
  w 0xd3607d07;         (* arm_LSL X7 X8 32 *)
  w 0xfa0c0022;         (* arm_SBCS X2 X1 X12 *)
  w 0x8b0800e3;         (* arm_ADD X3 X7 X8 *)
  w 0xfa1f008c;         (* arm_SBCS X12 X4 XZR *)
  w 0xd360fc61;         (* arm_LSR X1 X3 32 *)
  w 0xfa1f01e7;         (* arm_SBCS X7 X15 XZR *)
  w 0xda1f012f;         (* arm_SBC X15 X9 XZR *)
  w 0xeb030021;         (* arm_SUBS X1 X1 X3 *)
  w 0xda1f0064;         (* arm_SBC X4 X3 XZR *)
  w 0xd360fc89;         (* arm_LSR X9 X4 32 *)
  w 0x93c18088;         (* arm_EXTR X8 X4 X1 32 *)
  w 0xab030129;         (* arm_ADDS X9 X9 X3 *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb080221;         (* arm_SUBS X1 X17 X8 *)
  w 0xd3607c31;         (* arm_LSL X17 X1 32 *)
  w 0xfa090048;         (* arm_SBCS X8 X2 X9 *)
  w 0xfa040189;         (* arm_SBCS X9 X12 X4 *)
  w 0x8b010231;         (* arm_ADD X17 X17 X1 *)
  w 0x4e183e41;         (* arm_UMOV X1 Q18 1 8 *)
  w 0xd360fe22;         (* arm_LSR X2 X17 32 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x4e083e4c;         (* arm_UMOV X12 Q18 0 8 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0063;         (* arm_SBC X3 X3 XZR *)
  w 0xeb110044;         (* arm_SUBS X4 X2 X17 *)
  w 0xda1f0222;         (* arm_SBC X2 X17 XZR *)
  w 0xab0c01ac;         (* arm_ADDS X12 X13 X12 *)
  w 0xba010210;         (* arm_ADCS X16 X16 X1 *)
  w 0xd360fc4d;         (* arm_LSR X13 X2 32 *)
  w 0x93c48041;         (* arm_EXTR X1 X2 X4 32 *)
  w 0x9a1f01c2;         (* arm_ADC X2 X14 XZR *)
  w 0xab1101a4;         (* arm_ADDS X4 X13 X17 *)
  w 0x9b067ccd;         (* arm_MUL X13 X6 X6 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb010101;         (* arm_SUBS X1 X8 X1 *)
  w 0xfa040124;         (* arm_SBCS X4 X9 X4 *)
  w 0x4e083f89;         (* arm_UMOV X9 Q28 0 8 *)
  w 0xfa0e00e7;         (* arm_SBCS X7 X7 X14 *)
  w 0xfa1f01e8;         (* arm_SBCS X8 X15 XZR *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xda1f022e;         (* arm_SBC X14 X17 XZR *)
  w 0xab090131;         (* arm_ADDS X17 X9 X9 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x4e083e6f;         (* arm_UMOV X15 Q19 0 8 *)
  w 0xba100209;         (* arm_ADCS X9 X16 X16 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba020050;         (* arm_ADCS X16 X2 X2 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xab08016b;         (* arm_ADDS X11 X11 X8 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xba1f03e8;         (* arm_ADCS X8 XZR XZR *)
  w 0xab0d002d;         (* arm_ADDS X13 X1 X13 *)
  w 0x4e183e61;         (* arm_UMOV X1 Q19 1 8 *)
  w 0xba060086;         (* arm_ADCS X6 X4 X6 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xba0f00ef;         (* arm_ADCS X15 X7 X15 *)
  w 0xba050167;         (* arm_ADCS X7 X11 X5 *)
  w 0xba010061;         (* arm_ADCS X1 X3 X1 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0x9a1f010b;         (* arm_ADC X11 X8 XZR *)
  w 0xab1100c6;         (* arm_ADDS X6 X6 X17 *)
  w 0xba0c01e8;         (* arm_ADCS X8 X15 X12 *)
  w 0xba0900e3;         (* arm_ADCS X3 X7 X9 *)
  w 0xba10002f;         (* arm_ADCS X15 X1 X16 *)
  w 0xb26083f0;         (* arm_MOV X16 (rvalue (word 18446744069414584321)) *)
  w 0xba0201ce;         (* arm_ADCS X14 X14 X2 *)
  w 0xd2800022;         (* arm_MOV X2 (rvalue (word 1)) *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab1001bf;         (* arm_CMN X13 X16 *)
  w 0xba0400df;         (* arm_ADCS XZR X6 X4 *)
  w 0xba02011f;         (* arm_ADCS XZR X8 X2 *)
  w 0xba1f007f;         (* arm_ADCS XZR X3 XZR *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f01df;         (* arm_ADCS XZR X14 XZR *)
  w 0x9a1f0221;         (* arm_ADC X1 X17 XZR *)
  w 0xcb0103e9;         (* arm_NEG X9 X1 *)
  w 0x8a090201;         (* arm_AND X1 X16 X9 *)
  w 0xab0101ab;         (* arm_ADDS X11 X13 X1 *)
  w 0x8a09008d;         (* arm_AND X13 X4 X9 *)
  w 0xba0d00c5;         (* arm_ADCS X5 X6 X13 *)
  w 0x8a090041;         (* arm_AND X1 X2 X9 *)
  w 0xba010107;         (* arm_ADCS X7 X8 X1 *)
  w 0xa91217eb;         (* arm_STP X11 X5 SP (Immediate_Offset (iword (&288))) *)
  w 0xba1f006b;         (* arm_ADCS X11 X3 XZR *)
  w 0xba1f01e2;         (* arm_ADCS X2 X15 XZR *)
  w 0xa9132fe7;         (* arm_STP X7 X11 SP (Immediate_Offset (iword (&304))) *)
  w 0x9a1f01d1;         (* arm_ADC X17 X14 XZR *)
  w 0xa91447e2;         (* arm_STP X2 X17 SP (Immediate_Offset (iword (&320))) *)
  w 0x3dc00343;         (* arm_LDR Q3 X26 (Immediate_Offset (word 0)) *)
  w 0x3dc00ff9;         (* arm_LDR Q25 SP (Immediate_Offset (word 48)) *)
  w 0xa9435fed;         (* arm_LDP X13 X23 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9405743;         (* arm_LDP X3 X21 X26 (Immediate_Offset (iword (&0))) *)
  w 0x4ea00b37;         (* arm_REV64_VEC Q23 Q25 32 *)
  w 0x4e831b31;         (* arm_UZP1 Q17 Q25 Q3 32 *)
  w 0x9bcd7c6f;         (* arm_UMULH X15 X3 X13 *)
  w 0x4ea39ee6;         (* arm_MUL_VEC Q6 Q23 Q3 32 128 *)
  w 0x4e831863;         (* arm_UZP1 Q3 Q3 Q3 32 *)
  w 0x3dc017fb;         (* arm_LDR Q27 SP (Immediate_Offset (word 80)) *)
  w 0xa9416348;         (* arm_LDP X8 X24 X26 (Immediate_Offset (iword (&16))) *)
  w 0xeb150066;         (* arm_SUBS X6 X3 X21 *)
  w 0x3dc00b40;         (* arm_LDR Q0 X26 (Immediate_Offset (word 32)) *)
  w 0x6f00e5f7;         (* arm_MOVI Q23 (word 4294967295) *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0x9bd77eb3;         (* arm_UMULH X19 X21 X23 *)
  w 0x4ea00b64;         (* arm_REV64_VEC Q4 Q27 32 *)
  w 0x4e9b5b79;         (* arm_UZP2 Q25 Q27 Q27 32 *)
  w 0xda8624c4;         (* arm_CNEG X4 X6 Condition_CC *)
  w 0xeb0d02e7;         (* arm_SUBS X7 X23 X13 *)
  w 0x0ea12816;         (* arm_XTN Q22 Q0 32 *)
  w 0x0ea12b78;         (* arm_XTN Q24 Q27 32 *)
  w 0xda8724f4;         (* arm_CNEG X20 X7 Condition_CC *)
  w 0xa9443be6;         (* arm_LDP X6 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0x4ea09c9b;         (* arm_MUL_VEC Q27 Q4 Q0 32 128 *)
  w 0x6ea028d4;         (* arm_UADDLP Q20 Q6 32 *)
  w 0xda8a2145;         (* arm_CINV X5 X10 Condition_CC *)
  w 0x9b147c90;         (* arm_MUL X16 X4 X20 *)
  w 0x4e805806;         (* arm_UZP2 Q6 Q0 Q0 32 *)
  w 0x2eb9c2d5;         (* arm_UMULL_VEC Q21 Q22 Q25 32 *)
  w 0x4f605680;         (* arm_SHL_VEC Q0 Q20 32 64 128 *)
  w 0x2eb18060;         (* arm_UMLAL_VEC Q0 Q3 Q17 32 *)
  w 0x9b067d16;         (* arm_MUL X22 X8 X6 *)
  w 0x2eb9c0c1;         (* arm_UMULL_VEC Q1 Q6 Q25 32 *)
  w 0xeb08006c;         (* arm_SUBS X12 X3 X8 *)
  w 0x2eb8c2d4;         (* arm_UMULL_VEC Q20 Q22 Q24 32 *)
  w 0xda8c2591;         (* arm_CNEG X17 X12 Condition_CC *)
  w 0x9bc67d09;         (* arm_UMULH X9 X8 X6 *)
  w 0x4e183c0c;         (* arm_UMOV X12 Q0 1 8 *)
  w 0xca05020b;         (* arm_EOR X11 X16 X5 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0x6f601695;         (* arm_USRA_VEC Q21 Q20 32 64 128 *)
  w 0xab0c01ef;         (* arm_ADDS X15 X15 X12 *)
  w 0xba16026c;         (* arm_ADCS X12 X19 X22 *)
  w 0x9bd47c94;         (* arm_UMULH X20 X4 X20 *)
  w 0x9a1f0133;         (* arm_ADC X19 X9 XZR *)
  w 0x6f6016a1;         (* arm_USRA_VEC Q1 Q21 32 64 128 *)
  w 0xab0701f6;         (* arm_ADDS X22 X15 X7 *)
  w 0x4e371eba;         (* arm_AND_VEC Q26 Q21 Q23 128 *)
  w 0xba0f0190;         (* arm_ADCS X16 X12 X15 *)
  w 0x6ea02b79;         (* arm_UADDLP Q25 Q27 32 *)
  w 0xba0c0269;         (* arm_ADCS X9 X19 X12 *)
  w 0x2eb880da;         (* arm_UMLAL_VEC Q26 Q6 Q24 32 *)
  w 0x9a1f0264;         (* arm_ADC X4 X19 XZR *)
  w 0xab070210;         (* arm_ADDS X16 X16 X7 *)
  w 0x4f60573b;         (* arm_SHL_VEC Q27 Q25 32 64 128 *)
  w 0xba0f0129;         (* arm_ADCS X9 X9 X15 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0xca05028c;         (* arm_EOR X12 X20 X5 *)
  w 0x9a1f026f;         (* arm_ADC X15 X19 XZR *)
  w 0xeb0d00d4;         (* arm_SUBS X20 X6 X13 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0xda8a214a;         (* arm_CINV X10 X10 Condition_CC *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x9b147e33;         (* arm_MUL X19 X17 X20 *)
  w 0xba0b02cb;         (* arm_ADCS X11 X22 X11 *)
  w 0xba0c020c;         (* arm_ADCS X12 X16 X12 *)
  w 0xba050129;         (* arm_ADCS X9 X9 X5 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xba050096;         (* arm_ADCS X22 X4 X5 *)
  w 0x9a0501e5;         (* arm_ADC X5 X15 X5 *)
  w 0xeb0802b0;         (* arm_SUBS X16 X21 X8 *)
  w 0xda902614;         (* arm_CNEG X20 X16 Condition_CC *)
  w 0xca0a0273;         (* arm_EOR X19 X19 X10 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb1700d0;         (* arm_SUBS X16 X6 X23 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2eb882db;         (* arm_UMLAL_VEC Q27 Q22 Q24 32 *)
  w 0x9b107e8f;         (* arm_MUL X15 X20 X16 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x6f601741;         (* arm_USRA_VEC Q1 Q26 32 64 128 *)
  w 0xba130193;         (* arm_ADCS X19 X12 X19 *)
  w 0xca0a0231;         (* arm_EOR X17 X17 X10 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba0a02d6;         (* arm_ADCS X22 X22 X10 *)
  w 0xd3607cec;         (* arm_LSL X12 X7 32 *)
  w 0x9bd07e94;         (* arm_UMULH X20 X20 X16 *)
  w 0xca0401f0;         (* arm_EOR X16 X15 X4 *)
  w 0xa94547ef;         (* arm_LDP X15 X17 SP (Immediate_Offset (iword (&80))) *)
  w 0x8b070182;         (* arm_ADD X2 X12 X7 *)
  w 0x9a0a00a7;         (* arm_ADC X7 X5 X10 *)
  w 0xa9422b45;         (* arm_LDP X5 X10 X26 (Immediate_Offset (iword (&32))) *)
  w 0xd360fc41;         (* arm_LSR X1 X2 32 *)
  w 0xca04028c;         (* arm_EOR X12 X20 X4 *)
  w 0xeb020021;         (* arm_SUBS X1 X1 X2 *)
  w 0xda1f0054;         (* arm_SBC X20 X2 XZR *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x93c18281;         (* arm_EXTR X1 X20 X1 32 *)
  w 0xd360fe94;         (* arm_LSR X20 X20 32 *)
  w 0xba0c02d6;         (* arm_ADCS X22 X22 X12 *)
  w 0x9a0400f0;         (* arm_ADC X16 X7 X4 *)
  w 0xab02028c;         (* arm_ADDS X12 X20 X2 *)
  w 0x9bce7f07;         (* arm_UMULH X7 X24 X14 *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb010161;         (* arm_SUBS X1 X11 X1 *)
  w 0xfa0c0274;         (* arm_SBCS X20 X19 X12 *)
  w 0xfa04012c;         (* arm_SBCS X12 X9 X4 *)
  w 0xd3607c29;         (* arm_LSL X9 X1 32 *)
  w 0x8b010121;         (* arm_ADD X1 X9 X1 *)
  w 0xfa1f02c9;         (* arm_SBCS X9 X22 XZR *)
  w 0x9b0e7f16;         (* arm_MUL X22 X24 X14 *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xd360fc24;         (* arm_LSR X4 X1 32 *)
  w 0xda1f0053;         (* arm_SBC X19 X2 XZR *)
  w 0xeb010084;         (* arm_SUBS X4 X4 X1 *)
  w 0xda1f002b;         (* arm_SBC X11 X1 XZR *)
  w 0x93c48162;         (* arm_EXTR X2 X11 X4 32 *)
  w 0xd360fd64;         (* arm_LSR X4 X11 32 *)
  w 0xab010084;         (* arm_ADDS X4 X4 X1 *)
  w 0x9a1f03eb;         (* arm_ADC X11 XZR XZR *)
  w 0xeb020282;         (* arm_SUBS X2 X20 X2 *)
  w 0xfa040184;         (* arm_SBCS X4 X12 X4 *)
  w 0xfa0b0134;         (* arm_SBCS X20 X9 X11 *)
  w 0xd3607c4c;         (* arm_LSL X12 X2 32 *)
  w 0x8b020182;         (* arm_ADD X2 X12 X2 *)
  w 0xfa1f0209;         (* arm_SBCS X9 X16 XZR *)
  w 0xd360fc4b;         (* arm_LSR X11 X2 32 *)
  w 0xfa1f0273;         (* arm_SBCS X19 X19 XZR *)
  w 0xda1f0021;         (* arm_SBC X1 X1 XZR *)
  w 0xeb020170;         (* arm_SUBS X16 X11 X2 *)
  w 0xda1f004c;         (* arm_SBC X12 X2 XZR *)
  w 0x93d08190;         (* arm_EXTR X16 X12 X16 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0xab02018b;         (* arm_ADDS X11 X12 X2 *)
  w 0x9a1f03ec;         (* arm_ADC X12 XZR XZR *)
  w 0xeb10009a;         (* arm_SUBS X26 X4 X16 *)
  w 0x4e083f64;         (* arm_UMOV X4 Q27 0 8 *)
  w 0xfa0b029b;         (* arm_SBCS X27 X20 X11 *)
  w 0xfa0c0134;         (* arm_SBCS X20 X9 X12 *)
  w 0xfa1f026b;         (* arm_SBCS X11 X19 XZR *)
  w 0xfa1f0029;         (* arm_SBCS X9 X1 XZR *)
  w 0xa90a2ff4;         (* arm_STP X20 X11 SP (Immediate_Offset (iword (&160))) *)
  w 0x4e083c21;         (* arm_UMOV X1 Q1 0 8 *)
  w 0xda1f0054;         (* arm_SBC X20 X2 XZR *)
  w 0xeb05030c;         (* arm_SUBS X12 X24 X5 *)
  w 0x4e183f6b;         (* arm_UMOV X11 Q27 1 8 *)
  w 0xda8c2590;         (* arm_CNEG X16 X12 Condition_CC *)
  w 0xda9f23e2;         (* arm_CSETM X2 Condition_CC *)
  w 0xeb0e01f3;         (* arm_SUBS X19 X15 X14 *)
  w 0x4e183c2c;         (* arm_UMOV X12 Q1 1 8 *)
  w 0xda822042;         (* arm_CINV X2 X2 Condition_CC *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0xa90b53e9;         (* arm_STP X9 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0x9b137e09;         (* arm_MUL X9 X16 X19 *)
  w 0xab0400e4;         (* arm_ADDS X4 X7 X4 *)
  w 0xba0b002b;         (* arm_ADCS X11 X1 X11 *)
  w 0x9a1f0181;         (* arm_ADC X1 X12 XZR *)
  w 0xab160094;         (* arm_ADDS X20 X4 X22 *)
  w 0x9bd37e13;         (* arm_UMULH X19 X16 X19 *)
  w 0xba040167;         (* arm_ADCS X7 X11 X4 *)
  w 0xca020130;         (* arm_EOR X16 X9 X2 *)
  w 0xba0b0029;         (* arm_ADCS X9 X1 X11 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xab1600e7;         (* arm_ADDS X7 X7 X22 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba0b0189;         (* arm_ADCS X9 X12 X11 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xca020261;         (* arm_EOR X1 X19 X2 *)
  w 0xba10028b;         (* arm_ADCS X11 X20 X16 *)
  w 0xba0100f3;         (* arm_ADCS X19 X7 X1 *)
  w 0xba020081;         (* arm_ADCS X1 X4 X2 *)
  w 0xba020134;         (* arm_ADCS X20 X9 X2 *)
  w 0x9a020182;         (* arm_ADC X2 X12 X2 *)
  w 0xeb0a030c;         (* arm_SUBS X12 X24 X10 *)
  w 0xda8c2590;         (* arm_CNEG X16 X12 Condition_CC *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0xeb0e0229;         (* arm_SUBS X9 X17 X14 *)
  w 0xda8c218c;         (* arm_CINV X12 X12 Condition_CC *)
  w 0xda892529;         (* arm_CNEG X9 X9 Condition_CC *)
  w 0xeb030303;         (* arm_SUBS X3 X24 X3 *)
  w 0xfa1500b5;         (* arm_SBCS X21 X5 X21 *)
  w 0x9b097e18;         (* arm_MUL X24 X16 X9 *)
  w 0xfa080144;         (* arm_SBCS X4 X10 X8 *)
  w 0xda1f03e8;         (* arm_NGC X8 XZR *)
  w 0xeb0a00aa;         (* arm_SUBS X10 X5 X10 *)
  w 0xca0c0305;         (* arm_EOR X5 X24 X12 *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xda8a2558;         (* arm_CNEG X24 X10 Condition_CC *)
  w 0xeb0f022a;         (* arm_SUBS X10 X17 X15 *)
  w 0xda8720e7;         (* arm_CINV X7 X7 Condition_CC *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0xeb0e01ae;         (* arm_SUBS X14 X13 X14 *)
  w 0xfa0f02ef;         (* arm_SBCS X15 X23 X15 *)
  w 0xca0802ad;         (* arm_EOR X13 X21 X8 *)
  w 0x9b0a7f17;         (* arm_MUL X23 X24 X10 *)
  w 0xfa1100d1;         (* arm_SBCS X17 X6 X17 *)
  w 0xca080066;         (* arm_EOR X6 X3 X8 *)
  w 0xda1f03f5;         (* arm_NGC X21 XZR *)
  w 0x9bc97e09;         (* arm_UMULH X9 X16 X9 *)
  w 0xb100051f;         (* arm_CMN X8 (rvalue (word 1)) *)
  w 0xca0702e3;         (* arm_EOR X3 X23 X7 *)
  w 0xba1f00d7;         (* arm_ADCS X23 X6 XZR *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0xca080090;         (* arm_EOR X16 X4 X8 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0xca150224;         (* arm_EOR X4 X17 X21 *)
  w 0x9bca7f11;         (* arm_UMULH X17 X24 X10 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1501d8;         (* arm_EOR X24 X14 X21 *)
  w 0xca1501e6;         (* arm_EOR X6 X15 X21 *)
  w 0xba1f030f;         (* arm_ADCS X15 X24 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0x9a1f0086;         (* arm_ADC X6 X4 XZR *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0xca0c0124;         (* arm_EOR X4 X9 X12 *)
  w 0xba050273;         (* arm_ADCS X19 X19 X5 *)
  w 0x9bcf7ee5;         (* arm_UMULH X5 X23 X15 *)
  w 0xba040021;         (* arm_ADCS X1 X1 X4 *)
  w 0xba0c028a;         (* arm_ADCS X10 X20 X12 *)
  w 0xca070224;         (* arm_EOR X4 X17 X7 *)
  w 0x9a0c0042;         (* arm_ADC X2 X2 X12 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0xba03002c;         (* arm_ADCS X12 X1 X3 *)
  w 0xa94a63f1;         (* arm_LDP X17 X24 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b067e01;         (* arm_MUL X1 X16 X6 *)
  w 0xba040143;         (* arm_ADCS X3 X10 X4 *)
  w 0x9a070042;         (* arm_ADC X2 X2 X7 *)
  w 0xa94b13e7;         (* arm_LDP X7 X4 SP (Immediate_Offset (iword (&176))) *)
  w 0xab1a02d4;         (* arm_ADDS X20 X22 X26 *)
  w 0x9b0e7daa;         (* arm_MUL X10 X13 X14 *)
  w 0xba1b016b;         (* arm_ADCS X11 X11 X27 *)
  w 0xca150109;         (* arm_EOR X9 X8 X21 *)
  w 0xba11027a;         (* arm_ADCS X26 X19 X17 *)
  w 0xa9092ff4;         (* arm_STP X20 X11 SP (Immediate_Offset (iword (&144))) *)
  w 0xba18019b;         (* arm_ADCS X27 X12 X24 *)
  w 0x9b0f7ee8;         (* arm_MUL X8 X23 X15 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0xba04004c;         (* arm_ADCS X12 X2 X4 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0xeb1002f5;         (* arm_SUBS X21 X23 X16 *)
  w 0x9bc67e02;         (* arm_UMULH X2 X16 X6 *)
  w 0xa90b33e3;         (* arm_STP X3 X12 SP (Immediate_Offset (iword (&176))) *)
  w 0xda9526a3;         (* arm_CNEG X3 X21 Condition_CC *)
  w 0xda9f23f8;         (* arm_CSETM X24 Condition_CC *)
  w 0x9bce7dab;         (* arm_UMULH X11 X13 X14 *)
  w 0xeb1001b5;         (* arm_SUBS X21 X13 X16 *)
  w 0xca090107;         (* arm_EOR X7 X8 X9 *)
  w 0xda9526b1;         (* arm_CNEG X17 X21 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xeb0f00d5;         (* arm_SUBS X21 X6 X15 *)
  w 0xda9526b6;         (* arm_CNEG X22 X21 Condition_CC *)
  w 0xda982315;         (* arm_CINV X21 X24 Condition_CC *)
  w 0xeb0d02f4;         (* arm_SUBS X20 X23 X13 *)
  w 0x9bd67c6c;         (* arm_UMULH X12 X3 X22 *)
  w 0xda942697;         (* arm_CNEG X23 X20 Condition_CC *)
  w 0xda9f23f8;         (* arm_CSETM X24 Condition_CC *)
  w 0xeb0f01d4;         (* arm_SUBS X20 X14 X15 *)
  w 0xda982318;         (* arm_CINV X24 X24 Condition_CC *)
  w 0x9b167c76;         (* arm_MUL X22 X3 X22 *)
  w 0xda942683;         (* arm_CNEG X3 X20 Condition_CC *)
  w 0xeb0e00cd;         (* arm_SUBS X13 X6 X14 *)
  w 0xda8d25b4;         (* arm_CNEG X20 X13 Condition_CC *)
  w 0xda90220f;         (* arm_CINV X15 X16 Condition_CC *)
  w 0xab0a00ad;         (* arm_ADDS X13 X5 X10 *)
  w 0x9b037ee4;         (* arm_MUL X4 X23 X3 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f004e;         (* arm_ADC X14 X2 XZR *)
  w 0xab0801a5;         (* arm_ADDS X5 X13 X8 *)
  w 0xba0d0170;         (* arm_ADCS X16 X11 X13 *)
  w 0x9bc37ef7;         (* arm_UMULH X23 X23 X3 *)
  w 0xba0b01c3;         (* arm_ADCS X3 X14 X11 *)
  w 0x9a1f01c1;         (* arm_ADC X1 X14 XZR *)
  w 0xab08020a;         (* arm_ADDS X10 X16 X8 *)
  w 0xba0d0066;         (* arm_ADCS X6 X3 X13 *)
  w 0xba0b0028;         (* arm_ADCS X8 X1 X11 *)
  w 0x9bd47e2d;         (* arm_UMULH X13 X17 X20 *)
  w 0xca180081;         (* arm_EOR X1 X4 X24 *)
  w 0x9a1f01c4;         (* arm_ADC X4 X14 XZR *)
  w 0xb100071f;         (* arm_CMN X24 (rvalue (word 1)) *)
  w 0xba0100a1;         (* arm_ADCS X1 X5 X1 *)
  w 0xca1802f0;         (* arm_EOR X16 X23 X24 *)
  w 0xca09002b;         (* arm_EOR X11 X1 X9 *)
  w 0xba100157;         (* arm_ADCS X23 X10 X16 *)
  w 0xca1502c2;         (* arm_EOR X2 X22 X21 *)
  w 0xba1800c3;         (* arm_ADCS X3 X6 X24 *)
  w 0x9b147e2e;         (* arm_MUL X14 X17 X20 *)
  w 0xca0f01b1;         (* arm_EOR X17 X13 X15 *)
  w 0xba18010d;         (* arm_ADCS X13 X8 X24 *)
  w 0x9a180088;         (* arm_ADC X8 X4 X24 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xba0202e6;         (* arm_ADCS X6 X23 X2 *)
  w 0x92800030;         (* arm_MOVN X16 (word 1) 0 *)
  w 0xca150194;         (* arm_EOR X20 X12 X21 *)
  w 0xba140074;         (* arm_ADCS X20 X3 X20 *)
  w 0xca0f01d7;         (* arm_EOR X23 X14 X15 *)
  w 0xba1501a2;         (* arm_ADCS X2 X13 X21 *)
  w 0x9a150108;         (* arm_ADC X8 X8 X21 *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xa94913e5;         (* arm_LDP X5 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xba170296;         (* arm_ADCS X22 X20 X23 *)
  w 0xca0902d7;         (* arm_EOR X23 X22 X9 *)
  w 0xba110051;         (* arm_ADCS X17 X2 X17 *)
  w 0x9a0f0116;         (* arm_ADC X22 X8 X15 *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xba0500ef;         (* arm_ADCS X15 X7 X5 *)
  w 0xa94b3bea;         (* arm_LDP X10 X14 SP (Immediate_Offset (iword (&176))) *)
  w 0xca0900c1;         (* arm_EOR X1 X6 X9 *)
  w 0xd3607de2;         (* arm_LSL X2 X15 32 *)
  w 0xba040168;         (* arm_ADCS X8 X11 X4 *)
  w 0xba1a002d;         (* arm_ADCS X13 X1 X26 *)
  w 0xca0902c1;         (* arm_EOR X1 X22 X9 *)
  w 0xba1b02f8;         (* arm_ADCS X24 X23 X27 *)
  w 0xca09022b;         (* arm_EOR X11 X17 X9 *)
  w 0xba0a0177;         (* arm_ADCS X23 X11 X10 *)
  w 0xba0e0027;         (* arm_ADCS X7 X1 X14 *)
  w 0xba130131;         (* arm_ADCS X17 X9 X19 *)
  w 0xba1f0134;         (* arm_ADCS X20 X9 XZR *)
  w 0x8b0f0041;         (* arm_ADD X1 X2 X15 *)
  w 0xd360fc23;         (* arm_LSR X3 X1 32 *)
  w 0xba1f012b;         (* arm_ADCS X11 X9 XZR *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xeb010063;         (* arm_SUBS X3 X3 X1 *)
  w 0xda1f0026;         (* arm_SBC X6 X1 XZR *)
  w 0xab050318;         (* arm_ADDS X24 X24 X5 *)
  w 0xba0402e4;         (* arm_ADCS X4 X23 X4 *)
  w 0x93c380c3;         (* arm_EXTR X3 X6 X3 32 *)
  w 0xd360fcc6;         (* arm_LSR X6 X6 32 *)
  w 0xba1a00f5;         (* arm_ADCS X21 X7 X26 *)
  w 0xba1b022f;         (* arm_ADCS X15 X17 X27 *)
  w 0xba0a0287;         (* arm_ADCS X7 X20 X10 *)
  w 0xba0e0174;         (* arm_ADCS X20 X11 X14 *)
  w 0xb2407fee;         (* arm_MOV X14 (rvalue (word 4294967295)) *)
  w 0x9a130136;         (* arm_ADC X22 X9 X19 *)
  w 0xab0100cc;         (* arm_ADDS X12 X6 X1 *)
  w 0x9a1f03ea;         (* arm_ADC X10 XZR XZR *)
  w 0xeb030103;         (* arm_SUBS X3 X8 X3 *)
  w 0xfa0c01ac;         (* arm_SBCS X12 X13 X12 *)
  w 0xd3607c69;         (* arm_LSL X9 X3 32 *)
  w 0x8b030123;         (* arm_ADD X3 X9 X3 *)
  w 0xfa0a030a;         (* arm_SBCS X10 X24 X10 *)
  w 0xfa1f0098;         (* arm_SBCS X24 X4 XZR *)
  w 0xd360fc69;         (* arm_LSR X9 X3 32 *)
  w 0xfa1f02b5;         (* arm_SBCS X21 X21 XZR *)
  w 0xda1f0021;         (* arm_SBC X1 X1 XZR *)
  w 0xeb030129;         (* arm_SUBS X9 X9 X3 *)
  w 0xda1f006d;         (* arm_SBC X13 X3 XZR *)
  w 0x93c981a9;         (* arm_EXTR X9 X13 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0xab0301ad;         (* arm_ADDS X13 X13 X3 *)
  w 0x9a1f03e6;         (* arm_ADC X6 XZR XZR *)
  w 0xeb09018c;         (* arm_SUBS X12 X12 X9 *)
  w 0xfa0d0151;         (* arm_SBCS X17 X10 X13 *)
  w 0xd3607d82;         (* arm_LSL X2 X12 32 *)
  w 0xfa06030a;         (* arm_SBCS X10 X24 X6 *)
  w 0x8b0c0049;         (* arm_ADD X9 X2 X12 *)
  w 0xfa1f02a6;         (* arm_SBCS X6 X21 XZR *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xfa1f0035;         (* arm_SBCS X21 X1 XZR *)
  w 0xda1f006d;         (* arm_SBC X13 X3 XZR *)
  w 0xeb0900a8;         (* arm_SUBS X8 X5 X9 *)
  w 0xda1f0133;         (* arm_SBC X19 X9 XZR *)
  w 0xd360fe6c;         (* arm_LSR X12 X19 32 *)
  w 0x93c88263;         (* arm_EXTR X3 X19 X8 32 *)
  w 0xab090188;         (* arm_ADDS X8 X12 X9 *)
  w 0x9a1f03e1;         (* arm_ADC X1 XZR XZR *)
  w 0xeb030222;         (* arm_SUBS X2 X17 X3 *)
  w 0xfa08014c;         (* arm_SBCS X12 X10 X8 *)
  w 0xfa0100c5;         (* arm_SBCS X5 X6 X1 *)
  w 0xfa1f02a3;         (* arm_SBCS X3 X21 XZR *)
  w 0xfa1f01b3;         (* arm_SBCS X19 X13 XZR *)
  w 0xda1f0138;         (* arm_SBC X24 X9 XZR *)
  w 0xab0301f7;         (* arm_ADDS X23 X15 X3 *)
  w 0xba1300e8;         (* arm_ADCS X8 X7 X19 *)
  w 0xba18028b;         (* arm_ADCS X11 X20 X24 *)
  w 0x9a1f02c9;         (* arm_ADC X9 X22 XZR *)
  w 0x91000538;         (* arm_ADD X24 X9 (rvalue (word 1)) *)
  w 0xd3607f07;         (* arm_LSL X7 X24 32 *)
  w 0xeb070315;         (* arm_SUBS X21 X24 X7 *)
  w 0xda1f00ea;         (* arm_SBC X10 X7 XZR *)
  w 0xab150046;         (* arm_ADDS X6 X2 X21 *)
  w 0xba0a0187;         (* arm_ADCS X7 X12 X10 *)
  w 0xba1800b8;         (* arm_ADCS X24 X5 X24 *)
  w 0xba1f02ed;         (* arm_ADCS X13 X23 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f016f;         (* arm_ADCS X15 X11 XZR *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x8a17020b;         (* arm_AND X11 X16 X23 *)
  w 0x8a1701d4;         (* arm_AND X20 X14 X23 *)
  w 0xab1400d6;         (* arm_ADDS X22 X6 X20 *)
  w 0xca170283;         (* arm_EOR X3 X20 X23 *)
  w 0xba0300e5;         (* arm_ADCS X5 X7 X3 *)
  w 0xba0b030e;         (* arm_ADCS X14 X24 X11 *)
  w 0xa90917f6;         (* arm_STP X22 X5 SP (Immediate_Offset (iword (&144))) *)
  w 0xba1701a5;         (* arm_ADCS X5 X13 X23 *)
  w 0xba170115;         (* arm_ADCS X21 X8 X23 *)
  w 0xa90a17ee;         (* arm_STP X14 X5 SP (Immediate_Offset (iword (&160))) *)
  w 0x9a1701ec;         (* arm_ADC X12 X15 X23 *)
  w 0xa90b33f5;         (* arm_STP X21 X12 SP (Immediate_Offset (iword (&176))) *)
  w 0x3dc03fe1;         (* arm_LDR Q1 SP (Immediate_Offset (word 240)) *)
  w 0xa94f0be9;         (* arm_LDP X9 X2 SP (Immediate_Offset (iword (&240))) *)
  w 0x3dc03fe0;         (* arm_LDR Q0 SP (Immediate_Offset (word 240)) *)
  w 0xa9501be4;         (* arm_LDP X4 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0x4ea00835;         (* arm_REV64_VEC Q21 Q1 32 *)
  w 0x4e81583c;         (* arm_UZP2 Q28 Q1 Q1 32 *)
  w 0x9bc27d27;         (* arm_UMULH X7 X9 X2 *)
  w 0x0ea12831;         (* arm_XTN Q17 Q1 32 *)
  w 0x4ea09ebb;         (* arm_MUL_VEC Q27 Q21 Q0 32 128 *)
  w 0x3dc047f4;         (* arm_LDR Q20 SP (Immediate_Offset (word 272)) *)
  w 0x0ea1281e;         (* arm_XTN Q30 Q0 32 *)
  w 0x3dc047e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 272)) *)
  w 0x4e80581f;         (* arm_UZP2 Q31 Q0 Q0 32 *)
  w 0xa9512be5;         (* arm_LDP X5 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0x9bc47d28;         (* arm_UMULH X8 X9 X4 *)
  w 0x6ea02b63;         (* arm_UADDLP Q3 Q27 32 *)
  w 0x2eb1c3d0;         (* arm_UMULL_VEC Q16 Q30 Q17 32 *)
  w 0x9b047d30;         (* arm_MUL X16 X9 X4 *)
  w 0x2ebcc3db;         (* arm_UMULL_VEC Q27 Q30 Q28 32 *)
  w 0x0f208680;         (* arm_SHRN Q0 Q20 32 32 *)
  w 0x0ea12a87;         (* arm_XTN Q7 Q20 32 *)
  w 0x4f605474;         (* arm_SHL_VEC Q20 Q3 32 64 128 *)
  w 0x2ebcc3e3;         (* arm_UMULL_VEC Q3 Q31 Q28 32 *)
  w 0x9b047c43;         (* arm_MUL X3 X2 X4 *)
  w 0x2eb183d4;         (* arm_UMLAL_VEC Q20 Q30 Q17 32 *)
  w 0x2ea0c0f6;         (* arm_UMULL_VEC Q22 Q7 Q0 32 *)
  w 0x6f60161b;         (* arm_USRA_VEC Q27 Q16 32 64 128 *)
  w 0x9bc47c4b;         (* arm_UMULH X11 X2 X4 *)
  w 0x6f00e5f5;         (* arm_MOVI Q21 (word 4294967295) *)
  w 0x4e81583c;         (* arm_UZP2 Q28 Q1 Q1 32 *)
  w 0xab07020f;         (* arm_ADDS X15 X16 X7 *)
  w 0x4e351f65;         (* arm_AND_VEC Q5 Q27 Q21 128 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x6f601763;         (* arm_USRA_VEC Q3 Q27 32 64 128 *)
  w 0x4e080cdd;         (* arm_DUP_GEN Q29 X6 64 128 *)
  w 0xba1f0170;         (* arm_ADCS X16 X11 XZR *)
  w 0x4e083e8e;         (* arm_UMOV X14 Q20 0 8 *)
  w 0x2eb183e5;         (* arm_UMLAL_VEC Q5 Q31 Q17 32 *)
  w 0x9b027d28;         (* arm_MUL X8 X9 X2 *)
  w 0x4e183e87;         (* arm_UMOV X7 Q20 1 8 *)
  w 0x4f6156d3;         (* arm_SHL_VEC Q19 Q22 33 64 128 *)
  w 0x0ea12bb9;         (* arm_XTN Q25 Q29 32 *)
  w 0x4ea0083f;         (* arm_REV64_VEC Q31 Q1 32 *)
  w 0xd3607dcd;         (* arm_LSL X13 X14 32 *)
  w 0x4e9d5ba6;         (* arm_UZP2 Q6 Q29 Q29 32 *)
  w 0x2ea780f3;         (* arm_UMLAL_VEC Q19 Q7 Q7 32 *)
  w 0x6f6014a3;         (* arm_USRA_VEC Q3 Q5 32 64 128 *)
  w 0xab080101;         (* arm_ADDS X1 X8 X8 *)
  w 0x9bc47c88;         (* arm_UMULH X8 X4 X4 *)
  w 0x8b0e01ac;         (* arm_ADD X12 X13 X14 *)
  w 0x4ebd9ff1;         (* arm_MUL_VEC Q17 Q31 Q29 32 128 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0xba0f01ee;         (* arm_ADCS X14 X15 X15 *)
  w 0xd360fd8d;         (* arm_LSR X13 X12 32 *)
  w 0xba03006f;         (* arm_ADCS X15 X3 X3 *)
  w 0x2ebcc33f;         (* arm_UMULL_VEC Q31 Q25 Q28 32 *)
  w 0xba10020b;         (* arm_ADCS X11 X16 X16 *)
  w 0x2ea4c335;         (* arm_UMULL_VEC Q21 Q25 Q4 32 *)
  w 0x4e083c71;         (* arm_UMOV X17 Q3 0 8 *)
  w 0x2ebcc0d2;         (* arm_UMULL_VEC Q18 Q6 Q28 32 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0x6ea02a30;         (* arm_UADDLP Q16 Q17 32 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xeb0c01ad;         (* arm_SUBS X13 X13 X12 *)
  w 0x6f6016bf;         (* arm_USRA_VEC Q31 Q21 32 64 128 *)
  w 0xda1f0188;         (* arm_SBC X8 X12 XZR *)
  w 0xab010231;         (* arm_ADDS X17 X17 X1 *)
  w 0x9b047c81;         (* arm_MUL X1 X4 X4 *)
  w 0x4f60561c;         (* arm_SHL_VEC Q28 Q16 32 64 128 *)
  w 0x4e183c63;         (* arm_UMOV X3 Q3 1 8 *)
  w 0xba0e00ee;         (* arm_ADCS X14 X7 X14 *)
  w 0x93cd8107;         (* arm_EXTR X7 X8 X13 32 *)
  w 0xba0f006d;         (* arm_ADCS X13 X3 X15 *)
  w 0x4e211fe3;         (* arm_AND_VEC Q3 Q31 Q1 128 *)
  w 0xba0b002b;         (* arm_ADCS X11 X1 X11 *)
  w 0xd360fd01;         (* arm_LSR X1 X8 32 *)
  w 0x2ea480c3;         (* arm_UMLAL_VEC Q3 Q6 Q4 32 *)
  w 0x6f6017f2;         (* arm_USRA_VEC Q18 Q31 32 64 128 *)
  w 0x9a1f0203;         (* arm_ADC X3 X16 XZR *)
  w 0xab0c0021;         (* arm_ADDS X1 X1 X12 *)
  w 0x2ea4833c;         (* arm_UMLAL_VEC Q28 Q25 Q4 32 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xeb07022f;         (* arm_SUBS X15 X17 X7 *)
  w 0xfa0101c7;         (* arm_SBCS X7 X14 X1 *)
  w 0xd3607de1;         (* arm_LSL X1 X15 32 *)
  w 0xfa1001b0;         (* arm_SBCS X16 X13 X16 *)
  w 0x8b0f0028;         (* arm_ADD X8 X1 X15 *)
  w 0x6f601472;         (* arm_USRA_VEC Q18 Q3 32 64 128 *)
  w 0xfa1f016e;         (* arm_SBCS X14 X11 XZR *)
  w 0xd360fd01;         (* arm_LSR X1 X8 32 *)
  w 0xfa1f0071;         (* arm_SBCS X17 X3 XZR *)
  w 0xda1f018b;         (* arm_SBC X11 X12 XZR *)
  w 0xeb08002d;         (* arm_SUBS X13 X1 X8 *)
  w 0x9bca7c8c;         (* arm_UMULH X12 X4 X10 *)
  w 0xda1f0101;         (* arm_SBC X1 X8 XZR *)
  w 0x93cd802d;         (* arm_EXTR X13 X1 X13 32 *)
  w 0xd360fc21;         (* arm_LSR X1 X1 32 *)
  w 0xab08002f;         (* arm_ADDS X15 X1 X8 *)
  w 0x9a1f03e1;         (* arm_ADC X1 XZR XZR *)
  w 0xeb0d00e7;         (* arm_SUBS X7 X7 X13 *)
  w 0xfa0f020d;         (* arm_SBCS X13 X16 X15 *)
  w 0xd3607ce3;         (* arm_LSL X3 X7 32 *)
  w 0x9bc57c50;         (* arm_UMULH X16 X2 X5 *)
  w 0xfa0101cf;         (* arm_SBCS X15 X14 X1 *)
  w 0x8b070067;         (* arm_ADD X7 X3 X7 *)
  w 0xfa1f0223;         (* arm_SBCS X3 X17 XZR *)
  w 0xd360fce1;         (* arm_LSR X1 X7 32 *)
  w 0xfa1f016e;         (* arm_SBCS X14 X11 XZR *)
  w 0xda1f010b;         (* arm_SBC X11 X8 XZR *)
  w 0xeb070028;         (* arm_SUBS X8 X1 X7 *)
  w 0xda1f00e1;         (* arm_SBC X1 X7 XZR *)
  w 0x93c88028;         (* arm_EXTR X8 X1 X8 32 *)
  w 0xd360fc21;         (* arm_LSR X1 X1 32 *)
  w 0xab070021;         (* arm_ADDS X1 X1 X7 *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x9bc67d28;         (* arm_UMULH X8 X9 X6 *)
  w 0xfa0101e1;         (* arm_SBCS X1 X15 X1 *)
  w 0xfa110073;         (* arm_SBCS X19 X3 X17 *)
  w 0xfa1f01d4;         (* arm_SBCS X20 X14 XZR *)
  w 0x9b057c51;         (* arm_MUL X17 X2 X5 *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xa90c07ed;         (* arm_STP X13 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xda1f00ee;         (* arm_SBC X14 X7 XZR *)
  w 0x9b0a7c87;         (* arm_MUL X7 X4 X10 *)
  w 0xeb020121;         (* arm_SUBS X1 X9 X2 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xa90e3beb;         (* arm_STP X11 X14 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b067d2e;         (* arm_MUL X14 X9 X6 *)
  w 0xab110111;         (* arm_ADDS X17 X8 X17 *)
  w 0xba070207;         (* arm_ADCS X7 X16 X7 *)
  w 0x9a1f018d;         (* arm_ADC X13 X12 XZR *)
  w 0xeb0600ac;         (* arm_SUBS X12 X5 X6 *)
  w 0xda8c2583;         (* arm_CNEG X3 X12 Condition_CC *)
  w 0xda8f21f0;         (* arm_CINV X16 X15 Condition_CC *)
  w 0x9b037c28;         (* arm_MUL X8 X1 X3 *)
  w 0x9bc37c21;         (* arm_UMULH X1 X1 X3 *)
  w 0xca10010c;         (* arm_EOR X12 X8 X16 *)
  w 0xab0e022b;         (* arm_ADDS X11 X17 X14 *)
  w 0xba1100e3;         (* arm_ADCS X3 X7 X17 *)
  w 0xba0701af;         (* arm_ADCS X15 X13 X7 *)
  w 0x9a1f01a8;         (* arm_ADC X8 X13 XZR *)
  w 0xab0e0063;         (* arm_ADDS X3 X3 X14 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0xba070111;         (* arm_ADCS X17 X8 X7 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xeb040129;         (* arm_SUBS X9 X9 X4 *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0xda892529;         (* arm_CNEG X9 X9 Condition_CC *)
  w 0xeb040044;         (* arm_SUBS X4 X2 X4 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xeb060142;         (* arm_SUBS X2 X10 X6 *)
  w 0xda882108;         (* arm_CINV X8 X8 Condition_CC *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xba0c016b;         (* arm_ADCS X11 X11 X12 *)
  w 0x9b027d2c;         (* arm_MUL X12 X9 X2 *)
  w 0xba010063;         (* arm_ADCS X3 X3 X1 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x9bc27d29;         (* arm_UMULH X9 X9 X2 *)
  w 0xba100231;         (* arm_ADCS X17 X17 X16 *)
  w 0x9a1001ad;         (* arm_ADC X13 X13 X16 *)
  w 0xeb050141;         (* arm_SUBS X1 X10 X5 *)
  w 0xda8720e2;         (* arm_CINV X2 X7 Condition_CC *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xca080129;         (* arm_EOR X9 X9 X8 *)
  w 0xb100051f;         (* arm_CMN X8 (rvalue (word 1)) *)
  w 0xca080187;         (* arm_EOR X7 X12 X8 *)
  w 0x9b017c8c;         (* arm_MUL X12 X4 X1 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0xba0901e7;         (* arm_ADCS X7 X15 X9 *)
  w 0xba08022f;         (* arm_ADCS X15 X17 X8 *)
  w 0x9bc17c84;         (* arm_UMULH X4 X4 X1 *)
  w 0x9a0801a8;         (* arm_ADC X8 X13 X8 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xca020181;         (* arm_EOR X1 X12 X2 *)
  w 0xba0100e1;         (* arm_ADCS X1 X7 X1 *)
  w 0xa94c43e7;         (* arm_LDP X7 X16 SP (Immediate_Offset (iword (&192))) *)
  w 0xca02008c;         (* arm_EOR X12 X4 X2 *)
  w 0xba0c01e4;         (* arm_ADCS X4 X15 X12 *)
  w 0xa94e33ef;         (* arm_LDP X15 X12 SP (Immediate_Offset (iword (&224))) *)
  w 0x9a020108;         (* arm_ADC X8 X8 X2 *)
  w 0xab0e01cd;         (* arm_ADDS X13 X14 X14 *)
  w 0x9bca7cae;         (* arm_UMULH X14 X5 X10 *)
  w 0xba0b0162;         (* arm_ADCS X2 X11 X11 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba010021;         (* arm_ADCS X1 X1 X1 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0xba08010b;         (* arm_ADCS X11 X8 X8 *)
  w 0x9a1f03e8;         (* arm_ADC X8 XZR XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9b0a7cb0;         (* arm_MUL X16 X5 X10 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0xba140021;         (* arm_ADCS X1 X1 X20 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xd3607da9;         (* arm_LSL X9 X13 32 *)
  w 0x8b0d0129;         (* arm_ADD X9 X9 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x4e183f8d;         (* arm_UMOV X13 Q28 1 8 *)
  w 0xba0c016f;         (* arm_ADCS X15 X11 X12 *)
  w 0xd360fd27;         (* arm_LSR X7 X9 32 *)
  w 0x9a1f010b;         (* arm_ADC X11 X8 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0xda1f0131;         (* arm_SBC X17 X9 XZR *)
  w 0x93c78227;         (* arm_EXTR X7 X17 X7 32 *)
  w 0xd360fe31;         (* arm_LSR X17 X17 32 *)
  w 0xab090231;         (* arm_ADDS X17 X17 X9 *)
  w 0x9a1f03ec;         (* arm_ADC X12 XZR XZR *)
  w 0xeb070048;         (* arm_SUBS X8 X2 X7 *)
  w 0xfa110071;         (* arm_SBCS X17 X3 X17 *)
  w 0xd3607d07;         (* arm_LSL X7 X8 32 *)
  w 0xfa0c0022;         (* arm_SBCS X2 X1 X12 *)
  w 0x8b0800e3;         (* arm_ADD X3 X7 X8 *)
  w 0xfa1f008c;         (* arm_SBCS X12 X4 XZR *)
  w 0xd360fc61;         (* arm_LSR X1 X3 32 *)
  w 0xfa1f01e7;         (* arm_SBCS X7 X15 XZR *)
  w 0xda1f012f;         (* arm_SBC X15 X9 XZR *)
  w 0xeb030021;         (* arm_SUBS X1 X1 X3 *)
  w 0xda1f0064;         (* arm_SBC X4 X3 XZR *)
  w 0xd360fc89;         (* arm_LSR X9 X4 32 *)
  w 0x93c18088;         (* arm_EXTR X8 X4 X1 32 *)
  w 0xab030129;         (* arm_ADDS X9 X9 X3 *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb080221;         (* arm_SUBS X1 X17 X8 *)
  w 0xd3607c31;         (* arm_LSL X17 X1 32 *)
  w 0xfa090048;         (* arm_SBCS X8 X2 X9 *)
  w 0xfa040189;         (* arm_SBCS X9 X12 X4 *)
  w 0x8b010231;         (* arm_ADD X17 X17 X1 *)
  w 0x4e183e41;         (* arm_UMOV X1 Q18 1 8 *)
  w 0xd360fe22;         (* arm_LSR X2 X17 32 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x4e083e4c;         (* arm_UMOV X12 Q18 0 8 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0063;         (* arm_SBC X3 X3 XZR *)
  w 0xeb110044;         (* arm_SUBS X4 X2 X17 *)
  w 0xda1f0222;         (* arm_SBC X2 X17 XZR *)
  w 0xab0c01ac;         (* arm_ADDS X12 X13 X12 *)
  w 0xba010210;         (* arm_ADCS X16 X16 X1 *)
  w 0xd360fc4d;         (* arm_LSR X13 X2 32 *)
  w 0x93c48041;         (* arm_EXTR X1 X2 X4 32 *)
  w 0x9a1f01c2;         (* arm_ADC X2 X14 XZR *)
  w 0xab1101a4;         (* arm_ADDS X4 X13 X17 *)
  w 0x9b067ccd;         (* arm_MUL X13 X6 X6 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb010101;         (* arm_SUBS X1 X8 X1 *)
  w 0xfa040124;         (* arm_SBCS X4 X9 X4 *)
  w 0x4e083f89;         (* arm_UMOV X9 Q28 0 8 *)
  w 0xfa0e00e7;         (* arm_SBCS X7 X7 X14 *)
  w 0xfa1f01e8;         (* arm_SBCS X8 X15 XZR *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xda1f022e;         (* arm_SBC X14 X17 XZR *)
  w 0xab090131;         (* arm_ADDS X17 X9 X9 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x4e083e6f;         (* arm_UMOV X15 Q19 0 8 *)
  w 0xba100209;         (* arm_ADCS X9 X16 X16 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba020050;         (* arm_ADCS X16 X2 X2 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xab08016b;         (* arm_ADDS X11 X11 X8 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xba1f03e8;         (* arm_ADCS X8 XZR XZR *)
  w 0xab0d002d;         (* arm_ADDS X13 X1 X13 *)
  w 0x4e183e61;         (* arm_UMOV X1 Q19 1 8 *)
  w 0xba060086;         (* arm_ADCS X6 X4 X6 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xba0f00ef;         (* arm_ADCS X15 X7 X15 *)
  w 0xba050167;         (* arm_ADCS X7 X11 X5 *)
  w 0xba010061;         (* arm_ADCS X1 X3 X1 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0x9a1f010b;         (* arm_ADC X11 X8 XZR *)
  w 0xab1100c6;         (* arm_ADDS X6 X6 X17 *)
  w 0xba0c01e8;         (* arm_ADCS X8 X15 X12 *)
  w 0xba0900e3;         (* arm_ADCS X3 X7 X9 *)
  w 0xba10002f;         (* arm_ADCS X15 X1 X16 *)
  w 0xb26083f0;         (* arm_MOV X16 (rvalue (word 18446744069414584321)) *)
  w 0xba0201ce;         (* arm_ADCS X14 X14 X2 *)
  w 0xd2800022;         (* arm_MOV X2 (rvalue (word 1)) *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab1001bf;         (* arm_CMN X13 X16 *)
  w 0xba0400df;         (* arm_ADCS XZR X6 X4 *)
  w 0xba02011f;         (* arm_ADCS XZR X8 X2 *)
  w 0xba1f007f;         (* arm_ADCS XZR X3 XZR *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f01df;         (* arm_ADCS XZR X14 XZR *)
  w 0x9a1f0221;         (* arm_ADC X1 X17 XZR *)
  w 0xcb0103e9;         (* arm_NEG X9 X1 *)
  w 0x8a090201;         (* arm_AND X1 X16 X9 *)
  w 0xab0101b3;         (* arm_ADDS X19 X13 X1 *)
  w 0x8a09008d;         (* arm_AND X13 X4 X9 *)
  w 0xba0d00d4;         (* arm_ADCS X20 X6 X13 *)
  w 0x8a090041;         (* arm_AND X1 X2 X9 *)
  w 0xba010107;         (* arm_ADCS X7 X8 X1 *)
  w 0xba1f006b;         (* arm_ADCS X11 X3 XZR *)
  w 0xba1f01e2;         (* arm_ADCS X2 X15 XZR *)
  w 0xa90d2fe7;         (* arm_STP X7 X11 SP (Immediate_Offset (iword (&208))) *)
  w 0x9a1f01d1;         (* arm_ADC X17 X14 XZR *)
  w 0xa90e47e2;         (* arm_STP X2 X17 SP (Immediate_Offset (iword (&224))) *)
  w 0xa95207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&288))) *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0xeb0000c6;         (* arm_SUBS X6 X6 X0 *)
  w 0xb2607fe7;         (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  w 0xfa0100e7;         (* arm_SBCS X7 X7 X1 *)
  w 0xa95307e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&304))) *)
  w 0x92800028;         (* arm_MOVN X8 (word 1) 0 *)
  w 0xfa000108;         (* arm_SBCS X8 X8 X0 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0101a9;         (* arm_SBCS X9 X13 X1 *)
  w 0xa95407e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&320))) *)
  w 0xfa0001aa;         (* arm_SBCS X10 X13 X0 *)
  w 0xda0101ab;         (* arm_SBC X11 X13 X1 *)
  w 0xd280012c;         (* arm_MOV X12 (rvalue (word 9)) *)
  w 0x9b067d80;         (* arm_MUL X0 X12 X6 *)
  w 0x9b077d81;         (* arm_MUL X1 X12 X7 *)
  w 0x9b087d82;         (* arm_MUL X2 X12 X8 *)
  w 0x9b097d83;         (* arm_MUL X3 X12 X9 *)
  w 0x9b0a7d84;         (* arm_MUL X4 X12 X10 *)
  w 0x9b0b7d85;         (* arm_MUL X5 X12 X11 *)
  w 0x9bc67d86;         (* arm_UMULH X6 X12 X6 *)
  w 0x9bc77d87;         (* arm_UMULH X7 X12 X7 *)
  w 0x9bc87d88;         (* arm_UMULH X8 X12 X8 *)
  w 0x9bc97d89;         (* arm_UMULH X9 X12 X9 *)
  w 0x9bca7d8a;         (* arm_UMULH X10 X12 X10 *)
  w 0x9bcb7d8c;         (* arm_UMULH X12 X12 X11 *)
  w 0xab060021;         (* arm_ADDS X1 X1 X6 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xd2800026;         (* arm_MOV X6 (rvalue (word 1)) *)
  w 0x9a060186;         (* arm_ADC X6 X12 X6 *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&176))) *)
  w 0xd280018e;         (* arm_MOV X14 (rvalue (word 12)) *)
  w 0x9b087dcf;         (* arm_MUL X15 X14 X8 *)
  w 0x9bc87dc8;         (* arm_UMULH X8 X14 X8 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0x9b097dcf;         (* arm_MUL X15 X14 X9 *)
  w 0x9bc97dc9;         (* arm_UMULH X9 X14 X9 *)
  w 0xba0f0021;         (* arm_ADCS X1 X1 X15 *)
  w 0x9b0a7dcf;         (* arm_MUL X15 X14 X10 *)
  w 0x9bca7dca;         (* arm_UMULH X10 X14 X10 *)
  w 0xba0f0042;         (* arm_ADCS X2 X2 X15 *)
  w 0x9b0b7dcf;         (* arm_MUL X15 X14 X11 *)
  w 0x9bcb7dcb;         (* arm_UMULH X11 X14 X11 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9b0c7dcf;         (* arm_MUL X15 X14 X12 *)
  w 0x9bcc7dcc;         (* arm_UMULH X12 X14 X12 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x9b0d7dcf;         (* arm_MUL X15 X14 X13 *)
  w 0x9bcd7dcd;         (* arm_UMULH X13 X14 X13 *)
  w 0xba0f00a5;         (* arm_ADCS X5 X5 X15 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xab080021;         (* arm_ADDS X1 X1 X8 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba0a0063;         (* arm_ADCS X3 X3 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0xba0c00a5;         (* arm_ADCS X5 X5 X12 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xd3607cc7;         (* arm_LSL X7 X6 32 *)
  w 0xeb0700c8;         (* arm_SUBS X8 X6 X7 *)
  w 0xda1f00e7;         (* arm_SBC X7 X7 XZR *)
  w 0xab080000;         (* arm_ADDS X0 X0 X8 *)
  w 0xba070021;         (* arm_ADCS X1 X1 X7 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0x8a0600e7;         (* arm_AND X7 X7 X6 *)
  w 0xab070000;         (* arm_ADDS X0 X0 X7 *)
  w 0xca0600e7;         (* arm_EOR X7 X7 X6 *)
  w 0xba070021;         (* arm_ADCS X1 X1 X7 *)
  w 0x92800027;         (* arm_MOVN X7 (word 1) 0 *)
  w 0x8a0600e7;         (* arm_AND X7 X7 X6 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba060063;         (* arm_ADCS X3 X3 X6 *)
  w 0xba060084;         (* arm_ADCS X4 X4 X6 *)
  w 0x9a0600a5;         (* arm_ADC X5 X5 X6 *)
  w 0xa91207e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9130fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&304))) *)
  w 0xa91417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&320))) *)
  w 0x910003e2;         (* arm_ADD X2 SP (rvalue (word 0)) *)
  w 0xa9400c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&0))) *)
  w 0xeb040265;         (* arm_SUBS X5 X19 X4 *)
  w 0xfa030286;         (* arm_SBCS X6 X20 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9410c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9420c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0x3dc00fe1;         (* arm_LDR Q1 SP (Immediate_Offset (word 48)) *)
  w 0xa9430be9;         (* arm_LDP X9 X2 SP (Immediate_Offset (iword (&48))) *)
  w 0x3dc00fe0;         (* arm_LDR Q0 SP (Immediate_Offset (word 48)) *)
  w 0xa9441be4;         (* arm_LDP X4 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0x4ea00835;         (* arm_REV64_VEC Q21 Q1 32 *)
  w 0x4e81583c;         (* arm_UZP2 Q28 Q1 Q1 32 *)
  w 0x9bc27d27;         (* arm_UMULH X7 X9 X2 *)
  w 0x0ea12831;         (* arm_XTN Q17 Q1 32 *)
  w 0x4ea09ebb;         (* arm_MUL_VEC Q27 Q21 Q0 32 128 *)
  w 0x3dc017f4;         (* arm_LDR Q20 SP (Immediate_Offset (word 80)) *)
  w 0x0ea1281e;         (* arm_XTN Q30 Q0 32 *)
  w 0x3dc017e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 80)) *)
  w 0x4e80581f;         (* arm_UZP2 Q31 Q0 Q0 32 *)
  w 0xa9452be5;         (* arm_LDP X5 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x9bc47d28;         (* arm_UMULH X8 X9 X4 *)
  w 0x6ea02b63;         (* arm_UADDLP Q3 Q27 32 *)
  w 0x2eb1c3d0;         (* arm_UMULL_VEC Q16 Q30 Q17 32 *)
  w 0x9b047d30;         (* arm_MUL X16 X9 X4 *)
  w 0x2ebcc3db;         (* arm_UMULL_VEC Q27 Q30 Q28 32 *)
  w 0x0f208680;         (* arm_SHRN Q0 Q20 32 32 *)
  w 0x0ea12a87;         (* arm_XTN Q7 Q20 32 *)
  w 0x4f605474;         (* arm_SHL_VEC Q20 Q3 32 64 128 *)
  w 0x2ebcc3e3;         (* arm_UMULL_VEC Q3 Q31 Q28 32 *)
  w 0x9b047c43;         (* arm_MUL X3 X2 X4 *)
  w 0x2eb183d4;         (* arm_UMLAL_VEC Q20 Q30 Q17 32 *)
  w 0x2ea0c0f6;         (* arm_UMULL_VEC Q22 Q7 Q0 32 *)
  w 0x6f60161b;         (* arm_USRA_VEC Q27 Q16 32 64 128 *)
  w 0x9bc47c4b;         (* arm_UMULH X11 X2 X4 *)
  w 0x6f00e5f5;         (* arm_MOVI Q21 (word 4294967295) *)
  w 0x4e81583c;         (* arm_UZP2 Q28 Q1 Q1 32 *)
  w 0xab07020f;         (* arm_ADDS X15 X16 X7 *)
  w 0x4e351f65;         (* arm_AND_VEC Q5 Q27 Q21 128 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x6f601763;         (* arm_USRA_VEC Q3 Q27 32 64 128 *)
  w 0x4e080cdd;         (* arm_DUP_GEN Q29 X6 64 128 *)
  w 0xba1f0170;         (* arm_ADCS X16 X11 XZR *)
  w 0x4e083e8e;         (* arm_UMOV X14 Q20 0 8 *)
  w 0x2eb183e5;         (* arm_UMLAL_VEC Q5 Q31 Q17 32 *)
  w 0x9b027d28;         (* arm_MUL X8 X9 X2 *)
  w 0x4e183e87;         (* arm_UMOV X7 Q20 1 8 *)
  w 0x4f6156d3;         (* arm_SHL_VEC Q19 Q22 33 64 128 *)
  w 0x0ea12bb9;         (* arm_XTN Q25 Q29 32 *)
  w 0x4ea0083f;         (* arm_REV64_VEC Q31 Q1 32 *)
  w 0xd3607dcd;         (* arm_LSL X13 X14 32 *)
  w 0x4e9d5ba6;         (* arm_UZP2 Q6 Q29 Q29 32 *)
  w 0x2ea780f3;         (* arm_UMLAL_VEC Q19 Q7 Q7 32 *)
  w 0x6f6014a3;         (* arm_USRA_VEC Q3 Q5 32 64 128 *)
  w 0xab080101;         (* arm_ADDS X1 X8 X8 *)
  w 0x9bc47c88;         (* arm_UMULH X8 X4 X4 *)
  w 0x8b0e01ac;         (* arm_ADD X12 X13 X14 *)
  w 0x4ebd9ff1;         (* arm_MUL_VEC Q17 Q31 Q29 32 128 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0xba0f01ee;         (* arm_ADCS X14 X15 X15 *)
  w 0xd360fd8d;         (* arm_LSR X13 X12 32 *)
  w 0xba03006f;         (* arm_ADCS X15 X3 X3 *)
  w 0x2ebcc33f;         (* arm_UMULL_VEC Q31 Q25 Q28 32 *)
  w 0xba10020b;         (* arm_ADCS X11 X16 X16 *)
  w 0x2ea4c335;         (* arm_UMULL_VEC Q21 Q25 Q4 32 *)
  w 0x4e083c71;         (* arm_UMOV X17 Q3 0 8 *)
  w 0x2ebcc0d2;         (* arm_UMULL_VEC Q18 Q6 Q28 32 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0x6ea02a30;         (* arm_UADDLP Q16 Q17 32 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xeb0c01ad;         (* arm_SUBS X13 X13 X12 *)
  w 0x6f6016bf;         (* arm_USRA_VEC Q31 Q21 32 64 128 *)
  w 0xda1f0188;         (* arm_SBC X8 X12 XZR *)
  w 0xab010231;         (* arm_ADDS X17 X17 X1 *)
  w 0x9b047c81;         (* arm_MUL X1 X4 X4 *)
  w 0x4f60561c;         (* arm_SHL_VEC Q28 Q16 32 64 128 *)
  w 0x4e183c63;         (* arm_UMOV X3 Q3 1 8 *)
  w 0xba0e00ee;         (* arm_ADCS X14 X7 X14 *)
  w 0x93cd8107;         (* arm_EXTR X7 X8 X13 32 *)
  w 0xba0f006d;         (* arm_ADCS X13 X3 X15 *)
  w 0x4e211fe3;         (* arm_AND_VEC Q3 Q31 Q1 128 *)
  w 0xba0b002b;         (* arm_ADCS X11 X1 X11 *)
  w 0xd360fd01;         (* arm_LSR X1 X8 32 *)
  w 0x2ea480c3;         (* arm_UMLAL_VEC Q3 Q6 Q4 32 *)
  w 0x6f6017f2;         (* arm_USRA_VEC Q18 Q31 32 64 128 *)
  w 0x9a1f0203;         (* arm_ADC X3 X16 XZR *)
  w 0xab0c0021;         (* arm_ADDS X1 X1 X12 *)
  w 0x2ea4833c;         (* arm_UMLAL_VEC Q28 Q25 Q4 32 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xeb07022f;         (* arm_SUBS X15 X17 X7 *)
  w 0xfa0101c7;         (* arm_SBCS X7 X14 X1 *)
  w 0xd3607de1;         (* arm_LSL X1 X15 32 *)
  w 0xfa1001b0;         (* arm_SBCS X16 X13 X16 *)
  w 0x8b0f0028;         (* arm_ADD X8 X1 X15 *)
  w 0x6f601472;         (* arm_USRA_VEC Q18 Q3 32 64 128 *)
  w 0xfa1f016e;         (* arm_SBCS X14 X11 XZR *)
  w 0xd360fd01;         (* arm_LSR X1 X8 32 *)
  w 0xfa1f0071;         (* arm_SBCS X17 X3 XZR *)
  w 0xda1f018b;         (* arm_SBC X11 X12 XZR *)
  w 0xeb08002d;         (* arm_SUBS X13 X1 X8 *)
  w 0x9bca7c8c;         (* arm_UMULH X12 X4 X10 *)
  w 0xda1f0101;         (* arm_SBC X1 X8 XZR *)
  w 0x93cd802d;         (* arm_EXTR X13 X1 X13 32 *)
  w 0xd360fc21;         (* arm_LSR X1 X1 32 *)
  w 0xab08002f;         (* arm_ADDS X15 X1 X8 *)
  w 0x9a1f03e1;         (* arm_ADC X1 XZR XZR *)
  w 0xeb0d00e7;         (* arm_SUBS X7 X7 X13 *)
  w 0xfa0f020d;         (* arm_SBCS X13 X16 X15 *)
  w 0xd3607ce3;         (* arm_LSL X3 X7 32 *)
  w 0x9bc57c50;         (* arm_UMULH X16 X2 X5 *)
  w 0xfa0101cf;         (* arm_SBCS X15 X14 X1 *)
  w 0x8b070067;         (* arm_ADD X7 X3 X7 *)
  w 0xfa1f0223;         (* arm_SBCS X3 X17 XZR *)
  w 0xd360fce1;         (* arm_LSR X1 X7 32 *)
  w 0xfa1f016e;         (* arm_SBCS X14 X11 XZR *)
  w 0xda1f010b;         (* arm_SBC X11 X8 XZR *)
  w 0xeb070028;         (* arm_SUBS X8 X1 X7 *)
  w 0xda1f00e1;         (* arm_SBC X1 X7 XZR *)
  w 0x93c88028;         (* arm_EXTR X8 X1 X8 32 *)
  w 0xd360fc21;         (* arm_LSR X1 X1 32 *)
  w 0xab070021;         (* arm_ADDS X1 X1 X7 *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x9bc67d28;         (* arm_UMULH X8 X9 X6 *)
  w 0xfa0101e1;         (* arm_SBCS X1 X15 X1 *)
  w 0xfa110073;         (* arm_SBCS X19 X3 X17 *)
  w 0xfa1f01d4;         (* arm_SBCS X20 X14 XZR *)
  w 0x9b057c51;         (* arm_MUL X17 X2 X5 *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xa90c07ed;         (* arm_STP X13 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xda1f00ee;         (* arm_SBC X14 X7 XZR *)
  w 0x9b0a7c87;         (* arm_MUL X7 X4 X10 *)
  w 0xeb020121;         (* arm_SUBS X1 X9 X2 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xa90e3beb;         (* arm_STP X11 X14 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b067d2e;         (* arm_MUL X14 X9 X6 *)
  w 0xab110111;         (* arm_ADDS X17 X8 X17 *)
  w 0xba070207;         (* arm_ADCS X7 X16 X7 *)
  w 0x9a1f018d;         (* arm_ADC X13 X12 XZR *)
  w 0xeb0600ac;         (* arm_SUBS X12 X5 X6 *)
  w 0xda8c2583;         (* arm_CNEG X3 X12 Condition_CC *)
  w 0xda8f21f0;         (* arm_CINV X16 X15 Condition_CC *)
  w 0x9b037c28;         (* arm_MUL X8 X1 X3 *)
  w 0x9bc37c21;         (* arm_UMULH X1 X1 X3 *)
  w 0xca10010c;         (* arm_EOR X12 X8 X16 *)
  w 0xab0e022b;         (* arm_ADDS X11 X17 X14 *)
  w 0xba1100e3;         (* arm_ADCS X3 X7 X17 *)
  w 0xba0701af;         (* arm_ADCS X15 X13 X7 *)
  w 0x9a1f01a8;         (* arm_ADC X8 X13 XZR *)
  w 0xab0e0063;         (* arm_ADDS X3 X3 X14 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0xba070111;         (* arm_ADCS X17 X8 X7 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xeb040129;         (* arm_SUBS X9 X9 X4 *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0xda892529;         (* arm_CNEG X9 X9 Condition_CC *)
  w 0xeb040044;         (* arm_SUBS X4 X2 X4 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xeb060142;         (* arm_SUBS X2 X10 X6 *)
  w 0xda882108;         (* arm_CINV X8 X8 Condition_CC *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xba0c016b;         (* arm_ADCS X11 X11 X12 *)
  w 0x9b027d2c;         (* arm_MUL X12 X9 X2 *)
  w 0xba010063;         (* arm_ADCS X3 X3 X1 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x9bc27d29;         (* arm_UMULH X9 X9 X2 *)
  w 0xba100231;         (* arm_ADCS X17 X17 X16 *)
  w 0x9a1001ad;         (* arm_ADC X13 X13 X16 *)
  w 0xeb050141;         (* arm_SUBS X1 X10 X5 *)
  w 0xda8720e2;         (* arm_CINV X2 X7 Condition_CC *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xca080129;         (* arm_EOR X9 X9 X8 *)
  w 0xb100051f;         (* arm_CMN X8 (rvalue (word 1)) *)
  w 0xca080187;         (* arm_EOR X7 X12 X8 *)
  w 0x9b017c8c;         (* arm_MUL X12 X4 X1 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0xba0901e7;         (* arm_ADCS X7 X15 X9 *)
  w 0xba08022f;         (* arm_ADCS X15 X17 X8 *)
  w 0x9bc17c84;         (* arm_UMULH X4 X4 X1 *)
  w 0x9a0801a8;         (* arm_ADC X8 X13 X8 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xca020181;         (* arm_EOR X1 X12 X2 *)
  w 0xba0100e1;         (* arm_ADCS X1 X7 X1 *)
  w 0xa94c43e7;         (* arm_LDP X7 X16 SP (Immediate_Offset (iword (&192))) *)
  w 0xca02008c;         (* arm_EOR X12 X4 X2 *)
  w 0xba0c01e4;         (* arm_ADCS X4 X15 X12 *)
  w 0xa94e33ef;         (* arm_LDP X15 X12 SP (Immediate_Offset (iword (&224))) *)
  w 0x9a020108;         (* arm_ADC X8 X8 X2 *)
  w 0xab0e01cd;         (* arm_ADDS X13 X14 X14 *)
  w 0x9bca7cae;         (* arm_UMULH X14 X5 X10 *)
  w 0xba0b0162;         (* arm_ADCS X2 X11 X11 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba010021;         (* arm_ADCS X1 X1 X1 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0xba08010b;         (* arm_ADCS X11 X8 X8 *)
  w 0x9a1f03e8;         (* arm_ADC X8 XZR XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9b0a7cb0;         (* arm_MUL X16 X5 X10 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0xba140021;         (* arm_ADCS X1 X1 X20 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xd3607da9;         (* arm_LSL X9 X13 32 *)
  w 0x8b0d0129;         (* arm_ADD X9 X9 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x4e183f8d;         (* arm_UMOV X13 Q28 1 8 *)
  w 0xba0c016f;         (* arm_ADCS X15 X11 X12 *)
  w 0xd360fd27;         (* arm_LSR X7 X9 32 *)
  w 0x9a1f010b;         (* arm_ADC X11 X8 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0xda1f0131;         (* arm_SBC X17 X9 XZR *)
  w 0x93c78227;         (* arm_EXTR X7 X17 X7 32 *)
  w 0xd360fe31;         (* arm_LSR X17 X17 32 *)
  w 0xab090231;         (* arm_ADDS X17 X17 X9 *)
  w 0x9a1f03ec;         (* arm_ADC X12 XZR XZR *)
  w 0xeb070048;         (* arm_SUBS X8 X2 X7 *)
  w 0xfa110071;         (* arm_SBCS X17 X3 X17 *)
  w 0xd3607d07;         (* arm_LSL X7 X8 32 *)
  w 0xfa0c0022;         (* arm_SBCS X2 X1 X12 *)
  w 0x8b0800e3;         (* arm_ADD X3 X7 X8 *)
  w 0xfa1f008c;         (* arm_SBCS X12 X4 XZR *)
  w 0xd360fc61;         (* arm_LSR X1 X3 32 *)
  w 0xfa1f01e7;         (* arm_SBCS X7 X15 XZR *)
  w 0xda1f012f;         (* arm_SBC X15 X9 XZR *)
  w 0xeb030021;         (* arm_SUBS X1 X1 X3 *)
  w 0xda1f0064;         (* arm_SBC X4 X3 XZR *)
  w 0xd360fc89;         (* arm_LSR X9 X4 32 *)
  w 0x93c18088;         (* arm_EXTR X8 X4 X1 32 *)
  w 0xab030129;         (* arm_ADDS X9 X9 X3 *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb080221;         (* arm_SUBS X1 X17 X8 *)
  w 0xd3607c31;         (* arm_LSL X17 X1 32 *)
  w 0xfa090048;         (* arm_SBCS X8 X2 X9 *)
  w 0xfa040189;         (* arm_SBCS X9 X12 X4 *)
  w 0x8b010231;         (* arm_ADD X17 X17 X1 *)
  w 0x4e183e41;         (* arm_UMOV X1 Q18 1 8 *)
  w 0xd360fe22;         (* arm_LSR X2 X17 32 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x4e083e4c;         (* arm_UMOV X12 Q18 0 8 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0063;         (* arm_SBC X3 X3 XZR *)
  w 0xeb110044;         (* arm_SUBS X4 X2 X17 *)
  w 0xda1f0222;         (* arm_SBC X2 X17 XZR *)
  w 0xab0c01ac;         (* arm_ADDS X12 X13 X12 *)
  w 0xba010210;         (* arm_ADCS X16 X16 X1 *)
  w 0xd360fc4d;         (* arm_LSR X13 X2 32 *)
  w 0x93c48041;         (* arm_EXTR X1 X2 X4 32 *)
  w 0x9a1f01c2;         (* arm_ADC X2 X14 XZR *)
  w 0xab1101a4;         (* arm_ADDS X4 X13 X17 *)
  w 0x9b067ccd;         (* arm_MUL X13 X6 X6 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb010101;         (* arm_SUBS X1 X8 X1 *)
  w 0xfa040124;         (* arm_SBCS X4 X9 X4 *)
  w 0x4e083f89;         (* arm_UMOV X9 Q28 0 8 *)
  w 0xfa0e00e7;         (* arm_SBCS X7 X7 X14 *)
  w 0xfa1f01e8;         (* arm_SBCS X8 X15 XZR *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xda1f022e;         (* arm_SBC X14 X17 XZR *)
  w 0xab090131;         (* arm_ADDS X17 X9 X9 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x4e083e6f;         (* arm_UMOV X15 Q19 0 8 *)
  w 0xba100209;         (* arm_ADCS X9 X16 X16 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba020050;         (* arm_ADCS X16 X2 X2 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xab08016b;         (* arm_ADDS X11 X11 X8 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xba1f03e8;         (* arm_ADCS X8 XZR XZR *)
  w 0xab0d002d;         (* arm_ADDS X13 X1 X13 *)
  w 0x4e183e61;         (* arm_UMOV X1 Q19 1 8 *)
  w 0xba060086;         (* arm_ADCS X6 X4 X6 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xba0f00ef;         (* arm_ADCS X15 X7 X15 *)
  w 0xba050167;         (* arm_ADCS X7 X11 X5 *)
  w 0xba010061;         (* arm_ADCS X1 X3 X1 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0x9a1f010b;         (* arm_ADC X11 X8 XZR *)
  w 0xab1100c6;         (* arm_ADDS X6 X6 X17 *)
  w 0xba0c01e8;         (* arm_ADCS X8 X15 X12 *)
  w 0xba0900e3;         (* arm_ADCS X3 X7 X9 *)
  w 0xba10002f;         (* arm_ADCS X15 X1 X16 *)
  w 0xb26083f0;         (* arm_MOV X16 (rvalue (word 18446744069414584321)) *)
  w 0xba0201ce;         (* arm_ADCS X14 X14 X2 *)
  w 0xd2800022;         (* arm_MOV X2 (rvalue (word 1)) *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab1001bf;         (* arm_CMN X13 X16 *)
  w 0xba0400df;         (* arm_ADCS XZR X6 X4 *)
  w 0xba02011f;         (* arm_ADCS XZR X8 X2 *)
  w 0xba1f007f;         (* arm_ADCS XZR X3 XZR *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f01df;         (* arm_ADCS XZR X14 XZR *)
  w 0x9a1f0221;         (* arm_ADC X1 X17 XZR *)
  w 0xcb0103e9;         (* arm_NEG X9 X1 *)
  w 0x8a090201;         (* arm_AND X1 X16 X9 *)
  w 0xab0101ab;         (* arm_ADDS X11 X13 X1 *)
  w 0x8a09008d;         (* arm_AND X13 X4 X9 *)
  w 0xba0d00c5;         (* arm_ADCS X5 X6 X13 *)
  w 0x8a090041;         (* arm_AND X1 X2 X9 *)
  w 0xba010107;         (* arm_ADCS X7 X8 X1 *)
  w 0xa90c17eb;         (* arm_STP X11 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xba1f006b;         (* arm_ADCS X11 X3 XZR *)
  w 0xba1f01e2;         (* arm_ADCS X2 X15 XZR *)
  w 0xa90d2fe7;         (* arm_STP X7 X11 SP (Immediate_Offset (iword (&208))) *)
  w 0x9a1f01d1;         (* arm_ADC X17 X14 XZR *)
  w 0xa90e47e2;         (* arm_STP X2 X17 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9430fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95023e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9512be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9061b25;         (* arm_STP X5 X6 X25 (Immediate_Offset (iword (&96))) *)
  w 0xa9072327;         (* arm_STP X7 X8 X25 (Immediate_Offset (iword (&112))) *)
  w 0xa9082b29;         (* arm_STP X9 X10 X25 (Immediate_Offset (iword (&128))) *)
  w 0x3dc04be3;         (* arm_LDR Q3 SP (Immediate_Offset (word 288)) *)
  w 0x3dc01bf9;         (* arm_LDR Q25 SP (Immediate_Offset (word 96)) *)
  w 0xa9465fed;         (* arm_LDP X13 X23 SP (Immediate_Offset (iword (&96))) *)
  w 0xa95257e3;         (* arm_LDP X3 X21 SP (Immediate_Offset (iword (&288))) *)
  w 0x4ea00b37;         (* arm_REV64_VEC Q23 Q25 32 *)
  w 0x4e831b31;         (* arm_UZP1 Q17 Q25 Q3 32 *)
  w 0x9bcd7c6f;         (* arm_UMULH X15 X3 X13 *)
  w 0x4ea39ee6;         (* arm_MUL_VEC Q6 Q23 Q3 32 128 *)
  w 0x4e831863;         (* arm_UZP1 Q3 Q3 Q3 32 *)
  w 0x3dc023fb;         (* arm_LDR Q27 SP (Immediate_Offset (word 128)) *)
  w 0xa95363e8;         (* arm_LDP X8 X24 SP (Immediate_Offset (iword (&304))) *)
  w 0xeb150066;         (* arm_SUBS X6 X3 X21 *)
  w 0x3dc053e0;         (* arm_LDR Q0 SP (Immediate_Offset (word 320)) *)
  w 0x6f00e5f7;         (* arm_MOVI Q23 (word 4294967295) *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0x9bd77eb3;         (* arm_UMULH X19 X21 X23 *)
  w 0x4ea00b64;         (* arm_REV64_VEC Q4 Q27 32 *)
  w 0x4e9b5b79;         (* arm_UZP2 Q25 Q27 Q27 32 *)
  w 0xda8624c4;         (* arm_CNEG X4 X6 Condition_CC *)
  w 0xeb0d02e7;         (* arm_SUBS X7 X23 X13 *)
  w 0x0ea12816;         (* arm_XTN Q22 Q0 32 *)
  w 0x0ea12b78;         (* arm_XTN Q24 Q27 32 *)
  w 0xda8724f4;         (* arm_CNEG X20 X7 Condition_CC *)
  w 0xa9473be6;         (* arm_LDP X6 X14 SP (Immediate_Offset (iword (&112))) *)
  w 0x4ea09c9b;         (* arm_MUL_VEC Q27 Q4 Q0 32 128 *)
  w 0x6ea028d4;         (* arm_UADDLP Q20 Q6 32 *)
  w 0xda8a2145;         (* arm_CINV X5 X10 Condition_CC *)
  w 0x9b147c90;         (* arm_MUL X16 X4 X20 *)
  w 0x4e805806;         (* arm_UZP2 Q6 Q0 Q0 32 *)
  w 0x2eb9c2d5;         (* arm_UMULL_VEC Q21 Q22 Q25 32 *)
  w 0x4f605680;         (* arm_SHL_VEC Q0 Q20 32 64 128 *)
  w 0x2eb18060;         (* arm_UMLAL_VEC Q0 Q3 Q17 32 *)
  w 0x9b067d16;         (* arm_MUL X22 X8 X6 *)
  w 0x2eb9c0c1;         (* arm_UMULL_VEC Q1 Q6 Q25 32 *)
  w 0xeb08006c;         (* arm_SUBS X12 X3 X8 *)
  w 0x2eb8c2d4;         (* arm_UMULL_VEC Q20 Q22 Q24 32 *)
  w 0xda8c2591;         (* arm_CNEG X17 X12 Condition_CC *)
  w 0x9bc67d09;         (* arm_UMULH X9 X8 X6 *)
  w 0x4e183c0c;         (* arm_UMOV X12 Q0 1 8 *)
  w 0xca05020b;         (* arm_EOR X11 X16 X5 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0x6f601695;         (* arm_USRA_VEC Q21 Q20 32 64 128 *)
  w 0xab0c01ef;         (* arm_ADDS X15 X15 X12 *)
  w 0xba16026c;         (* arm_ADCS X12 X19 X22 *)
  w 0x9bd47c94;         (* arm_UMULH X20 X4 X20 *)
  w 0x9a1f0133;         (* arm_ADC X19 X9 XZR *)
  w 0x6f6016a1;         (* arm_USRA_VEC Q1 Q21 32 64 128 *)
  w 0xab0701f6;         (* arm_ADDS X22 X15 X7 *)
  w 0x4e371eba;         (* arm_AND_VEC Q26 Q21 Q23 128 *)
  w 0xba0f0190;         (* arm_ADCS X16 X12 X15 *)
  w 0x6ea02b79;         (* arm_UADDLP Q25 Q27 32 *)
  w 0xba0c0269;         (* arm_ADCS X9 X19 X12 *)
  w 0x2eb880da;         (* arm_UMLAL_VEC Q26 Q6 Q24 32 *)
  w 0x9a1f0264;         (* arm_ADC X4 X19 XZR *)
  w 0xab070210;         (* arm_ADDS X16 X16 X7 *)
  w 0x4f60573b;         (* arm_SHL_VEC Q27 Q25 32 64 128 *)
  w 0xba0f0129;         (* arm_ADCS X9 X9 X15 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0xca05028c;         (* arm_EOR X12 X20 X5 *)
  w 0x9a1f026f;         (* arm_ADC X15 X19 XZR *)
  w 0xeb0d00d4;         (* arm_SUBS X20 X6 X13 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0xda8a214a;         (* arm_CINV X10 X10 Condition_CC *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x9b147e33;         (* arm_MUL X19 X17 X20 *)
  w 0xba0b02cb;         (* arm_ADCS X11 X22 X11 *)
  w 0xba0c020c;         (* arm_ADCS X12 X16 X12 *)
  w 0xba050129;         (* arm_ADCS X9 X9 X5 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xba050096;         (* arm_ADCS X22 X4 X5 *)
  w 0x9a0501e5;         (* arm_ADC X5 X15 X5 *)
  w 0xeb0802b0;         (* arm_SUBS X16 X21 X8 *)
  w 0xda902614;         (* arm_CNEG X20 X16 Condition_CC *)
  w 0xca0a0273;         (* arm_EOR X19 X19 X10 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb1700d0;         (* arm_SUBS X16 X6 X23 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2eb882db;         (* arm_UMLAL_VEC Q27 Q22 Q24 32 *)
  w 0x9b107e8f;         (* arm_MUL X15 X20 X16 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x6f601741;         (* arm_USRA_VEC Q1 Q26 32 64 128 *)
  w 0xba130193;         (* arm_ADCS X19 X12 X19 *)
  w 0xca0a0231;         (* arm_EOR X17 X17 X10 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba0a02d6;         (* arm_ADCS X22 X22 X10 *)
  w 0xd3607cec;         (* arm_LSL X12 X7 32 *)
  w 0x9bd07e94;         (* arm_UMULH X20 X20 X16 *)
  w 0xca0401f0;         (* arm_EOR X16 X15 X4 *)
  w 0xa94847ef;         (* arm_LDP X15 X17 SP (Immediate_Offset (iword (&128))) *)
  w 0x8b070182;         (* arm_ADD X2 X12 X7 *)
  w 0x9a0a00a7;         (* arm_ADC X7 X5 X10 *)
  w 0xa9542be5;         (* arm_LDP X5 X10 SP (Immediate_Offset (iword (&320))) *)
  w 0xd360fc41;         (* arm_LSR X1 X2 32 *)
  w 0xca04028c;         (* arm_EOR X12 X20 X4 *)
  w 0xeb020021;         (* arm_SUBS X1 X1 X2 *)
  w 0xda1f0054;         (* arm_SBC X20 X2 XZR *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x93c18281;         (* arm_EXTR X1 X20 X1 32 *)
  w 0xd360fe94;         (* arm_LSR X20 X20 32 *)
  w 0xba0c02d6;         (* arm_ADCS X22 X22 X12 *)
  w 0x9a0400f0;         (* arm_ADC X16 X7 X4 *)
  w 0xab02028c;         (* arm_ADDS X12 X20 X2 *)
  w 0x9bce7f07;         (* arm_UMULH X7 X24 X14 *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb010161;         (* arm_SUBS X1 X11 X1 *)
  w 0xfa0c0274;         (* arm_SBCS X20 X19 X12 *)
  w 0xfa04012c;         (* arm_SBCS X12 X9 X4 *)
  w 0xd3607c29;         (* arm_LSL X9 X1 32 *)
  w 0x8b010121;         (* arm_ADD X1 X9 X1 *)
  w 0xfa1f02c9;         (* arm_SBCS X9 X22 XZR *)
  w 0x9b0e7f16;         (* arm_MUL X22 X24 X14 *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xd360fc24;         (* arm_LSR X4 X1 32 *)
  w 0xda1f0053;         (* arm_SBC X19 X2 XZR *)
  w 0xeb010084;         (* arm_SUBS X4 X4 X1 *)
  w 0xda1f002b;         (* arm_SBC X11 X1 XZR *)
  w 0x93c48162;         (* arm_EXTR X2 X11 X4 32 *)
  w 0xd360fd64;         (* arm_LSR X4 X11 32 *)
  w 0xab010084;         (* arm_ADDS X4 X4 X1 *)
  w 0x9a1f03eb;         (* arm_ADC X11 XZR XZR *)
  w 0xeb020282;         (* arm_SUBS X2 X20 X2 *)
  w 0xfa040184;         (* arm_SBCS X4 X12 X4 *)
  w 0xfa0b0134;         (* arm_SBCS X20 X9 X11 *)
  w 0xd3607c4c;         (* arm_LSL X12 X2 32 *)
  w 0x8b020182;         (* arm_ADD X2 X12 X2 *)
  w 0xfa1f0209;         (* arm_SBCS X9 X16 XZR *)
  w 0xd360fc4b;         (* arm_LSR X11 X2 32 *)
  w 0xfa1f0273;         (* arm_SBCS X19 X19 XZR *)
  w 0xda1f0021;         (* arm_SBC X1 X1 XZR *)
  w 0xeb020170;         (* arm_SUBS X16 X11 X2 *)
  w 0xda1f004c;         (* arm_SBC X12 X2 XZR *)
  w 0x93d08190;         (* arm_EXTR X16 X12 X16 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0xab02018b;         (* arm_ADDS X11 X12 X2 *)
  w 0x9a1f03ec;         (* arm_ADC X12 XZR XZR *)
  w 0xeb10009a;         (* arm_SUBS X26 X4 X16 *)
  w 0x4e083f64;         (* arm_UMOV X4 Q27 0 8 *)
  w 0xfa0b029b;         (* arm_SBCS X27 X20 X11 *)
  w 0xfa0c0134;         (* arm_SBCS X20 X9 X12 *)
  w 0xfa1f026b;         (* arm_SBCS X11 X19 XZR *)
  w 0xfa1f0029;         (* arm_SBCS X9 X1 XZR *)
  w 0xa9102ff4;         (* arm_STP X20 X11 SP (Immediate_Offset (iword (&256))) *)
  w 0x4e083c21;         (* arm_UMOV X1 Q1 0 8 *)
  w 0xda1f0054;         (* arm_SBC X20 X2 XZR *)
  w 0xeb05030c;         (* arm_SUBS X12 X24 X5 *)
  w 0x4e183f6b;         (* arm_UMOV X11 Q27 1 8 *)
  w 0xda8c2590;         (* arm_CNEG X16 X12 Condition_CC *)
  w 0xda9f23e2;         (* arm_CSETM X2 Condition_CC *)
  w 0xeb0e01f3;         (* arm_SUBS X19 X15 X14 *)
  w 0x4e183c2c;         (* arm_UMOV X12 Q1 1 8 *)
  w 0xda822042;         (* arm_CINV X2 X2 Condition_CC *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0xa91153e9;         (* arm_STP X9 X20 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b137e09;         (* arm_MUL X9 X16 X19 *)
  w 0xab0400e4;         (* arm_ADDS X4 X7 X4 *)
  w 0xba0b002b;         (* arm_ADCS X11 X1 X11 *)
  w 0x9a1f0181;         (* arm_ADC X1 X12 XZR *)
  w 0xab160094;         (* arm_ADDS X20 X4 X22 *)
  w 0x9bd37e13;         (* arm_UMULH X19 X16 X19 *)
  w 0xba040167;         (* arm_ADCS X7 X11 X4 *)
  w 0xca020130;         (* arm_EOR X16 X9 X2 *)
  w 0xba0b0029;         (* arm_ADCS X9 X1 X11 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xab1600e7;         (* arm_ADDS X7 X7 X22 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba0b0189;         (* arm_ADCS X9 X12 X11 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xca020261;         (* arm_EOR X1 X19 X2 *)
  w 0xba10028b;         (* arm_ADCS X11 X20 X16 *)
  w 0xba0100f3;         (* arm_ADCS X19 X7 X1 *)
  w 0xba020081;         (* arm_ADCS X1 X4 X2 *)
  w 0xba020134;         (* arm_ADCS X20 X9 X2 *)
  w 0x9a020182;         (* arm_ADC X2 X12 X2 *)
  w 0xeb0a030c;         (* arm_SUBS X12 X24 X10 *)
  w 0xda8c2590;         (* arm_CNEG X16 X12 Condition_CC *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0xeb0e0229;         (* arm_SUBS X9 X17 X14 *)
  w 0xda8c218c;         (* arm_CINV X12 X12 Condition_CC *)
  w 0xda892529;         (* arm_CNEG X9 X9 Condition_CC *)
  w 0xeb030303;         (* arm_SUBS X3 X24 X3 *)
  w 0xfa1500b5;         (* arm_SBCS X21 X5 X21 *)
  w 0x9b097e18;         (* arm_MUL X24 X16 X9 *)
  w 0xfa080144;         (* arm_SBCS X4 X10 X8 *)
  w 0xda1f03e8;         (* arm_NGC X8 XZR *)
  w 0xeb0a00aa;         (* arm_SUBS X10 X5 X10 *)
  w 0xca0c0305;         (* arm_EOR X5 X24 X12 *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xda8a2558;         (* arm_CNEG X24 X10 Condition_CC *)
  w 0xeb0f022a;         (* arm_SUBS X10 X17 X15 *)
  w 0xda8720e7;         (* arm_CINV X7 X7 Condition_CC *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0xeb0e01ae;         (* arm_SUBS X14 X13 X14 *)
  w 0xfa0f02ef;         (* arm_SBCS X15 X23 X15 *)
  w 0xca0802ad;         (* arm_EOR X13 X21 X8 *)
  w 0x9b0a7f17;         (* arm_MUL X23 X24 X10 *)
  w 0xfa1100d1;         (* arm_SBCS X17 X6 X17 *)
  w 0xca080066;         (* arm_EOR X6 X3 X8 *)
  w 0xda1f03f5;         (* arm_NGC X21 XZR *)
  w 0x9bc97e09;         (* arm_UMULH X9 X16 X9 *)
  w 0xb100051f;         (* arm_CMN X8 (rvalue (word 1)) *)
  w 0xca0702e3;         (* arm_EOR X3 X23 X7 *)
  w 0xba1f00d7;         (* arm_ADCS X23 X6 XZR *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0xca080090;         (* arm_EOR X16 X4 X8 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0xca150224;         (* arm_EOR X4 X17 X21 *)
  w 0x9bca7f11;         (* arm_UMULH X17 X24 X10 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1501d8;         (* arm_EOR X24 X14 X21 *)
  w 0xca1501e6;         (* arm_EOR X6 X15 X21 *)
  w 0xba1f030f;         (* arm_ADCS X15 X24 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0x9a1f0086;         (* arm_ADC X6 X4 XZR *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0xca0c0124;         (* arm_EOR X4 X9 X12 *)
  w 0xba050273;         (* arm_ADCS X19 X19 X5 *)
  w 0x9bcf7ee5;         (* arm_UMULH X5 X23 X15 *)
  w 0xba040021;         (* arm_ADCS X1 X1 X4 *)
  w 0xba0c028a;         (* arm_ADCS X10 X20 X12 *)
  w 0xca070224;         (* arm_EOR X4 X17 X7 *)
  w 0x9a0c0042;         (* arm_ADC X2 X2 X12 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0xba03002c;         (* arm_ADCS X12 X1 X3 *)
  w 0xa95063f1;         (* arm_LDP X17 X24 SP (Immediate_Offset (iword (&256))) *)
  w 0x9b067e01;         (* arm_MUL X1 X16 X6 *)
  w 0xba040143;         (* arm_ADCS X3 X10 X4 *)
  w 0x9a070042;         (* arm_ADC X2 X2 X7 *)
  w 0xa95113e7;         (* arm_LDP X7 X4 SP (Immediate_Offset (iword (&272))) *)
  w 0xab1a02d4;         (* arm_ADDS X20 X22 X26 *)
  w 0x9b0e7daa;         (* arm_MUL X10 X13 X14 *)
  w 0xba1b016b;         (* arm_ADCS X11 X11 X27 *)
  w 0xca150109;         (* arm_EOR X9 X8 X21 *)
  w 0xba11027a;         (* arm_ADCS X26 X19 X17 *)
  w 0xa90f2ff4;         (* arm_STP X20 X11 SP (Immediate_Offset (iword (&240))) *)
  w 0xba18019b;         (* arm_ADCS X27 X12 X24 *)
  w 0x9b0f7ee8;         (* arm_MUL X8 X23 X15 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0xba04004c;         (* arm_ADCS X12 X2 X4 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0xeb1002f5;         (* arm_SUBS X21 X23 X16 *)
  w 0x9bc67e02;         (* arm_UMULH X2 X16 X6 *)
  w 0xa91133e3;         (* arm_STP X3 X12 SP (Immediate_Offset (iword (&272))) *)
  w 0xda9526a3;         (* arm_CNEG X3 X21 Condition_CC *)
  w 0xda9f23f8;         (* arm_CSETM X24 Condition_CC *)
  w 0x9bce7dab;         (* arm_UMULH X11 X13 X14 *)
  w 0xeb1001b5;         (* arm_SUBS X21 X13 X16 *)
  w 0xca090107;         (* arm_EOR X7 X8 X9 *)
  w 0xda9526b1;         (* arm_CNEG X17 X21 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xeb0f00d5;         (* arm_SUBS X21 X6 X15 *)
  w 0xda9526b6;         (* arm_CNEG X22 X21 Condition_CC *)
  w 0xda982315;         (* arm_CINV X21 X24 Condition_CC *)
  w 0xeb0d02f4;         (* arm_SUBS X20 X23 X13 *)
  w 0x9bd67c6c;         (* arm_UMULH X12 X3 X22 *)
  w 0xda942697;         (* arm_CNEG X23 X20 Condition_CC *)
  w 0xda9f23f8;         (* arm_CSETM X24 Condition_CC *)
  w 0xeb0f01d4;         (* arm_SUBS X20 X14 X15 *)
  w 0xda982318;         (* arm_CINV X24 X24 Condition_CC *)
  w 0x9b167c76;         (* arm_MUL X22 X3 X22 *)
  w 0xda942683;         (* arm_CNEG X3 X20 Condition_CC *)
  w 0xeb0e00cd;         (* arm_SUBS X13 X6 X14 *)
  w 0xda8d25b4;         (* arm_CNEG X20 X13 Condition_CC *)
  w 0xda90220f;         (* arm_CINV X15 X16 Condition_CC *)
  w 0xab0a00ad;         (* arm_ADDS X13 X5 X10 *)
  w 0x9b037ee4;         (* arm_MUL X4 X23 X3 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f004e;         (* arm_ADC X14 X2 XZR *)
  w 0xab0801a5;         (* arm_ADDS X5 X13 X8 *)
  w 0xba0d0170;         (* arm_ADCS X16 X11 X13 *)
  w 0x9bc37ef7;         (* arm_UMULH X23 X23 X3 *)
  w 0xba0b01c3;         (* arm_ADCS X3 X14 X11 *)
  w 0x9a1f01c1;         (* arm_ADC X1 X14 XZR *)
  w 0xab08020a;         (* arm_ADDS X10 X16 X8 *)
  w 0xba0d0066;         (* arm_ADCS X6 X3 X13 *)
  w 0xba0b0028;         (* arm_ADCS X8 X1 X11 *)
  w 0x9bd47e2d;         (* arm_UMULH X13 X17 X20 *)
  w 0xca180081;         (* arm_EOR X1 X4 X24 *)
  w 0x9a1f01c4;         (* arm_ADC X4 X14 XZR *)
  w 0xb100071f;         (* arm_CMN X24 (rvalue (word 1)) *)
  w 0xba0100a1;         (* arm_ADCS X1 X5 X1 *)
  w 0xca1802f0;         (* arm_EOR X16 X23 X24 *)
  w 0xca09002b;         (* arm_EOR X11 X1 X9 *)
  w 0xba100157;         (* arm_ADCS X23 X10 X16 *)
  w 0xca1502c2;         (* arm_EOR X2 X22 X21 *)
  w 0xba1800c3;         (* arm_ADCS X3 X6 X24 *)
  w 0x9b147e2e;         (* arm_MUL X14 X17 X20 *)
  w 0xca0f01b1;         (* arm_EOR X17 X13 X15 *)
  w 0xba18010d;         (* arm_ADCS X13 X8 X24 *)
  w 0x9a180088;         (* arm_ADC X8 X4 X24 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xba0202e6;         (* arm_ADCS X6 X23 X2 *)
  w 0x92800030;         (* arm_MOVN X16 (word 1) 0 *)
  w 0xca150194;         (* arm_EOR X20 X12 X21 *)
  w 0xba140074;         (* arm_ADCS X20 X3 X20 *)
  w 0xca0f01d7;         (* arm_EOR X23 X14 X15 *)
  w 0xba1501a2;         (* arm_ADCS X2 X13 X21 *)
  w 0x9a150108;         (* arm_ADC X8 X8 X21 *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xa94f13e5;         (* arm_LDP X5 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xba170296;         (* arm_ADCS X22 X20 X23 *)
  w 0xca0902d7;         (* arm_EOR X23 X22 X9 *)
  w 0xba110051;         (* arm_ADCS X17 X2 X17 *)
  w 0x9a0f0116;         (* arm_ADC X22 X8 X15 *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xba0500ef;         (* arm_ADCS X15 X7 X5 *)
  w 0xa9513bea;         (* arm_LDP X10 X14 SP (Immediate_Offset (iword (&272))) *)
  w 0xca0900c1;         (* arm_EOR X1 X6 X9 *)
  w 0xd3607de2;         (* arm_LSL X2 X15 32 *)
  w 0xba040168;         (* arm_ADCS X8 X11 X4 *)
  w 0xba1a002d;         (* arm_ADCS X13 X1 X26 *)
  w 0xca0902c1;         (* arm_EOR X1 X22 X9 *)
  w 0xba1b02f8;         (* arm_ADCS X24 X23 X27 *)
  w 0xca09022b;         (* arm_EOR X11 X17 X9 *)
  w 0xba0a0177;         (* arm_ADCS X23 X11 X10 *)
  w 0xba0e0027;         (* arm_ADCS X7 X1 X14 *)
  w 0xba130131;         (* arm_ADCS X17 X9 X19 *)
  w 0xba1f0134;         (* arm_ADCS X20 X9 XZR *)
  w 0x8b0f0041;         (* arm_ADD X1 X2 X15 *)
  w 0xd360fc23;         (* arm_LSR X3 X1 32 *)
  w 0xba1f012b;         (* arm_ADCS X11 X9 XZR *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xeb010063;         (* arm_SUBS X3 X3 X1 *)
  w 0xda1f0026;         (* arm_SBC X6 X1 XZR *)
  w 0xab050318;         (* arm_ADDS X24 X24 X5 *)
  w 0xba0402e4;         (* arm_ADCS X4 X23 X4 *)
  w 0x93c380c3;         (* arm_EXTR X3 X6 X3 32 *)
  w 0xd360fcc6;         (* arm_LSR X6 X6 32 *)
  w 0xba1a00f5;         (* arm_ADCS X21 X7 X26 *)
  w 0xba1b022f;         (* arm_ADCS X15 X17 X27 *)
  w 0xba0a0287;         (* arm_ADCS X7 X20 X10 *)
  w 0xba0e0174;         (* arm_ADCS X20 X11 X14 *)
  w 0xb2407fee;         (* arm_MOV X14 (rvalue (word 4294967295)) *)
  w 0x9a130136;         (* arm_ADC X22 X9 X19 *)
  w 0xab0100cc;         (* arm_ADDS X12 X6 X1 *)
  w 0x9a1f03ea;         (* arm_ADC X10 XZR XZR *)
  w 0xeb030103;         (* arm_SUBS X3 X8 X3 *)
  w 0xfa0c01ac;         (* arm_SBCS X12 X13 X12 *)
  w 0xd3607c69;         (* arm_LSL X9 X3 32 *)
  w 0x8b030123;         (* arm_ADD X3 X9 X3 *)
  w 0xfa0a030a;         (* arm_SBCS X10 X24 X10 *)
  w 0xfa1f0098;         (* arm_SBCS X24 X4 XZR *)
  w 0xd360fc69;         (* arm_LSR X9 X3 32 *)
  w 0xfa1f02b5;         (* arm_SBCS X21 X21 XZR *)
  w 0xda1f0021;         (* arm_SBC X1 X1 XZR *)
  w 0xeb030129;         (* arm_SUBS X9 X9 X3 *)
  w 0xda1f006d;         (* arm_SBC X13 X3 XZR *)
  w 0x93c981a9;         (* arm_EXTR X9 X13 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0xab0301ad;         (* arm_ADDS X13 X13 X3 *)
  w 0x9a1f03e6;         (* arm_ADC X6 XZR XZR *)
  w 0xeb09018c;         (* arm_SUBS X12 X12 X9 *)
  w 0xfa0d0151;         (* arm_SBCS X17 X10 X13 *)
  w 0xd3607d82;         (* arm_LSL X2 X12 32 *)
  w 0xfa06030a;         (* arm_SBCS X10 X24 X6 *)
  w 0x8b0c0049;         (* arm_ADD X9 X2 X12 *)
  w 0xfa1f02a6;         (* arm_SBCS X6 X21 XZR *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xfa1f0035;         (* arm_SBCS X21 X1 XZR *)
  w 0xda1f006d;         (* arm_SBC X13 X3 XZR *)
  w 0xeb0900a8;         (* arm_SUBS X8 X5 X9 *)
  w 0xda1f0133;         (* arm_SBC X19 X9 XZR *)
  w 0xd360fe6c;         (* arm_LSR X12 X19 32 *)
  w 0x93c88263;         (* arm_EXTR X3 X19 X8 32 *)
  w 0xab090188;         (* arm_ADDS X8 X12 X9 *)
  w 0x9a1f03e1;         (* arm_ADC X1 XZR XZR *)
  w 0xeb030222;         (* arm_SUBS X2 X17 X3 *)
  w 0xfa08014c;         (* arm_SBCS X12 X10 X8 *)
  w 0xfa0100c5;         (* arm_SBCS X5 X6 X1 *)
  w 0xfa1f02a3;         (* arm_SBCS X3 X21 XZR *)
  w 0xfa1f01b3;         (* arm_SBCS X19 X13 XZR *)
  w 0xda1f0138;         (* arm_SBC X24 X9 XZR *)
  w 0xab0301f7;         (* arm_ADDS X23 X15 X3 *)
  w 0xba1300e8;         (* arm_ADCS X8 X7 X19 *)
  w 0xba18028b;         (* arm_ADCS X11 X20 X24 *)
  w 0x9a1f02c9;         (* arm_ADC X9 X22 XZR *)
  w 0x91000538;         (* arm_ADD X24 X9 (rvalue (word 1)) *)
  w 0xd3607f07;         (* arm_LSL X7 X24 32 *)
  w 0xeb070315;         (* arm_SUBS X21 X24 X7 *)
  w 0xda1f00ea;         (* arm_SBC X10 X7 XZR *)
  w 0xab150046;         (* arm_ADDS X6 X2 X21 *)
  w 0xba0a0187;         (* arm_ADCS X7 X12 X10 *)
  w 0xba1800b8;         (* arm_ADCS X24 X5 X24 *)
  w 0xba1f02ed;         (* arm_ADCS X13 X23 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f016f;         (* arm_ADCS X15 X11 XZR *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0x8a17020b;         (* arm_AND X11 X16 X23 *)
  w 0x8a1701d4;         (* arm_AND X20 X14 X23 *)
  w 0xab1400d6;         (* arm_ADDS X22 X6 X20 *)
  w 0xca170283;         (* arm_EOR X3 X20 X23 *)
  w 0xba0300e5;         (* arm_ADCS X5 X7 X3 *)
  w 0xba0b030e;         (* arm_ADCS X14 X24 X11 *)
  w 0xa90f17f6;         (* arm_STP X22 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xba1701a5;         (* arm_ADCS X5 X13 X23 *)
  w 0xba17010c;         (* arm_ADCS X12 X8 X23 *)
  w 0xa91017ee;         (* arm_STP X14 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0x9a1701f3;         (* arm_ADC X19 X15 X23 *)
  w 0xa9490be1;         (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0xd37ef420;         (* arm_LSL X0 X1 2 *)
  w 0xa95223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&288))) *)
  w 0xeb070000;         (* arm_SUBS X0 X0 X7 *)
  w 0x93c1f841;         (* arm_EXTR X1 X2 X1 62 *)
  w 0xfa080021;         (* arm_SBCS X1 X1 X8 *)
  w 0xa95323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0x93c2f862;         (* arm_EXTR X2 X3 X2 62 *)
  w 0xfa070042;         (* arm_SBCS X2 X2 X7 *)
  w 0x93c3f883;         (* arm_EXTR X3 X4 X3 62 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x93c4f8a4;         (* arm_EXTR X4 X5 X4 62 *)
  w 0xa95423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0xfa070084;         (* arm_SBCS X4 X4 X7 *)
  w 0x93c5f8c5;         (* arm_EXTR X5 X6 X5 62 *)
  w 0xfa0800a5;         (* arm_SBCS X5 X5 X8 *)
  w 0xd37efcc6;         (* arm_LSR X6 X6 62 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xd3607cc7;         (* arm_LSL X7 X6 32 *)
  w 0xeb0700c8;         (* arm_SUBS X8 X6 X7 *)
  w 0xda1f00e7;         (* arm_SBC X7 X7 XZR *)
  w 0xab080000;         (* arm_ADDS X0 X0 X8 *)
  w 0xba070021;         (* arm_ADCS X1 X1 X7 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0xb2407fe9;         (* arm_MOV X9 (rvalue (word 4294967295)) *)
  w 0x8a080129;         (* arm_AND X9 X9 X8 *)
  w 0xab090000;         (* arm_ADDS X0 X0 X9 *)
  w 0xca080129;         (* arm_EOR X9 X9 X8 *)
  w 0xba090021;         (* arm_ADCS X1 X1 X9 *)
  w 0x92800029;         (* arm_MOVN X9 (word 1) 0 *)
  w 0x8a080129;         (* arm_AND X9 X9 X8 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0xa9000720;         (* arm_STP X0 X1 X25 (Immediate_Offset (iword (&0))) *)
  w 0xa9010f22;         (* arm_STP X2 X3 X25 (Immediate_Offset (iword (&16))) *)
  w 0xa9021724;         (* arm_STP X4 X5 X25 (Immediate_Offset (iword (&32))) *)
  w 0xa94c07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0xeb0000c6;         (* arm_SUBS X6 X6 X0 *)
  w 0xb2607fe7;         (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  w 0xfa0100e7;         (* arm_SBCS X7 X7 X1 *)
  w 0xa94d07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&208))) *)
  w 0x92800028;         (* arm_MOVN X8 (word 1) 0 *)
  w 0xfa000108;         (* arm_SBCS X8 X8 X0 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0101a9;         (* arm_SBCS X9 X13 X1 *)
  w 0xa94e07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa0001aa;         (* arm_SBCS X10 X13 X0 *)
  w 0xda0101ab;         (* arm_SBC X11 X13 X1 *)
  w 0xd37df0c0;         (* arm_LSL X0 X6 3 *)
  w 0x93c6f4e1;         (* arm_EXTR X1 X7 X6 61 *)
  w 0x93c7f502;         (* arm_EXTR X2 X8 X7 61 *)
  w 0x93c8f523;         (* arm_EXTR X3 X9 X8 61 *)
  w 0x93c9f544;         (* arm_EXTR X4 X10 X9 61 *)
  w 0x93caf565;         (* arm_EXTR X5 X11 X10 61 *)
  w 0xd37dfd66;         (* arm_LSR X6 X11 61 *)
  w 0x910004c6;         (* arm_ADD X6 X6 (rvalue (word 1)) *)
  w 0xa94f27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9502fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&256))) *)
  w 0xd280006e;         (* arm_MOV X14 (rvalue (word 3)) *)
  w 0x9b087dcf;         (* arm_MUL X15 X14 X8 *)
  w 0x9bc87dc8;         (* arm_UMULH X8 X14 X8 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0x9b097dcf;         (* arm_MUL X15 X14 X9 *)
  w 0x9bc97dc9;         (* arm_UMULH X9 X14 X9 *)
  w 0xba0f0021;         (* arm_ADCS X1 X1 X15 *)
  w 0x9b0a7dcf;         (* arm_MUL X15 X14 X10 *)
  w 0x9bca7dca;         (* arm_UMULH X10 X14 X10 *)
  w 0xba0f0042;         (* arm_ADCS X2 X2 X15 *)
  w 0x9b0b7dcf;         (* arm_MUL X15 X14 X11 *)
  w 0x9bcb7dcb;         (* arm_UMULH X11 X14 X11 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9b0c7dcf;         (* arm_MUL X15 X14 X12 *)
  w 0x9bcc7dcc;         (* arm_UMULH X12 X14 X12 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x9b137dcf;         (* arm_MUL X15 X14 X19 *)
  w 0x9bd37dcd;         (* arm_UMULH X13 X14 X19 *)
  w 0xba0f00a5;         (* arm_ADCS X5 X5 X15 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xab080021;         (* arm_ADDS X1 X1 X8 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba0a0063;         (* arm_ADCS X3 X3 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0xba0c00a5;         (* arm_ADCS X5 X5 X12 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xd3607cc7;         (* arm_LSL X7 X6 32 *)
  w 0xeb0700c8;         (* arm_SUBS X8 X6 X7 *)
  w 0xda1f00e7;         (* arm_SBC X7 X7 XZR *)
  w 0xab080000;         (* arm_ADDS X0 X0 X8 *)
  w 0xba070021;         (* arm_ADCS X1 X1 X7 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0x8a0600e7;         (* arm_AND X7 X7 X6 *)
  w 0xab070000;         (* arm_ADDS X0 X0 X7 *)
  w 0xca0600e7;         (* arm_EOR X7 X7 X6 *)
  w 0xba070021;         (* arm_ADCS X1 X1 X7 *)
  w 0x92800027;         (* arm_MOVN X7 (word 1) 0 *)
  w 0x8a0600e7;         (* arm_AND X7 X7 X6 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba060063;         (* arm_ADCS X3 X3 X6 *)
  w 0xba060084;         (* arm_ADCS X4 X4 X6 *)
  w 0x9a0600a5;         (* arm_ADC X5 X5 X6 *)
  w 0xa9030720;         (* arm_STP X0 X1 X25 (Immediate_Offset (iword (&48))) *)
  w 0xa9040f22;         (* arm_STP X2 X3 X25 (Immediate_Offset (iword (&64))) *)
  w 0xa9051724;         (* arm_STP X4 X5 X25 (Immediate_Offset (iword (&80))) *)
  w 0xa95553f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9565bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95763f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9586bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9597ffb;         (* arm_LDP X27 XZR SP (Immediate_Offset (iword (&400))) *)
  w 0x910683ff;         (* arm_ADD SP SP (rvalue (word 416)) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let p384_montjscalarmulbase_table_data =
  last p384_montjscalarmulbase_const_data_list;;

let P384_MONTJSCALARMULBASE_EXEC =
  ARM_MK_EXEC_RULE p384_montjscalarmulbase_mc;;

(* ------------------------------------------------------------------------- *)
(* The code: Lp384_montjscalarmulbase_p384_montjmixadd_scan, the 4941        *)
(* instructions (19764 bytes) at .text offset 0xfbc of                       *)
(* arm/p384/p384_montjscalarmulbase.o, as a literal. It has no relocations.  *)
(* Its 4053 non-scan instructions are exactly those of p384_montjmixadd.o.   *)
(* ------------------------------------------------------------------------- *)

let p384_montjscalarmulbase_mixadd_scan_mc =
  let ops = [
  0xa9bf53f3; 0xa9bf5bf5; 0xa9bf63f7; 0xa9bf6bf9; 0xd10483ff; 0xaa0003f8; 0xaa0103f9; 0xaa0203fa;
  0x3dc00380; 0xa9460f22; 0xa9471724; 0xa9481f26; 0x9b037c4e; 0x3dc00781; 0x9b047c4f; 0x9b047c70;
  0x9b027c48; 0x9b037c6a; 0x9b047c8c; 0x3dc00b82; 0x9bc37c51; 0xab1101ef; 0x9bc47c51; 0xba110210;
  0x3dc00f83; 0x9bc47c71; 0xba1f0231; 0x9bc27c49; 0x9bc37c6b; 0x9bc47c8d; 0x3dc01384; 0xab0e01ce;
  0xba0f01ef; 0xba100210; 0xba110231; 0x3dc01785; 0x9a1f01ad; 0xab0e0129; 0xba0f014a; 0xba10016b;
  0xba11018c; 0x3dc01b90; 0x9a1f01ad; 0xd3607d10; 0x8b080208; 0xd360fd10; 0x3dc01f91; 0xeb080210;
  0xda1f010f; 0x93d081f0; 0xd360fdef; 0xab0801ef; 0x3dc02392; 0x9a1f03ee; 0xeb100129; 0xfa0f014a;
  0xfa0e016b; 0x3dc02793; 0xfa1f018c; 0xfa1f01ad; 0xda1f0108; 0xd3607d30; 0x8b090209; 0x3dc02b94;
  0xd360fd30; 0xeb090210; 0xda1f012f; 0x93d081f0; 0xd360fdef; 0x3dc02f95; 0xab0901ef; 0x9a1f03ee;
  0xeb10014a; 0xfa0f016b; 0x6ef73716; 0xfa0e018c; 0xfa1f01ad; 0xfa1f0108; 0xda1f0129; 0xd3607d50;
  0x4ef986f7; 0x8b0a020a; 0xd360fd50; 0xeb0a0210; 0xda1f014f; 0x6eb61e00; 0x93d081f0; 0xd360fdef;
  0xab0a01ef; 0x9a1f03ee; 0xeb10016b; 0x6eb61e21; 0xfa0f018c; 0xfa0e01ad; 0xfa1f0108; 0xfa1f0129;
  0x6eb61e42; 0xda1f014a; 0xa90033eb; 0xa90123ed; 0xa9022be9; 0x9b057c48; 0x6eb61e63; 0x9b067c6e;
  0x9b077c8f; 0x9bc57c50; 0x9bc67c71; 0x6eb61e84; 0x9bc77c81; 0xab0e0210; 0xba0f0231; 0x9a1f0021;
  0xab080209; 0x6eb61ea5; 0xba10022a; 0xba11002b; 0x9a1f002c; 0xab08014a; 0x3dc03390; 0xba10016b;
  0xba11018c; 0x9a1f002d; 0xeb030051; 0xda912631; 0x3dc03791; 0xda9f23ee; 0xeb0500cf; 0xda8f25ef;
  0x9b0f7e30; 0x9bcf7e2f; 0x3dc03b92; 0xda8e21ce; 0xca0e0210; 0xca0e01ef; 0xb10005df; 0x3dc03f93;
  0xba100129; 0xba0f014a; 0xba0e016b; 0xba0e018c; 0x9a0e01ad; 0x3dc04394; 0xeb040051; 0xda912631;
  0xda9f23ee; 0xeb0500ef; 0x3dc04795; 0xda8f25ef; 0x9b0f7e30; 0x9bcf7e2f; 0xda8e21ce; 0xca0e0210;
  0x6ef73716; 0xca0e01ef; 0xb10005df; 0xba10014a; 0xba0f016b; 0x4ef986f7; 0xba0e018c; 0x9a0e01ad;
  0xeb040071; 0xda912631; 0xda9f23ee; 0x6eb61e00; 0xeb0600ef; 0xda8f25ef; 0x9b0f7e30; 0x9bcf7e2f;
  0x6eb61e21; 0xda8e21ce; 0xca0e0210; 0xca0e01ef; 0xb10005df; 0xba10016b; 0x6eb61e42; 0xba0f018c;
  0x9a0e01ad; 0xab080108; 0xba090129; 0xba0a014a; 0x6eb61e63; 0xba0b016b; 0xba0c018c; 0xba0d01ad;
  0x9a1f03f1; 0x6eb61e84; 0xa9400fe2; 0xab020108; 0xba030129; 0xa9410fe2; 0xba02014a; 0x6eb61ea5;
  0xba03016b; 0xa9420fe2; 0xba02018c; 0xba0301ad; 0x3dc04b90; 0x9a1f0231; 0xd3607d04; 0x8b080088;
  0xd360fd04; 0xeb080084; 0x3dc04f91; 0xda1f0103; 0x93c48064; 0xd360fc63; 0xab080063; 0x3dc05392;
  0x9a1f03e2; 0xeb040129; 0xfa03014a; 0xfa02016b; 0xfa1f018c; 0x3dc05793; 0xfa1f01ad; 0xda1f0108;
  0xd3607d24; 0x8b090089; 0x3dc05b94; 0xd360fd24; 0xeb090084; 0xda1f0123; 0x93c48064; 0xd360fc63;
  0x3dc05f95; 0xab090063; 0x9a1f03e2; 0xeb04014a; 0xfa03016b; 0x6ef73716; 0xfa02018c; 0xfa1f01ad;
  0xfa1f0108; 0xda1f0129; 0xd3607d44; 0x4ef986f7; 0x8b0a008a; 0xd360fd44; 0xeb0a0084; 0xda1f0143;
  0x93c48064; 0x6eb61e00; 0xd360fc63; 0xab0a0063; 0x9a1f03e2; 0xeb04016b; 0x6eb61e21; 0xfa03018c;
  0xfa0201ad; 0xfa1f0108; 0xfa1f0129; 0xda1f014a; 0x6eb61e42; 0xab080231; 0xba1f0128; 0xba1f0149;
  0xba1f03ea; 0x6eb61e63; 0x9b057ca1; 0xab01016b; 0x9b067cce; 0x9b077cef; 0x9bc57ca1; 0x6eb61e84;
  0xba01018c; 0x9bc67cc1; 0xba0e01ad; 0xba010231; 0x6eb61ea5; 0x9bc77ce1; 0xba0f0108; 0xba010129;
  0x9a1f014a; 0x9b067ca1; 0x3dc06390; 0x9b077cae; 0x9b077ccf; 0x9bc67cb0; 0xab1001ce; 0x3dc06791;
  0x9bc77cb0; 0xba1001ef; 0x9bc77cd0; 0x9a1f0210; 0xab010021; 0x3dc06b92; 0xba0e01ce; 0xba0f01ef;
  0xba100210; 0x9a1f03e5; 0x3dc06f93; 0xab01018c; 0xba0e01ad; 0xba0f0231; 0xba100108; 0xba050129;
  0x3dc07394; 0x9a1f014a; 0xb26083e1; 0xb2407fee; 0xd280002f; 0xab01017f; 0x3dc07795; 0xba0e019f;
  0xba0f01bf; 0xba1f023f; 0xba1f011f; 0x6ef73716; 0xba1f013f; 0x9a1f014a; 0xcb0a03ea; 0x8a0a0021;
  0xab01016b; 0x4ef986f7; 0x8a0a01ce; 0xba0e018c; 0x8a0a01ef; 0xba0f01ad; 0x6eb61e00; 0xba1f0231;
  0xba1f0108; 0x9a1f0129; 0xa90033eb; 0xa90147ed; 0x6eb61e21; 0xa90227e8; 0xa9461323; 0xa9471b25;
  0xa9482327; 0x6eb61e42; 0xa9432b49; 0xa944334b; 0xa9453b4d; 0x9b097c6f; 0x9b0a7c95; 0x6eb61e63;
  0x9b0b7cb6; 0x9bc97c77; 0x9bca7c80; 0x9bcb7ca1; 0x6eb61e84; 0xab1502f7; 0xba160000; 0x9a1f0021;
  0xab0f02f0; 0xba170011; 0x6eb61ea5; 0xba000033; 0x9a1f0034; 0xab0f0231; 0xba170273; 0xba000294;
  0x3dc07b90; 0x9a1f0021; 0xeb040060; 0xda802400; 0xda9f23f7; 0x3dc07f91; 0xeb090156; 0xda9626d6;
  0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x3dc08392; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150210;
  0x3dc08793; 0xba160231; 0xba170273; 0xba170294; 0x9a170021; 0xeb050060; 0x3dc08b94; 0xda802400;
  0xda9f23f7; 0xeb090176; 0xda9626d6; 0x3dc08f95; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5;
  0xca1702d6; 0x6ef73716; 0xb10006ff; 0xba150231; 0xba160273; 0xba170294; 0x4ef986f7; 0x9a170021;
  0xeb050080; 0xda802400; 0xda9f23f7; 0xeb0a0176; 0x6eb61e00; 0xda9626d6; 0x9b167c15; 0x9bd67c16;
  0xda9722f7; 0x6eb61e21; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150273; 0xba160294; 0x6eb61e42;
  0x9a170021; 0xd3607df7; 0x8b0f02ef; 0xd360fdf7; 0xeb0f02f7; 0x6eb61e63; 0xda1f01f6; 0x93d782d7;
  0xd360fed6; 0xab0f02d6; 0x6eb61e84; 0x9a1f03f5; 0xeb170210; 0xfa160231; 0xfa150273; 0xfa1f0294;
  0x6eb61ea5; 0xfa1f0021; 0xda1f01ef; 0xd3607e17; 0x8b1002f0; 0x3dc09390; 0xd360fe17; 0xeb1002f7;
  0xda1f0216; 0x93d782d7; 0xd360fed6; 0x3dc09791; 0xab1002d6; 0x9a1f03f5; 0xeb170231; 0xfa160273;
  0x3dc09b92; 0xfa150294; 0xfa1f0021; 0xfa1f01ef; 0xda1f0210; 0xd3607e37; 0x3dc09f93; 0x8b1102f1;
  0xd360fe37; 0xeb1102f7; 0xda1f0236; 0x3dc0a394; 0x93d782d7; 0xd360fed6; 0xab1102d6; 0x9a1f03f5;
  0xeb170273; 0x3dc0a795; 0xfa160294; 0xfa150021; 0xfa1f01ef; 0xfa1f0210; 0x6ef73716; 0xda1f0231;
  0xa90353f3; 0xa9043fe1; 0xa90547f0; 0x9b0c7ccf; 0x4ef986f7; 0x9b0d7cf5; 0x9b0e7d16; 0x9bcc7cd7;
  0x9bcd7ce0; 0x9bce7d01; 0x6eb61e00; 0xab1502f7; 0xba160000; 0x9a1f0021; 0xab0f02f0; 0x6eb61e21;
  0xba170011; 0xba000033; 0x9a1f0034; 0xab0f0231; 0xba170273; 0x6eb61e42; 0xba000294; 0x9a1f0021;
  0xeb0700c0; 0xda802400; 0x6eb61e63; 0xda9f23f7; 0xeb0c01b6; 0xda9626d6; 0x9b167c15; 0x9bd67c16;
  0x6eb61e84; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0x6eb61ea5; 0xba150210; 0xba160231;
  0xba170273; 0xba170294; 0x9a170021; 0x3dc0ab90; 0xeb0800c0; 0xda802400; 0xda9f23f7; 0xeb0c01d6;
  0x3dc0af91; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0x3dc0b392; 0xca1702d6;
  0xb10006ff; 0xba150231; 0xba160273; 0xba170294; 0x3dc0b793; 0x9a170021; 0xeb0800e0; 0xda802400;
  0xda9f23f7; 0x3dc0bb94; 0xeb0d01d6; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x3dc0bf95;
  0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150273; 0x6ef73716; 0xba160294; 0x9a170021; 0xeb0300c6;
  0xfa0400e7; 0xfa050108; 0x4ef986f7; 0xda1f03e3; 0xb100047f; 0xca0300c6; 0xba1f00c6; 0x6eb61e00;
  0xca0300e7; 0xba1f00e7; 0xca030108; 0x9a1f0108; 0xeb0c0129; 0x6eb61e21; 0xfa0d014a; 0xfa0e016b;
  0xda1f03ee; 0xb10005df; 0x6eb61e42; 0xca0e0129; 0xba1f0129; 0xca0e014a; 0xba1f014a; 0xca0e016b;
  0x6eb61e63; 0x9a1f016b; 0xca0e006e; 0xa9435bf5; 0xab1501ef; 0x6eb61e84; 0xba160210; 0xa9445bf5;
  0xba150231; 0xba160273; 0xa9455bf5; 0x6eb61ea5; 0xba150294; 0xba160021; 0x9a1f03e2; 0xa90343ef;
  0xa9044ff1; 0x3dc0c390; 0xa90507f4; 0x9b097ccf; 0x9b0a7cf5; 0x9b0b7d16; 0x3dc0c791; 0x9bc97cd7;
  0x9bca7ce0; 0x9bcb7d01; 0xab1502f7; 0xba160000; 0x3dc0cb92; 0x9a1f0021; 0xab0f02f0; 0xba170011;
  0xba000033; 0x3dc0cf93; 0x9a1f0034; 0xab0f0231; 0xba170273; 0xba000294; 0x9a1f0021; 0x3dc0d394;
  0xeb0700c0; 0xda802400; 0xda9f23f7; 0xeb090156; 0x3dc0d795; 0xda9626d6; 0x9b167c15; 0x9bd67c16;
  0xda9722f7; 0xca1702b5; 0x6ef73716; 0xca1702d6; 0xb10006ff; 0xba150210; 0xba160231; 0x4ef986f7;
  0xba170273; 0xba170294; 0x9a170021; 0xeb0800c0; 0xda802400; 0x6eb61e00; 0xda9f23f7; 0xeb090176;
  0xda9626d6; 0x9b167c15; 0x6eb61e21; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff;
  0x6eb61e42; 0xba150231; 0xba160273; 0xba170294; 0x9a170021; 0xeb0800e0; 0x6eb61e63; 0xda802400;
  0xda9f23f7; 0xeb0a0176; 0xda9626d6; 0x6eb61e84; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5;
  0xca1702d6; 0x6eb61ea5; 0xb10006ff; 0xba150273; 0xba160294; 0x9a170021; 0x3dc0db90; 0xa94313e3;
  0xa9441be5; 0xa94523e7; 0xb10005df; 0xca0e01ef; 0x3dc0df91; 0xba0301ef; 0xca0e0210; 0xba040210;
  0xca0e0231; 0x3dc0e392; 0xba050231; 0xca0e0273; 0xba060273; 0xca0e0294; 0xba070294; 0x3dc0e793;
  0xca0e0021; 0xba080021; 0xba0201c9; 0xba1f01ca; 0x3dc0eb94; 0xba1f01cb; 0x9a1f01cc; 0xab030273;
  0xba040294; 0xba050021; 0x3dc0ef95; 0xba060129; 0xba07014a; 0xba08016b; 0x9a02018c; 0xd3607df7;
  0x6ef73716; 0x8b0f02ef; 0xd360fdf7; 0xeb0f02f7; 0xda1f01f6; 0x4ef986f7; 0x93d782d7; 0xd360fed6;
  0xab0f02d6; 0x9a1f03f5; 0xeb170210; 0x6eb61e00; 0xfa160231; 0xfa150273; 0xfa1f0294; 0xfa1f0021;
  0x6eb61e21; 0xda1f01ef; 0xd3607e17; 0x8b1002f0; 0xd360fe17; 0xeb1002f7; 0x6eb61e42; 0xda1f0216;
  0x93d782d7; 0xd360fed6; 0xab1002d6; 0x6eb61e63; 0x9a1f03f5; 0xeb170231; 0xfa160273; 0xfa150294;
  0xfa1f0021; 0x6eb61e84; 0xfa1f01ef; 0xda1f0210; 0xd3607e37; 0x8b1102f1; 0x6eb61ea5; 0xd360fe37;
  0xeb1102f7; 0xda1f0236; 0x93d782d7; 0xd360fed6; 0x3dc0f390; 0xab1102d6; 0x9a1f03f5; 0xeb170273;
  0xfa160294; 0x3dc0f791; 0xfa150021; 0xfa1f01ef; 0xfa1f0210; 0xda1f0231; 0xab0f0129; 0x3dc0fb92;
  0xba10014a; 0xba11016b; 0x9a1f018c; 0x91000596; 0xd3607ed5; 0x3dc0ff93; 0xeb1502c0; 0xda1f02b5;
  0xab000273; 0xba150294; 0x3dc10394; 0xba160021; 0xba1f0129; 0xba1f014a; 0xba1f016b; 0xda9f23f6;
  0x3dc10795; 0xb2407ff7; 0x8a1602f7; 0xab170273; 0xca1602f7; 0x6ef73716; 0xba170294; 0x92800037;
  0x8a1602f7; 0xba170021; 0xba160129; 0x4ef986f7; 0xba16014a; 0x9a16016b; 0xa90353f3; 0xa90427e1;
  0x6eb61e00; 0xa9052fea; 0xa94013e3; 0xa9411be5; 0xa94223e7; 0xa9402b49; 0x6eb61e21; 0xa941334b;
  0xa9423b4d; 0x9b097c6f; 0x9b0a7c95; 0x6eb61e42; 0x9b0b7cb6; 0x9bc97c77; 0x9bca7c80; 0x9bcb7ca1;
  0xab1502f7; 0x6eb61e63; 0xba160000; 0x9a1f0021; 0xab0f02f0; 0xba170011; 0x6eb61e84; 0xba000033;
  0x9a1f0034; 0xab0f0231; 0xba170273; 0xba000294; 0x6eb61ea5; 0x9a1f0021; 0xeb040060; 0xda802400;
  0xda9f23f7; 0xeb090156; 0x3dc10b90; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x3dc10f91;
  0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150210; 0xba160231; 0x3dc11392; 0xba170273; 0xba170294;
  0x9a170021; 0xeb050060; 0x3dc11793; 0xda802400; 0xda9f23f7; 0xeb090176; 0xda9626d6; 0x9b167c15;
  0x3dc11b94; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0x3dc11f95; 0xb10006ff; 0xba150231;
  0xba160273; 0xba170294; 0x9a170021; 0x6ef73716; 0xeb050080; 0xda802400; 0xda9f23f7; 0xeb0a0176;
  0x4ef986f7; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0x6eb61e00; 0xca1702d6;
  0xb10006ff; 0xba150273; 0xba160294; 0x9a170021; 0x6eb61e21; 0xd3607df7; 0x8b0f02ef; 0xd360fdf7;
  0xeb0f02f7; 0x6eb61e42; 0xda1f01f6; 0x93d782d7; 0xd360fed6; 0xab0f02d6; 0x9a1f03f5; 0x6eb61e63;
  0xeb170210; 0xfa160231; 0xfa150273; 0xfa1f0294; 0x6eb61e84; 0xfa1f0021; 0xda1f01ef; 0xd3607e17;
  0x8b1002f0; 0xd360fe17; 0x6eb61ea5; 0xeb1002f7; 0xda1f0216; 0x93d782d7; 0xd360fed6; 0x3dc12390;
  0xab1002d6; 0x9a1f03f5; 0xeb170231; 0xfa160273; 0xfa150294; 0x3dc12791; 0xfa1f0021; 0xfa1f01ef;
  0xda1f0210; 0xd3607e37; 0x3dc12b92; 0x8b1102f1; 0xd360fe37; 0xeb1102f7; 0xda1f0236; 0x93d782d7;
  0x3dc12f93; 0xd360fed6; 0xab1102d6; 0x9a1f03f5; 0xeb170273; 0x3dc13394; 0xfa160294; 0xfa150021;
  0xfa1f01ef; 0xfa1f0210; 0xda1f0231; 0x3dc13795; 0xa90653f3; 0xa9073fe1; 0xa90847f0; 0x9b0c7ccf;
  0x9b0d7cf5; 0x6ef73716; 0x9b0e7d16; 0x9bcc7cd7; 0x9bcd7ce0; 0x9bce7d01; 0x4ef986f7; 0xab1502f7;
  0xba160000; 0x9a1f0021; 0xab0f02f0; 0xba170011; 0x6eb61e00; 0xba000033; 0x9a1f0034; 0xab0f0231;
  0xba170273; 0x6eb61e21; 0xba000294; 0x9a1f0021; 0xeb0700c0; 0xda802400; 0xda9f23f7; 0x6eb61e42;
  0xeb0c01b6; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0x6eb61e63; 0xda9722f7; 0xca1702b5; 0xca1702d6;
  0xb10006ff; 0xba150210; 0x6eb61e84; 0xba160231; 0xba170273; 0xba170294; 0x9a170021; 0x6eb61ea5;
  0xeb0800c0; 0xda802400; 0xda9f23f7; 0xeb0c01d6; 0xda9626d6; 0x3dc13b90; 0x9b167c15; 0x9bd67c16;
  0xda9722f7; 0xca1702b5; 0x3dc13f91; 0xca1702d6; 0xb10006ff; 0xba150231; 0xba160273; 0xba170294;
  0x3dc14392; 0x9a170021; 0xeb0800e0; 0xda802400; 0xda9f23f7; 0xeb0d01d6; 0x3dc14793; 0xda9626d6;
  0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x3dc14b94; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150273;
  0xba160294; 0x3dc14f95; 0x9a170021; 0xeb0300c6; 0xfa0400e7; 0xfa050108; 0x6ef73716; 0xda1f03e3;
  0xb100047f; 0xca0300c6; 0xba1f00c6; 0xca0300e7; 0x4ef986f7; 0xba1f00e7; 0xca030108; 0x9a1f0108;
  0xeb0c0129; 0x6eb61e00; 0xfa0d014a; 0xfa0e016b; 0xda1f03ee; 0xb10005df; 0xca0e0129; 0x6eb61e21;
  0xba1f0129; 0xca0e014a; 0xba1f014a; 0xca0e016b; 0x6eb61e42; 0x9a1f016b; 0xca0e006e; 0xa9465bf5;
  0xab1501ef; 0xba160210; 0x6eb61e63; 0xa9475bf5; 0xba150231; 0xba160273; 0xa9485bf5; 0xba150294;
  0x6eb61e84; 0xba160021; 0x9a1f03e2; 0xa90643ef; 0xa9074ff1; 0x6eb61ea5; 0xa90807f4; 0x9b097ccf;
  0x9b0a7cf5; 0x9b0b7d16; 0x9bc97cd7; 0x3dc15390; 0x9bca7ce0; 0x9bcb7d01; 0xab1502f7; 0xba160000;
  0x3dc15791; 0x9a1f0021; 0xab0f02f0; 0xba170011; 0xba000033; 0x9a1f0034; 0x3dc15b92; 0xab0f0231;
  0xba170273; 0xba000294; 0x9a1f0021; 0x3dc15f93; 0xeb0700c0; 0xda802400; 0xda9f23f7; 0xeb090156;
  0xda9626d6; 0x3dc16394; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0x3dc16795; 0xca1702d6;
  0xb10006ff; 0xba150210; 0xba160231; 0xba170273; 0x6ef73716; 0xba170294; 0x9a170021; 0xeb0800c0;
  0xda802400; 0x4ef986f7; 0xda9f23f7; 0xeb090176; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0x6eb61e00;
  0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150231; 0x6eb61e21; 0xba160273; 0xba170294;
  0x9a170021; 0xeb0800e0; 0x6eb61e42; 0xda802400; 0xda9f23f7; 0xeb0a0176; 0xda9626d6; 0x9b167c15;
  0x6eb61e63; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0x6eb61e84; 0xb10006ff; 0xba150273;
  0xba160294; 0x9a170021; 0xa94613e3; 0x6eb61ea5; 0xa9471be5; 0xa94823e7; 0xb10005df; 0xca0e01ef;
  0x3dc16b90; 0xba0301ef; 0xca0e0210; 0xba040210; 0xca0e0231; 0xba050231; 0x3dc16f91; 0xca0e0273;
  0xba060273; 0xca0e0294; 0xba070294; 0x3dc17392; 0xca0e0021; 0xba080021; 0xba0201c9; 0xba1f01ca;
  0xba1f01cb; 0x3dc17793; 0x9a1f01cc; 0xab030273; 0xba040294; 0xba050021; 0x3dc17b94; 0xba060129;
  0xba07014a; 0xba08016b; 0x9a02018c; 0xd3607df7; 0x3dc17f95; 0x8b0f02ef; 0xd360fdf7; 0xeb0f02f7;
  0xda1f01f6; 0x93d782d7; 0x6ef73716; 0xd360fed6; 0xab0f02d6; 0x9a1f03f5; 0xeb170210; 0x4ef986f7;
  0xfa160231; 0xfa150273; 0xfa1f0294; 0xfa1f0021; 0xda1f01ef; 0x6eb61e00; 0xd3607e17; 0x8b1002f0;
  0xd360fe17; 0xeb1002f7; 0x6eb61e21; 0xda1f0216; 0x93d782d7; 0xd360fed6; 0xab1002d6; 0x9a1f03f5;
  0x6eb61e42; 0xeb170231; 0xfa160273; 0xfa150294; 0xfa1f0021; 0x6eb61e63; 0xfa1f01ef; 0xda1f0210;
  0xd3607e37; 0x8b1102f1; 0xd360fe37; 0x6eb61e84; 0xeb1102f7; 0xda1f0236; 0x93d782d7; 0xd360fed6;
  0x6eb61ea5; 0xab1102d6; 0x9a1f03f5; 0xeb170273; 0xfa160294; 0xfa150021; 0x3dc18390; 0xfa1f01ef;
  0xfa1f0210; 0xda1f0231; 0xab0f0129; 0xba10014a; 0x3dc18791; 0xba11016b; 0x9a1f018c; 0x91000596;
  0xd3607ed5; 0x3dc18b92; 0xeb1502c0; 0xda1f02b5; 0xab000273; 0xba150294; 0xba160021; 0x3dc18f93;
  0xba1f0129; 0xba1f014a; 0xba1f016b; 0xda9f23f6; 0x3dc19394; 0xb2407ff7; 0x8a1602f7; 0xab170273;
  0xca1602f7; 0xba170294; 0x3dc19795; 0x92800037; 0x8a1602f7; 0xba170021; 0xba160129; 0x6ef73716;
  0xba16014a; 0x9a16016b; 0xa90653f3; 0xa90727e1; 0xa9082fea; 0x4ef986f7; 0xa94013e3; 0xa9411be5;
  0xa94223e7; 0xa9432be9; 0x6eb61e00; 0xa94433eb; 0xa9453bed; 0x9b097c6f; 0x9b0a7c95; 0x9b0b7cb6;
  0x6eb61e21; 0x9bc97c77; 0x9bca7c80; 0x9bcb7ca1; 0xab1502f7; 0x6eb61e42; 0xba160000; 0x9a1f0021;
  0xab0f02f0; 0xba170011; 0xba000033; 0x6eb61e63; 0x9a1f0034; 0xab0f0231; 0xba170273; 0xba000294;
  0x9a1f0021; 0x6eb61e84; 0xeb040060; 0xda802400; 0xda9f23f7; 0xeb090156; 0x6eb61ea5; 0xda9626d6;
  0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0x3dc19b90; 0xca1702d6; 0xb10006ff; 0xba150210;
  0xba160231; 0x3dc19f91; 0xba170273; 0xba170294; 0x9a170021; 0xeb050060; 0xda802400; 0x3dc1a392;
  0xda9f23f7; 0xeb090176; 0xda9626d6; 0x9b167c15; 0x3dc1a793; 0x9bd67c16; 0xda9722f7; 0xca1702b5;
  0xca1702d6; 0xb10006ff; 0x3dc1ab94; 0xba150231; 0xba160273; 0xba170294; 0x9a170021; 0x3dc1af95;
  0xeb050080; 0xda802400; 0xda9f23f7; 0xeb0a0176; 0xda9626d6; 0x6ef73716; 0x9b167c15; 0x9bd67c16;
  0xda9722f7; 0xca1702b5; 0x4ef986f7; 0xca1702d6; 0xb10006ff; 0xba150273; 0xba160294; 0x9a170021;
  0x6eb61e00; 0xd3607df7; 0x8b0f02ef; 0xd360fdf7; 0xeb0f02f7; 0xda1f01f6; 0x6eb61e21; 0x93d782d7;
  0xd360fed6; 0xab0f02d6; 0x9a1f03f5; 0x6eb61e42; 0xeb170210; 0xfa160231; 0xfa150273; 0xfa1f0294;
  0xfa1f0021; 0x6eb61e63; 0xda1f01ef; 0xd3607e17; 0x8b1002f0; 0xd360fe17; 0x6eb61e84; 0xeb1002f7;
  0xda1f0216; 0x93d782d7; 0xd360fed6; 0xab1002d6; 0x6eb61ea5; 0x9a1f03f5; 0xeb170231; 0xfa160273;
  0xfa150294; 0x3dc1b390; 0xfa1f0021; 0xfa1f01ef; 0xda1f0210; 0xd3607e37; 0x8b1102f1; 0x3dc1b791;
  0xd360fe37; 0xeb1102f7; 0xda1f0236; 0x93d782d7; 0x3dc1bb92; 0xd360fed6; 0xab1102d6; 0x9a1f03f5;
  0xeb170273; 0xfa160294; 0x3dc1bf93; 0xfa150021; 0xfa1f01ef; 0xfa1f0210; 0xda1f0231; 0xa90353f3;
  0x3dc1c394; 0xa9043fe1; 0xa90547f0; 0x9b0c7ccf; 0x9b0d7cf5; 0x3dc1c795; 0x9b0e7d16; 0x9bcc7cd7;
  0x9bcd7ce0; 0x9bce7d01; 0xab1502f7; 0x6ef73716; 0xba160000; 0x9a1f0021; 0xab0f02f0; 0xba170011;
  0x4ef986f7; 0xba000033; 0x9a1f0034; 0xab0f0231; 0xba170273; 0xba000294; 0x6eb61e00; 0x9a1f0021;
  0xeb0700c0; 0xda802400; 0xda9f23f7; 0x6eb61e21; 0xeb0c01b6; 0xda9626d6; 0x9b167c15; 0x9bd67c16;
  0xda9722f7; 0x6eb61e42; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150210; 0x6eb61e63; 0xba160231;
  0xba170273; 0xba170294; 0x9a170021; 0xeb0800c0; 0x6eb61e84; 0xda802400; 0xda9f23f7; 0xeb0c01d6;
  0xda9626d6; 0x6eb61ea5; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0x3dc1cb90;
  0xb10006ff; 0xba150231; 0xba160273; 0xba170294; 0x9a170021; 0x3dc1cf91; 0xeb0800e0; 0xda802400;
  0xda9f23f7; 0xeb0d01d6; 0x3dc1d392; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5;
  0x3dc1d793; 0xca1702d6; 0xb10006ff; 0xba150273; 0xba160294; 0x3dc1db94; 0x9a170021; 0xeb0300c6;
  0xfa0400e7; 0xfa050108; 0xda1f03e3; 0x3dc1df95; 0xb100047f; 0xca0300c6; 0xba1f00c6; 0xca0300e7;
  0x6ef73716; 0xba1f00e7; 0xca030108; 0x9a1f0108; 0xeb0c0129; 0xfa0d014a; 0x4ef986f7; 0xfa0e016b;
  0xda1f03ee; 0xb10005df; 0xca0e0129; 0x6eb61e00; 0xba1f0129; 0xca0e014a; 0xba1f014a; 0xca0e016b;
  0x9a1f016b; 0x6eb61e21; 0xca0e006e; 0xa9435bf5; 0xab1501ef; 0xba160210; 0x6eb61e42; 0xa9445bf5;
  0xba150231; 0xba160273; 0xa9455bf5; 0xba150294; 0x6eb61e63; 0xba160021; 0x9a1f03e2; 0xa90343ef;
  0xa9044ff1; 0xa90507f4; 0x6eb61e84; 0x9b097ccf; 0x9b0a7cf5; 0x9b0b7d16; 0x9bc97cd7; 0x6eb61ea5;
  0x9bca7ce0; 0x9bcb7d01; 0xab1502f7; 0xba160000; 0x9a1f0021; 0x3dc1e390; 0xab0f02f0; 0xba170011;
  0xba000033; 0x9a1f0034; 0x3dc1e791; 0xab0f0231; 0xba170273; 0xba000294; 0x9a1f0021; 0xeb0700c0;
  0x3dc1eb92; 0xda802400; 0xda9f23f7; 0xeb090156; 0xda9626d6; 0x3dc1ef93; 0x9b167c15; 0x9bd67c16;
  0xda9722f7; 0xca1702b5; 0xca1702d6; 0x3dc1f394; 0xb10006ff; 0xba150210; 0xba160231; 0xba170273;
  0x3dc1f795; 0xba170294; 0x9a170021; 0xeb0800c0; 0xda802400; 0xda9f23f7; 0x6ef73716; 0xeb090176;
  0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x4ef986f7; 0xca1702b5; 0xca1702d6; 0xb10006ff;
  0xba150231; 0x6eb61e00; 0xba160273; 0xba170294; 0x9a170021; 0xeb0800e0; 0xda802400; 0x6eb61e21;
  0xda9f23f7; 0xeb0a0176; 0xda9626d6; 0x9b167c15; 0x6eb61e42; 0x9bd67c16; 0xda9722f7; 0xca1702b5;
  0xca1702d6; 0xb10006ff; 0x6eb61e63; 0xba150273; 0xba160294; 0x9a170021; 0xa94313e3; 0x6eb61e84;
  0xa9441be5; 0xa94523e7; 0xb10005df; 0xca0e01ef; 0xba0301ef; 0x6eb61ea5; 0xca0e0210; 0xba040210;
  0xca0e0231; 0xba050231; 0x3dc1fb90; 0xca0e0273; 0xba060273; 0xca0e0294; 0xba070294; 0xca0e0021;
  0x3dc1ff91; 0xba080021; 0xba0201c9; 0xba1f01ca; 0xba1f01cb; 0x3dc20392; 0x9a1f01cc; 0xab030273;
  0xba040294; 0xba050021; 0xba060129; 0x3dc20793; 0xba07014a; 0xba08016b; 0x9a02018c; 0xd3607df7;
  0x8b0f02ef; 0x3dc20b94; 0xd360fdf7; 0xeb0f02f7; 0xda1f01f6; 0x93d782d7; 0x3dc20f95; 0xd360fed6;
  0xab0f02d6; 0x9a1f03f5; 0xeb170210; 0xfa160231; 0x6ef73716; 0xfa150273; 0xfa1f0294; 0xfa1f0021;
  0xda1f01ef; 0x4ef986f7; 0xd3607e17; 0x8b1002f0; 0xd360fe17; 0xeb1002f7; 0xda1f0216; 0x6eb61e00;
  0x93d782d7; 0xd360fed6; 0xab1002d6; 0x9a1f03f5; 0x6eb61e21; 0xeb170231; 0xfa160273; 0xfa150294;
  0xfa1f0021; 0xfa1f01ef; 0x6eb61e42; 0xda1f0210; 0xd3607e37; 0x8b1102f1; 0xd360fe37; 0x6eb61e63;
  0xeb1102f7; 0xda1f0236; 0x93d782d7; 0xd360fed6; 0xab1102d6; 0x6eb61e84; 0x9a1f03f5; 0xeb170273;
  0xfa160294; 0xfa150021; 0x6eb61ea5; 0xfa1f01ef; 0xfa1f0210; 0xda1f0231; 0xab0f0129; 0xba10014a;
  0x3dc21390; 0xba11016b; 0x9a1f018c; 0x91000596; 0xd3607ed5; 0xeb1502c0; 0x3dc21791; 0xda1f02b5;
  0xab000273; 0xba150294; 0xba160021; 0x3dc21b92; 0xba1f0129; 0xba1f014a; 0xba1f016b; 0xda9f23f6;
  0xb2407ff7; 0x3dc21f93; 0x8a1602f7; 0xab170273; 0xca1602f7; 0xba170294; 0x3dc22394; 0x92800037;
  0x8a1602f7; 0xba170021; 0xba160129; 0xba16014a; 0x3dc22795; 0x9a16016b; 0xa90353f3; 0xa90427e1;
  0xa9052fea; 0x6ef73716; 0xa9461be5; 0xa9400f24; 0xeb0400a5; 0xfa0300c6; 0xa94723e7; 0x4ef986f7;
  0xa9410f24; 0xfa0400e7; 0xfa030108; 0xa9482be9; 0x6eb61e00; 0xa9420f24; 0xfa040129; 0xfa03014a;
  0xda9f23e3; 0xb2407fe4; 0x6eb61e21; 0x8a030084; 0xab0400a5; 0xca030084; 0xba0400c6; 0x92800024;
  0x6eb61e42; 0x8a030084; 0xba0400e7; 0xba030108; 0xba030129; 0x6eb61e63; 0x9a03014a; 0xa90f1be5;
  0xa91023e7; 0xa9112be9; 0xa9431be5; 0x6eb61e84; 0xa9430f24; 0xeb0400a5; 0xfa0300c6; 0xa94423e7;
  0x6eb61ea5; 0xa9440f24; 0xfa0400e7; 0xfa030108; 0xa9452be9; 0xa9450f24; 0x3dc22b90; 0xfa040129;
  0xfa03014a; 0xda9f23e3; 0xb2407fe4; 0x3dc22f91; 0x8a030084; 0xab0400a5; 0xca030084; 0xba0400c6;
  0x92800024; 0x3dc23392; 0x8a030084; 0xba0400e7; 0xba030108; 0xba030129; 0x3dc23793; 0x9a03014a;
  0xa9031be5; 0xa90423e7; 0xa9052be9; 0xa94f0fe2; 0x3dc23b94; 0xa95017e4; 0xa9511fe6; 0x9b037c4e;
  0x9b047c4f; 0x3dc23f95; 0x9b047c70; 0x9b027c48; 0x9b037c6a; 0x9b047c8c; 0x9bc37c51; 0x6ef73716;
  0xab1101ef; 0x9bc47c51; 0xba110210; 0x9bc47c71; 0xba1f0231; 0x4ef986f7; 0x9bc27c49; 0x9bc37c6b;
  0x9bc47c8d; 0xab0e01ce; 0x6eb61e00; 0xba0f01ef; 0xba100210; 0xba110231; 0x9a1f01ad; 0xab0e0129;
  0x6eb61e21; 0xba0f014a; 0xba10016b; 0xba11018c; 0x9a1f01ad; 0x6eb61e42; 0xd3607d10; 0x8b080208;
  0xd360fd10; 0xeb080210; 0xda1f010f; 0x6eb61e63; 0x93d081f0; 0xd360fdef; 0xab0801ef; 0x9a1f03ee;
  0x6eb61e84; 0xeb100129; 0xfa0f014a; 0xfa0e016b; 0xfa1f018c; 0xfa1f01ad; 0x6eb61ea5; 0xda1f0108;
  0xd3607d30; 0x8b090209; 0xd360fd30; 0x3dc24390; 0xeb090210; 0xda1f012f; 0x93d081f0; 0xd360fdef;
  0xab0901ef; 0x3dc24791; 0x9a1f03ee; 0xeb10014a; 0xfa0f016b; 0xfa0e018c; 0x3dc24b92; 0xfa1f01ad;
  0xfa1f0108; 0xda1f0129; 0xd3607d50; 0x8b0a020a; 0x3dc24f93; 0xd360fd50; 0xeb0a0210; 0xda1f014f;
  0x93d081f0; 0xd360fdef; 0x3dc25394; 0xab0a01ef; 0x9a1f03ee; 0xeb10016b; 0xfa0f018c; 0x3dc25795;
  0xfa0e01ad; 0xfa1f0108; 0xfa1f0129; 0xda1f014a; 0xa90933eb; 0x6ef73716; 0xa90a23ed; 0xa90b2be9;
  0x9b057c48; 0x9b067c6e; 0x4ef986f7; 0x9b077c8f; 0x9bc57c50; 0x9bc67c71; 0x9bc77c81; 0xab0e0210;
  0x6eb61e00; 0xba0f0231; 0x9a1f0021; 0xab080209; 0xba10022a; 0x6eb61e21; 0xba11002b; 0x9a1f002c;
  0xab08014a; 0xba10016b; 0xba11018c; 0x6eb61e42; 0x9a1f002d; 0xeb030051; 0xda912631; 0xda9f23ee;
  0x6eb61e63; 0xeb0500cf; 0xda8f25ef; 0x9b0f7e30; 0x9bcf7e2f; 0xda8e21ce; 0x6eb61e84; 0xca0e0210;
  0xca0e01ef; 0xb10005df; 0xba100129; 0xba0f014a; 0x6eb61ea5; 0xba0e016b; 0xba0e018c; 0x9a0e01ad;
  0xeb040051; 0x3dc25b90; 0xda912631; 0xda9f23ee; 0xeb0500ef; 0xda8f25ef; 0x9b0f7e30; 0x3dc25f91;
  0x9bcf7e2f; 0xda8e21ce; 0xca0e0210; 0xca0e01ef; 0x3dc26392; 0xb10005df; 0xba10014a; 0xba0f016b;
  0xba0e018c; 0x9a0e01ad; 0x3dc26793; 0xeb040071; 0xda912631; 0xda9f23ee; 0xeb0600ef; 0x3dc26b94;
  0xda8f25ef; 0x9b0f7e30; 0x9bcf7e2f; 0xda8e21ce; 0xca0e0210; 0x3dc26f95; 0xca0e01ef; 0xb10005df;
  0xba10016b; 0xba0f018c; 0x6ef73716; 0x9a0e01ad; 0xab080108; 0xba090129; 0xba0a014a; 0xba0b016b;
  0x4ef986f7; 0xba0c018c; 0xba0d01ad; 0x9a1f03f1; 0xa9490fe2; 0x6eb61e00; 0xab020108; 0xba030129;
  0xa94a0fe2; 0xba02014a; 0xba03016b; 0x6eb61e21; 0xa94b0fe2; 0xba02018c; 0xba0301ad; 0x9a1f0231;
  0xd3607d04; 0x6eb61e42; 0x8b080088; 0xd360fd04; 0xeb080084; 0xda1f0103; 0x6eb61e63; 0x93c48064;
  0xd360fc63; 0xab080063; 0x9a1f03e2; 0xeb040129; 0x6eb61e84; 0xfa03014a; 0xfa02016b; 0xfa1f018c;
  0xfa1f01ad; 0x6eb61ea5; 0xda1f0108; 0xd3607d24; 0x8b090089; 0xd360fd24; 0xeb090084; 0x3dc27390;
  0xda1f0123; 0x93c48064; 0xd360fc63; 0xab090063; 0x3dc27791; 0x9a1f03e2; 0xeb04014a; 0xfa03016b;
  0xfa02018c; 0xfa1f01ad; 0x3dc27b92; 0xfa1f0108; 0xda1f0129; 0xd3607d44; 0x8b0a008a; 0x3dc27f93;
  0xd360fd44; 0xeb0a0084; 0xda1f0143; 0x93c48064; 0xd360fc63; 0x3dc28394; 0xab0a0063; 0x9a1f03e2;
  0xeb04016b; 0xfa03018c; 0x3dc28795; 0xfa0201ad; 0xfa1f0108; 0xfa1f0129; 0xda1f014a; 0xab080231;
  0x6ef73716; 0xba1f0128; 0xba1f0149; 0xba1f03ea; 0x9b057ca1; 0xab01016b; 0x4ef986f7; 0x9b067cce;
  0x9b077cef; 0x9bc57ca1; 0xba01018c; 0x6eb61e00; 0x9bc67cc1; 0xba0e01ad; 0xba010231; 0x9bc77ce1;
  0xba0f0108; 0x6eb61e21; 0xba010129; 0x9a1f014a; 0x9b067ca1; 0x9b077cae; 0x6eb61e42; 0x9b077ccf;
  0x9bc67cb0; 0xab1001ce; 0x9bc77cb0; 0xba1001ef; 0x6eb61e63; 0x9bc77cd0; 0x9a1f0210; 0xab010021;
  0xba0e01ce; 0x6eb61e84; 0xba0f01ef; 0xba100210; 0x9a1f03e5; 0xab01018c; 0xba0e01ad; 0x6eb61ea5;
  0xba0f0231; 0xba100108; 0xba050129; 0x9a1f014a; 0x3dc28b90; 0xb26083e1; 0xb2407fee; 0xd280002f;
  0xab01017f; 0xba0e019f; 0x3dc28f91; 0xba0f01bf; 0xba1f023f; 0xba1f011f; 0xba1f013f; 0x9a1f014a;
  0x3dc29392; 0xcb0a03ea; 0x8a0a0021; 0xab01016b; 0x8a0a01ce; 0x3dc29793; 0xba0e018c; 0x8a0a01ef;
  0xba0f01ad; 0xba1f0231; 0xba1f0108; 0x3dc29b94; 0x9a1f0129; 0xa90933eb; 0xa90a47ed; 0xa90b27e8;
  0x3dc29f95; 0xa9430fe2; 0xa94417e4; 0xa9451fe6; 0x9b037c4e; 0x9b047c4f; 0x6ef73716; 0x9b047c70;
  0x9b027c48; 0x9b037c6a; 0x9b047c8c; 0x4ef986f7; 0x9bc37c51; 0xab1101ef; 0x9bc47c51; 0xba110210;
  0x9bc47c71; 0x6eb61e00; 0xba1f0231; 0x9bc27c49; 0x9bc37c6b; 0x9bc47c8d; 0x6eb61e21; 0xab0e01ce;
  0xba0f01ef; 0xba100210; 0xba110231; 0x9a1f01ad; 0x6eb61e42; 0xab0e0129; 0xba0f014a; 0xba10016b;
  0xba11018c; 0x6eb61e63; 0x9a1f01ad; 0xd3607d10; 0x8b080208; 0xd360fd10; 0xeb080210; 0x6eb61e84;
  0xda1f010f; 0x93d081f0; 0xd360fdef; 0xab0801ef; 0x9a1f03ee; 0x6eb61ea5; 0xeb100129; 0xfa0f014a;
  0xfa0e016b; 0xfa1f018c; 0x3dc2a390; 0xfa1f01ad; 0xda1f0108; 0xd3607d30; 0x8b090209; 0xd360fd30;
  0x3dc2a791; 0xeb090210; 0xda1f012f; 0x93d081f0; 0xd360fdef; 0x3dc2ab92; 0xab0901ef; 0x9a1f03ee;
  0xeb10014a; 0xfa0f016b; 0xfa0e018c; 0x3dc2af93; 0xfa1f01ad; 0xfa1f0108; 0xda1f0129; 0xd3607d50;
  0x3dc2b394; 0x8b0a020a; 0xd360fd50; 0xeb0a0210; 0xda1f014f; 0x93d081f0; 0x3dc2b795; 0xd360fdef;
  0xab0a01ef; 0x9a1f03ee; 0xeb10016b; 0x6ef73716; 0xfa0f018c; 0xfa0e01ad; 0xfa1f0108; 0xfa1f0129;
  0xda1f014a; 0x4ef986f7; 0xa90033eb; 0xa90123ed; 0xa9022be9; 0x9b057c48; 0x6eb61e00; 0x9b067c6e;
  0x9b077c8f; 0x9bc57c50; 0x9bc67c71; 0x9bc77c81; 0x6eb61e21; 0xab0e0210; 0xba0f0231; 0x9a1f0021;
  0xab080209; 0xba10022a; 0x6eb61e42; 0xba11002b; 0x9a1f002c; 0xab08014a; 0xba10016b; 0x6eb61e63;
  0xba11018c; 0x9a1f002d; 0xeb030051; 0xda912631; 0xda9f23ee; 0x6eb61e84; 0xeb0500cf; 0xda8f25ef;
  0x9b0f7e30; 0x9bcf7e2f; 0x6eb61ea5; 0xda8e21ce; 0xca0e0210; 0xca0e01ef; 0xb10005df; 0xba100129;
  0x3dc2bb90; 0xba0f014a; 0xba0e016b; 0xba0e018c; 0x9a0e01ad; 0x3dc2bf91; 0xeb040051; 0xda912631;
  0xda9f23ee; 0xeb0500ef; 0xda8f25ef; 0x3dc2c392; 0x9b0f7e30; 0x9bcf7e2f; 0xda8e21ce; 0xca0e0210;
  0x3dc2c793; 0xca0e01ef; 0xb10005df; 0xba10014a; 0xba0f016b; 0xba0e018c; 0x3dc2cb94; 0x9a0e01ad;
  0xeb040071; 0xda912631; 0xda9f23ee; 0xeb0600ef; 0x3dc2cf95; 0xda8f25ef; 0x9b0f7e30; 0x9bcf7e2f;
  0xda8e21ce; 0x6ef73716; 0xca0e0210; 0xca0e01ef; 0xb10005df; 0xba10016b; 0xba0f018c; 0x4ef986f7;
  0x9a0e01ad; 0xab080108; 0xba090129; 0xba0a014a; 0x6eb61e00; 0xba0b016b; 0xba0c018c; 0xba0d01ad;
  0x9a1f03f1; 0xa9400fe2; 0x6eb61e21; 0xab020108; 0xba030129; 0xa9410fe2; 0xba02014a; 0x6eb61e42;
  0xba03016b; 0xa9420fe2; 0xba02018c; 0xba0301ad; 0x9a1f0231; 0x6eb61e63; 0xd3607d04; 0x8b080088;
  0xd360fd04; 0xeb080084; 0x6eb61e84; 0xda1f0103; 0x93c48064; 0xd360fc63; 0xab080063; 0x9a1f03e2;
  0x6eb61ea5; 0xeb040129; 0xfa03014a; 0xfa02016b; 0xfa1f018c; 0x3dc2d390; 0xfa1f01ad; 0xda1f0108;
  0xd3607d24; 0x8b090089; 0xd360fd24; 0x3dc2d791; 0xeb090084; 0xda1f0123; 0x93c48064; 0xd360fc63;
  0xab090063; 0x3dc2db92; 0x9a1f03e2; 0xeb04014a; 0xfa03016b; 0xfa02018c; 0x3dc2df93; 0xfa1f01ad;
  0xfa1f0108; 0xda1f0129; 0xd3607d44; 0x8b0a008a; 0x3dc2e394; 0xd360fd44; 0xeb0a0084; 0xda1f0143;
  0x93c48064; 0x3dc2e795; 0xd360fc63; 0xab0a0063; 0x9a1f03e2; 0xeb04016b; 0xfa03018c; 0x6ef73716;
  0xfa0201ad; 0xfa1f0108; 0xfa1f0129; 0xda1f014a; 0x4ef986f7; 0xab080231; 0xba1f0128; 0xba1f0149;
  0xba1f03ea; 0x9b057ca1; 0x6eb61e00; 0xab01016b; 0x9b067cce; 0x9b077cef; 0x9bc57ca1; 0x6eb61e21;
  0xba01018c; 0x9bc67cc1; 0xba0e01ad; 0xba010231; 0x9bc77ce1; 0x6eb61e42; 0xba0f0108; 0xba010129;
  0x9a1f014a; 0x9b067ca1; 0x6eb61e63; 0x9b077cae; 0x9b077ccf; 0x9bc67cb0; 0xab1001ce; 0x9bc77cb0;
  0x6eb61e84; 0xba1001ef; 0x9bc77cd0; 0x9a1f0210; 0xab010021; 0xba0e01ce; 0x6eb61ea5; 0xba0f01ef;
  0xba100210; 0x9a1f03e5; 0xab01018c; 0x3dc2eb90; 0xba0e01ad; 0xba0f0231; 0xba100108; 0xba050129;
  0x9a1f014a; 0x3dc2ef91; 0xb26083e1; 0xb2407fee; 0xd280002f; 0xab01017f; 0x3dc2f392; 0xba0e019f;
  0xba0f01bf; 0xba1f023f; 0xba1f011f; 0xba1f013f; 0x3dc2f793; 0x9a1f014a; 0xcb0a03ea; 0x8a0a0021;
  0xab01016b; 0x3dc2fb94; 0x8a0a01ce; 0xba0e018c; 0x8a0a01ef; 0xba0f01ad; 0xba1f0231; 0x3dc2ff95;
  0xba1f0108; 0x9a1f0129; 0xa90033eb; 0xa90147ed; 0x6ef73716; 0xa90227e8; 0xa94913e3; 0xa94a1be5;
  0xa94b23e7; 0xa9402b29; 0x4ef986f7; 0xa941332b; 0xa9423b2d; 0x9b097c6f; 0x9b0a7c95; 0x9b0b7cb6;
  0x6eb61e00; 0x9bc97c77; 0x9bca7c80; 0x9bcb7ca1; 0xab1502f7; 0x6eb61e21; 0xba160000; 0x9a1f0021;
  0xab0f02f0; 0xba170011; 0xba000033; 0x6eb61e42; 0x9a1f0034; 0xab0f0231; 0xba170273; 0xba000294;
  0x6eb61e63; 0x9a1f0021; 0xeb040060; 0xda802400; 0xda9f23f7; 0xeb090156; 0x6eb61e84; 0xda9626d6;
  0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x6eb61ea5; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150210;
  0xba160231; 0x3dc30390; 0xba170273; 0xba170294; 0x9a170021; 0xeb050060; 0x3dc30791; 0xda802400;
  0xda9f23f7; 0xeb090176; 0xda9626d6; 0x9b167c15; 0x3dc30b92; 0x9bd67c16; 0xda9722f7; 0xca1702b5;
  0xca1702d6; 0x3dc30f93; 0xb10006ff; 0xba150231; 0xba160273; 0xba170294; 0x9a170021; 0x3dc31394;
  0xeb050080; 0xda802400; 0xda9f23f7; 0xeb0a0176; 0xda9626d6; 0x3dc31795; 0x9b167c15; 0x9bd67c16;
  0xda9722f7; 0xca1702b5; 0x6ef73716; 0xca1702d6; 0xb10006ff; 0xba150273; 0xba160294; 0x9a170021;
  0x4ef986f7; 0xd3607df7; 0x8b0f02ef; 0xd360fdf7; 0xeb0f02f7; 0x6eb61e00; 0xda1f01f6; 0x93d782d7;
  0xd360fed6; 0xab0f02d6; 0x9a1f03f5; 0x6eb61e21; 0xeb170210; 0xfa160231; 0xfa150273; 0xfa1f0294;
  0x6eb61e42; 0xfa1f0021; 0xda1f01ef; 0xd3607e17; 0x8b1002f0; 0xd360fe17; 0x6eb61e63; 0xeb1002f7;
  0xda1f0216; 0x93d782d7; 0xd360fed6; 0x6eb61e84; 0xab1002d6; 0x9a1f03f5; 0xeb170231; 0xfa160273;
  0xfa150294; 0x6eb61ea5; 0xfa1f0021; 0xfa1f01ef; 0xda1f0210; 0xd3607e37; 0x3dc31b90; 0x8b1102f1;
  0xd360fe37; 0xeb1102f7; 0xda1f0236; 0x93d782d7; 0x3dc31f91; 0xd360fed6; 0xab1102d6; 0x9a1f03f5;
  0xeb170273; 0xfa160294; 0x3dc32392; 0xfa150021; 0xfa1f01ef; 0xfa1f0210; 0xda1f0231; 0x3dc32793;
  0xa90c53f3; 0xa90d3fe1; 0xa90e47f0; 0x9b0c7ccf; 0x9b0d7cf5; 0x3dc32b94; 0x9b0e7d16; 0x9bcc7cd7;
  0x9bcd7ce0; 0x9bce7d01; 0x3dc32f95; 0xab1502f7; 0xba160000; 0x9a1f0021; 0xab0f02f0; 0xba170011;
  0x6ef73716; 0xba000033; 0x9a1f0034; 0xab0f0231; 0xba170273; 0x4ef986f7; 0xba000294; 0x9a1f0021;
  0xeb0700c0; 0xda802400; 0xda9f23f7; 0x6eb61e00; 0xeb0c01b6; 0xda9626d6; 0x9b167c15; 0x9bd67c16;
  0x6eb61e21; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150210; 0x6eb61e42; 0xba160231;
  0xba170273; 0xba170294; 0x9a170021; 0xeb0800c0; 0x6eb61e63; 0xda802400; 0xda9f23f7; 0xeb0c01d6;
  0xda9626d6; 0x6eb61e84; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0x6eb61ea5;
  0xb10006ff; 0xba150231; 0xba160273; 0xba170294; 0x3dc33390; 0x9a170021; 0xeb0800e0; 0xda802400;
  0xda9f23f7; 0xeb0d01d6; 0x3dc33791; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x3dc33b92;
  0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150273; 0xba160294; 0x3dc33f93; 0x9a170021; 0xeb0300c6;
  0xfa0400e7; 0xfa050108; 0x3dc34394; 0xda1f03e3; 0xb100047f; 0xca0300c6; 0xba1f00c6; 0xca0300e7;
  0x3dc34795; 0xba1f00e7; 0xca030108; 0x9a1f0108; 0xeb0c0129; 0x6ef73716; 0xfa0d014a; 0xfa0e016b;
  0xda1f03ee; 0xb10005df; 0xca0e0129; 0x4ef986f7; 0xba1f0129; 0xca0e014a; 0xba1f014a; 0xca0e016b;
  0x9a1f016b; 0x6eb61e00; 0xca0e006e; 0xa94c5bf5; 0xab1501ef; 0xba160210; 0x6eb61e21; 0xa94d5bf5;
  0xba150231; 0xba160273; 0xa94e5bf5; 0xba150294; 0x6eb61e42; 0xba160021; 0x9a1f03e2; 0xa90c43ef;
  0xa90d4ff1; 0x6eb61e63; 0xa90e07f4; 0x9b097ccf; 0x9b0a7cf5; 0x9b0b7d16; 0x9bc97cd7; 0x6eb61e84;
  0x9bca7ce0; 0x9bcb7d01; 0xab1502f7; 0xba160000; 0x6eb61ea5; 0x9a1f0021; 0xab0f02f0; 0xba170011;
  0xba000033; 0x9a1f0034; 0x3dc34b90; 0xab0f0231; 0xba170273; 0xba000294; 0x9a1f0021; 0x3dc34f91;
  0xeb0700c0; 0xda802400; 0xda9f23f7; 0xeb090156; 0xda9626d6; 0x3dc35392; 0x9b167c15; 0x9bd67c16;
  0xda9722f7; 0xca1702b5; 0x3dc35793; 0xca1702d6; 0xb10006ff; 0xba150210; 0xba160231; 0xba170273;
  0x3dc35b94; 0xba170294; 0x9a170021; 0xeb0800c0; 0xda802400; 0xda9f23f7; 0x3dc35f95; 0xeb090176;
  0xda9626d6; 0x9b167c15; 0x9bd67c16; 0x6ef73716; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff;
  0xba150231; 0x4ef986f7; 0xba160273; 0xba170294; 0x9a170021; 0xeb0800e0; 0x6eb61e00; 0xda802400;
  0xda9f23f7; 0xeb0a0176; 0xda9626d6; 0x9b167c15; 0x6eb61e21; 0x9bd67c16; 0xda9722f7; 0xca1702b5;
  0xca1702d6; 0x6eb61e42; 0xb10006ff; 0xba150273; 0xba160294; 0x9a170021; 0xa94c13e3; 0x6eb61e63;
  0xa94d1be5; 0xa94e23e7; 0xb10005df; 0xca0e01ef; 0x6eb61e84; 0xba0301ef; 0xca0e0210; 0xba040210;
  0xca0e0231; 0xba050231; 0x6eb61ea5; 0xca0e0273; 0xba060273; 0xca0e0294; 0xba070294; 0xca0e0021;
  0x3dc36390; 0xba080021; 0xba0201c9; 0xba1f01ca; 0xba1f01cb; 0x3dc36791; 0x9a1f01cc; 0xab030273;
  0xba040294; 0xba050021; 0xba060129; 0x3dc36b92; 0xba07014a; 0xba08016b; 0x9a02018c; 0xd3607df7;
  0x3dc36f93; 0x8b0f02ef; 0xd360fdf7; 0xeb0f02f7; 0xda1f01f6; 0x93d782d7; 0x3dc37394; 0xd360fed6;
  0xab0f02d6; 0x9a1f03f5; 0xeb170210; 0x3dc37795; 0xfa160231; 0xfa150273; 0xfa1f0294; 0xfa1f0021;
  0xda1f01ef; 0x6ef73716; 0xd3607e17; 0x8b1002f0; 0xd360fe17; 0xeb1002f7; 0x4ef986f7; 0xda1f0216;
  0x93d782d7; 0xd360fed6; 0xab1002d6; 0x9a1f03f5; 0x6eb61e00; 0xeb170231; 0xfa160273; 0xfa150294;
  0xfa1f0021; 0x6eb61e21; 0xfa1f01ef; 0xda1f0210; 0xd3607e37; 0x8b1102f1; 0xd360fe37; 0x6eb61e42;
  0xeb1102f7; 0xda1f0236; 0x93d782d7; 0xd360fed6; 0xab1102d6; 0x6eb61e63; 0x9a1f03f5; 0xeb170273;
  0xfa160294; 0xfa150021; 0x6eb61e84; 0xfa1f01ef; 0xfa1f0210; 0xda1f0231; 0xab0f0129; 0xba10014a;
  0x6eb61ea5; 0xba11016b; 0x9a1f018c; 0x91000596; 0xd3607ed5; 0x3dc37b90; 0xeb1502c0; 0xda1f02b5;
  0xab000273; 0xba150294; 0xba160021; 0x3dc37f91; 0xba1f0129; 0xba1f014a; 0xba1f016b; 0xda9f23f6;
  0x3dc38392; 0xb2407ff7; 0x8a1602f7; 0xab170273; 0xca1602f7; 0xba170294; 0x3dc38793; 0x92800037;
  0x8a1602f7; 0xba170021; 0xba160129; 0x3dc38b94; 0xba16014a; 0x9a16016b; 0xa90c53f3; 0xa90d27e1;
  0xa90e2fea; 0x3dc38f95; 0xa94913e3; 0xa94a1be5; 0xa94b23e7; 0xa9462be9; 0x6ef73716; 0xa94733eb;
  0xa9483bed; 0x9b097c6f; 0x9b0a7c95; 0x9b0b7cb6; 0x4ef986f7; 0x9bc97c77; 0x9bca7c80; 0x9bcb7ca1;
  0xab1502f7; 0xba160000; 0x6eb61e00; 0x9a1f0021; 0xab0f02f0; 0xba170011; 0xba000033; 0x6eb61e21;
  0x9a1f0034; 0xab0f0231; 0xba170273; 0xba000294; 0x9a1f0021; 0x6eb61e42; 0xeb040060; 0xda802400;
  0xda9f23f7; 0xeb090156; 0x6eb61e63; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5;
  0x6eb61e84; 0xca1702d6; 0xb10006ff; 0xba150210; 0xba160231; 0x6eb61ea5; 0xba170273; 0xba170294;
  0x9a170021; 0xeb050060; 0xda802400; 0x3dc39390; 0xda9f23f7; 0xeb090176; 0xda9626d6; 0x9b167c15;
  0x3dc39791; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0x3dc39b92; 0xba150231;
  0xba160273; 0xba170294; 0x9a170021; 0xeb050080; 0x3dc39f93; 0xda802400; 0xda9f23f7; 0xeb0a0176;
  0xda9626d6; 0x3dc3a394; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0x3dc3a795;
  0xb10006ff; 0xba150273; 0xba160294; 0x9a170021; 0x6ef73716; 0xd3607df7; 0x8b0f02ef; 0xd360fdf7;
  0xeb0f02f7; 0xda1f01f6; 0x4ef986f7; 0x93d782d7; 0xd360fed6; 0xab0f02d6; 0x9a1f03f5; 0x6eb61e00;
  0xeb170210; 0xfa160231; 0xfa150273; 0xfa1f0294; 0xfa1f0021; 0x6eb61e21; 0xda1f01ef; 0xd3607e17;
  0x8b1002f0; 0xd360fe17; 0x6eb61e42; 0xeb1002f7; 0xda1f0216; 0x93d782d7; 0xd360fed6; 0xab1002d6;
  0x6eb61e63; 0x9a1f03f5; 0xeb170231; 0xfa160273; 0xfa150294; 0x6eb61e84; 0xfa1f0021; 0xfa1f01ef;
  0xda1f0210; 0xd3607e37; 0x8b1102f1; 0x6eb61ea5; 0xd360fe37; 0xeb1102f7; 0xda1f0236; 0x93d782d7;
  0xd360fed6; 0x3dc3ab90; 0xab1102d6; 0x9a1f03f5; 0xeb170273; 0xfa160294; 0x3dc3af91; 0xfa150021;
  0xfa1f01ef; 0xfa1f0210; 0xda1f0231; 0xa90653f3; 0x3dc3b392; 0xa9073fe1; 0xa90847f0; 0x9b0c7ccf;
  0x9b0d7cf5; 0x3dc3b793; 0x9b0e7d16; 0x9bcc7cd7; 0x9bcd7ce0; 0x9bce7d01; 0xab1502f7; 0x3dc3bb94;
  0xba160000; 0x9a1f0021; 0xab0f02f0; 0xba170011; 0x3dc3bf95; 0xba000033; 0x9a1f0034; 0xab0f0231;
  0xba170273; 0xba000294; 0x6ef73716; 0x9a1f0021; 0xeb0700c0; 0xda802400; 0xda9f23f7; 0x4ef986f7;
  0xeb0c01b6; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x6eb61e00; 0xca1702b5; 0xca1702d6;
  0xb10006ff; 0xba150210; 0x6eb61e21; 0xba160231; 0xba170273; 0xba170294; 0x9a170021; 0xeb0800c0;
  0x6eb61e42; 0xda802400; 0xda9f23f7; 0xeb0c01d6; 0xda9626d6; 0x9b167c15; 0x6eb61e63; 0x9bd67c16;
  0xda9722f7; 0xca1702b5; 0xca1702d6; 0x6eb61e84; 0xb10006ff; 0xba150231; 0xba160273; 0xba170294;
  0x9a170021; 0x6eb61ea5; 0xeb0800e0; 0xda802400; 0xda9f23f7; 0xeb0d01d6; 0x3dc3c390; 0xda9626d6;
  0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0x3dc3c791; 0xca1702d6; 0xb10006ff; 0xba150273;
  0xba160294; 0x3dc3cb92; 0x9a170021; 0xeb0300c6; 0xfa0400e7; 0xfa050108; 0xda1f03e3; 0x3dc3cf93;
  0xb100047f; 0xca0300c6; 0xba1f00c6; 0xca0300e7; 0x3dc3d394; 0xba1f00e7; 0xca030108; 0x9a1f0108;
  0xeb0c0129; 0xfa0d014a; 0x3dc3d795; 0xfa0e016b; 0xda1f03ee; 0xb10005df; 0xca0e0129; 0xba1f0129;
  0x6ef73716; 0xca0e014a; 0xba1f014a; 0xca0e016b; 0x9a1f016b; 0x4ef986f7; 0xca0e006e; 0xa9465bf5;
  0xab1501ef; 0xba160210; 0xa9475bf5; 0x6eb61e00; 0xba150231; 0xba160273; 0xa9485bf5; 0xba150294;
  0x6eb61e21; 0xba160021; 0x9a1f03e2; 0xa90643ef; 0xa9074ff1; 0xa90807f4; 0x6eb61e42; 0x9b097ccf;
  0x9b0a7cf5; 0x9b0b7d16; 0x9bc97cd7; 0x6eb61e63; 0x9bca7ce0; 0x9bcb7d01; 0xab1502f7; 0xba160000;
  0x9a1f0021; 0x6eb61e84; 0xab0f02f0; 0xba170011; 0xba000033; 0x9a1f0034; 0x6eb61ea5; 0xab0f0231;
  0xba170273; 0xba000294; 0x9a1f0021; 0xeb0700c0; 0x3dc3db90; 0xda802400; 0xda9f23f7; 0xeb090156;
  0xda9626d6; 0x3dc3df91; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0x3dc3e392;
  0xb10006ff; 0xba150210; 0xba160231; 0xba170273; 0xba170294; 0x3dc3e793; 0x9a170021; 0xeb0800c0;
  0xda802400; 0xda9f23f7; 0x3dc3eb94; 0xeb090176; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7;
  0x3dc3ef95; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150231; 0x6ef73716; 0xba160273; 0xba170294;
  0x9a170021; 0xeb0800e0; 0xda802400; 0x4ef986f7; 0xda9f23f7; 0xeb0a0176; 0xda9626d6; 0x9b167c15;
  0x6eb61e00; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0x6eb61e21; 0xba150273;
  0xba160294; 0x9a170021; 0xa94613e3; 0x6eb61e42; 0xa9471be5; 0xa94823e7; 0xb10005df; 0xca0e01ef;
  0xba0301ef; 0x6eb61e63; 0xca0e0210; 0xba040210; 0xca0e0231; 0xba050231; 0x6eb61e84; 0xca0e0273;
  0xba060273; 0xca0e0294; 0xba070294; 0xca0e0021; 0x6eb61ea5; 0xba080021; 0xba0201c9; 0xba1f01ca;
  0xba1f01cb; 0x9a1f01cc; 0x3dc3f390; 0xab030273; 0xba040294; 0xba050021; 0xba060129; 0x3dc3f791;
  0xba07014a; 0xba08016b; 0x9a02018c; 0xd3607df7; 0x8b0f02ef; 0x3dc3fb92; 0xd360fdf7; 0xeb0f02f7;
  0xda1f01f6; 0x93d782d7; 0x3dc3ff93; 0xd360fed6; 0xab0f02d6; 0x9a1f03f5; 0xeb170210; 0xfa160231;
  0x3dc40394; 0xfa150273; 0xfa1f0294; 0xfa1f0021; 0xda1f01ef; 0x3dc40795; 0xd3607e17; 0x8b1002f0;
  0xd360fe17; 0xeb1002f7; 0xda1f0216; 0x6ef73716; 0x93d782d7; 0xd360fed6; 0xab1002d6; 0x9a1f03f5;
  0x4ef986f7; 0xeb170231; 0xfa160273; 0xfa150294; 0xfa1f0021; 0xfa1f01ef; 0x6eb61e00; 0xda1f0210;
  0xd3607e37; 0x8b1102f1; 0xd360fe37; 0xeb1102f7; 0x6eb61e21; 0xda1f0236; 0x93d782d7; 0xd360fed6;
  0xab1102d6; 0x6eb61e42; 0x9a1f03f5; 0xeb170273; 0xfa160294; 0xfa150021; 0xfa1f01ef; 0x6eb61e63;
  0xfa1f0210; 0xda1f0231; 0xab0f0129; 0xba10014a; 0x6eb61e84; 0xba11016b; 0x9a1f018c; 0x91000596;
  0xd3607ed5; 0xeb1502c0; 0x6eb61ea5; 0xda1f02b5; 0xab000273; 0xba150294; 0xba160021; 0x3dc40b90;
  0xba1f0129; 0xba1f014a; 0xba1f016b; 0xda9f23f6; 0xb2407ff7; 0x3dc40f91; 0x8a1602f7; 0xab170273;
  0xca1602f7; 0xba170294; 0x3dc41392; 0x92800037; 0x8a1602f7; 0xba170021; 0xba160129; 0xba16014a;
  0x3dc41793; 0x9a16016b; 0xa90653f3; 0xa90727e1; 0xa9082fea; 0x3dc41b94; 0xa9401be5; 0xa94c0fe4;
  0xeb0400a5; 0xfa0300c6; 0xa94123e7; 0x3dc41f95; 0xa94d0fe4; 0xfa0400e7; 0xfa030108; 0xa9422be9;
  0xa94e0fe4; 0x6ef73716; 0xfa040129; 0xfa03014a; 0xda9f23e3; 0xb2407fe4; 0x4ef986f7; 0x8a030084;
  0xab0400a5; 0xca030084; 0xba0400c6; 0x92800024; 0x6eb61e00; 0x8a030084; 0xba0400e7; 0xba030108;
  0xba030129; 0x6eb61e21; 0x9a03014a; 0xa9001be5; 0xa90123e7; 0xa9022be9; 0xa9461be5; 0x6eb61e42;
  0xa94c0fe4; 0xeb0400a5; 0xfa0300c6; 0xa94723e7; 0x6eb61e63; 0xa94d0fe4; 0xfa0400e7; 0xfa030108;
  0xa9482be9; 0xa94e0fe4; 0x6eb61e84; 0xfa040129; 0xfa03014a; 0xda9f23e3; 0xb2407fe4; 0x6eb61ea5;
  0x8a030084; 0xab0400a5; 0xca030084; 0xba0400c6; 0x92800024; 0x3dc42390; 0x8a030084; 0xba0400e7;
  0xba030108; 0xba030129; 0x3dc42791; 0x9a03014a; 0xa9091be5; 0xa90a23e7; 0xa90b2be9; 0xa94f13e3;
  0x3dc42b92; 0xa9501be5; 0xa95123e7; 0xa9462b29; 0xa947332b; 0xa9483b2d; 0x3dc42f93; 0x9b097c6f;
  0x9b0a7c95; 0x9b0b7cb6; 0x9bc97c77; 0x3dc43394; 0x9bca7c80; 0x9bcb7ca1; 0xab1502f7; 0xba160000;
  0x9a1f0021; 0x3dc43795; 0xab0f02f0; 0xba170011; 0xba000033; 0x9a1f0034; 0x6ef73716; 0xab0f0231;
  0xba170273; 0xba000294; 0x9a1f0021; 0xeb040060; 0x4ef986f7; 0xda802400; 0xda9f23f7; 0xeb090156;
  0xda9626d6; 0x6eb61e00; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0x6eb61e21;
  0xb10006ff; 0xba150210; 0xba160231; 0xba170273; 0x6eb61e42; 0xba170294; 0x9a170021; 0xeb050060;
  0xda802400; 0xda9f23f7; 0x6eb61e63; 0xeb090176; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7;
  0x6eb61e84; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150231; 0x6eb61ea5; 0xba160273; 0xba170294;
  0x9a170021; 0xeb050080; 0xda802400; 0x3dc43b90; 0xda9f23f7; 0xeb0a0176; 0xda9626d6; 0x9b167c15;
  0x3dc43f91; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0x3dc44392; 0xba150273;
  0xba160294; 0x9a170021; 0xd3607df7; 0x3dc44793; 0x8b0f02ef; 0xd360fdf7; 0xeb0f02f7; 0xda1f01f6;
  0x93d782d7; 0x3dc44b94; 0xd360fed6; 0xab0f02d6; 0x9a1f03f5; 0xeb170210; 0x3dc44f95; 0xfa160231;
  0xfa150273; 0xfa1f0294; 0xfa1f0021; 0xda1f01ef; 0x6ef73716; 0xd3607e17; 0x8b1002f0; 0xd360fe17;
  0xeb1002f7; 0x4ef986f7; 0xda1f0216; 0x93d782d7; 0xd360fed6; 0xab1002d6; 0x9a1f03f5; 0x6eb61e00;
  0xeb170231; 0xfa160273; 0xfa150294; 0xfa1f0021; 0xfa1f01ef; 0x6eb61e21; 0xda1f0210; 0xd3607e37;
  0x8b1102f1; 0xd360fe37; 0x6eb61e42; 0xeb1102f7; 0xda1f0236; 0x93d782d7; 0xd360fed6; 0xab1102d6;
  0x6eb61e63; 0x9a1f03f5; 0xeb170273; 0xfa160294; 0xfa150021; 0x6eb61e84; 0xfa1f01ef; 0xfa1f0210;
  0xda1f0231; 0xa90f53f3; 0xa9103fe1; 0x6eb61ea5; 0xa91147f0; 0x9b0c7ccf; 0x9b0d7cf5; 0x9b0e7d16;
  0x3dc45390; 0x9bcc7cd7; 0x9bcd7ce0; 0x9bce7d01; 0xab1502f7; 0xba160000; 0x3dc45791; 0x9a1f0021;
  0xab0f02f0; 0xba170011; 0xba000033; 0x3dc45b92; 0x9a1f0034; 0xab0f0231; 0xba170273; 0xba000294;
  0x9a1f0021; 0x3dc45f93; 0xeb0700c0; 0xda802400; 0xda9f23f7; 0xeb0c01b6; 0x3dc46394; 0xda9626d6;
  0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0x3dc46795; 0xca1702d6; 0xb10006ff; 0xba150210;
  0xba160231; 0xba170273; 0x6ef73716; 0xba170294; 0x9a170021; 0xeb0800c0; 0xda802400; 0x4ef986f7;
  0xda9f23f7; 0xeb0c01d6; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0x6eb61e00; 0xda9722f7; 0xca1702b5;
  0xca1702d6; 0xb10006ff; 0x6eb61e21; 0xba150231; 0xba160273; 0xba170294; 0x9a170021; 0xeb0800e0;
  0x6eb61e42; 0xda802400; 0xda9f23f7; 0xeb0d01d6; 0xda9626d6; 0x6eb61e63; 0x9b167c15; 0x9bd67c16;
  0xda9722f7; 0xca1702b5; 0xca1702d6; 0x6eb61e84; 0xb10006ff; 0xba150273; 0xba160294; 0x9a170021;
  0x6eb61ea5; 0xeb0300c6; 0xfa0400e7; 0xfa050108; 0xda1f03e3; 0xb100047f; 0x3dc46b90; 0xca0300c6;
  0xba1f00c6; 0xca0300e7; 0xba1f00e7; 0xca030108; 0x3dc46f91; 0x9a1f0108; 0xeb0c0129; 0xfa0d014a;
  0xfa0e016b; 0x3dc47392; 0xda1f03ee; 0xb10005df; 0xca0e0129; 0xba1f0129; 0xca0e014a; 0x3dc47793;
  0xba1f014a; 0xca0e016b; 0x9a1f016b; 0xca0e006e; 0x3dc47b94; 0xa94f5bf5; 0xab1501ef; 0xba160210;
  0xa9505bf5; 0xba150231; 0x3dc47f95; 0xba160273; 0xa9515bf5; 0xba150294; 0xba160021; 0x6ef73716;
  0x9a1f03e2; 0xa90f43ef; 0xa9104ff1; 0xa91107f4; 0x9b097ccf; 0x4ef986f7; 0x9b0a7cf5; 0x9b0b7d16;
  0x9bc97cd7; 0x9bca7ce0; 0x6eb61e00; 0x9bcb7d01; 0xab1502f7; 0xba160000; 0x9a1f0021; 0xab0f02f0;
  0x6eb61e21; 0xba170011; 0xba000033; 0x9a1f0034; 0xab0f0231; 0x6eb61e42; 0xba170273; 0xba000294;
  0x9a1f0021; 0xeb0700c0; 0xda802400; 0x6eb61e63; 0xda9f23f7; 0xeb090156; 0xda9626d6; 0x9b167c15;
  0x9bd67c16; 0x6eb61e84; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0x6eb61ea5; 0xba150210;
  0xba160231; 0xba170273; 0xba170294; 0x9a170021; 0x3dc48390; 0xeb0800c0; 0xda802400; 0xda9f23f7;
  0xeb090176; 0x3dc48791; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0x3dc48b92;
  0xca1702d6; 0xb10006ff; 0xba150231; 0xba160273; 0x3dc48f93; 0xba170294; 0x9a170021; 0xeb0800e0;
  0xda802400; 0xda9f23f7; 0x3dc49394; 0xeb0a0176; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0x3dc49795;
  0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150273; 0x6ef73716; 0xba160294; 0x9a170021;
  0xa94f13e3; 0xa9501be5; 0x4ef986f7; 0xa95123e7; 0xb10005df; 0xca0e01ef; 0xba0301ef; 0xca0e0210;
  0x6eb61e00; 0xba040210; 0xca0e0231; 0xba050231; 0xca0e0273; 0xba060273; 0x6eb61e21; 0xca0e0294;
  0xba070294; 0xca0e0021; 0xba080021; 0x6eb61e42; 0xba0201c9; 0xba1f01ca; 0xba1f01cb; 0x9a1f01cc;
  0xab030273; 0x6eb61e63; 0xba040294; 0xba050021; 0xba060129; 0xba07014a; 0x6eb61e84; 0xba08016b;
  0x9a02018c; 0xd3607df7; 0x8b0f02ef; 0xd360fdf7; 0x6eb61ea5; 0xeb0f02f7; 0xda1f01f6; 0x93d782d7;
  0xd360fed6; 0x3dc49b90; 0xab0f02d6; 0x9a1f03f5; 0xeb170210; 0xfa160231; 0xfa150273; 0x3dc49f91;
  0xfa1f0294; 0xfa1f0021; 0xda1f01ef; 0xd3607e17; 0x3dc4a392; 0x8b1002f0; 0xd360fe17; 0xeb1002f7;
  0xda1f0216; 0x93d782d7; 0x3dc4a793; 0xd360fed6; 0xab1002d6; 0x9a1f03f5; 0xeb170231; 0xfa160273;
  0x3dc4ab94; 0xfa150294; 0xfa1f0021; 0xfa1f01ef; 0xda1f0210; 0x3dc4af95; 0xd3607e37; 0x8b1102f1;
  0xd360fe37; 0xeb1102f7; 0xda1f0236; 0x6ef73716; 0x93d782d7; 0xd360fed6; 0xab1102d6; 0x9a1f03f5;
  0x4ef986f7; 0xeb170273; 0xfa160294; 0xfa150021; 0xfa1f01ef; 0xfa1f0210; 0x6eb61e00; 0xda1f0231;
  0xab0f0129; 0xba10014a; 0xba11016b; 0x6eb61e21; 0x9a1f018c; 0x91000596; 0xd3607ed5; 0xeb1502c0;
  0xda1f02b5; 0x6eb61e42; 0xab000273; 0xba150294; 0xba160021; 0xba1f0129; 0x6eb61e63; 0xba1f014a;
  0xba1f016b; 0xda9f23f6; 0xb2407ff7; 0x8a1602f7; 0x6eb61e84; 0xab170273; 0xca1602f7; 0xba170294;
  0x92800037; 0x6eb61ea5; 0x8a1602f7; 0xba170021; 0xba160129; 0xba16014a; 0x9a16016b; 0x3dc4b390;
  0xa90f53f3; 0xa91027e1; 0xa9112fea; 0xa9401be5; 0xa9460fe4; 0x3dc4b791; 0xeb0400a5; 0xfa0300c6;
  0xa94123e7; 0xa9470fe4; 0x3dc4bb92; 0xfa0400e7; 0xfa030108; 0xa9422be9; 0xa9480fe4; 0xfa040129;
  0x3dc4bf93; 0xfa03014a; 0xda9f23e3; 0xb2407fe4; 0x8a030084; 0x3dc4c394; 0xab0400a5; 0xca030084;
  0xba0400c6; 0x92800024; 0x8a030084; 0x3dc4c795; 0xba0400e7; 0xba030108; 0xba030129; 0x9a03014a;
  0x6ef73716; 0xa9001be5; 0xa90123e7; 0xa9022be9; 0xa94c1be5; 0xa9400fe4; 0x4ef986f7; 0xeb0400a5;
  0xfa0300c6; 0xa94d23e7; 0xa9410fe4; 0x6eb61e00; 0xfa0400e7; 0xfa030108; 0xa94e2be9; 0xa9420fe4;
  0xfa040129; 0x6eb61e21; 0xfa03014a; 0xda9f23e3; 0xb2407fe4; 0x8a030084; 0x6eb61e42; 0xab0400a5;
  0xca030084; 0xba0400c6; 0x92800024; 0x8a030084; 0x6eb61e63; 0xba0400e7; 0xba030108; 0xba030129;
  0x9a03014a; 0xa90c1be5; 0x6eb61e84; 0xa90d23e7; 0xa90e2be9; 0xa94913e3; 0xa94a1be5; 0x6eb61ea5;
  0xa94b23e7; 0xa9432b29; 0xa944332b; 0xa9453b2d; 0x9b097c6f; 0x3dc4cb90; 0x9b0a7c95; 0x9b0b7cb6;
  0x9bc97c77; 0x9bca7c80; 0x3dc4cf91; 0x9bcb7ca1; 0xab1502f7; 0xba160000; 0x9a1f0021; 0xab0f02f0;
  0x3dc4d392; 0xba170011; 0xba000033; 0x9a1f0034; 0xab0f0231; 0x3dc4d793; 0xba170273; 0xba000294;
  0x9a1f0021; 0xeb040060; 0xda802400; 0x3dc4db94; 0xda9f23f7; 0xeb090156; 0xda9626d6; 0x9b167c15;
  0x3dc4df95; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0x6ef73716; 0xba150210;
  0xba160231; 0xba170273; 0xba170294; 0x9a170021; 0x4ef986f7; 0xeb050060; 0xda802400; 0xda9f23f7;
  0xeb090176; 0x6eb61e00; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0x6eb61e21;
  0xca1702d6; 0xb10006ff; 0xba150231; 0xba160273; 0x6eb61e42; 0xba170294; 0x9a170021; 0xeb050080;
  0xda802400; 0xda9f23f7; 0x6eb61e63; 0xeb0a0176; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0x6eb61e84;
  0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150273; 0x6eb61ea5; 0xba160294; 0x9a170021;
  0xd3607df7; 0x8b0f02ef; 0x3dc4e390; 0xd360fdf7; 0xeb0f02f7; 0xda1f01f6; 0x93d782d7; 0xd360fed6;
  0x3dc4e791; 0xab0f02d6; 0x9a1f03f5; 0xeb170210; 0xfa160231; 0x3dc4eb92; 0xfa150273; 0xfa1f0294;
  0xfa1f0021; 0xda1f01ef; 0xd3607e17; 0x3dc4ef93; 0x8b1002f0; 0xd360fe17; 0xeb1002f7; 0xda1f0216;
  0x93d782d7; 0x3dc4f394; 0xd360fed6; 0xab1002d6; 0x9a1f03f5; 0xeb170231; 0x3dc4f795; 0xfa160273;
  0xfa150294; 0xfa1f0021; 0xfa1f01ef; 0xda1f0210; 0x6ef73716; 0xd3607e37; 0x8b1102f1; 0xd360fe37;
  0xeb1102f7; 0x4ef986f7; 0xda1f0236; 0x93d782d7; 0xd360fed6; 0xab1102d6; 0x9a1f03f5; 0x6eb61e00;
  0xeb170273; 0xfa160294; 0xfa150021; 0xfa1f01ef; 0x6eb61e21; 0xfa1f0210; 0xda1f0231; 0xa90953f3;
  0xa90a3fe1; 0xa90b47f0; 0x6eb61e42; 0x9b0c7ccf; 0x9b0d7cf5; 0x9b0e7d16; 0x9bcc7cd7; 0x6eb61e63;
  0x9bcd7ce0; 0x9bce7d01; 0xab1502f7; 0xba160000; 0x9a1f0021; 0x6eb61e84; 0xab0f02f0; 0xba170011;
  0xba000033; 0x9a1f0034; 0x6eb61ea5; 0xab0f0231; 0xba170273; 0xba000294; 0x9a1f0021; 0xeb0700c0;
  0x3dc4fb90; 0xda802400; 0xda9f23f7; 0xeb0c01b6; 0xda9626d6; 0x9b167c15; 0x3dc4ff91; 0x9bd67c16;
  0xda9722f7; 0xca1702b5; 0xca1702d6; 0x3dc50392; 0xb10006ff; 0xba150210; 0xba160231; 0xba170273;
  0xba170294; 0x3dc50793; 0x9a170021; 0xeb0800c0; 0xda802400; 0xda9f23f7; 0x3dc50b94; 0xeb0c01d6;
  0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x3dc50f95; 0xca1702b5; 0xca1702d6; 0xb10006ff;
  0xba150231; 0x6ef73716; 0xba160273; 0xba170294; 0x9a170021; 0xeb0800e0; 0xda802400; 0x4ef986f7;
  0xda9f23f7; 0xeb0d01d6; 0xda9626d6; 0x9b167c15; 0x6eb61e00; 0x9bd67c16; 0xda9722f7; 0xca1702b5;
  0xca1702d6; 0xb10006ff; 0x6eb61e21; 0xba150273; 0xba160294; 0x9a170021; 0xeb0300c6; 0xfa0400e7;
  0x6eb61e42; 0xfa050108; 0xda1f03e3; 0xb100047f; 0xca0300c6; 0x6eb61e63; 0xba1f00c6; 0xca0300e7;
  0xba1f00e7; 0xca030108; 0x9a1f0108; 0x6eb61e84; 0xeb0c0129; 0xfa0d014a; 0xfa0e016b; 0xda1f03ee;
  0x6eb61ea5; 0xb10005df; 0xca0e0129; 0xba1f0129; 0xca0e014a; 0xba1f014a; 0x3dc51390; 0xca0e016b;
  0x9a1f016b; 0xca0e006e; 0xa9495bf5; 0x3dc51791; 0xab1501ef; 0xba160210; 0xa94a5bf5; 0xba150231;
  0xba160273; 0x3dc51b92; 0xa94b5bf5; 0xba150294; 0xba160021; 0x9a1f03e2; 0x3dc51f93; 0xa90943ef;
  0xa90a4ff1; 0xa90b07f4; 0x9b097ccf; 0x9b0a7cf5; 0x3dc52394; 0x9b0b7d16; 0x9bc97cd7; 0x9bca7ce0;
  0x9bcb7d01; 0x3dc52795; 0xab1502f7; 0xba160000; 0x9a1f0021; 0xab0f02f0; 0xba170011; 0x6ef73716;
  0xba000033; 0x9a1f0034; 0xab0f0231; 0xba170273; 0xba000294; 0x4ef986f7; 0x9a1f0021; 0xeb0700c0;
  0xda802400; 0xda9f23f7; 0x6eb61e00; 0xeb090156; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7;
  0x6eb61e21; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150210; 0x6eb61e42; 0xba160231; 0xba170273;
  0xba170294; 0x9a170021; 0xeb0800c0; 0x6eb61e63; 0xda802400; 0xda9f23f7; 0xeb090176; 0xda9626d6;
  0x6eb61e84; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0x6eb61ea5; 0xb10006ff;
  0xba150231; 0xba160273; 0xba170294; 0x3dc52b90; 0x9a170021; 0xeb0800e0; 0xda802400; 0xda9f23f7;
  0xeb0a0176; 0x3dc52f91; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x3dc53392; 0xca1702b5;
  0xca1702d6; 0xb10006ff; 0xba150273; 0xba160294; 0x3dc53793; 0x9a170021; 0xa94913e3; 0xa94a1be5;
  0xa94b23e7; 0xb10005df; 0x3dc53b94; 0xca0e01ef; 0xba0301ef; 0xca0e0210; 0xba040210; 0x3dc53f95;
  0xca0e0231; 0xba050231; 0xca0e0273; 0xba060273; 0xca0e0294; 0x6ef73716; 0xba070294; 0xca0e0021;
  0xba080021; 0xba0201c9; 0x4ef986f7; 0xba1f01ca; 0xba1f01cb; 0x9a1f01cc; 0xab030273; 0xba040294;
  0x6eb61e00; 0xba050021; 0xba060129; 0xba07014a; 0xba08016b; 0x6eb61e21; 0x9a02018c; 0xd3607df7;
  0x8b0f02ef; 0xd360fdf7; 0xeb0f02f7; 0x6eb61e42; 0xda1f01f6; 0x93d782d7; 0xd360fed6; 0xab0f02d6;
  0x6eb61e63; 0x9a1f03f5; 0xeb170210; 0xfa160231; 0xfa150273; 0xfa1f0294; 0x6eb61e84; 0xfa1f0021;
  0xda1f01ef; 0xd3607e17; 0x8b1002f0; 0xd360fe17; 0x6eb61ea5; 0xeb1002f7; 0xda1f0216; 0x93d782d7;
  0xd360fed6; 0x3dc54390; 0xab1002d6; 0x9a1f03f5; 0xeb170231; 0xfa160273; 0xfa150294; 0x3dc54791;
  0xfa1f0021; 0xfa1f01ef; 0xda1f0210; 0xd3607e37; 0x3dc54b92; 0x8b1102f1; 0xd360fe37; 0xeb1102f7;
  0xda1f0236; 0x93d782d7; 0x3dc54f93; 0xd360fed6; 0xab1102d6; 0x9a1f03f5; 0xeb170273; 0x3dc55394;
  0xfa160294; 0xfa150021; 0xfa1f01ef; 0xfa1f0210; 0xda1f0231; 0x3dc55795; 0xab0f0129; 0xba10014a;
  0xba11016b; 0x9a1f018c; 0x6ef73716; 0x91000596; 0xd3607ed5; 0xeb1502c0; 0xda1f02b5; 0xab000273;
  0x4ef986f7; 0xba150294; 0xba160021; 0xba1f0129; 0xba1f014a; 0x6eb61e00; 0xba1f016b; 0xda9f23f6;
  0xb2407ff7; 0x8a1602f7; 0xab170273; 0x6eb61e21; 0xca1602f7; 0xba170294; 0x92800037; 0x8a1602f7;
  0xba170021; 0x6eb61e42; 0xba160129; 0xba16014a; 0x9a16016b; 0xa90953f3; 0x6eb61e63; 0xa90a27e1;
  0xa90b2fea; 0xa94313e3; 0xa9441be5; 0xa94523e7; 0x6eb61e84; 0xa94c2be9; 0xa94d33eb; 0xa94e3bed;
  0x9b097c6f; 0x6eb61ea5; 0x9b0a7c95; 0x9b0b7cb6; 0x9bc97c77; 0x9bca7c80; 0x9bcb7ca1; 0x3dc55b90;
  0xab1502f7; 0xba160000; 0x9a1f0021; 0xab0f02f0; 0x3dc55f91; 0xba170011; 0xba000033; 0x9a1f0034;
  0xab0f0231; 0xba170273; 0x3dc56392; 0xba000294; 0x9a1f0021; 0xeb040060; 0xda802400; 0x3dc56793;
  0xda9f23f7; 0xeb090156; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0x3dc56b94; 0xda9722f7; 0xca1702b5;
  0xca1702d6; 0xb10006ff; 0x3dc56f95; 0xba150210; 0xba160231; 0xba170273; 0xba170294; 0x9a170021;
  0x6ef73716; 0xeb050060; 0xda802400; 0xda9f23f7; 0xeb090176; 0xda9626d6; 0x4ef986f7; 0x9b167c15;
  0x9bd67c16; 0xda9722f7; 0xca1702b5; 0x6eb61e00; 0xca1702d6; 0xb10006ff; 0xba150231; 0xba160273;
  0xba170294; 0x6eb61e21; 0x9a170021; 0xeb050080; 0xda802400; 0xda9f23f7; 0x6eb61e42; 0xeb0a0176;
  0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x6eb61e63; 0xca1702b5; 0xca1702d6; 0xb10006ff;
  0xba150273; 0x6eb61e84; 0xba160294; 0x9a170021; 0xd3607df7; 0x8b0f02ef; 0xd360fdf7; 0x6eb61ea5;
  0xeb0f02f7; 0xda1f01f6; 0x93d782d7; 0xd360fed6; 0x3dc57390; 0xab0f02d6; 0x9a1f03f5; 0xeb170210;
  0xfa160231; 0xfa150273; 0x3dc57791; 0xfa1f0294; 0xfa1f0021; 0xda1f01ef; 0xd3607e17; 0x8b1002f0;
  0x3dc57b92; 0xd360fe17; 0xeb1002f7; 0xda1f0216; 0x93d782d7; 0x3dc57f93; 0xd360fed6; 0xab1002d6;
  0x9a1f03f5; 0xeb170231; 0xfa160273; 0x3dc58394; 0xfa150294; 0xfa1f0021; 0xfa1f01ef; 0xda1f0210;
  0x3dc58795; 0xd3607e37; 0x8b1102f1; 0xd360fe37; 0xeb1102f7; 0xda1f0236; 0x6ef73716; 0x93d782d7;
  0xd360fed6; 0xab1102d6; 0x9a1f03f5; 0x4ef986f7; 0xeb170273; 0xfa160294; 0xfa150021; 0xfa1f01ef;
  0xfa1f0210; 0x6eb61e00; 0xda1f0231; 0xa90c53f3; 0xa90d3fe1; 0xa90e47f0; 0x6eb61e21; 0x9b0c7ccf;
  0x9b0d7cf5; 0x9b0e7d16; 0x9bcc7cd7; 0x9bcd7ce0; 0x6eb61e42; 0x9bce7d01; 0xab1502f7; 0xba160000;
  0x9a1f0021; 0x6eb61e63; 0xab0f02f0; 0xba170011; 0xba000033; 0x9a1f0034; 0xab0f0231; 0x6eb61e84;
  0xba170273; 0xba000294; 0x9a1f0021; 0xeb0700c0; 0xda802400; 0x6eb61ea5; 0xda9f23f7; 0xeb0c01b6;
  0xda9626d6; 0x9b167c15; 0x3dc58b90; 0x9bd67c16; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff;
  0x3dc58f91; 0xba150210; 0xba160231; 0xba170273; 0xba170294; 0x3dc59392; 0x9a170021; 0xeb0800c0;
  0xda802400; 0xda9f23f7; 0xeb0c01d6; 0x3dc59793; 0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7;
  0x3dc59b94; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0xba150231; 0xba160273; 0x3dc59f95; 0xba170294;
  0x9a170021; 0xeb0800e0; 0xda802400; 0x6ef73716; 0xda9f23f7; 0xeb0d01d6; 0xda9626d6; 0x9b167c15;
  0x9bd67c16; 0x4ef986f7; 0xda9722f7; 0xca1702b5; 0xca1702d6; 0xb10006ff; 0x6eb61e00; 0xba150273;
  0xba160294; 0x9a170021; 0xeb0300c6; 0xfa0400e7; 0x6eb61e21; 0xfa050108; 0xda1f03e3; 0xb100047f;
  0xca0300c6; 0xba1f00c6; 0x6eb61e42; 0xca0300e7; 0xba1f00e7; 0xca030108; 0x9a1f0108; 0x6eb61e63;
  0xeb0c0129; 0xfa0d014a; 0xfa0e016b; 0xda1f03ee; 0xb10005df; 0x6eb61e84; 0xca0e0129; 0xba1f0129;
  0xca0e014a; 0xba1f014a; 0x6eb61ea5; 0xca0e016b; 0x9a1f016b; 0xca0e006e; 0xa94c5bf5; 0xab1501ef;
  0x3dc5a390; 0xba160210; 0xa94d5bf5; 0xba150231; 0xba160273; 0x3dc5a791; 0xa94e5bf5; 0xba150294;
  0xba160021; 0x9a1f03e2; 0xa90c43ef; 0x3dc5ab92; 0xa90d4ff1; 0xa90e07f4; 0x9b097ccf; 0x9b0a7cf5;
  0x3dc5af93; 0x9b0b7d16; 0x9bc97cd7; 0x9bca7ce0; 0x9bcb7d01; 0xab1502f7; 0x3dc5b394; 0xba160000;
  0x9a1f0021; 0xab0f02f0; 0xba170011; 0xba000033; 0x3dc5b795; 0x9a1f0034; 0xab0f0231; 0xba170273;
  0xba000294; 0x6ef73716; 0x9a1f0021; 0xeb0700c0; 0xda802400; 0xda9f23f7; 0xeb090156; 0x4ef986f7;
  0xda9626d6; 0x9b167c15; 0x9bd67c16; 0xda9722f7; 0x6eb61e00; 0xca1702b5; 0xca1702d6; 0xb10006ff;
  0xba150210; 0xba160231; 0x6eb61e21; 0xba170273; 0xba170294; 0x9a170021; 0xeb0800c0; 0x6eb61e42;
  0xda802400; 0xda9f23f7; 0xeb090176; 0xda9626d6; 0x9b167c15; 0x6eb61e63; 0x9bd67c16; 0xda9722f7;
  0xca1702b5; 0xca1702d6; 0x6eb61e84; 0xb10006ff; 0xba150231; 0xba160273; 0xba170294; 0x9a170021;
  0x6eb61ea5; 0xeb0800e0; 0xda802400; 0xda9f23f7; 0xeb0a0176; 0x3dc5bb90; 0xda9626d6; 0x9b167c15;
  0x9bd67c16; 0xda9722f7; 0xca1702b5; 0x3dc5bf91; 0xca1702d6; 0xb10006ff; 0xba150273; 0xba160294;
  0x9a170021; 0x3dc5c392; 0xa94c13e3; 0xa94d1be5; 0xa94e23e7; 0xb10005df; 0x3dc5c793; 0xca0e01ef;
  0xba0301ef; 0xca0e0210; 0xba040210; 0xca0e0231; 0x3dc5cb94; 0xba050231; 0xca0e0273; 0xba060273;
  0xca0e0294; 0x3dc5cf95; 0xba070294; 0xca0e0021; 0xba080021; 0xba0201c9; 0xba1f01ca; 0x6ef73716;
  0xba1f01cb; 0x9a1f01cc; 0xab030273; 0xba040294; 0x4ef986f7; 0xba050021; 0xba060129; 0xba07014a;
  0xba08016b; 0x9a02018c; 0x6eb61e00; 0xd3607df7; 0x8b0f02ef; 0xd360fdf7; 0xeb0f02f7; 0x6eb61e21;
  0xda1f01f6; 0x93d782d7; 0xd360fed6; 0xab0f02d6; 0x9a1f03f5; 0x6eb61e42; 0xeb170210; 0xfa160231;
  0xfa150273; 0xfa1f0294; 0x6eb61e63; 0xfa1f0021; 0xda1f01ef; 0xd3607e17; 0x8b1002f0; 0xd360fe17;
  0x6eb61e84; 0xeb1002f7; 0xda1f0216; 0x93d782d7; 0xd360fed6; 0xab1002d6; 0x6eb61ea5; 0x9a1f03f5;
  0xeb170231; 0xfa160273; 0xfa150294; 0x3dc5d390; 0xfa1f0021; 0xfa1f01ef; 0xda1f0210; 0xd3607e37;
  0x8b1102f1; 0x3dc5d791; 0xd360fe37; 0xeb1102f7; 0xda1f0236; 0x93d782d7; 0x3dc5db92; 0xd360fed6;
  0xab1102d6; 0x9a1f03f5; 0xeb170273; 0xfa160294; 0x3dc5df93; 0xfa150021; 0xfa1f01ef; 0xfa1f0210;
  0xda1f0231; 0x3dc5e394; 0xab0f0129; 0xba10014a; 0xba11016b; 0x9a1f018c; 0x91000596; 0x3dc5e795;
  0xd3607ed5; 0xeb1502c0; 0xda1f02b5; 0xab000273; 0x6ef73716; 0xba150294; 0xba160021; 0xba1f0129;
  0xba1f014a; 0xba1f016b; 0x4ef986f7; 0xda9f23f6; 0xb2407ff7; 0x8a1602f7; 0xab170273; 0xca1602f7;
  0x6eb61e00; 0xba170294; 0x92800037; 0x8a1602f7; 0xba170021; 0x6eb61e21; 0xba160129; 0xba16014a;
  0x9a16016b; 0xa90c53f3; 0xa90d27e1; 0x6eb61e42; 0xa90e2fea; 0xa94c1be5; 0xa9490fe4; 0xeb0400a5;
  0x6eb61e63; 0xfa0300c6; 0xa94d23e7; 0xa94a0fe4; 0xfa0400e7; 0xfa030108; 0x6eb61e84; 0xa94e2be9;
  0xa94b0fe4; 0xfa040129; 0xfa03014a; 0x6eb61ea5; 0xda9f23e3; 0xb2407fe4; 0x8a030084; 0xab0400a5;
  0xca030084; 0x3dc5eb90; 0xba0400c6; 0x92800024; 0x8a030084; 0xba0400e7; 0x3dc5ef91; 0xba030108;
  0xba030129; 0x9a03014a; 0xa90c1be5; 0xa90d23e7; 0x3dc5f392; 0xa90e2be9; 0xa9460720; 0xa9470f22;
  0xa9481724; 0x3dc5f793; 0xaa010006; 0xaa030047; 0xaa050088; 0xaa0700c6; 0xaa0800c6; 0x3dc5fb94;
  0xeb1f00df; 0xa94007e0; 0xa9405353; 0x9a931000; 0x9a941021; 0x3dc5ff95; 0xa9410fe2; 0xa9415353;
  0x9a931042; 0x9a941063; 0x6ef73716; 0xa94217e4; 0xa9425353; 0x9a931084; 0x9a9410a5; 0xa94c1fe6;
  0x4ef986f7; 0xa9435353; 0x9a9310c6; 0x9a9410e7; 0xa94d27e8; 0x6eb61e00; 0xa9445353; 0x9a931108;
  0x9a941129; 0xa94e2fea; 0xa9455353; 0x6eb61e21; 0x9a93114a; 0x9a94116b; 0xa94f37ec; 0xb26083f3;
  0x6eb61e42; 0xb2407ff4; 0x9a93118c; 0x9a9411ad; 0xa9503fee; 0xd2800033; 0x6eb61e63; 0x9a9311ce;
  0x9a9f11ef; 0xa95147f0; 0x9a9f1210; 0x6eb61e84; 0x9a9f1231; 0xa9000700; 0xa9010f02; 0xa9021704;
  0xa9031f06; 0x6eb61ea5; 0xa9042708; 0xa9052f0a; 0xa906370c; 0xa9073f0e; 0xa9084710; 0x910483ff;
  0xa8c16bf9; 0xa8c163f7; 0xa8c15bf5; 0xa8c153f3; 0xd65f03c0
  ] in
  let bs = Bytes.create (4 * List.length ops) in
  List.iteri (fun i w ->
    Bytes.set bs (4 * i) (Char.chr (w land 255));
    Bytes.set bs (4 * i + 1) (Char.chr ((w lsr 8) land 255));
    Bytes.set bs (4 * i + 2) (Char.chr ((w lsr 16) land 255));
    Bytes.set bs (4 * i + 3) (Char.chr ((w lsr 24) land 255))) ops;
  define_word_list "p384_montjscalarmulbase_mixadd_scan_mc"
    (term_of_bytes bs);;

let P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC =
  ARM_MK_EXEC_RULE p384_montjscalarmulbase_mixadd_scan_mc;;

(* ------------------------------------------------------------------------- *)
(* The scan: closed forms of the selected entry.                             *)
(* ------------------------------------------------------------------------- *)


let bm_sel_entry = new_definition
 `bm_sel_entry (tab:int64) e c s =
    read (memory :> bytes128 (word_add tab (word(96 * (e - 1) + 16 * c)))) s`;;

(* Chunk k (k = 0..5, 16 bytes) of entry e (e = 0..63) of a row whose
   6144 bytes, read as a number, are t *)

let bmscan_ent = new_definition
 `bmscan_ent (t:num) (e:num) (k:num) : int128 =
    word (t DIV 2 EXP (128 * (6 * e + k)))`;;

(* Chunk k of the entry held in v_k once entries 0 .. e-1 have been
   scanned with magnitude bf: entry 0 is loaded directly and entry e'
   (e' >= 1) replaces it iff bf > e', so this is entry MIN bf e - 1
   (natural subtraction: entry 0 when bf = 0) *)

let bmscan_sel = new_definition
 `bmscan_sel (t:num) (bf:int64) (e:num) (k:num) : int128 =
    bmscan_ent t (MIN (val bf) e - 1) k`;;

let BMSCAN_READ_BYTES_SLICE16 = prove
 (`!(a:A word) n m s t.
      read (bytes(a,m)) s = t /\ n + 16 <= m
      ==> read (bytes(word_add a (word n),16)) s =
          (t DIV 2 EXP (8 * n)) MOD 2 EXP 128`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add a (word n):A word`; `m - n:num`; `16`;
                 `s:A word->byte`] READ_BYTES_MOD) THEN
  MP_TAC(ISPECL [`a:A word`; `m:num`; `n:num`; `s:A word->byte`]
    READ_BYTES_DIV) THEN
  ASM_SIMP_TAC[ARITH_RULE `n + 16 <= m ==> MIN (m - n) 16 = 16`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `8 * 16 = 128`]);;

let BMSCAN_ROW_READ = prove
 (`!(tab:int64) t s e k.
     read (memory :> bytes(tab,6144)) s = t /\ 6 * e + k < 384
     ==> read (memory :> bytes128 (word_add tab (word (96 * e + 16 * k)))) s =
         bmscan_ent t e k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[bmscan_ent] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  MP_TAC(ISPECL [`tab:int64`; `96 * e + 16 * k`; `6144`; `read memory s`;
                 `t:num`] BMSCAN_READ_BYTES_SLICE16) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(ACCEPT_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE]);
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ARITH_RULE `8 * (96 * e + 16 * k) = 128 * (6 * e + k)`] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_128; MOD_MOD_REFL]);;

(* Normalizing the cmhi mask: v24 is word_duplicate bf, v23 a numeral or
   word_duplicate (word 1) *)

let BMSCAN_DUP_SUBWORD = prove
 (`!x:int64. word_subword (word_duplicate x:int128) (64,64):int64 = x /\
             word_subword (word_duplicate x:int128) (0,64):int64 = x`,
  CONV_TAC WORD_BLAST);;

let BMSCAN_JOIN_SUBWORD = prove
 (`!x y:int64. word_subword (word_join x y:int128) (64,64):int64 = x /\
               word_subword (word_join x y:int128) (0,64):int64 = y`,
  CONV_TAC WORD_BLAST);;

let BMSCAN_BIT_MASK = prove
 (`!b (d:int128) (n:int128).
     word_or (word_and d
               (word_not (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))))
             (word_and n (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))) =
     if b then n else d`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_BLAST);;

(* Entry 0 loaded directly is the closed form after one entry *)

let BMSCAN_SEL_1 = prove
 (`!t bf k. bmscan_ent t 0 k = bmscan_sel t bf 1 k`,
  REWRITE_TAC[bmscan_sel] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* One bit v_k, v_(16+j), v22 with the mask for counter e *)

let BMSCAN_SEL_STEP = prove
 (`!t bf e k.
     e < 2 EXP 64
     ==> word_or
          (word_and (bmscan_sel t bf e k)
            (word_not
              (word_join
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
               :int128)))
          (word_and (bmscan_ent t e k)
              (word_join
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
               :int128)) =
         bmscan_sel t bf (e + 1) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BMSCAN_BIT_MASK] THEN
  REWRITE_TAC[WORD_UGT; GT] THEN
  SUBGOAL_THEN `val(word e:int64) = e` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN ASM_REWRITE_TAC[DIMINDEX_64]; ALL_TAC] THEN
  REWRITE_TAC[bmscan_sel] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `MIN (val(bf:int64)) (e + 1) - 1 = e` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]];
    SUBGOAL_THEN `MIN (val(bf:int64)) (e + 1) = MIN (val bf) e` SUBST1_TAC
    THENL [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

(* After all 64 entries: entry bf - 1 (entry 0 if bf = 0), as a memory
   read and in the form bm_sel_entry of the old proof *)

let BMSCAN_SEL_64 = prove
 (`!(tab:int64) t s bf k.
     read (memory :> bytes(tab,6144)) s = t /\ val bf <= 64 /\ k < 6
     ==> bmscan_sel t bf 64 k =
         read (memory :> bytes128
                (word_add tab (word (96 * (val bf - 1) + 16 * k)))) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bmscan_sel] THEN
  SUBGOAL_THEN `MIN (val(bf:int64)) 64 = val bf` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC BMSCAN_ROW_READ THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let BMSCAN_SEL_64_BM = prove
 (`!(tab:int64) t s bf k.
     read (memory :> bytes(tab,6144)) s = t /\ val bf <= 64 /\ k < 6
     ==> bmscan_sel t bf 64 k = bm_sel_entry tab (val bf) k s`,
  REWRITE_TAC[bm_sel_entry; BMSCAN_SEL_64]);;

(* ------------------------------------------------------------------------- *)
(* The scan state at each point of the code, by abstract interpretation of  *)
(* the scan instructions (any instruction mentioning a Q register) in code  *)
(* order. A scan instruction is one of                                       *)
(*   ldr q_d, [x_row, #96e+16k]   q_d := chunk k of entry e                  *)
(*                                (d < 6: only entry 0, k = d, the direct    *)
(*                                load, giving bmscan_sel tt bf 1 d)         *)
(*   cmhi v_d, v24, v23           v_d := mask "bf > counter"                 *)
(*   add v23, v23, v25            counter := counter + 1                     *)
(*   bit v_k, v_j, v_m            v_k := bmscan_sel tt bf (e+1) k, needing   *)
(*                                v_k = bmscan_sel tt bf e k, v_j = chunk k  *)
(*                                of entry e and v_m the mask for e          *)
(* with v24 = word_duplicate bf and v25 = word_duplicate (word 1) fixed.     *)
(* The generated conjuncts mention the variables row (the row pointer, in   *)
(* x_row), tt (the row's 6144 bytes) and bf, which must be the names used   *)
(* in the goal.                                                              *)
(* ------------------------------------------------------------------------- *)

type bmscan_val =
    Bmscan_sel of int         (* v_k = bmscan_sel tt bf e k *)
  | Bmscan_ent of int * int   (* bmscan_ent tt e k *)
  | Bmscan_mask of int        (* the mask for counter e *)
  | Bmscan_cnt0               (* counter 1 as word_duplicate (word 1) *)
  | Bmscan_cnt of int         (* counter c as the numeral c * (2^64 + 1) *)
  | Bmscan_bf                 (* word_duplicate bf *)
  | Bmscan_one;;              (* word_duplicate (word 1) *)

(* The state at the entry of the mixed addition: counter 1 (entry 0 is
   loaded directly) *)

let bmscan_init_state =
  [23,Bmscan_cnt0; 24,Bmscan_bf; 25,Bmscan_one];;

let bmscan_dup_num c =
  Num.mult_num (Num.num_of_int c) (Num.num_of_string "18446744073709551617");;

let bmscan_is_qreg t =
  match t with
    Const(c,_) ->
      String.length c >= 2 && c.[0] = 'Q' &&
      (try ignore(int_of_string (String.sub c 1 (String.length c - 1))); true
       with _ -> false)
  | _ -> false;;

let bmscan_qnum t =
  if bmscan_is_qreg t then
    let c = fst(dest_const t) in int_of_string (String.sub c 1 (String.length c - 1))
  else failwith "bmscan_qnum";;

let bmscan_is_scan_inst inst = can (find_term bmscan_is_qreg) inst;;

let bmscan_inst_at execth off =
  if off < 0 || off >= Array.length (snd execth) then None else
  match (snd execth).(off) with
    Some th -> Some (rand (snd (dest_imp (snd (strip_forall (concl th))))))
  | None -> None;;

(* The scan instructions of the code, in order, as (byte offset, inst) *)

let bmscan_scan_insts execth =
  let n = Array.length (snd execth) in
  let rec go off acc =
    if off >= n then rev acc else
    match bmscan_inst_at execth off with
      Some i -> go (off + 4) (if bmscan_is_scan_inst i then (off,i)::acc
                              else acc)
    | None -> go (off + 4) acc in
  go 0 [];;

let bmscan_counter v =
  match v with
    Bmscan_cnt0 -> 1
  | Bmscan_cnt c -> c
  | _ -> failwith "bmscan_counter";;

let bmscan_update st r v = (r,v) :: filter (fun (r',_) -> r' <> r) st;;

let bmscan_get st r =
  try assoc r st with Failure _ ->
    failwith ("bmscan: Q" ^ string_of_int r ^ " undefined");;

let bmscan_absstep rowreg st inst =
  let f,args = strip_comb inst in
  let opc = fst(dest_const f) in
  let q i = bmscan_qnum (el i args) in
  if opc = "arm_LDR" then
    let d = q 0 in
    let _ = if fst(dest_const(el 1 args)) <> rowreg
            then failwith "bmscan_absstep: ldr base" else () in
    let off = dest_small_numeral (rand(rand(el 2 args))) in
    let e = off / 96 and k = (off mod 96) / 16 in
    if off mod 16 <> 0 || e >= 64 then failwith "bmscan_absstep: ldr offset"
    else if d < 6 then
      if e = 0 && k = d then bmscan_update st d (Bmscan_sel 1)
      else failwith "bmscan_absstep: ldr into v0-v5"
    else bmscan_update st d (Bmscan_ent(e,k))
  else if opc = "arm_CMHI_VEC" then
    let d = q 0 and n = q 1 and m = q 2 in
    if bmscan_get st n <> Bmscan_bf then failwith "bmscan_absstep: cmhi"
    else bmscan_update st d (Bmscan_mask(bmscan_counter(bmscan_get st m)))
  else if opc = "arm_ADD_VEC" then
    let d = q 0 and n = q 1 and m = q 2 in
    if bmscan_get st m <> Bmscan_one then failwith "bmscan_absstep: add"
    else bmscan_update st d (Bmscan_cnt(bmscan_counter(bmscan_get st n) + 1))
  else if opc = "arm_BIT" then
    let d = q 0 and n = q 1 and m = q 2 in
    (match bmscan_get st d, bmscan_get st n, bmscan_get st m with
       Bmscan_sel e, Bmscan_ent(e',k), Bmscan_mask e''
         when e' = e && e'' = e && k = d ->
           bmscan_update st d (Bmscan_sel(e + 1))
     | _ -> failwith "bmscan_absstep: bit")
  else failwith ("bmscan_absstep: unexpected " ^ opc);;

(* Registers read and written by a scan instruction *)

let bmscan_rw inst =
  let f,args = strip_comb inst in
  let opc = fst(dest_const f) in
  let q i = bmscan_qnum (el i args) in
  if opc = "arm_LDR" then [],[q 0]
  else if opc = "arm_BIT" then [q 0; q 1; q 2],[q 0]
  else [q 1; q 2],[q 0];;

(* A scan description: the instructions (as an array) and the abstract
   state before each, sts.(p) being the state after p scan instructions *)

let bmscan_analyse rowreg init execth =
  let scans = bmscan_scan_insts execth in
  let insts = Array.of_list (map snd scans) in
  let n = Array.length insts in
  let sts = Array.make (n + 1) init in
  for p = 0 to n - 1 do
    sts.(p+1) <- bmscan_absstep rowreg sts.(p) insts.(p)
  done;
  insts,sts;;

let bmscan_live insts p r =
  let n = Array.length insts in
  let rec go q =
    if q >= n then false else
    let rd,wr = bmscan_rw insts.(q) in
    if mem r rd then true else if mem r wr then false else go (q + 1) in
  go p;;

(* The state after p scan instructions as conjuncts for state variable sv.
   v0-v5, v24 and v25 are always given; the temporaries, the mask and the
   counter only while some later scan instruction reads them. *)

let bmscan_conjs rowreg (insts,sts) p sv =
  let st = sts.(p) in
  let one r =
    match bmscan_get st r with
      Bmscan_sel e ->
        Some(sprintf "read Q%d %s = bmscan_sel tt bf %d %d" r sv e r)
    | Bmscan_bf ->
        Some(sprintf "read Q%d %s = word_duplicate (bf:int64)" r sv)
    | Bmscan_one ->
        Some(sprintf "read Q%d %s = word_duplicate (word 1:int64)" r sv)
    | _ when not (bmscan_live insts p r) -> None
    | Bmscan_ent(e,k) ->
        Some(sprintf "read Q%d %s = bmscan_ent tt %d %d" r sv e k)
    | Bmscan_mask e ->
        Some(sprintf "read Q%d %s = word_join (word_neg (word (bitval (word_ugt (bf:int64) (word %d)))):int64) (word_neg (word (bitval (word_ugt bf (word %d)))):int64)" r sv e e)
    | Bmscan_cnt0 ->
        Some(sprintf "read Q%d %s = word_duplicate (word 1:int64)" r sv)
    | Bmscan_cnt c ->
        Some(sprintf "read Q%d %s = word %s" r sv
               (Num.string_of_num (bmscan_dup_num c))) in
  let regs = sort (<) (map fst st) in
  [sprintf "read %s %s = row" rowreg sv;
   sprintf "read (memory :> bytes(row,6144)) %s = tt" sv] @
  mapfilter (fun r -> match one r with Some x -> x | None -> failwith "") regs;;

let bmscan_string rowreg scan p sv =
  String.concat " /\\\n " (bmscan_conjs rowreg scan p sv);;

(* ------------------------------------------------------------------------- *)
(* Scan-aware stepping. BMSCAN_SCAN_PENDING_TAC steps every scan            *)
(* instruction at the current PC, keeping v0-v5 in the closed form and the  *)
(* other scan registers canonical; BMSCAN_ACCSTEPS_TAC and BMSCAN_STEPS_TAC *)
(* replace ARM_ACCSTEPS_TAC and ARM_STEPS_TAC, calling it before each       *)
(* step, so a core tactic written with them works unchanged on code with    *)
(* scan instructions interleaved. Scan steps name their states v<n>, n the  *)
(* instruction index.                                                        *)
(* ------------------------------------------------------------------------- *)

let bmscan_pc_offset (asl,w) =
  let s = rand w in
  let pcth = snd (find (fun (_,th) ->
    let c = concl th in
    is_eq c && is_read_pc (lhs c) && rand (lhs c) = s) asl) in
  match rand (concl pcth) with
    Comb(Const("word",_),Var("pc",_)) -> 0
  | Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n)) ->
      dest_small_numeral n
  | _ -> failwith "bmscan_pc_offset";;

let bmscan_next_inst execth (asl,w) =
  match bmscan_inst_at execth (bmscan_pc_offset (asl,w)) with
    Some i -> i
  | None -> failwith "bmscan_next_inst";;

let bmscan_find_row (asl:(string*thm) list) (s:term) =
  let pat = `read (memory :> bytes(p:int64,6144)) s = t:num` in
  let ok th =
    try let i = term_match [] pat (concl th) in
        rand(lhand(instantiate i pat)) = s
    with Failure _ -> false in
  snd (find (fun (_,th) -> ok th) asl);;

let bmscan_is_read_of names tm =
  is_eq tm &&
  (match lhs tm with
     Comb(Comb(Const("read",_),Const(c,_)),Var(_,_)) -> mem c names
   | _ -> false);;

(* Before ldr q_d,[x_row,#96e+16k]: the read of that chunk *)

let BMSCAN_READ_CHUNK_TAC e k : tactic =
  fun (asl,w) ->
    let s = rand w in
    let rowth = bmscan_find_row asl s in
    let ptr = lhand(rand(rand(lhand(lhand(concl rowth))))) in
    let th = MATCH_MP (SPECL [mk_small_numeral e; mk_small_numeral k]
                        (SPECL [ptr; rand(concl rowth); s] BMSCAN_ROW_READ))
               (CONJ rowth (EQT_ELIM (NUM_REDUCE_CONV
                  (mk_binary "<" (mk_binary "+" (mk_binary "*"
                    (`6`, mk_small_numeral e), mk_small_numeral k), `384`))))) in
    ASSUME_TAC (CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV NUM_REDUCE_CONV THENC
                                      REWRITE_CONV[WORD_ADD_0])) th) (asl,w);;

let bmscan_is_entry_read tm =
  is_eq tm &&
  (match lhs tm, rhs tm with
     Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
          Comb(Const("bytes128",_),_))),_),
     Comb(Comb(Comb(Const("bmscan_ent",_),_),_),_) -> true
   | _ -> false);;

let BMSCAN_DROP_READS_TAC =
  DISCARD_ASSUMPTIONS_TAC (bmscan_is_entry_read o concl);;

(* After cmhi: the mask in canonical form *)

let BMSCAN_NORM_MASK_TAC d =
  let qd = "Q" ^ string_of_int d in
  RULE_ASSUM_TAC (fun th ->
    if bmscan_is_read_of [qd] (concl th) then
      CONV_RULE (RAND_CONV (REWRITE_CONV[BMSCAN_DUP_SUBWORD;
                                         BMSCAN_JOIN_SUBWORD])) th
    else th);;

(* After bit v_k: fold v_k into the closed form for one more entry *)

let BMSCAN_FOLD_CONV tm =
  let th = PART_MATCH (lhs o rand) BMSCAN_SEL_STEP tm in
  let th' = MP th (EQT_ELIM (NUM_REDUCE_CONV (lhand (concl th)))) in
  CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV NUM_ADD_CONV)) th';;

let BMSCAN_FOLD_TAC d =
  let qd = "Q" ^ string_of_int d in
  let is_wor tm = match tm with
      Comb(Comb(Const("word_or",_),_),_) -> true | _ -> false in
  RULE_ASSUM_TAC (fun th ->
    let c = concl th in
    if bmscan_is_read_of [qd] c && is_wor (rhs c) then
      (try CONV_RULE (RAND_CONV BMSCAN_FOLD_CONV) th with Failure _ ->
        (Printf.printf "BMSCAN_FOLD_TAC: cannot fold %s\n%!"
           (string_of_term c); th))
    else th);;

(* After ldr q_k,[x_row,#16k], k < 6: entry 0 loaded directly is the
   closed form bmscan_sel tt bf 1 k; bf is read off v24 *)

let bmscan_find_bf (asl:(string*thm) list) s =
  let c = concl (snd (find (fun (_,th) ->
            bmscan_is_read_of ["Q24"] (concl th) && rand(lhs(concl th)) = s)
            asl)) in
  match rhs c with
    Comb(Const("word_duplicate",_),a) -> a
  | Comb(Comb(Const("word_join",_),a),_) -> a
  | _ -> failwith "bmscan_find_bf";;

let BMSCAN_DIRECT_TAC k : tactic =
  fun (asl,w) ->
    let s = rand w in
    let bf = bmscan_find_bf asl s in
    let qk = "Q" ^ string_of_int k in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if bmscan_is_read_of [qk] c && rand(lhs c) = s then
        match rhs c with
          Comb(Comb(Comb(Const("bmscan_ent",_),tt),e),kk) when e = `0` ->
            TRANS th (SPECL [tt; bf; kk] BMSCAN_SEL_1)
        | _ -> th
      else th) (asl,w);;

(* One scan instruction *)

let BMSCAN_SCAN_STEP_TAC execth : tactic =
  fun (asl,w) ->
    let n = bmscan_pc_offset (asl,w) in
    let inst = bmscan_next_inst execth (asl,w) in
    let sname = "v" ^ string_of_int (n / 4) in
    let f,args = strip_comb inst in
    let opc = fst(dest_const f) in
    let pre,post =
      if opc = "arm_LDR" then
        let off = dest_small_numeral (rand(rand(el 2 args))) in
        let d = bmscan_qnum (el 0 args) in
        BMSCAN_READ_CHUNK_TAC (off / 96) ((off mod 96) / 16),
        (BMSCAN_DROP_READS_TAC THEN
         (if d < 6 then BMSCAN_DIRECT_TAC d else ALL_TAC))
      else if opc = "arm_CMHI_VEC" then
        ALL_TAC, BMSCAN_NORM_MASK_TAC (bmscan_qnum (el 0 args))
      else if opc = "arm_BIT" then
        ALL_TAC, BMSCAN_FOLD_TAC (bmscan_qnum (el 0 args))
      else ALL_TAC, ALL_TAC in
    (pre THEN ARM_SINGLE_STEP_TAC execth sname THEN post) (asl,w);;

let rec BMSCAN_SCAN_PENDING_TAC execth : tactic =
  fun (asl,w) ->
    let scan = try bmscan_is_scan_inst (bmscan_next_inst execth (asl,w))
               with Failure _ -> false in
    if scan then
      (BMSCAN_SCAN_STEP_TAC execth THEN BMSCAN_SCAN_PENDING_TAC execth) (asl,w)
    else ALL_TAC (asl,w);;

let BMSCAN_ACCSTEPS_TAC execth anums snums =
  MAP_EVERY (fun n ->
    BMSCAN_SCAN_PENDING_TAC execth THEN
    ARM_XACCSTEP_TAC execth [`SP`] (mem n anums) ("s"^string_of_int n)) snums;;

let BMSCAN_STEPS_TAC execth snums =
  MAP_EVERY (fun n ->
    BMSCAN_SCAN_PENDING_TAC execth THEN
    ARM_SINGLE_STEP_TAC execth ("s"^string_of_int n)) snums;;

(* For the macro templates: the number of scan instructions before byte
   offset off, and the extent of the macro instance of nmacro (non-scan)
   instructions starting at off as (scan instructions in it, total
   instructions). An instance ends right after its last macro instruction,
   so scan instructions between two instances belong to the second. *)

let bmscan_scan_before execth off =
  let rec count p acc =
    if p >= off then acc else
    match bmscan_inst_at execth p with
      Some i -> count (p + 4) (if bmscan_is_scan_inst i then acc + 1 else acc)
    | None -> count (p + 4) acc in
  count 0 0;;

let bmscan_instance_extent execth off nmacro =
  let rec walk p nm ns =
    if nm = nmacro then (ns, nm + ns) else
    match bmscan_inst_at execth p with
      Some i -> if bmscan_is_scan_inst i then walk (p + 4) nm (ns + 1)
                else walk (p + 4) (nm + 1) ns
    | None -> failwith "bmscan_instance_extent: no instruction" in
  walk off 0 0;;

(* A macro instance with the scan state at its ends: template_fn p0 p1
   gives the template for scan positions p0 (start) and p1 (end); prep
   (non-scan) instructions are stepped first, as ARM_MACRO_SIM_ABBREV_TAC
   does. *)

let BMSCAN_MACRO_SIM_ABBREV_TAC execth mc lvs nmacro template_fn core_tac =
  fun prep ilist (asl,w) ->
    let off0 = bmscan_pc_offset (asl,w) in
    let off = off0 + 4 * prep in
    let p0 = bmscan_scan_before execth off in
    let _ = if bmscan_scan_before execth off0 <> p0
            then failwith "BMSCAN_MACRO_SIM_ABBREV_TAC: scan in prep" else () in
    let nscan,total = bmscan_instance_extent execth off nmacro in
    let template = template_fn p0 (p0 + nscan) in
    ARM_MACRO_SIM_ABBREV_TAC execth mc total lvs template core_tac
      prep ilist (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The lemmas and core tactics of p384_montjmixadd.ml (montred_tac,          *)
(* montred_subst_tac and the cores of LOCAL_MONTSQR_P384_TAC,                *)
(* LOCAL_MONTMUL_P384_TAC and LOCAL_SUB_P384_TAC), copied with bmscan_ /     *)
(* BMSCAN_ names (other proofs loaded with this one redefine the originals)  *)
(* and with the stepping tactics replaced by the scan-aware versions.        *)
(* ------------------------------------------------------------------------- *)

let BMSCAN_SINGLE_STEP_TAC execth sname =
  BMSCAN_SCAN_PENDING_TAC execth THEN ARM_SINGLE_STEP_TAC execth sname;;

let BMSCAN_SIM_TAC execth snums =
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ENSURES_INIT_TAC "s0" THEN
  BMSCAN_STEPS_TAC execth snums THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN ASM_REWRITE_TAC[];;

let BMSCAN_DESUM_RULE = cache DESUM_RULE
and BMSCAN_DECARRY_RULE = cache DECARRY_RULE;;

let bmscan_lemma1 = prove
 (`!(x0:num) x1 (y0:num) y1.
       (if y0 <= y1
        then if x1 <= x0 then word 0 else word 18446744073709551615
        else word_not
         (if x1 <= x0 then word 0 else word 18446744073709551615)):int64 =
   word_neg(word(bitval(y0 <= y1 <=> x0 < x1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]) THEN
  CONV_TAC WORD_REDUCE_CONV);;

let bmscan_lemma2 = prove
 (`!(x0:int64) (x1:int64) (y0:int64) (y1:int64).
        &(val(if val x1 <= val x0 then word_sub x0 x1
              else word_neg (word_sub x0 x1))) *
        &(val(if val y0 <= val y1 then word_sub y1 y0
              else word_neg (word_sub y1 y0))):real =
        --(&1) pow bitval(val y0 <= val y1 <=> val x0 < val x1) *
        (&(val x0) - &(val x1)) * (&(val y1) - &(val y0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE; WORD_NEG_SUB] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (ARITH_RULE
   `~(m:num <= n) ==> n <= m /\ ~(m <= n)`))) THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_CASES; GSYM REAL_OF_NUM_SUB] THEN
  REAL_ARITH_TAC);;

let bmscan_swlemma = WORD_RULE
  `word_add (word_shl x 32) x:int64 = word(4294967297 * val x)`;;

let bmscan_p384shortredlemma = prove
 (`!n. n < 3 * p_384
       ==> let q = (n DIV 2 EXP 384) + 1 in
           q <= 3 /\
           q * p_384 <= n + p_384 /\
           n < q * p_384 + p_384`,
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[p_384] THEN ARITH_TAC);;

(*** Intricate Montgomery steps done generically ***)

let bmscan_montred_tac execth regs n =
  let topflag,[d7;d6;d5;d4;d3;d2;d1;d0; t3;t2;t1] =
    let rlist = dest_list regs in
    if length rlist = 11 then true,rlist
    else false,`XZR`::rlist in
  let modterm = subst
   ([d0,`X2`; d1,`X3`; d2,`X4`; d3,`X5`; d4,`X6`; d5,`X7`; d6,`X1`; d7,`X0`;
     t1,`X10`; t2,`X9`; t3,`X8`] @
    (map (fun i -> mk_var("s"^string_of_int(i+n-3),`:armstate`),
                   mk_var("s"^string_of_int(i),`:armstate`))
         (3--20)) @
    [mk_var("sum_s"^string_of_int(7+n-3),`:int64`),
     mk_var("sum_s"^string_of_int(7),`:int64`);
     mk_var("sum_s"^string_of_int(8+n-3),`:int64`),
     mk_var("sum_s"^string_of_int(8),`:int64`)] @
    [mk_var("mvl_"^string_of_int n,`:num`),mk_var("mvl",`:num`);
     mk_var("nvl_"^string_of_int n,`:num`),mk_var("nvl",`:num`);
     mk_var("ww_"^string_of_int n,`:int64`),mk_var("w",`:int64`);
     mk_var("tt_"^string_of_int n,`:num`),mk_var("t",`:num`)])
  and modstring =
   C assoc
    (zip (statenames "s" (3--20)) (statenames "s" (n--(n+17))) @
    ["mvl","mvl_"^string_of_int n;
     "w","ww_"^string_of_int n;
     "t","tt_"^string_of_int n]) in
  (*** Abbreviate the input ***)
  ABBREV_TAC
   (modterm `mvl =
    bignum_of_wordlist[read X2 s3; read X3 s3; read X4 s3; read X5 s3;
                       read X6 s3; read X7 s3]`) THEN
  POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (if topflag then
     ABBREV_TAC
     (modterm `nvl =
      bignum_of_wordlist[read X2 s3; read X3 s3; read X4 s3; read X5 s3;
                         read X6 s3; read X7 s3; read X1 s3]`) THEN
     POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
   else ALL_TAC) THEN
  (*** Selection of the multiplier, similar to the x86 case ***)
  MAP_EVERY (BMSCAN_SINGLE_STEP_TAC execth)
            (map modstring (statenames "s" (4--5))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[bmscan_swlemma]) THEN
  REABBREV_TAC (modterm `w = read X2 s5`) THEN
  (*** Next three steps setting up [t2;t1] = 2^64 * w - w + w_hi ***)
  BMSCAN_SINGLE_STEP_TAC execth (modstring "s6") THEN
  BMSCAN_SINGLE_STEP_TAC execth (modstring "s7") THEN
  ACCUMULATE_ARITH_TAC (modstring "s7") THEN
  BMSCAN_SINGLE_STEP_TAC execth (modstring "s8") THEN
  ACCUMULATE_ARITH_TAC (modstring "s8") THEN
  SUBGOAL_THEN
   (modterm `&2 pow 64 * &(val(read X9 s8)) + &(val(read X10 s8)):real =
    &2 pow 64 * &(val(w:int64)) - &(val w) + &(val w DIV 2 EXP 32)`)
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[VAL_WORD_USHR] THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  (*** Next four steps setting up
   *** [t3;t2;t1] = (2^128 + 2^96 - 2^32 + 1) * w - w MOD 2^32
   ***)
  BMSCAN_SINGLE_STEP_TAC execth (modstring "s9") THEN
  BMSCAN_SINGLE_STEP_TAC execth (modstring "s10") THEN
  BMSCAN_SINGLE_STEP_TAC execth (modstring "s11") THEN
  ACCUMULATE_ARITH_TAC (modstring "s11") THEN
  BMSCAN_SINGLE_STEP_TAC execth (modstring "s12") THEN
  (*** This is what we really want ***)
  ABBREV_TAC
   (modterm `t = 2 EXP 64 * val(sum_s8:int64) + val(sum_s7:int64)`) THEN
  SUBGOAL_THEN
   (modterm `&(bignum_of_wordlist
       [word(mvl MOD 2 EXP 64); read X10 s12; read X9 s12; read X8 s12]):real =
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) * &(val(w:int64))`)
  MP_TAC THEN
  EXPAND_TAC (modstring "mvl") THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD; WORD_VAL] THENL
   [TRANS_TAC EQ_TRANS
     (modterm `&2 pow 128 * &(val(w:int64)) +
      &2 pow 32 * &t + &(val w MOD 2 EXP 32)`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
      MATCH_MP_TAC(GEN_ALL(fst(EQ_IMP_RULE(SPEC_ALL EQ_DIVMOD))));
      EXPAND_TAC (modstring "t") THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_MOD; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC] THEN
    EXISTS_TAC `2 EXP 64` THEN ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
    SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    SIMP_TAC[DIV_LT; VAL_BOUND_64; ADD_CLAUSES] THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE
       `(2 EXP 128 * w + 2 EXP 32 * t + r MOD 2 EXP 32) DIV 2 EXP 64 =
        2 EXP 64 * w + t DIV 2 EXP 32`];
      REWRITE_TAC[GSYM CONG; num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!y:int. z = y /\ (y == x) (mod n)
                ==> (x == z) (mod n)`) THEN
      EXISTS_TAC
       (modterm `(&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
                 &(val(w:int64)):int`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_sub_th; int_add_th;
                    int_of_num_th] THEN
        EXPAND_TAC (modstring "t") THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_MOD; GSYM REAL_OF_NUM_CLAUSES] THEN
        REAL_ARITH_TAC;
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check
         (can (term_match [] `word(4294967297 * x) = w`) o concl)) THEN
        REWRITE_TAC[GSYM INT_REM_EQ; VAL_WORD; DIMINDEX_64] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
        CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
        MATCH_MP_TAC(INTEGER_RULE
         `(a * b:int == &1) (mod p) ==> (a * b * x == x) (mod p)`) THEN
        REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV]] THEN
    ASM_REWRITE_TAC[bignum_of_wordlist; ADD_CLAUSES; VAL_WORD_BITVAL] THEN
    REWRITE_TAC[DIMINDEX_64; MULT_CLAUSES; ADD_CLAUSES] THEN
    REWRITE_TAC[ARITH_RULE `s + 2 EXP 64 * c = 2 EXP 64 * c + s`] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES; DIMINDEX_64] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MOD_CONV) THEN
    SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; ARITH_LE; ARITH_LT; VAL_WORD_USHR] THEN
    REWRITE_TAC[VAL_WORD_0] THEN EXPAND_TAC (modstring "t") THEN ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  (*** The main accumulation of the same-size portion and adding to w ***)
  MAP_EVERY (fun s ->
        BMSCAN_SINGLE_STEP_TAC execth s THEN
        ACCUMULATE_ARITH_TAC s THEN CLARIFY_TAC)
    (map modstring (statenames "s" (13--18))) THEN
  SUBGOAL_THEN
   (modterm
     (if topflag then
       `&2 pow 64 * &(bignum_of_wordlist[read X3 s18; read X4 s18; read X5 s18;
                                  read X6 s18; read X7 s18; read X2 s18]) =
        &mvl + &p_384 * &(val(w:int64))`
      else
       `&2 pow 64 * &(bignum_of_wordlist[read X3 s18; read X4 s18; read X5 s18;
                                  read X6 s18; read X7 s18; read X1 s18]) =
        &mvl + &p_384 * &(val(w:int64))`))
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    EXPAND_TAC(modstring "mvl") THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE (LAND_CONV o RAND_CONV)
     [CONJUNCT2 bignum_of_wordlist]) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    REWRITE_TAC[VAL_WORD_BITVAL] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP (REAL_ARITH
     `x + a:real = b ==> x = b - a`)) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ASM_REWRITE_TAC[] THEN ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  (*** Final little accumulation in the non-short case ***)
  (if topflag then
     DISCH_TAC THEN
     BMSCAN_SINGLE_STEP_TAC execth (modstring "s19") THEN
     ACCUMULATE_ARITH_TAC (modstring "s19") THEN
     BMSCAN_SINGLE_STEP_TAC execth (modstring "s20") THEN
     SUBGOAL_THEN (modterm
      `&2 pow 64 * &(bignum_of_wordlist[read X3 s20; read X4 s20; read X5 s20;
                       read X6 s20; read X7 s20; read X1 s20; read X0 s20]) =
        &nvl + &p_384 * &(val(w:int64))`)
     MP_TAC THENL
      [ASM_REWRITE_TAC[] THEN
       FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
        `x:real = m + p * w  ==> n - m = y - x ==> y = n + p * w`)) THEN
       FIRST_X_ASSUM(fun th ->
         GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
       FIRST_X_ASSUM(fun th ->
         GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
       DISCH_THEN SUBST1_TAC THEN
       REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL] THEN REAL_ARITH_TAC;
       FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (MESON[]
        `x:real = m + p * w ==> (y = n + p * w ==> q)
         ==> y = n + p * w ==> q`)) THEN
       ASM_REWRITE_TAC[ADD_CLAUSES] THEN
       ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
       RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES])]
   else ALL_TAC);;

let bmscan_montred_subst_tac execth regs n =
  bmscan_montred_tac execth regs n THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
                    [SYM th]) THEN
  DISCH_THEN(SUBST_ALL_TAC o MATCH_MP (REAL_ARITH
   `a:real = b + c ==> b = a - c`));;

let BMSCAN_MONTSQR_P384_TAC execth =
 REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the a EXP 2 <= 2 EXP 384 * p_384  assumption ***)

  ASM_CASES_TAC `a EXP 2 <= 2 EXP 384 * p_384` THENL
   [ASM_REWRITE_TAC[]; BMSCAN_SIM_TAC execth (1--260)] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** Squaring of the lower half ***)

  BMSCAN_ACCSTEPS_TAC execth (1--28) (1--28) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[x_0; x_1; x_2] EXP 2 =
    bignum_of_wordlist [mullo_s7; sum_s24; sum_s25; sum_s26; sum_s27; sum_s28]`
  ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST
     (MP_TAC o end_itlist CONJ o BMSCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Three short Montgomery reductions ***)

  bmscan_montred_tac execth
   `[X8;X13;X12;X11;X10;X9;X8; X14;X15;X16]` 28 THEN
  REPLICATE_TAC 2 (FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
                    [SYM th])) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `a:real = b + c ==> a - c = b`)) THEN

  bmscan_montred_subst_tac execth
   `[X9;X8;X13;X12;X11;X10;X9; X14;X15;X16]` 43 THEN
  bmscan_montred_subst_tac execth
   `[X10;X9;X8;X13;X12;X11;X10; X14;X15;X16]` 58 THEN
  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  DISCARD_MATCHING_ASSUMPTIONS [`word a = b`] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`read (rvalue a) s = b`] THEN

  (*** Three stashing stores ***)

  BMSCAN_STEPS_TAC execth [74;75;76] THEN

  (*** ADK cross-product ***)

  BMSCAN_ACCSTEPS_TAC execth
   ([77;78;79] @ (83--93) @ [99] @ (105--109) @ [115] @
   (121--124) @ [130] @ (136--138)) (77--138) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN

  SUBGOAL_THEN
   `bignum_of_wordlist [x_0; x_1; x_2] * bignum_of_wordlist [x_3; x_4; x_5] =
    bignum_of_wordlist [mullo_s77; sum_s105; sum_s121;
                        sum_s136; sum_s137; sum_s138]`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[bmscan_lemma1; bmscan_lemma2] THEN
    REWRITE_TAC[WORD_XOR_MASK] THEN
    REPEAT(COND_CASES_TAC THEN
           ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT]) THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o BMSCAN_DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o
       filter (is_ratconst o rand o concl) o BMSCAN_DECARRY_RULE o
       CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a = b`]] THEN

 (*** Double the cross-product and add the Montgomerified lower square ***)

  BMSCAN_ACCSTEPS_TAC execth (139--155) (139--155) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN

  SUBGOAL_THEN
   `bignum_of_wordlist[x_0; x_1; x_2] EXP 2 +
    2 * 2 EXP 192 * bignum_of_wordlist [x_0; x_1; x_2] *
                    bignum_of_wordlist [x_3; x_4; x_5] +
    p_384 * bignum_of_wordlist[ww_28; ww_43; ww_58] =
    2 EXP 192 *
    bignum_of_wordlist
     [sum_s147; sum_s148; sum_s150; sum_s151; sum_s153; sum_s154; sum_s155]`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [GSYM REAL_OF_NUM_EQ] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
    REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST
     (MP_TAC o end_itlist CONJ o BMSCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Three more Montgomery reductions on that sum ***)

  bmscan_montred_tac execth
   `[X8;X13;X12;X11;X10;X9;X8; X2;X3;X4]` 155 THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
                    [SYM th]) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `a:real = b + c ==> a - c = b`)) THEN

  bmscan_montred_subst_tac execth
   `[X9;X8;X13;X12;X11;X10;X9; X2;X3;X4]` 170 THEN

  bmscan_montred_subst_tac execth
   `[X10;X9;X8;X13;X12;X11;X10; X2;X3;X4]` 185 THEN

  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  DISCARD_MATCHING_ASSUMPTIONS [`word a = b`] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`read (rvalue a) s = b`] THEN

  (*** Montgomery accumulation and addition of the high square ***)

  BMSCAN_ACCSTEPS_TAC execth (201--237) (201--237) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN

  (*** Main pre-reduced result ***)

  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s206; sum_s232; sum_s233;
          sum_s234; sum_s235; sum_s236; sum_s237]` THEN
  SUBGOAL_THEN
   `t < 2 * p_384 /\ (2 EXP 384 * t == a EXP 2) (mod p_384)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `2 EXP 384 * t =
      a EXP 2 +
      p_384 * bignum_of_wordlist
        [ww_28; ww_43; ww_58; ww_155; ww_170; ww_185]`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
      `(bignum_of_wordlist[x_0; x_1; x_2] EXP 2 +
        2 * 2 EXP 192 * bignum_of_wordlist [x_0; x_1; x_2] *
                        bignum_of_wordlist [x_3; x_4; x_5] +
        p_384 * bignum_of_wordlist[ww_28; ww_43; ww_58]) +
       2 EXP 384 * bignum_of_wordlist[x_3;x_4;x_5] EXP 2 +
       2 EXP 192 * p_384 *
       bignum_of_wordlist [ww_155; ww_170; ww_185]` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_RING
         `x' - x:real = &(bignum_of_wordlist(CONS h t))
          ==> e * (&(bignum_of_wordlist(CONS h t')) -
                   &(bignum_of_wordlist(CONS h t))) = (w - e * (x' - x)) - z
              ==> w = e * &(bignum_of_wordlist(CONS h t')) + z`));
        EXPAND_TAC "a" THEN REWRITE_TAC[bignum_of_wordlist] THEN
        ARITH_TAC] THEN
      EXPAND_TAC "t" THEN
      REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
      REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL] THEN
      ACCUMULATOR_POP_ASSUM_LIST
       (MP_TAC o end_itlist CONJ o BMSCAN_DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[NUMBER_RULE `(x + p * n:num == x) (mod p)`] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
        `ab <= 2 EXP 384 * p
         ==> 2 EXP 384 * t < ab + 2 EXP 384 * p ==> t < 2 * p`)) THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
      BOUNDER_TAC[]];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word_subword a b = c`]] THEN

 (*** To make bounds reasoning more transparent, recast top as a bit ***)

  MP_TAC(fst(EQ_IMP_RULE(SPEC `val(sum_s237:int64)` NUM_AS_BITVAL_ALT))) THEN
  REWRITE_TAC[VAL_EQ_BITVAL] THEN ANTS_TAC THENL
   [UNDISCH_TAC `t < 2 * p_384` THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384; bignum_of_wordlist] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `topc:bool` SUBST_ALL_TAC)] THEN

  (*** Final comparison ****)

  BMSCAN_ACCSTEPS_TAC execth (238--247) (238--247) THEN
  SUBGOAL_THEN
   `sum_s247:int64 = word(bitval(p_384 <= t))`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC WORD_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONJ_TAC THENL
     [UNDISCH_TAC `t < 2 * p_384` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN REAL_ARITH_TAC;
      EXPAND_TAC "t" THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
      REWRITE_TAC[VAL_WORD_BITVAL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_BITVAL]) THEN
      ACCUMULATOR_POP_ASSUM_LIST
       (MP_TAC o end_itlist CONJ o BMSCAN_DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[]];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Corrective masked subtraction ***)

  BMSCAN_STEPS_TAC execth [248] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
   `word_sub (word 0) x:int64 = word_neg x`]) THEN
  BMSCAN_ACCSTEPS_TAC execth (249--260) (249--260) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `t MOD p_384` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == a EXP 2) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * a EXP 2) (mod p)`)) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV] THEN
  ASM_SIMP_TAC[MOD_CASES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD] THEN
  ONCE_REWRITE_TAC[COND_RAND] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM REAL_OF_NUM_ADD; GSYM NOT_LT] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [UNDISCH_TAC `t < 2 * p_384` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o BMSCAN_DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let BMSCAN_MONTMUL_P384_TAC execth =
 REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the a * b <= 2 EXP 384 * p_384  assumption ***)

  ASM_CASES_TAC `a * b <= 2 EXP 384 * p_384` THENL
   [ASM_REWRITE_TAC[]; BMSCAN_SIM_TAC execth (1--377)] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

 (*** First ADK block multiplying lower halves.
  ***)

  BMSCAN_ACCSTEPS_TAC execth
   ([7;8;9] @ (13--23) @ [29] @ (35--39) @ [45] @ (51--54) @ [60] @ (66--68))
   (1--68) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[mullo_s7; sum_s35; sum_s51; sum_s66; sum_s67; sum_s68] =
    bignum_of_wordlist[x_0;x_1;x_2] * bignum_of_wordlist[y_0;y_1;y_2]`
  (ASSUME_TAC o SYM) THENL
   [ASM_REWRITE_TAC[bignum_of_wordlist] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[bmscan_lemma1; bmscan_lemma2] THEN
    REWRITE_TAC[WORD_XOR_MASK] THEN
    REPEAT(COND_CASES_TAC THEN
           ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT]) THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o BMSCAN_DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o
      BMSCAN_DECARRY_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** the three Montgomery steps on the low half ***)

  bmscan_montred_tac execth
   `[X15;X1;X20;X19;X17;X16;X15; X21;X22;X23]` 68 THEN
  REPLICATE_TAC 2 (FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
                    [SYM th])) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `a:real = b + c ==> a - c = b`)) THEN

  bmscan_montred_subst_tac execth
   `[X16;X15;X1;X20;X19;X17;X16; X21;X22;X23]` 83 THEN
  bmscan_montred_subst_tac execth
   `[X17;X16;X15;X1;X20;X19;X17; X21;X22;X23]` 98 THEN

  BMSCAN_STEPS_TAC execth (114--116) THEN
  SUBGOAL_THEN
   `2 EXP 192 *
    bignum_of_wordlist
     [sum_s108; sum_s109; sum_s110; sum_s111; sum_s112; sum_s113] =
    bignum_of_wordlist[x_0;x_1;x_2] * bignum_of_wordlist[y_0;y_1;y_2] +
    p_384 * bignum_of_wordlist[ww_68; ww_83; ww_98]`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_EQ] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN

  ABBREV_TAC
    `L' = bignum_of_wordlist
            [sum_s108; sum_s109; sum_s110; sum_s111; sum_s112; sum_s113]` THEN

 (*** Second ADK block multiplying upper halves.
  ***)

  BMSCAN_ACCSTEPS_TAC execth
   ([117;118;119] @ (123--133) @ [139] @ (145--149) @ [155] @
    (161--164) @ [170] @ (176--178))
   (117--178) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
      [mullo_s117; sum_s145; sum_s161; sum_s176; sum_s177; sum_s178] =
    bignum_of_wordlist[x_3;x_4;x_5] * bignum_of_wordlist[y_3;y_4;y_5]`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[bignum_of_wordlist] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[bmscan_lemma1; bmscan_lemma2] THEN
    REWRITE_TAC[WORD_XOR_MASK] THEN
    REPEAT(COND_CASES_TAC THEN
           ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT]) THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o BMSCAN_DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o
      BMSCAN_DECARRY_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** First absolute difference computation ***)

  BMSCAN_ACCSTEPS_TAC execth
   [179;180;181;185;187;189] (179--189) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; WORD_RULE
   `word_sub (word 0) x = word_neg x`]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist[sum_s185;sum_s187;sum_s189]) =
    abs(&(bignum_of_wordlist[x_3;x_4;x_5]) -
        &(bignum_of_wordlist[x_0;x_1;x_2])) /\
    (carry_s181 <=> bignum_of_wordlist[x_3;x_4;x_5] <
                   bignum_of_wordlist[x_0;x_1;x_2])`
  (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `192` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ACCUMULATOR_POP_ASSUM_LIST
       (MP_TAC o end_itlist CONJ o BMSCAN_DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      DISCH_THEN SUBST_ALL_TAC] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`192`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[REAL_OF_NUM_LT; REAL_ARITH
     `abs(x - y):real = if x < y then y - x else x - y`] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES; WORD_NEG_0; WORD_NEG_1] THEN
    REWRITE_TAC[WORD_XOR_NOT; WORD_XOR_0] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; BITVAL_CLAUSES; DIMINDEX_64] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o BMSCAN_DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Second absolute difference computation ***)

  BMSCAN_ACCSTEPS_TAC execth
   [190;191;192;196;198;200] (190--200) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; WORD_RULE
   `word_sub (word 0) x = word_neg x`]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist[sum_s196;sum_s198;sum_s200]) =
    abs(&(bignum_of_wordlist[y_0;y_1;y_2]) -
        &(bignum_of_wordlist[y_3;y_4;y_5])) /\
    (carry_s192 <=> bignum_of_wordlist[y_0;y_1;y_2] <
                    bignum_of_wordlist[y_3;y_4;y_5])`
  (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `192` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ACCUMULATOR_POP_ASSUM_LIST
       (MP_TAC o end_itlist CONJ o BMSCAN_DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      DISCH_THEN SUBST_ALL_TAC] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`192`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[REAL_OF_NUM_LT; REAL_ARITH
     `abs(x - y):real = if x < y then y - x else x - y`] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES; WORD_NEG_0; WORD_NEG_1] THEN
    REWRITE_TAC[WORD_XOR_NOT; WORD_XOR_0] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; BITVAL_CLAUSES; DIMINDEX_64] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o BMSCAN_DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Collective sign-magnitude representation  of middle product ***)

  BMSCAN_STEPS_TAC execth [201] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_XOR_MASKS]) THEN
  ABBREV_TAC
   `msgn <=> ~(bignum_of_wordlist[x_3;x_4;x_5] <
               bignum_of_wordlist[x_0;x_1;x_2] <=>
               bignum_of_wordlist[y_0;y_1;y_2] <
               bignum_of_wordlist[y_3;y_4;y_5])` THEN
  SUBGOAL_THEN
   `--(&1) pow bitval msgn *
    &(bignum_of_wordlist[sum_s185;sum_s187;sum_s189] *
      bignum_of_wordlist[sum_s196;sum_s198;sum_s200]) =
    (&(bignum_of_wordlist[x_3;x_4;x_5]) - &(bignum_of_wordlist[x_0;x_1;x_2])) *
    (&(bignum_of_wordlist[y_0;y_1;y_2]) - &(bignum_of_wordlist[y_3;y_4;y_5]))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_SGN_ABS] THEN
    ASM_REWRITE_TAC[REAL_ABS_MUL; GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC(REAL_RING
     `(~(z = &0) ==> x = y) ==> x * z = y * z`) THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_ABS_ZERO; REAL_SUB_0; DE_MORGAN_THM] THEN
    EXPAND_TAC "msgn" THEN POP_ASSUM_LIST(K ALL_TAC) THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_POW_NEG; EVEN_BITVAL; REAL_POW_ONE] THEN
    ONCE_REWRITE_TAC[REAL_ARITH
     `(x - y) * (u - v):real = (y - x) * (v - u)`] THEN
    REWRITE_TAC[REAL_SGN_MUL; GSYM REAL_OF_NUM_LT; real_sgn; REAL_SUB_LT] THEN
    REWRITE_TAC[MESON[]
     `(if p <=> q then x else y) =
      (if p then if q then x else y else if q then y else x)`] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** the H + L' addition (a result that we then use twice) ***)

  BMSCAN_ACCSTEPS_TAC execth (202--214) (202--214) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s203; sum_s204; sum_s206;
      sum_s207; sum_s209; sum_s210; word(bitval carry_s210)] =
    bignum_of_wordlist[x_3;x_4;x_5] * bignum_of_wordlist[y_3;y_4;y_5] + L'`
  ASSUME_TAC THENL
   [EXPAND_TAC "L'" THEN FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    REWRITE_TAC[VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST
     (MP_TAC o end_itlist CONJ o BMSCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Third and final ADK block computing the mid-product ***)

  BMSCAN_ACCSTEPS_TAC execth
   ([215;216;217] @ (221--231) @ [237] @ (243--247) @ [253] @
    (259--262) @ [268] @ (274--276))
   (215--276) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
      [mullo_s215; sum_s243; sum_s259; sum_s274; sum_s275; sum_s276] =
    bignum_of_wordlist[sum_s185;sum_s187;sum_s189] *
    bignum_of_wordlist[sum_s196;sum_s198;sum_s200]`
  (SUBST_ALL_TAC o SYM) THENL
   [ASM_REWRITE_TAC[bignum_of_wordlist] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[bmscan_lemma1; bmscan_lemma2] THEN
    REWRITE_TAC[WORD_XOR_MASK] THEN
    REPEAT(COND_CASES_TAC THEN
           ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT]) THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o BMSCAN_DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o
      BMSCAN_DECARRY_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Big net accumulation computation absorbing cases over sign ***)

  BMSCAN_ACCSTEPS_TAC execth
   ([282;284;286;288;290] @ (292--303)) (277--303) THEN
  SUBGOAL_THEN
   `2 EXP 192 *
    bignum_of_wordlist
      [sum_s282; sum_s284; sum_s286; sum_s297; sum_s298; sum_s299;
       sum_s300; sum_s301; sum_s302; sum_s303] =
    a * b + p_384 * (2 EXP 192 + 1) * bignum_of_wordlist[ww_68; ww_83; ww_98]`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`832`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&a * &b +
      &p_384 * (&2 pow 192 + &1) * &(bignum_of_wordlist[ww_68; ww_83; ww_98]) =
      (&2 pow 192 + &1) *
      &(2 EXP 192 * bignum_of_wordlist
        [sum_s203; sum_s204; sum_s206; sum_s207;
         sum_s209; sum_s210; word(bitval carry_s210)]) +
      &2 pow 192 *
      -- &1 pow bitval msgn *
        &(bignum_of_wordlist
           [mullo_s215; sum_s243; sum_s259; sum_s274; sum_s275; sum_s276])`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[LEFT_ADD_DISTRIB] THEN
      MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      REWRITE_TAC[VAL_WORD_BITVAL]] THEN
    ACCUMULATOR_POP_ASSUM_LIST
     (MP_TAC o end_itlist CONJ o BMSCAN_DESUM_RULE) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    BOOL_CASES_TAC `msgn:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; WORD_XOR_NOT; WORD_XOR_0;
                SYM(WORD_REDUCE_CONV `word_not(word 0):int64`)] THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Last three Montgomery steps to get the pre-reduced result ***)

  bmscan_montred_tac execth
   `[X15;X1;X20;X19;X17;X16;X15; X21;X22;X23]` 303 THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
                    [SYM th]) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `a:real = b + c ==> a - c = b`)) THEN

  bmscan_montred_subst_tac execth
   `[X16;X15;X1;X20;X19;X17;X16; X21;X22;X23]` 318 THEN

  bmscan_montred_subst_tac execth
   `[X17;X16;X15;X1;X20;X19;X17; X21;X22;X23]` 333 THEN

  BMSCAN_ACCSTEPS_TAC execth (349--352) (349--352) THEN

  ABBREV_TAC `t = bignum_of_wordlist
   [sum_s343; sum_s344; sum_s345; sum_s349; sum_s350; sum_s351; sum_s352]` THEN

  SUBGOAL_THEN
   `2 EXP 384 * t =
    a * b +
    p_384 * ((2 EXP 192 + 1) * bignum_of_wordlist[ww_68; ww_83; ww_98] +
             2 EXP 192 * bignum_of_wordlist[ww_303; ww_318; ww_333])`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`832`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"; "t"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED; REAL_ADD_RID] THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB; ADD_ASSOC] THEN FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC
      (RAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV o LAND_CONV)
      [SYM th]) THEN
    MATCH_MP_TAC(MESON[REAL_ARITH `(x + y) - y:real = x`]
     `!y. integer((x + y) - y) ==> integer(x)`) THEN
    EXISTS_TAC
     `&(bignum_of_wordlist
         [sum_s282; sum_s284; sum_s286; sum_s297; sum_s298; sum_s299]) /
      &2 pow 640` THEN
    FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC
        (RAND_CONV o  RAND_CONV o LAND_CONV)
        [SYM th]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o BMSCAN_DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  SUBGOAL_THEN
   `t < 3 * p_384 /\ (2 EXP 384 * t == a * b) (mod p_384)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NUMBER_RULE `(x + p * n:num == x) (mod p)`] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
     `ab <= 2 EXP 384 * p
      ==> 2 EXP 384 * t < ab + 2 * 2 EXP 384 * p ==> t < 3 * p`)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    REWRITE_TAC[p_384; REAL_ARITH `a:real < b + c <=> a - b < c`] THEN
    ASM_REWRITE_TAC[VAL_WORD_BITVAL] THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** Quotient approximation computation and main property ***)

  ABBREV_TAC `h = t DIV 2 EXP 384` THEN
  SUBGOAL_THEN `h < 3` ASSUME_TAC THENL
   [UNDISCH_TAC `t < 3 * p_384` THEN REWRITE_TAC[p_384] THEN
    EXPAND_TAC "h" THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sum_s352:int64 = word h` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "t"] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  MP_TAC(SPEC `t:num` bmscan_p384shortredlemma) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV let_CONV) THEN STRIP_TAC THEN

  BMSCAN_ACCSTEPS_TAC execth (357--362) (353--362) THEN
  SUBGOAL_THEN
   `&2 pow 384 * (&(bitval carry_s362) - &1) +
    &(bignum_of_wordlist
       [sum_s357; sum_s358; sum_s359; sum_s360; sum_s361; sum_s362]) =
    &t - (&h + &1) * &p_384`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    UNDISCH_TAC `h < 3` THEN
    SPEC_TAC(`h:num`,`h:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV ORELSEC
                        GEN_REWRITE_CONV I [BITVAL_CLAUSES])) THEN
    REPEAT CONJ_TAC THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o BMSCAN_DECARRY_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  SUBGOAL_THEN `carry_s362 <=> (h + 1) * p_384 <= t` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th] THEN
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN

  BMSCAN_STEPS_TAC execth [363] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM NOT_LT; COND_SWAP; GSYM WORD_MASK;
    SYM(WORD_REDUCE_CONV `word_not(word 0):int64`)]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN

  (*** The final corrective masked addition ***)

  BMSCAN_ACCSTEPS_TAC execth
   [366;368;371;372;373;374] (364--377) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `t MOD p_384` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == a * b) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * a * b) (mod p)`)) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV] THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`h + 1`; `384`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `topcar <=> t < (h + 1) * p_384` THEN
  REWRITE_TAC[p_384] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (REAL_ARITH
   `&2 pow 384 * c + w:real = t - hp
    ==> t = (hp + w) + &2 pow 384 * c`)) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o BMSCAN_DESUM_RULE) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  BOOL_CASES_TAC `topcar:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let BMSCAN_SUB_P384_TAC execth =
 REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  BMSCAN_ACCSTEPS_TAC execth (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o BMSCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  BMSCAN_STEPS_TAC execth [13] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN

  BMSCAN_ACCSTEPS_TAC execth (14--27) (14--27) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s27" THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC `--(&(bitval(m < n))):int` THEN REWRITE_TAC[INT_ABS_NUM] THEN
  REWRITE_TAC[INT_ARITH `m - n:int = --b * p + z <=> z = b * p + m - n`] THEN
  REWRITE_TAC[int_eq; int_le; int_lt] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_sub_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(REAL_ARITH
  `!t:real. p < t /\
            (&0 <= a /\ a < p) /\
            (&0 <= z /\ z < t) /\
            ((&0 <= z /\ z < t) /\ (&0 <= a /\ a < t) ==> z = a)
            ==> z = a /\ &0 <= z /\ z < p`) THEN
  EXISTS_TAC `(&2:real) pow 384` THEN

  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_384`; `n < p_384`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    ASM_CASES_TAC `&m:real < &n` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[p_384] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN

  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o BMSCAN_DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

let bmscan_unilemma0 = prove
 (`x = a MOD p_384 ==> x < p_384 /\ &x = &a rem &p_384`,
  REWRITE_TAC[INT_OF_NUM_REM; p_384] THEN ARITH_TAC);;

let bmscan_unilemma1 = prove
 (`&x = a rem &p_384 ==> x < p_384 /\ &x = a rem &p_384`,
  SIMP_TAC[GSYM INT_OF_NUM_LT; INT_LT_REM_EQ; p_384] THEN INT_ARITH_TAC);;

let bmscan_lemont = prove
 (`(&i * x * y) rem &p_384 = (&i * x rem &p_384 * y rem &p_384) rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let bmscan_demont = prove
 (`(&(NUMERAL n) * &x) rem &p_384 = (&(NUMERAL n) * &x rem &p_384) rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let bmscan_pumont = prove
 (`(&(inverse_mod p_384 (2 EXP 384)) *
    (&2 pow 384 * x) rem &p_384 * (&2 pow 384 * y) rem &p_384) rem &p_384 =
   (&2 pow 384 * x * y) rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(i * t:int == &1) (mod p)
    ==> (i * (t * x) * (t * y) == t * x * y) (mod p)`) THEN
  REWRITE_TAC[GSYM num_congruent; INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let bmscan_dismont = prove
 (`((&2 pow 384 * x) rem &p_384 + (&2 pow 384 * y) rem &p_384) rem &p_384 =
   (&2 pow 384 * (x + y)) rem &p_384 /\
   ((&2 pow 384 * x) rem &p_384 - (&2 pow 384 * y) rem &p_384) rem &p_384 =
   (&2 pow 384 * (x - y)) rem &p_384 /\
   (&(NUMERAL n) * (&2 pow 384 * x) rem &p_384) rem &p_384 =
   (&2 pow 384 * (&(NUMERAL n) * x)) rem &p_384`,
  REPEAT CONJ_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let bmscan_unmont = prove
 (`(&(inverse_mod p_384 (2 EXP 384)) * (&2 pow 384 * x) rem &p_384) rem &p_384 =
   x rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(i * e:int == &1) (mod p) ==> (i * e * x == x) (mod p)`) THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent; INVERSE_MOD_LMUL_EQ] THEN
  REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let bmscan_unreplemma = prove
 (`!x. x < p_384
         ==> x =
             (2 EXP 384 * (inverse_mod p_384 (2 EXP 384) * x) MOD p_384) MOD
             p_384`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_REWRITE_TAC[MOD_UNIQUE] THEN
  REWRITE_TAC[CONG] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
   `(i * e == 1) (mod p) ==> (i * e * x == x) (mod p)`) THEN
  REWRITE_TAC[INVERSE_MOD_RMUL_EQ] THEN
  REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let bmscan_weierstrass_of_affine_p384 = prove
 (`weierstrass_of_jacobian (integer_mod_ring p_384)
                           (x rem &p_384,y rem &p_384,&1 rem &p_384) =
   SOME(x rem &p_384,y rem &p_384)`,
  MP_TAC(ISPEC `integer_mod_ring p_384` RING_INV_1) THEN
  REWRITE_TAC[weierstrass_of_jacobian; ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[GSYM p_384; option_INJ; PAIR_EQ; INT_MUL_RID; INT_REM_REM]);;

let bmscan_weierstrass_of_jacobian_p384_add = prove
 (`!P1 P2 x1 y1 z1 x2 y2 z2 x3 y3 z3.
        ~(weierstrass_of_jacobian (integer_mod_ring p_384)
           (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384) =
          weierstrass_of_jacobian (integer_mod_ring p_384)
           (x2 rem &p_384,y2 rem &p_384,z2 rem &p_384)) /\
        jacobian_add_unexceptional nistp384
         (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384)
         (x2 rem &p_384,y2 rem &p_384,z2 rem &p_384) =
        (x3 rem &p_384,y3 rem &p_384,z3 rem &p_384)
        ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384) = P1 /\
            weierstrass_of_jacobian (integer_mod_ring p_384)
                (x2 rem &p_384,y2 rem &p_384,z2 rem &p_384) = P2
            ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                  (x3 rem &p_384,y3 rem &p_384,z3 rem &p_384) =
                group_mul p384_group P1 P2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[nistp384; P384_GROUP] THEN
  MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [ALL_TAC;
    W(MP_TAC o PART_MATCH (rand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o
      rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384] THEN
  ASM_REWRITE_TAC[jacobian_point; INTEGER_MOD_RING_CHAR;
                  INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p_384; b_384] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The scan state of this code: 888 scan instructions, row pointer in x28.  *)
(* ------------------------------------------------------------------------- *)

let bmscan_mixadd_scan =
  bmscan_analyse "X28" bmscan_init_state
    P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC;;

let () =
  let insts,sts = bmscan_mixadd_scan in
  let n = Array.length insts in
  if n <> 888 ||
     map (fun k -> assoc k sts.(n)) (0--5) <> replicate (Bmscan_sel 64) 6
  then failwith "bmscan_mixadd_scan: not the expected scan" else ();;

let bmscan_mixadd_state p sv = bmscan_string "X28" bmscan_mixadd_scan p sv;;

let bmscan_qmaych =
  "MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23]";;

(* ------------------------------------------------------------------------- *)
(* Local variables and field operation instances, as in p384_montjmixadd.ml *)
(* with the scan state at the ends of each instance.                         *)
(* ------------------------------------------------------------------------- *)

let bmscan_lvs =
 ["x_1",[`X25`;`0`];
  "y_1",[`X25`;`48`];
  "z_1",[`X25`;`96`];
  "x_2",[`X26`;`0`];
  "y_2",[`X26`;`48`];
  "x_3",[`X24`;`0`];
  "y_3",[`X24`;`48`];
  "z_3",[`X24`;`96`];
  "zp2",[`SP`;`0`];
  "ww",[`SP`;`0`];
  "resx",[`SP`;`0`];
  "yd",[`SP`;`48`];
  "y2a",[`SP`;`48`];
  "x2a",[`SP`;`96`];
  "zzx2",[`SP`;`96`];
  "zz",[`SP`;`144`];
  "t1",[`SP`;`144`];
  "t2",[`SP`;`192`];
  "zzx1",[`SP`;`192`];
  "resy",[`SP`;`192`];
  "xd",[`SP`;`240`];
  "resz",[`SP`;`240`]];;

let bmscan_montsqr_template p0 p1 = parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = a
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,0x4d34) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_montjscalarmulbase_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X24 s = read X24 t /\\
              read X25 s = read X25 t /\\
              read X26 s = read X26 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              a)
         (\\s. read PC s = pcout /\\
              (a EXP 2 <= 2 EXP 384 * p_384
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                    8 * 6)) s =
                   (inverse_mod p_384 (2 EXP 384) * a EXP 2) MOD p_384) /\\
              %s)
         (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                     X11; X12; X13; X14; X15; X16; X17] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  (bmscan_mixadd_state p0 "s") (bmscan_mixadd_state p1 "s") bmscan_qmaych);;

let bmscan_montmul_template p0 p1 = parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = a
    ==>
    !b. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = b
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,0x4d34) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_montjscalarmulbase_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X24 s = read X24 t /\\
              read X25 s = read X25 t /\\
              read X26 s = read X26 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              a /\\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              b)
         (\\s. read PC s = pcout /\\
              (a * b <= 2 EXP 384 * p_384
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 6)) s =
                   (inverse_mod p_384 (2 EXP 384) * a * b) MOD p_384) /\\
              %s)
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                     X10; X11; X12; X13; X14; X15; X16; X17; X19;
                     X20; X21; X22; X23] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  (bmscan_mixadd_state p0 "s") (bmscan_mixadd_state p1 "s") bmscan_qmaych);;

let bmscan_sub_template p0 p1 = parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,0x4d34) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_montjscalarmulbase_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X24 s = read X24 t /\\
              read X25 s = read X25 t /\\
              read X26 s = read X26 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
         (\\s. read PC s = pcout /\\
              (m < p_384 /\\ n < p_384
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 6)) s) = (&m - &n) rem &p_384) /\\
              %s)
         (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  (bmscan_mixadd_state p0 "s") (bmscan_mixadd_state p1 "s") bmscan_qmaych);;

let LOCAL_MONTSQR_SCAN_TAC =
  BMSCAN_MACRO_SIM_ABBREV_TAC P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC
    p384_montjscalarmulbase_mixadd_scan_mc bmscan_lvs 260
    bmscan_montsqr_template
    (BMSCAN_MONTSQR_P384_TAC P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC);;

let LOCAL_MONTMUL_SCAN_TAC =
  BMSCAN_MACRO_SIM_ABBREV_TAC P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC
    p384_montjscalarmulbase_mixadd_scan_mc bmscan_lvs 377
    bmscan_montmul_template
    (BMSCAN_MONTMUL_P384_TAC P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC);;

let LOCAL_SUB_SCAN_TAC =
  BMSCAN_MACRO_SIM_ABBREV_TAC P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC
    p384_montjscalarmulbase_mixadd_scan_mc bmscan_lvs 27
    bmscan_sub_template
    (BMSCAN_SUB_P384_TAC P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC);;

(* At the end: v0-v5 = bmscan_sel tt bf 64 k becomes bm_sel_entry row       *)
(* (val bf) k in the current state                                           *)

let BMSCAN_SEL_TO_BM_TAC : tactic =
  fun (asl,w) ->
    let s = rand w in
    let rowth = bmscan_find_row asl s in
    let row = lhand(rand(rand(lhand(lhand(concl rowth))))) in
    let bfth bf =
      snd(find (fun (_,th) ->
        concl th = mk_binary "<=" (mk_comb(`val:int64->num`,bf),`64`)) asl) in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if is_eq c && is_comb(lhs c) && rand(lhs c) = s then
        match rhs c with
          Comb(Comb(Comb(Comb(Const("bmscan_sel",_),tt),bf),e),k)
            when e = `64` ->
             let kth = EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<" (k,`6`))) in
             TRANS th (MP (SPECL [row; tt; s; bf; k] BMSCAN_SEL_64_BM)
                          (CONJ rowth (CONJ (bfth bf) kth)))
        | _ -> th
      else th) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The mixed addition with the scan, the body (after the register saves).   *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_MIXADD_SCAN_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,288))
            [(word pc,0x4d34); (p1,144); (p2,96); (p3,144); (row,6144)] /\
        nonoverlapping (p3,144) (word pc,0x4d34) /\
        nonoverlapping (p3,144) (row,6144) /\
        1 <= val bf /\ val bf <= 64
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    p384_montjscalarmulbase_mixadd_scan_mc /\
                  read PC s = word(pc + 0x14) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  read X28 s = row /\
                  read Q24 s = word_duplicate (bf:int64) /\
                  read Q23 s = word_duplicate (word 1:int64) /\
                  read Q25 s = word_duplicate (word 1:int64) /\
                  bignum_triple_from_memory (p1,6) s = t1 /\
                  bignum_pair_from_memory (p2,6) s = t2)
             (\s. read PC s = word (pc + 0x4d1c) /\
                  (!P1 P2. represents_p384 P1 t1 /\
                           represents2_p384 P2 t2 /\
                           ~(P1 = P2)
                           ==> represents_p384
                                (group_mul p384_group P1 P2)
                                (bignum_triple_from_memory(p3,6) s)) /\
                  read Q0 s = bm_sel_entry row (val bf) 0 s /\
                  read Q1 s = bm_sel_entry row (val bf) 1 s /\
                  read Q2 s = bm_sel_entry row (val bf) 2 s /\
                  read Q3 s = bm_sel_entry row (val bf) 3 s /\
                  read Q4 s = bm_sel_entry row (val bf) 4 s /\
                  read Q5 s = bm_sel_entry row (val bf) 5 s /\
                  read Q24 s = word_duplicate bf /\
                  read Q25 s = word_duplicate (word 1:int64))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20;
                      X21; X22; X23; X24; X25; X26] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(stackpointer,288)])`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
    `x2:num`; `y2:num`; `row:int64`; `bf:int64`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ;
              bignum_pair_from_memory; bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `tt = read (memory :> bytes(row,6144)) s0` THEN

  LOCAL_MONTSQR_SCAN_TAC 3 ["zp2";"z_1"] THEN
  LOCAL_MONTMUL_SCAN_TAC 0 ["y2a";"z_1";"y_2"] THEN
  LOCAL_MONTMUL_SCAN_TAC 0 ["x2a";"zp2";"x_2"] THEN
  LOCAL_MONTMUL_SCAN_TAC 0 ["y2a";"zp2";"y2a"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["xd";"x2a";"x_1"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["yd";"y2a";"y_1"] THEN
  LOCAL_MONTSQR_SCAN_TAC 0 ["zz";"xd"] THEN
  LOCAL_MONTSQR_SCAN_TAC 0 ["ww";"yd"] THEN
  LOCAL_MONTMUL_SCAN_TAC 0 ["zzx1";"zz";"x_1"] THEN
  LOCAL_MONTMUL_SCAN_TAC 0 ["zzx2";"zz";"x2a"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["resx";"ww";"zzx1"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["t1";"zzx2";"zzx1"] THEN
  LOCAL_MONTMUL_SCAN_TAC 0 ["resz";"xd";"z_1"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["resx";"resx";"zzx2"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["t2";"zzx1";"resx"] THEN
  LOCAL_MONTMUL_SCAN_TAC 0 ["t1";"t1";"y_1"] THEN
  LOCAL_MONTMUL_SCAN_TAC 0 ["t2";"yd";"t2"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["resy";"t2";"t1"] THEN

  BIGNUM_LDIGITIZE_TAC "z1_"
   `read (memory :> bytes (word_add p1 (word 96),8 * 6)) s21` THEN
  BIGNUM_LDIGITIZE_TAC "x2_"
   `read (memory :> bytes (p2,8 * 6)) s21` THEN
  BIGNUM_LDIGITIZE_TAC "y2_"
   `read (memory :> bytes (word_add p2 (word 48),8 * 6)) s21` THEN
  BIGNUM_LDIGITIZE_TAC "resx_"
   `read (memory :> bytes (stackpointer,8 * 6)) s21` THEN
  BIGNUM_LDIGITIZE_TAC "resy_"
   `read (memory :> bytes (word_add stackpointer (word 192),8 * 6)) s21` THEN
  BIGNUM_LDIGITIZE_TAC "resz_"
   `read (memory :> bytes (word_add stackpointer (word 240),8 * 6)) s21` THEN
  BMSCAN_STEPS_TAC P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC (22--75) THEN
  BMSCAN_SEL_TO_BM_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s75" THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`1 <= val(b:int64)`; `val(b:int64) <= 64`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[represents_p384; represents2_p384; tripled; paired] THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP bmscan_unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP bmscan_unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; INT_OF_NUM_EQ; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC `[z1_0:int64;z1_1;z1_2;z1_3;z1_4;z1_5]`
   BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL; GSYM INT_OF_NUM_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[bignum_of_wordlist] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[p_384] THEN
    CONV_TAC(LAND_CONV(funpow 3 RAND_CONV
     (ONCE_DEPTH_CONV INVERSE_MOD_CONV))) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    ONCE_REWRITE_TAC[GSYM MOD_MOD_REFL] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MOD_CONV) THEN
    REWRITE_TAC[GSYM p_384; GSYM(NUM_REDUCE_CONV `2 EXP 384`)] THEN
    REWRITE_TAC[MOD_MOD_REFL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[bmscan_weierstrass_of_affine_p384] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "P1" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P384_GROUP; weierstrass_add];
    ALL_TAC] THEN
  MAP_EVERY (MP_TAC o C SPEC bmscan_unreplemma)
   [`y2:num`; `x2:num`; `z1:num`; `y1:num`; `x1:num`] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN POP_ASSUM(K ALL_TAC))
   [`x1d = inverse_mod p_384 (2 EXP 384) * x1`;
    `y1d = inverse_mod p_384 (2 EXP 384) * y1`;
    `z1d = inverse_mod p_384 (2 EXP 384) * z1`;
    `x2d = inverse_mod p_384 (2 EXP 384) * x2`;
    `y2d = inverse_mod p_384 (2 EXP 384) * y2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[bmscan_lemont; bmscan_demont]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_REM] THEN
  REWRITE_TAC[bmscan_pumont; bmscan_dismont; bmscan_unmont] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GSYM
    bmscan_weierstrass_of_affine_p384]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC bmscan_weierstrass_of_jacobian_p384_add THEN
  ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; nistp384;
                  INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `~(&z1d rem &p_384 = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(&z1:int = &0)` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    REWRITE_TAC[INT_REM_EQ_0] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM p_384] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The subroutine form, with the register saves and restores. (Named        *)
(* ..._SUBROUTINE_LEMMA, not ..._SUBROUTINE_CORRECT, so that it is not       *)
(* taken by tools/collect-specs.sh for the specification of a function.)    *)
(* bm_sel_entry is expanded in both the goal and the body theorem first, so *)
(* that the epilogue steps carry the memory reads to the final state.       *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_MIXADD_SCAN_SUBROUTINE_LEMMA = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word 352),352))
          [(word pc,0x4d34); (p1,144); (p2,96); (p3,144); (row,6144)] /\
      nonoverlapping (p3,144) (word pc,0x4d34) /\
      nonoverlapping (p3,144) (row,6144) /\
      1 <= val bf /\ val bf <= 64
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc)
                  p384_montjscalarmulbase_mixadd_scan_mc /\
                read PC s = word pc /\ read SP s = stackpointer /\
                read X30 s = returnaddress /\ C_ARGUMENTS [p3; p1; p2] s /\
                read X28 s = row /\ read Q24 s = word_duplicate (bf:int64) /\
                read Q23 s = word_duplicate (word 1:int64) /\
                read Q25 s = word_duplicate (word 1:int64) /\
                bignum_triple_from_memory (p1,6) s = t1 /\
                bignum_pair_from_memory (p2,6) s = t2)
           (\s. read PC s = returnaddress /\
                (!P1 P2. represents_p384 P1 t1 /\
                         represents2_p384 P2 t2 /\ ~(P1 = P2)
                         ==> represents_p384 (group_mul p384_group P1 P2)
                               (bignum_triple_from_memory(p3,6) s)) /\
                read Q0 s = bm_sel_entry row (val bf) 0 s /\
                read Q1 s = bm_sel_entry row (val bf) 1 s /\
                read Q2 s = bm_sel_entry row (val bf) 2 s /\
                read Q3 s = bm_sel_entry row (val bf) 3 s /\
                read Q4 s = bm_sel_entry row (val bf) 4 s /\
                read Q5 s = bm_sel_entry row (val bf) 5 s /\
                read Q24 s = word_duplicate bf /\
                read Q25 s = word_duplicate (word 1:int64))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(p3,144);
                       memory :> bytes(word_sub stackpointer (word 352),352)])`,
  REWRITE_TAC[bm_sel_entry] THEN
  ARM_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC
   (REWRITE_RULE[bm_sel_entry] P384_MONTJSCALARMULBASE_MIXADD_SCAN_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26]` 352);;

(* ------------------------------------------------------------------------- *)
(* The comb digit computation (combdigit7 / combdigit6 in the code).         *)
(* ------------------------------------------------------------------------- *)

(* Bit k of a 64-bit window of u starting at bit p. *)

let HMB_BIT_OF_WINDOW = prove
 (`!u p (x:int64) k.
        val x = (u DIV 2 EXP p) MOD 2 EXP 64 /\ k < 64
        ==> (u DIV 2 EXP (p + k)) MOD 2 = bitval(bit k x)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[BIT_VAL; BITVAL_ODD] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SPEC_TAC(`u DIV 2 EXP p`,`a:num`) THEN GEN_TAC THEN
  REWRITE_TAC[DIV_MOD] THEN
  SUBGOAL_THEN `2 EXP k * 2 = 2 EXP (k + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_ADD; EXP_1]; ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  ASM_SIMP_TAC[ARITH_RULE `k < 64 ==> MIN 64 (k + 1) = k + 1`]);;

(* The terms computed by the code from the window x = word_subword ...    *)

let hmb_cd_terms nt =
  let mask = if nt = 7 then `word 63:int64` else `word 31:int64` in
  let topb = if nt = 7 then `42` else `35` in
  let x = `x:int64` in
  let v = mk_binop `word_and:int64->int64->int64` x `word 34630287489:int64` in
  let orsh v n = mk_binop `word_or:int64->int64->int64` v
                   (mk_binop `word_ushr:int64->num->int64` v
                             (mk_small_numeral n)) in
  let v3 = orsh (orsh (orsh v 6) 12) 24 in
  let m = mk_binop `word_sub:int64->int64->int64`
            (mk_comb(mk_comb(`word_subword:int64->num#num->int64`,x),
                     mk_pair(topb,`1`))) `word 1:int64` in
  let r = mk_binop `word_add:int64->int64->int64`
           (mk_binop `word_and:int64->int64->int64`
             (mk_binop `word_xor:int64->int64->int64` v3 m) mask)
           `word 1:int64` in
  r,m;;

let HMB_COMBDIGIT_PROVE nt =
  let r,m = hmb_cd_terms nt in
  let tb = if nt = 7 then 42 else 35 in
  let ntm = mk_small_numeral nt in
  let w = end_itlist (fun a b -> mk_binop `(+):num->num->num` a b)
    (map (fun t -> let bt = subst [mk_small_numeral(7*t),`k:num`]
                     `bitval(bit k (x:int64))` in
                   if t = 0 then bt else
                   mk_binop `( * ):num->num->num` (mk_small_numeral(1 lsl t)) bt)
         (0--(nt-1))) in
  let h = mk_small_numeral(1 lsl (nt-1)) and h1 = mk_small_numeral(1 lsl (nt-1) - 1) in
  let top = subst [mk_small_numeral tb,`k:num`] `bit k (x:int64)` in
  let ra = lhand r in
  let tha = BITBLAST_RULE
    (subst [ra,`r:int64`; w,`w:num`; top,`b:bool`; h,`h:num`]
      `b ==> val(r:int64) + h = w`)
  and thb = BITBLAST_RULE
    (subst [ra,`r:int64`; w,`w:num`; top,`b:bool`; h1,`h1:num`]
      `~b ==> val(r:int64) + w = h1`)
  and thc = BITBLAST_RULE
    (subst [m,`m:int64`; top,`b:bool`]
      `m:int64 = if b then word 0 else word 18446744073709551615`)
  and thw = BITBLAST_RULE
    (subst [w,`w:num`; top,`b:bool`; h,`h:num`] `w < h <=> ~b`) in
  let mcond = if nt = 7 then `m < 7` else `m = 7` in
  let mt = if nt = 7 then `m:num` else `7` in
  let goal = list_mk_forall([`u:num`; `m:num`; `i:num`; `x:int64`],
   subst [mcond,`c:bool`; r,`r:int64`; m,`mm:int64`]
   `c /\ val (x:int64) = (u DIV 2 EXP (49 * m + i)) MOD 2 EXP 64
    ==> r:int64 = word(hmb_idx u m i + 1) /\
        mm:int64 = if hmb_neg u m i then word 18446744073709551615 else word 0`) in
  prove(goal,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    (if nt = 6 then
       FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
       RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV))
     else ALL_TAC) THEN
    SUBGOAL_THEN (subst [ntm,`n:num`; mt,`m:num`] `hmb_teeth m = n`)
    ASSUME_TAC THENL
     [REWRITE_TAC[hmb_teeth] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (mk_eq(subst [mt,`m:num`] `hmb_window u m i`,w))
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[hmb_window] THEN
      REWRITE_TAC[ARITH_RULE `a + 7 * t + i = (a + i) + 7 * t`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(LAND_CONV EXPAND_NSUM_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC(map (fun k -> MP (SPEC (mk_small_numeral k)
           (MATCH_MP (MESON[HMB_BIT_OF_WINDOW]
             `val (x:int64) = (u DIV 2 EXP p) MOD 2 EXP 64
              ==> !k. k < 64 ==> (u DIV 2 EXP (p + k)) MOD 2 = bitval(bit k x)`) th))
           (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool`
              (mk_small_numeral k) `64`))))
          (map (fun t -> 7 * t) (0--(nt-1))))) THEN
      REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; ADD_AC; MULT_AC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[hmb_idx; hmb_neg] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[thw] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
      REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN
      MP_TAC tha THEN MP_TAC thb THEN
      ASM_CASES_TAC top THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC;
      REWRITE_TAC[thc] THEN ASM_CASES_TAC top THEN ASM_REWRITE_TAC[]]);;

let HMB_COMBDIGIT7 = time HMB_COMBDIGIT_PROVE 7;;
let HMB_COMBDIGIT6 = time HMB_COMBDIGIT_PROVE 6;;

(* ------------------------------------------------------------------------- *)
(* The array of (bf,mask) pairs written by the code: pair j < 56 is for      *)
(* block m = 7 - j MOD 8 at position i = 6 - j DIV 8, and pair 56 is the     *)
(* dummy (1,0). Word k of the array is the bf (k even) or the mask (k odd)   *)
(* of pair k DIV 2.                                                          *)
(* ------------------------------------------------------------------------- *)

let hmb_pbf = new_definition
 `hmb_pbf u j:int64 =
    if j = 56 then word 1
    else word(hmb_idx u (7 - j MOD 8) (6 - j DIV 8) + 1)`;;

let hmb_pmask = new_definition
 `hmb_pmask u j:int64 =
    if j = 56 then word 0
    else if hmb_neg u (7 - j MOD 8) (6 - j DIV 8)
    then word 18446744073709551615 else word 0`;;

let hmb_dword = new_definition
 `hmb_dword u k = if EVEN k then hmb_pbf u (k DIV 2) else hmb_pmask u (k DIV 2)`;;

let hmb_digits = new_definition
 `hmb_digits u = bignum_of_wordlist (list_of_seq (hmb_dword u) 114)`;;

(* ------------------------------------------------------------------------- *)
(* The digit computation: from u in x3..x9, the 57 (bf,mask) pairs.          *)
(* ------------------------------------------------------------------------- *)

let HMB_EXTR_WINDOW = prove
 (`!u p l (lo:int64) (hi:int64) sh.
        u DIV 2 EXP p = bignum_of_wordlist (CONS lo (CONS hi l)) /\ sh < 64
        ==> val(word_subword (word_join hi lo:int128) (sh,64):int64) =
            (u DIV 2 EXP (p + sh)) MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN; DIMINDEX_64; LE_REFL] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  ONCE_REWRITE_TAC[ARITH_RULE
   `a + b * (c + d * e):num = (a + b * c) + (b * d) * e`] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  SUBGOAL_THEN `2 EXP (64 + 64) = 2 EXP sh * 2 EXP (128 - sh)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  SUBGOAL_THEN `2 EXP (128 - sh) = 2 EXP 64 * 2 EXP (64 - sh)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MULT_ASSOC; MOD_MULT_ADD] THEN
  REWRITE_TAC[ADD_SYM; MULT_SYM]);;

(* The 7 words of u and the facts u DIV 2^(64k) = words k.. of u. *)

let hmb_hs = [`h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`;
              `h4:int64`; `h5:int64`; `h6:int64`];;

let hmb_u_tm = mk_comb(`bignum_of_wordlist`,mk_list(hmb_hs,`:int64`));;

let HMB_U_DIV_THMS =
  let mk_th k =
    let p = mk_small_numeral(64 * k) in
    let tm = mk_eq(mk_binop `DIV` hmb_u_tm (mk_binop `EXP` `2` p),
                   mk_comb(`bignum_of_wordlist`,
                           mk_list(snd(chop_list k hmb_hs),`:int64`))) in
    if k = 0 then prove(tm,REWRITE_TAC[EXP; DIV_1]) else
    let prod = end_itlist (fun a b -> mk_binop `( * ):num->num->num` a b)
                 (replicate `2 EXP 64` k) in
    prove(tm,
      SUBST1_TAC(EQT_ELIM(NUM_REDUCE_CONV(mk_eq(mk_binop `EXP` `2` p,prod)))) THEN
      REWRITE_TAC[GSYM DIV_DIV; BIGNUM_OF_WORDLIST_DIV]) in
  map mk_th (0--5);;

(* The theorem for the digit pair j < 56: the two stored terms are bf and
   mask. *)

let HMB_EXP_REDUCE_CONV =
  DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV);;

let hmb_digit_thm j =
  let m = 7 - j mod 8 and i = 6 - j / 8 in
  let p = 49 * m + i in
  let k = p / 64 and sh = p mod 64 in
  let lo = el k hmb_hs and hi = el (k + 1) hmb_hs in
  let dth = el k HMB_U_DIV_THMS in
  let x = subst [hi,`hi:int64`; lo,`lo:int64`; mk_small_numeral sh,`sh:num`]
           `word_subword (word_join (hi:int64) (lo:int64):int128) (sh,64):int64` in
  let eth = MP (SPECL [hmb_u_tm; mk_small_numeral(64 * k);
                       mk_list(snd(chop_list (k + 2) hmb_hs),`:int64`);
                       lo; hi; mk_small_numeral sh] HMB_EXTR_WINDOW)
               (CONJ dth (EQT_ELIM(NUM_REDUCE_CONV
                  (mk_binop `(<):num->num->bool` (mk_small_numeral sh) `64`)))) in
  let eth' = CONV_RULE(RAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) eth in
  let cth = SPECL [hmb_u_tm; mk_small_numeral m; mk_small_numeral i; x]
                  (if m = 7 then HMB_COMBDIGIT6 else HMB_COMBDIGIT7) in
  let cth' = CONV_RULE(LAND_CONV HMB_EXP_REDUCE_CONV THENC
                       LAND_CONV(LAND_CONV NUM_REDUCE_CONV) THENC
                       REWRITE_CONV[]) cth in
  MP cth' eth';;

let HMB_ASSOC_CONV ths =
  let prs = map (fun th -> lhs(concl th),th) ths in
  fun tm -> try assoc tm prs with Failure _ -> failwith "HMB_ASSOC_CONV";;

let hmb_digit_thms = map hmb_digit_thm (0--55);;

let HMB_DIGITS = time prove
 (`!pc tables stackpointer (h0:int64) h1 h2 h3 h4 h5 h6.
    nonoverlapping (word pc,0x8d5c) (word_add stackpointer (word 384),912)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc)
            (p384_montjscalarmulbase_mc pc tables) /\
          read PC s = word(pc + 0x134) /\ read SP s = stackpointer /\
          read X3 s = h0 /\ read X4 s = h1 /\ read X5 s = h2 /\
          read X6 s = h3 /\ read X7 s = h4 /\ read X8 s = h5 /\
          read X9 s = h6)
     (\s. read PC s = word(pc + 0xaf0) /\
          read (memory :> bytes(word_add stackpointer (word 384),912)) s =
          hmb_digits (bignum_of_wordlist [h0;h1;h2;h3;h4;h5;h6]))
     (MAYCHANGE [PC; X0; X10; X11; X12; X13] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add stackpointer (word 384),912)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--623) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[hmb_digits] THEN
  CONV_TAC(RAND_CONV(RAND_CONV LIST_OF_SEQ_CONV)) THEN
  SUBST1_TAC(ARITH_RULE `912 = 8 * 114`) THEN
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV(HMB_ASSOC_CONV(map CONJUNCT1 hmb_digit_thms))) THEN
  CONV_TAC(ONCE_DEPTH_CONV(HMB_ASSOC_CONV(map CONJUNCT2 hmb_digit_thms))) THEN
  REWRITE_TAC[hmb_dword] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[hmb_pbf; hmb_pmask] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

(* Reading one pair back from the array. *)

let HMB_DIGITS_READ = prove
 (`!d u s j.
     read (memory :> bytes(d,912)) s = hmb_digits u /\ j < 57
     ==> read (memory :> bytes64 (word_add d (word(16 * j)))) s =
         hmb_pbf u j /\
         read (memory :> bytes64 (word_add d (word(16 * j + 8)))) s =
         hmb_pmask u j`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(ARITH_RULE `912 = 8 * 114`) THEN
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`114`; `d:int64`; `s:armstate`] BIGDIGIT_BIGNUM_FROM_MEMORY) THEN
  ASM_REWRITE_TAC[hmb_digits] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `list_of_seq (hmb_dword u) 114` BIGDIGIT_BIGNUM_OF_WORDLIST) THEN
  ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN DISCH_TAC THEN
  CONJ_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `2 * j`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `2 * j`);
    FIRST_X_ASSUM(MP_TAC o SPEC `2 * j + 1`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `2 * j + 1`)] THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ; ARITH_RULE `j < 57 ==> 2 * j < 114`;
               ARITH_RULE `j < 57 ==> 2 * j + 1 < 114`] THEN
  REWRITE_TAC[hmb_dword; EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
  REWRITE_TAC[ARITH_RULE `(2 * j) DIV 2 = j /\ (2 * j + 1) DIV 2 = j`] THEN
  REWRITE_TAC[ARITH_RULE `8 * 2 * j = 16 * j /\
                          8 * (2 * j + 1) = 16 * j + 8`] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The scalar preparation: k = n mod n_384, the fold, the parity and u.      *)
(* ------------------------------------------------------------------------- *)

let HMB_SUBWORD1 = REWRITE_RULE[EXP_1; ARITH_RULE `64 - 1 = 63`]
  (MATCH_MP VAL_WORD_SUBWORD_JOIN_64 (ARITH_RULE `1 <= 64`));;

let HMB_HALVE = prove
 (`!a0 a1 a2 a3 a4 a5:int64.
        bignum_of_wordlist
         [word_subword (word_join a1 a0:int128) (1,64);
          word_subword (word_join a2 a1:int128) (1,64);
          word_subword (word_join a3 a2:int128) (1,64);
          word_subword (word_join a4 a3:int128) (1,64);
          word_subword (word_join a5 a4:int128) (1,64);
          word_ushr a5 1] =
        bignum_of_wordlist [a0;a1;a2;a3;a4;a5] DIV 2`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `val(a0:int64) MOD 2` THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_USHR; HMB_SUBWORD1; EXP_1] THEN
  CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [mk_comb(`val:int64->num`,t); `2`]
                                   (CONJUNCT1 DIVISION_SIMP)))
   [`a0:int64`; `a1:int64`; `a2:int64`; `a3:int64`; `a4:int64`; `a5:int64`] THEN
  MAP_EVERY (fun t -> SPEC_TAC(mk_binop `MOD` (mk_comb(`val:int64->num`,t)) `2`,
                               mk_var("r"^fst(dest_var t),`:num`)) THEN
                      SPEC_TAC(mk_binop `DIV` (mk_comb(`val:int64->num`,t)) `2`,
                               mk_var("q"^fst(dest_var t),`:num`)))
   [`a0:int64`; `a1:int64`; `a2:int64`; `a3:int64`; `a4:int64`; `a5:int64`] THEN
  SPEC_TAC(`val(a0:int64)`,`b0:num`) THEN SPEC_TAC(`val(a1:int64)`,`b1:num`) THEN
  SPEC_TAC(`val(a2:int64)`,`b2:num`) THEN SPEC_TAC(`val(a3:int64)`,`b3:num`) THEN
  SPEC_TAC(`val(a4:int64)`,`b4:num`) THEN SPEC_TAC(`val(a5:int64)`,`b5:num`) THEN
  ARITH_TAC);;

let HMB_EVEN_BIT = prove
 (`!a:int64.
     word_xor (word_and a (word 1)) (word 1):int64 =
     word(bitval(~bit 0 a))`,
  GEN_TAC THEN REWRITE_TAC[WORD_AND_1_BITVAL] THEN
  BOOL_CASES_TAC `bit 0 (a:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let HMB_BIGNUM_TOP1 = prove
 (`!a0 a1 a2 a3 a4 a5:int64.
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5;word 1] =
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5] + 2 EXP 384`,
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_1] THEN ARITH_TAC);;

let HMB_EVEN_BIGNUM = prove
 (`!(a:int64) l. EVEN(bignum_of_wordlist (CONS a l)) <=> ~bit 0 a`,
  REWRITE_TAC[bignum_of_wordlist; BIT_LSB; GSYM NOT_EVEN; EVEN_ADD; EVEN_MULT;
              EVEN_EXP; ARITH_EVEN; ARITH_EQ]);;

(* Part B: from k = n mod n_384 in X3..X8 to kf DIV 2, the parity and the
   fold flag. *)

let HMB_PREP_B = prove
 (`!res n pc tables.
     ensures arm
      (\s. aligned_bytes_loaded s (word pc)
             (p384_montjscalarmulbase_mc pc tables) /\
           read PC s = word(pc + 0x8c) /\
           read X21 s = res /\
           bignum_of_wordlist [read X3 s; read X4 s; read X5 s; read X6 s;
                               read X7 s; read X8 s] = n MOD n_384 /\
           read X15 s = word 0xecec196accc52973 /\
           read X16 s = word 0x581a0db248b0a77a /\
           read X17 s = word 0xc7634d81f4372ddf)
      (\s. read PC s = word(pc + 0x134) /\
           read X21 s = res /\
           bignum_of_wordlist [read X3 s; read X4 s; read X5 s; read X6 s;
                               read X7 s; read X8 s] = hmb_kf n DIV 2 /\
           read X9 s = word 1 /\
           read X24 s = word(bitval(hmb_even n)) /\
           read X25 s = word(bitval(hmb_fold n)))
      (MAYCHANGE [PC; X0; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                  X13; X14; X15; X16; X17; X24; X25] ,,
       MAYCHANGE SOME_FLAGS)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),r)))
   [("k0",`read X3 s0`); ("k1",`read X4 s0`); ("k2",`read X5 s0`);
    ("k3",`read X6 s0`); ("k4",`read X7 s0`); ("k5",`read X8 s0`)] THEN
  ABBREV_TAC `k = n MOD n_384` THEN
  SUBGOAL_THEN `k < n_384` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[MOD_LT_EQ; n_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_EXEC
   [2;3;4;5;6;7;21;22;23;24;25;26] (1--42) THEN
  SUBGOAL_THEN `carry_s26 <=> (n_384 - 1) DIV 2 < k` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    UNDISCH_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5] = k`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[HMB_N384_HALF; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `carry_s7 <=> n_384 < k` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    UNDISCH_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5] = k`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n_384 < k)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; BITVAL_CLAUSES])) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s2; sum_s3; sum_s4; sum_s5; sum_s6; sum_s7] =
    n_384 - k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
    UNDISCH_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5] = k`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[hmb_kf; hmb_even; hmb_fold] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(n_384 - 1) DIV 2 < k` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; HMB_HALVE; HMB_EVEN_BIT] THENL
   [UNDISCH_THEN
     `bignum_of_wordlist [sum_s2; sum_s3; sum_s4; sum_s5; sum_s6; sum_s7] =
      n_384 - k` (SUBST1_TAC o SYM);
    UNDISCH_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5] = k`
     (SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[HMB_EVEN_BIGNUM]);;

(* Part A: k = n mod n_384 in X3..X8. *)

let HMB_PREP_A = prove
 (`!res scalar n pc tables.
     ensures arm
      (\s. aligned_bytes_loaded s (word pc)
             (p384_montjscalarmulbase_mc pc tables) /\
           read PC s = word(pc + 0x1c) /\
           C_ARGUMENTS [res; scalar] s /\
           bignum_from_memory (scalar,6) s = n)
      (\s. read PC s = word(pc + 0x8c) /\
           read X21 s = res /\
           bignum_of_wordlist [read X3 s; read X4 s; read X5 s; read X6 s;
                               read X7 s; read X8 s] = n MOD n_384 /\
           read X15 s = word 0xecec196accc52973 /\
           read X16 s = word 0x581a0db248b0a77a /\
           read X17 s = word 0xc7634d81f4372ddf)
      (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                  X14; X15; X16; X17; X21] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `pc:num`; `tables:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  BIGNUM_TERMRANGE_TAC `6` `n:num` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 6)) s0` THEN
  ARM_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_EXEC (17--22) (1--28) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [REAL_BITVAL_NOT; ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN `carry_s22 <=> n_384 <= n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    EXPAND_TAC "n" THEN REWRITE_TAC[n_384; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[NOT_LE] THEN DISCARD_STATE_TAC "s28" THEN
  ASM_CASES_TAC `n < n_384` THEN ASM_SIMP_TAC[MOD_LT] THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `n MOD n_384 = n - n_384` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    UNDISCH_TAC `n < 2 EXP (64 * 6)` THEN UNDISCH_TAC `~(n < n_384)` THEN
    REWRITE_TAC[n_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[bignum_of_wordlist; n_384; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two constant-time scan loops for the first two lookups: entry e is    *)
(* taken iff bf > e, so the last one taken is entry bf - 1.                  *)
(* ------------------------------------------------------------------------- *)

let BM_DUP0 = prove
 (`word_duplicate (word 0:int64):int128 = word 0`, CONV_TAC WORD_BLAST);;

let BM_DUP_JOIN = prove
 (`!x:int64. (word_duplicate x:int128) = word_join x x`, CONV_TAC WORD_BLAST);;

let BM_SUBWORD_JOIN_HI = prove
 (`!x y:int64. word_subword (word_join x y:int128) (64,64):int64 = x`,
  CONV_TAC WORD_BLAST);;

let BM_SUBWORD_JOIN_LO = prove
 (`!x y:int64. word_subword (word_join x y:int128) (0,64):int64 = y`,
  CONV_TAC WORD_BLAST);;

let BM_BIT_MASK = prove
 (`!b (d:int128) (n:int128).
     word_or (word_and d
               (word_not (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))))
             (word_and n (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))) =
     if b then n else d`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_BLAST);;

let BM_DUP1 = prove
 (`word_duplicate (word 1:int64):int128 = word 18446744073709551617`,
  REWRITE_TAC[BM_DUP_JOIN] THEN CONV_TAC WORD_REDUCE_CONV);;

(* The loop invariant, for a loop of k iterations. *)

let hmb_sel_inv k =
  subst [mk_small_numeral k,`k:num`]
  `\i s.
   read X0 s = word_add tab (word(96 * i)) /\
   read X3 s = word(k - i) /\
   read Q23 s = word_duplicate (word i:int64) /\
   read Q24 s = word_duplicate (bf:int64) /\
   read Q25 s = word_duplicate (word 1:int64) /\
   read Q0 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 0 s) /\
   read Q1 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 1 s) /\
   read Q2 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 2 s) /\
   read Q3 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 3 s) /\
   read Q4 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 4 s) /\
   read Q5 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 5 s) /\
   (0 < i ==> (read ZF s <=> i = k))`;;

let hmb_sel_goal off k =
  subst [mk_small_numeral off,`off:num`; mk_small_numeral (off + 0x38),`fin:num`;
         mk_small_numeral k,`k:num`]
  `!pc tables tab bf.
     val bf <= k
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_montjscalarmulbase_mc pc tables) /\
               read PC s = word(pc + off) /\
               read X0 s = tab /\ read X3 s = word k /\
               read Q23 s = word 0 /\
               read Q24 s = word_duplicate (bf:int64) /\
               read Q25 s = word_duplicate (word 1:int64) /\
               read Q0 s = word 0 /\ read Q1 s = word 0 /\ read Q2 s = word 0 /\
               read Q3 s = word 0 /\ read Q4 s = word 0 /\ read Q5 s = word 0)
          (\s. read PC s = word(pc + fin) /\
               read Q0 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 0 s) /\
               read Q1 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 1 s) /\
               read Q2 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 2 s) /\
               read Q3 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 3 s) /\
               read Q4 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 4 s) /\
               read Q5 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 5 s))
          (MAYCHANGE [PC; X0; X3] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q16; Q17; Q18; Q19; Q20; Q21;
                      Q22; Q23] ,,
           MAYCHANGE [NF; ZF; CF; VF] ,, MAYCHANGE [events])`;;

(* Abbreviate the six 128-bit reads of entry i in state s0. *)

let BM_SEL_ABBREV_TAC prefix =
  MAP_EVERY (fun c ->
    let v = mk_var(prefix ^ string_of_int c, `:int128`) in
    let rhs =
      if c = 0 then
        `read (memory :> bytes128 (word_add tab (word (96 * i)):int64)) s0`
      else subst [mk_small_numeral(16 * c),`ofs:num`]
        `read (memory :> bytes128
                (word_add tab (word (96 * i + ofs)):int64)) s0` in
    ABBREV_TAC (mk_eq(v,rhs))) (0--5);;

(* Abbreviate the six 128-bit reads at word_add tab (word (base + 16 * c))
   in state s0 (the form used in the invariant). *)

let BM_SEL_OLD_ABBREV_TAC prefix base =
  MAP_EVERY (fun c ->
    let v = mk_var(prefix ^ string_of_int c, `:int128`) in
    let rhs = subst [base,`b:num`; mk_small_numeral c,`c:num`]
      `read (memory :> bytes128 (word_add tab (word (b + 16 * c)):int64)) s0` in
    ABBREV_TAC (mk_eq(v,rhs))) (0--5);;

let BM_MASK_TAC =
  REWRITE_TAC[BM_DUP_JOIN; BM_SUBWORD_JOIN_HI; BM_SUBWORD_JOIN_LO] THEN
  REWRITE_TAC[BM_BIT_MASK];;

let BM_SEL_CASE_TAC =
  ASM_CASES_TAC `i < val(bf:int64)` THENL
   [SUBGOAL_THEN `MIN (val(bf:int64)) (i + 1) = i + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN BM_MASK_TAC THEN ASM_REWRITE_TAC[WORD_UGT; GT];
    SUBGOAL_THEN `MIN (val(bf:int64)) (i + 1) = MIN (val bf) i` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN BM_MASK_TAC THEN ASM_REWRITE_TAC[WORD_UGT; GT]];;

let HMB_SEL_PROVE off k =
  let kt = mk_small_numeral k in
  let pc1 = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)
  and pc2 = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral (off+0x34)) in
  prove
  (hmb_sel_goal off k,
   REPEAT STRIP_TAC THEN
   ENSURES_WHILE_UP_TAC kt pc1 pc2 (hmb_sel_inv k) THEN
   REPEAT CONJ_TAC THENL
    [ARITH_TAC;

     ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
     ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; LT_REFL;
                 ARITH_RULE `MIN m 0 = 0`; BM_DUP0];

     X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[bm_sel_entry] THEN
     ENSURES_INIT_TAC "s0" THEN BM_SEL_ABBREV_TAC "t" THEN
     BM_SEL_OLD_ABBREV_TAC "m" `96 * (MIN (val(bf:int64)) i - 1)` THEN
     ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--13) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN (subst [kt,`k:num`]
       `word_sub (word (k - i)) (word 1):int64 = word(k - (i + 1))`)
      SUBST1_TAC THENL
      [REWRITE_TAC[ARITH_RULE `k - (i + 1) = (k - i) - 1`] THEN
       GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
       ASM_SIMP_TAC[ARITH_RULE `i < k ==> 1 <= k - i`];
       REWRITE_TAC[]] THEN
     SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
      [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
       UNDISCH_TAC (subst [kt,`k:num`] `i < k`) THEN ARITH_TAC; ALL_TAC] THEN
     REPEAT CONJ_TAC THENL
      [CONV_TAC WORD_RULE;
       REWRITE_TAC[BM_DUP_JOIN; BM_SUBWORD_JOIN_HI; BM_SUBWORD_JOIN_LO;
                   WORD_ADD];
       BM_SEL_CASE_TAC; BM_SEL_CASE_TAC; BM_SEL_CASE_TAC;
       BM_SEL_CASE_TAC; BM_SEL_CASE_TAC; BM_SEL_CASE_TAC;
       SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64;
                ARITH_RULE (subst [kt,`k:num`] `k - (i + 1) < 2 EXP 64`)] THEN
       UNDISCH_TAC (subst [kt,`k:num`] `i < k`) THEN ARITH_TAC];

     X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[bm_sel_entry] THEN
     SUBGOAL_THEN (subst [kt,`k:num`] `~(i:num = k)`) ASSUME_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
     ASM_REWRITE_TAC[] THEN
     ENSURES_INIT_TAC "s0" THEN
     BM_SEL_OLD_ABBREV_TAC "m" `96 * (MIN (val(bf:int64)) i - 1)` THEN
     ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--1) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

     REWRITE_TAC[bm_sel_entry] THEN
     SUBGOAL_THEN (subst [kt,`k:num`] `MIN (val(bf:int64)) k = val bf`)
      SUBST1_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
     CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
     ENSURES_INIT_TAC "s0" THEN
     BM_SEL_OLD_ABBREV_TAC "m" `96 * (val(bf:int64) - 1)` THEN
     ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--1) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let HMB_SEL_TOP = time (HMB_SEL_PROVE 0xb30) 32;;
let HMB_SEL_ROW6 = time (HMB_SEL_PROVE 0xc14) 64;;

(* ------------------------------------------------------------------------- *)
(* The storeentry blocks: store the selected entry in v0-v5 to the stack,    *)
(* negating y (p_384 - y) if the mask is all ones.                           *)
(* ------------------------------------------------------------------------- *)

let hmb_stack_addr ofs =
  if ofs = 0 then `stackpointer:int64`
  else mk_comb(mk_comb(`word_add:int64->int64->int64`,`stackpointer:int64`),
               mk_comb(`word:num->int64`,mk_small_numeral ofs));;

let hmb_storeentry_goal off pofs flag =
  let pt = hmb_stack_addr pofs and pt48 = hmb_stack_addr (pofs + 48) in
  list_mk_forall
   ([`pc:num`; `tables:num`; `stackpointer:int64`; `row:int64`; `idx:num`;
     `x:num`; `y:num`; `b:bool`],
  subst [mk_small_numeral off,`off:num`; mk_small_numeral (off + 0x68),`fin:num`;
         pt,`pt:int64`; pt48,`pt48:int64`;
         flag,`FLAGREG:(armstate,int64)component`]
  `aligned 16 stackpointer /\
   nonoverlapping (word pc,0x8d5c) (pt:int64,96) /\ y < p_384
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_montjscalarmulbase_mc pc tables) /\
               read PC s = word(pc + off) /\ read SP s = stackpointer /\
               read Q0 s = bm_sel_entry row (idx + 1) 0 s /\
               read Q1 s = bm_sel_entry row (idx + 1) 1 s /\
               read Q2 s = bm_sel_entry row (idx + 1) 2 s /\
               read Q3 s = bm_sel_entry row (idx + 1) 3 s /\
               read Q4 s = bm_sel_entry row (idx + 1) 4 s /\
               read Q5 s = bm_sel_entry row (idx + 1) 5 s /\
               bignum_from_memory (word_add row (word(96 * idx)),6) s = x /\
               bignum_from_memory (word_add row (word(96 * idx + 48)),6) s = y /\
               read FLAGREG s =
               (if b then word 18446744073709551615 else word 0:int64))
          (\s. read PC s = word(pc + fin) /\
               bignum_from_memory (pt,6) s = x /\
               bignum_from_memory (pt48,6) s = (if b then p_384 - y else y))
          (MAYCHANGE [PC; X0; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(pt,96)])`);;

let hmb_is_qread tm =
  is_eq tm &&
  (match lhs tm with
     Comb(Comb(Const("read",_),Const(c,_)),_) ->
       String.length c >= 2 && c.[0] = 'Q'
   | _ -> false);;

let HMB_QRULE_TAC rule =
  RULE_ASSUM_TAC(fun th -> if hmb_is_qread(concl th) then rule th else th);;

let HMB_STOREENTRY_PROVE off pofs flag =
  prove(hmb_storeentry_goal off pofs flag,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[SOME_FLAGS; bm_sel_entry; ADD_SUB; BIGNUM_FROM_MEMORY_BYTES] THEN
    BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
    (ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `ent = word_add row (word(96 * idx)):int64` THEN
    SUBGOAL_THEN
     `!c. word_add row (word (96 * idx + 16 * c)):int64 =
          word_add ent (word (16 * c))`
    (fun th -> HMB_QRULE_TAC(REWRITE_RULE[th])) THENL
     [GEN_TAC THEN EXPAND_TAC "ent" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    SUBGOAL_THEN
     `word_add row (word (96 * idx + 48)):int64 = word_add ent (word 48)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [EXPAND_TAC "ent" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    HMB_QRULE_TAC(REWRITE_RULE[WORD_ADD_0] o
                  CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
    HMB_QRULE_TAC(REWRITE_RULE[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)]) THEN
    HMB_QRULE_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes(ent,8 * 6)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "y_"
     `read (memory :> bytes(word_add ent (word 48),8 * 6)) s0` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--3) THEN
    MEMORY_SPLIT_TAC 1 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[BM_SUBWORD_JOIN_LO; BM_SUBWORD_JOIN_HI]) THEN
    ARM_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_EXEC
      [8;10;12;14;15;16] (4--26) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    TRY(MATCH_MP_TAC CONG_IMP_EQ THEN
        EXISTS_TAC `2 EXP 384` THEN
        CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
        CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
        REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
        REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
        REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
        EXPAND_TAC "y" THEN
        REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
        ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC)));;

let HMB_STOREENTRY_B68 = time (HMB_STOREENTRY_PROVE 0xb68 0) `X2`;;
let HMB_STOREENTRY_C4C = time (HMB_STOREENTRY_PROVE 0xc4c 144) `X2`;;
let HMB_STOREENTRY_CC0 = time (HMB_STOREENTRY_PROVE 0xcc0 144) `X29`;;
let HMB_STOREENTRY_D5C = time (HMB_STOREENTRY_PROVE 0xd5c 144) `X29`;;
let HMB_STOREENTRY_DEC = time (HMB_STOREENTRY_PROVE 0xdec 144) `X29`;;

(* ------------------------------------------------------------------------- *)
(* The precomputed table: the top row (block 7, 32 entries), rows for the    *)
(* blocks 6, 5, ..., 0 (64 entries each) and -G.                             *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p384_montjscalarmulbase_table_data <=>
   read (memory :> bytes(tab,46176)) s =
   num_of_bytelist p384_montjscalarmulbase_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` p384_montjscalarmulbase_table_data)]);;

(* Rewriting with the 5772 read facts by REWRITE_TAC is slow, so the reads
   are resolved by a hash table keyed on the read term. *)

let hmb_read_tbl : (string, thm) Hashtbl.t = Hashtbl.create 10000;;

let hmb_is_read64 tm =
  match tm with
    Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                   Comb(Const("bytes64",_),_))),_) -> true
  | _ -> false;;

let HMB_READ_CONV tm =
  if hmb_is_read64 tm then
    try Hashtbl.find hmb_read_tbl (string_of_term tm)
    with Not_found -> failwith "HMB_READ_CONV: not found"
  else failwith "HMB_READ_CONV";;

let HMB_FILL_READ_TABLE_TAC (asl,w) =
  Hashtbl.clear hmb_read_tbl;
  List.iter
   (fun c -> Hashtbl.replace hmb_read_tbl (string_of_term(lhs(concl c))) c)
   (CONJUNCTS(snd(hd asl)));
  ALL_TAC (asl,w);;

let hmb_entry_represents2_thms =
  HMB_NEG_G_REPRESENTS2 ::
  flat(map (fun m -> map (HMB_ENTRY_REPRESENTS2 m)
                         (0--(1 lsl (hmb_teeth_ml m - 1) - 1)))
           (0--7));;

let P384_MONTJSCALARMULBASE_TABLE_LEMMA = time prove
 (`read (memory :> bytes(wpc,46176)) s =
   num_of_bytelist p384_montjscalarmulbase_table_data
   ==> (!idx. idx < 32
              ==> represents2_p384
                   (group_zpow p384_group G_384 (hmb_entry 7 idx))
                   (bignum_from_memory (word_add wpc (word(96 * idx)),6) s,
                    bignum_from_memory
                     (word_add wpc (word(96 * idx + 48)),6) s)) /\
       (!r. r < 7
            ==> !idx. idx < 64
                      ==> represents2_p384
                           (group_zpow p384_group G_384 (hmb_entry (6 - r) idx))
                           (bignum_from_memory
                             (word_add (word_add wpc (word(3072 + 6144 * r)))
                                       (word(96 * idx)),6) s,
                            bignum_from_memory
                             (word_add (word_add wpc (word(3072 + 6144 * r)))
                                       (word(96 * idx + 48)),6) s)) /\
       represents2_p384 (group_zpow p384_group G_384 (-- &1))
        (bignum_from_memory (word_add wpc (word 46080),6) s,
         bignum_from_memory (word_add wpc (word 46128),6) s)`,
  REWRITE_TAC[GSYM P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              p384_montjscalarmulbase_table_data] THEN
  SUBST1_TAC(WORD_RULE `wpc:int64 = word(val wpc + 0)`) THEN
  SPEC_TAC(`val(wpc:int64)`,`pc:num`) THEN GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  HMB_FILL_READ_TABLE_TAC THEN
  CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(RAND_CONV(LAND_CONV(BINDER_CONV(RAND_CONV EXPAND_CASES_CONV)))) THEN
  CONV_TAC(RAND_CONV(LAND_CONV EXPAND_CASES_CONV)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV HMB_READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC hmb_entry_represents2_thms);;

(* ------------------------------------------------------------------------- *)
(* The two local subroutines: the copy of p384_montjdouble and the mixed     *)
(* addition with the interleaved table scan.                                 *)
(* ------------------------------------------------------------------------- *)

let hmb_jdouble_offset = 0x5cf0 and hmb_mixadd_scan_offset = 0xfbc;;

let hmb_mc = SPECL [`pc:num`; `tables:num`] p384_montjscalarmulbase_mc;;

(* The doubling is P384_MONTJDOUBLE_SUBROUTINE_CORRECT itself. Its frame    *)
(* MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI includes the SIMD registers,   *)
(* which the code really uses, so the code sets up v25 again after it.      *)

let LOCAL_JDOUBLE_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory]
        P384_MONTJDOUBLE_SUBROUTINE_CORRECT) in
  ARM_SUBROUTINE_SIM_TAC
   (hmb_mc,P384_MONTJSCALARMULBASE_EXEC,hmb_jdouble_offset,
    p384_montjdouble_mc,th)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
   mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral hmb_jdouble_offset);
   `read SP s`; `read X30 s`];;

(* The mixed addition and scan; bf is the scan index, a term without s. *)

let LOCAL_MIXADD_SCAN_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bm_sel_entry; bignum_triple_from_memory;
                    bignum_pair_from_memory; BM_DUP1]
       P384_MONTJSCALARMULBASE_MIXADD_SCAN_SUBROUTINE_LEMMA) in
  fun bf ->
    ARM_SUBROUTINE_SIM_TAC
     (hmb_mc,P384_MONTJSCALARMULBASE_EXEC,hmb_mixadd_scan_offset,
      p384_montjscalarmulbase_mixadd_scan_mc,th)
    [`read X0 s`; `read X1 s`;
     `read(memory :> bytes(read X1 s,8 * 6)) s,
      read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
      read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
     `read X2 s`;
     `read(memory :> bytes(read X2 s,8 * 6)) s,
      read(memory :> bytes(word_add (read X2 s) (word 48),8 * 6)) s`;
     `read X28 s`; bf;
     mk_binop `(+):num->num->num` `pc:num`
              (mk_small_numeral hmb_mixadd_scan_offset);
     `read SP s`; `read X30 s`];;

(* The storeentry lemmas in the form used after a mixadd_scan, whose Q
   facts have bm_sel_entry unfolded and (idx + 1) - 1 simplified. *)

let HMB_STOREENTRY_RULE =
  CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) o REWRITE_RULE[bm_sel_entry; ADD_SUB];;

(* Instantiate a storeentry lemma and normalize its addresses. *)

let HMB_STOREENTRY_INST th tms =
  CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
   (SPECL tms (HMB_STOREENTRY_RULE th));;

(* ------------------------------------------------------------------------- *)
(* The (bf,mask) pairs at the indices used by the loops.                     *)
(* ------------------------------------------------------------------------- *)

let HMB_PAIR_GEN = prove
 (`!u i m. i < 7 /\ m < 8
           ==> hmb_pbf u (8 * (6 - i) + (7 - m)) = word(hmb_idx u m i + 1) /\
               hmb_pmask u (8 * (6 - i) + (7 - m)) =
               (if hmb_neg u m i then word 18446744073709551615 else word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hmb_pbf; hmb_pmask] THEN
  SUBGOAL_THEN `~(8 * (6 - i) + (7 - m) = 56)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(8 * (6 - i) + (7 - m)) MOD 8 = 7 - m /\
                (8 * (6 - i) + (7 - m)) DIV 8 = 6 - i`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `6 - i`;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `7 - m`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `7 - (7 - m) = m /\ 6 - (6 - i) = i`
   (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;

let HMB_PAIR_INNER = prove
 (`!u i t. i < 7 /\ t < 6
           ==> hmb_pbf u (8 * (6 - i) + 2 + t) = word(hmb_idx u (5 - t) i + 1) /\
               hmb_pmask u (8 * (6 - i) + 2 + t) =
               (if hmb_neg u (5 - t) i
                then word 18446744073709551615 else word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `5 - t`] HMB_PAIR_GEN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `8 * (6 - i) + (7 - (5 - t)) = 8 * (6 - i) + 2 + t`
   (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;

let HMB_PAIR_TOP = prove
 (`!u j. j < 6
         ==> hmb_pbf u (8 * (j + 1)) = word(hmb_idx u 7 (5 - j) + 1) /\
             hmb_pmask u (8 * (j + 1)) =
             (if hmb_neg u 7 (5 - j)
              then word 18446744073709551615 else word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `5 - j`; `7`] HMB_PAIR_GEN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `8 * (6 - (5 - j)) + (7 - 7) = 8 * (j + 1)`
   (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;

let HMB_PAIR_ROW6 = prove
 (`!u j. j < 6
         ==> hmb_pbf u (8 * (j + 1) + 1) = word(hmb_idx u 6 (5 - j) + 1) /\
             hmb_pmask u (8 * (j + 1) + 1) =
             (if hmb_neg u 6 (5 - j)
              then word 18446744073709551615 else word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `5 - j`; `6`] HMB_PAIR_GEN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `8 * (6 - (5 - j)) + (7 - 6) = 8 * (j + 1) + 1`
   (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;

(* The value of a bf word, and its range for the scans. *)

let HMB_IDX_BOUND_ROW = prove
 (`!u m i. hmb_idx u m i < (if m = 7 then 32 else 64)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] HMB_IDX_BOUND) THEN
  REWRITE_TAC[hmb_teeth] THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let HMB_VAL_BF = prove
 (`!u m i. val(word(hmb_idx u m i + 1):int64) = hmb_idx u m i + 1 /\
           1 <= val(word(hmb_idx u m i + 1):int64) /\
           val(word(hmb_idx u m i + 1):int64) <= 64`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] HMB_IDX_BOUND_ROW) THEN
  SUBGOAL_THEN `val(word(hmb_idx u m i + 1):int64) = hmb_idx u m i + 1`
   SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] HMB_IDX_BOUND_ROW) THEN
    COND_CASES_TAC THEN ARITH_TAC;
    COND_CASES_TAC THEN ARITH_TAC]);;

(* The digit pair reads in the address form of the ldp at the digit pointer
   word_add sp (word(848 + 16 * j)). *)

let HMB_DIGITS_READ_SP = prove
 (`!sp u s j.
      read (memory :> bytes(word_add sp (word 848),912)) s = hmb_digits u /\
      j < 57
      ==> read (memory :> bytes64 (word_add sp (word(848 + 16 * j)))) s =
          hmb_pbf u j /\
          read (memory :> bytes64 (word_add sp (word((848 + 16 * j) + 8)))) s =
          hmb_pmask u j`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HMB_DIGITS_READ) THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add sp (word 848)) (word(16 * j)):int64 =
    word_add sp (word(848 + 16 * j))`;
   WORD_RULE
   `word_add (word_add sp (word 848)) (word(16 * j + 8)):int64 =
    word_add sp (word((848 + 16 * j) + 8))`]);;

let HMB_PBF_RANGE = prove
 (`!u j. 1 <= val(hmb_pbf u j) /\ val(hmb_pbf u j) <= 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hmb_pbf] THEN COND_CASES_TAC THEN
  REWRITE_TAC[HMB_VAL_BF; VAL_WORD_1] THEN CONV_TAC NUM_REDUCE_CONV);;

let HMB_PAIR0 = prove
 (`!u. hmb_pbf u 0 = word(hmb_idx u 7 6 + 1) /\
       hmb_pmask u 0 =
       (if hmb_neg u 7 6 then word 18446744073709551615 else word 0)`,
  GEN_TAC THEN MP_TAC(SPECL [`u:num`; `6`; `7`] HMB_PAIR_GEN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HMB_PAIR1 = prove
 (`!u. hmb_pbf u 1 = word(hmb_idx u 6 6 + 1) /\
       hmb_pmask u 1 =
       (if hmb_neg u 6 6 then word 18446744073709551615 else word 0)`,
  GEN_TAC THEN MP_TAC(SPECL [`u:num`; `6`; `6`] HMB_PAIR_GEN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Common tactics for the loop bodies.                                       *)
(* ------------------------------------------------------------------------- *)

let HMB_SEL_OFFSETS = ARITH_RULE
  `16 * 0 = 0 /\ 16 * 1 = 16 /\ 16 * 2 = 32 /\ 16 * 3 = 48 /\
   16 * 4 = 64 /\ 16 * 5 = 80`;;

(* Abbreviate the accumulator and the stored entry in state s0. *)

let HMB_ABBREV_ACC_TAB_TAC =
  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:num`),r)))
   [("XA",`read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s0`);
    ("YA",`read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s0`);
    ("ZA",`read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s0`);
    ("XT",`read (memory :> bytes(word_add stackpointer (word 608),8 * 6)) s0`);
    ("YT",`read (memory :> bytes(word_add stackpointer (word 656),8 * 6)) s0`)];;

(* Given the mixadd_scan result assumption, prove the represents goal for
   group_zpow G (hmb_acc u i m) from p1 = group_zpow G (hmb_acc u i (m + 1))
   (in the form a1) and p2 = group_zpow G (hmb_comb u m i). The arithmetic
   facts needed to put the lemma instances in the right form are given. *)

let hmb_is_mixadd_result th =
  is_forall(concl th) &&
  can (find_term (fun t -> try fst(dest_const t) = "group_mul" with Failure _ -> false))
      (concl th);;

let HMB_MIXADD_RESULT_TAC p1 p2 nodbl accstep arith =
  FIRST_X_ASSUM(MP_TAC o SPECL [p1; p2] o check hmb_is_mixadd_result) THEN
  MP_TAC nodbl THEN MP_TAC accstep THEN
  REWRITE_TAC arith THEN ASM_REWRITE_TAC[ADD_CLAUSES; ARITH] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The inner loop over the blocks 6, ..., 1 at position i: the additions of  *)
(* d(6,i), ..., d(1,i) with the scans for d(5,i), ..., d(0,i), then the     *)
(* addition of d(0,i) with the scan of the top row for the next position.   *)
(* ------------------------------------------------------------------------- *)

let HMB_INNER = prove
 (`!pc tables stackpointer u i.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (stackpointer,1760))
         [(word pc,0x8d5c); (word tables,46176)] /\
     2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 7
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_montjscalarmulbase_mc pc tables) /\
               read PC s = word(pc + 0xdc4) /\
               read SP s = word_add stackpointer (word 464) /\
               read X19 s = word tables /\
               read X28 s = word_add (word tables) (word 3072) /\
               read X22 s =
               word_add stackpointer (word(848 + 16 * (8 * (6 - i) + 2))) /\
               read Q25 s = word_duplicate (word 1:int64) /\
               read (memory :> bytes(word_add stackpointer (word 848),912)) s =
               hmb_digits u /\
               read (memory :> bytes(word tables,46176)) s =
               num_of_bytelist p384_montjscalarmulbase_table_data /\
               represents_p384
                (group_zpow p384_group G_384 (hmb_acc u i 7))
                (read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s) /\
               represents2_p384
                (group_zpow p384_group G_384 (hmb_comb u 6 i))
                (read (memory :> bytes(word_add stackpointer (word 608),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 656),8 * 6)) s))
          (\s. read PC s = word(pc + 0xe7c) /\
               read X28 s = word tables /\
               read X22 s =
               word_add stackpointer (word(848 + 16 * (8 * (7 - i) + 1))) /\
               read X29 s = hmb_pmask u (8 * (7 - i)) /\
               read Q0 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 0 s /\
               read Q1 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 1 s /\
               read Q2 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 2 s /\
               read Q3 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 3 s /\
               read Q4 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 4 s /\
               read Q5 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 5 s /\
               read Q25 s = word_duplicate (word 1:int64) /\
               represents_p384
                (group_zpow p384_group G_384 (hmb_acc u i 0))
                (read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X22; X23; X28; X29; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,704)])`,
  MAP_EVERY X_GEN_TAC
   [`pc:num`; `tables:num`; `stackpointer:int64`; `u:num`; `i:num`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PUP_TAC `6` `pc + 0xdc8` `pc + 0xe58`
   `\t s. (read SP s = word_add stackpointer (word 464) /\
           read X19 s = word tables /\
           read X28 s = word_add (word tables) (word(3072 + 6144 * t)) /\
           read X22 s =
           word_add stackpointer (word(848 + 16 * (8 * (6 - i) + 2 + t))) /\
           read X23 s = word(6 - t) /\
           read Q25 s = word_duplicate (word 1:int64) /\
           read (memory :> bytes(word_add stackpointer (word 848),912)) s =
           hmb_digits u /\
           read (memory :> bytes(word tables,46176)) s =
           num_of_bytelist p384_montjscalarmulbase_table_data /\
           represents_p384
            (group_zpow p384_group G_384 (hmb_acc u i (7 - t)))
            (read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s) /\
           represents2_p384
            (group_zpow p384_group G_384 (hmb_comb u (6 - t) i))
            (read (memory :> bytes(word_add stackpointer (word 608),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 656),8 * 6)) s)) /\
          (read ZF s <=> t = 6)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_0] THEN ASM_REWRITE_TAC[];

    (*** The loop body ***)

    X_GEN_TAC `t:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[BM_DUP1]) THEN HMB_ABBREV_ACC_TAB_TAC THEN
    MP_TAC(SPECL [`stackpointer:int64`; `u:num`; `s0:armstate`;
                  `8 * (6 - i) + 2 + t`] HMB_DIGITS_READ_SP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`u:num`; `i:num`; `t:num`] HMB_PAIR_INNER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    ABBREV_TAC `bf:int64 = word(hmb_idx u (5 - t) i + 1)` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--9) THEN
    SUBGOAL_THEN
     `word_add (word_add (word tables) (word (3072 + 6144 * t)))
               (word 6144):int64 =
      word_add (word tables) (word(3072 + 6144 * (t + 1))) /\
      word_add (word_add stackpointer
                 (word (848 + 16 * (8 * (6 - i) + 2 + t))))
               (word 16):int64 =
      word_add stackpointer (word(848 + 16 * (8 * (6 - i) + 2 + (t + 1))))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONJ_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM BM_DUP_JOIN]) THEN
    MP_TAC(SPECL [`u:num`; `5 - t`; `i:num`] HMB_VAL_BF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    LOCAL_MIXADD_SCAN_TAC `bf:int64` 10 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP P384_MONTJSCALARMULBASE_TABLE_LEMMA o
      check (fun th -> free_in `s10:armstate` (concl th) &&
                       free_in `p384_montjscalarmulbase_table_data`
                               (concl th))) THEN
    DISCH_THEN(MP_TAC o SPEC `t + 1` o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `hmb_idx u (5 - t) i`) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`u:num`; `5 - t`; `i:num`] HMB_IDX_BOUND_ROW) THEN
      SUBGOAL_THEN `~(5 - t = 7)` (fun th -> REWRITE_TAC[th]) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    SUBGOAL_THEN `6 - (t + 1) = 5 - t` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    ABBREV_TAC `xe = read (memory :> bytes (word_add (word tables)
       (word ((3072 + 6144 * (t + 1)) + 96 * hmb_idx u (5 - t) i)),8 * 6)) s10` THEN
    ABBREV_TAC `ye = read (memory :> bytes (word_add (word tables)
       (word ((3072 + 6144 * (t + 1)) + 96 * hmb_idx u (5 - t) i + 48)),8 * 6))
       s10` THEN
    MP_TAC(HMB_STOREENTRY_INST HMB_STOREENTRY_DEC
     [`pc:num`; `tables:num`; `word_add stackpointer (word 464):int64`;
      `word_add (word tables) (word(3072 + 6144 * (t + 1))):int64`;
      `hmb_idx u (5 - t) i`; `xe:num`; `ye:num`; `hmb_neg u (5 - t) i`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
        FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `hmb_entry` (concl th))) THEN
        SIMP_TAC[represents2_p384]];
      ALL_TAC] THEN
    REWRITE_TAC[SOME_FLAGS] THEN
    ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s11" THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (12--12) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `word_sub (word (6 - t)) (word 1):int64 = word(5 - t)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `6 - t = (5 - t) + 1` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[BM_DUP1] THEN
    SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64; ARITH_RULE `5 - t < 2 EXP 64`] THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL
     [MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
      ASM_ARITH_TAC]] THEN
    HMB_MIXADD_RESULT_TAC
     `group_zpow p384_group G_384 (hmb_acc u i (7 - t))`
     `group_zpow p384_group G_384 (hmb_comb u (6 - t) i)`
     (SPECL [`u:num`; `i:num`; `6 - t`] HMB_NO_DOUBLING_STEP_GROUP)
     (SPECL [`u:num`; `i:num`; `6 - t`] HMB_ACC_STEP_GROUP)
     [ARITH_RULE `t < 6 ==> 6 - t + 1 = 7 - t /\ 7 - (t + 1) = 6 - t /\ 6 - t < 7`
      |> C MP (ASSUME `t < 6`)];

    (*** The back edge ***)

    X_GEN_TAC `t:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The exit: the addition of d(0,i) and the scan of the top row ***)

    SUBGOAL_THEN `8 * (6 - i) + 2 + 6 = 8 * (7 - i)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `7 - 6 = 1 /\ 6 - 6 = 0`] THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[BM_DUP1]) THEN HMB_ABBREV_ACC_TAB_TAC THEN
    MP_TAC(SPECL [`stackpointer:int64`; `u:num`; `s0:armstate`;
                  `8 * (7 - i)`] HMB_DIGITS_READ_SP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    ABBREV_TAC `bf = hmb_pbf u (8 * (7 - i))` THEN
    MP_TAC(SPECL [`u:num`; `8 * (7 - i)`] HMB_PBF_RANGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--9) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM BM_DUP_JOIN]) THEN
    LOCAL_MIXADD_SCAN_TAC `bf:int64` 10 THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[bm_sel_entry; HMB_SEL_OFFSETS] THEN
    ASM_REWRITE_TAC[BM_DUP1] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    HMB_MIXADD_RESULT_TAC
     `group_zpow p384_group G_384 (hmb_acc u i 1)`
     `group_zpow p384_group G_384 (hmb_comb u 0 i)`
     (SPECL [`u:num`; `i:num`; `0`] HMB_NO_DOUBLING_STEP_GROUP)
     (SPECL [`u:num`; `i:num`; `0`] HMB_ACC_STEP_GROUP) []]);;

(* ------------------------------------------------------------------------- *)
(* Representation lemmas: affine as Jacobian with z = 2^384 MOD p_384 (1 in *)
(* Montgomery form), uniqueness, and the negation p_384 - y of a point other *)
(* than the identity.                                                        *)
(* ------------------------------------------------------------------------- *)

let HMB_REPRESENTS_P384_2 = prove
 (`!P x y. represents_p384 P (x,y,340282367000166625977638945021017194497) <=>
           represents2_p384 P (x,y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents_p384; represents2_p384; tripled; paired] THEN
  SUBGOAL_THEN
   `montgomery_decode (384,p_384) 340282367000166625977638945021017194497 =
    &1 rem &p_384`
  SUBST1_TAC THENL
   [REWRITE_TAC[montgomery_decode; p_384] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `340282367000166625977638945021017194497 < p_384`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[montgomery_decode; bmscan_weierstrass_of_affine_p384]);;

let HMB_REPRESENTS_UNIQUE = prove
 (`!P Q t. represents_p384 P t /\ represents_p384 Q t ==> P = Q`,
  REWRITE_TAC[FORALL_PAIR_THM; represents_p384] THEN MESON_TAC[]);;

let HMB_REPRESENTS_NEGATION_MONT = prove
 (`!P x y z.
        represents_p384 P (x,y,z)
        ==> P IN group_carrier p384_group
            ==> represents_p384 (group_inv p384_group P)
                   (x,(if y = 0 then 0 else p_384 - y),z)`,
  REWRITE_TAC[represents_p384] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_384`; `ring_neg (integer_mod_ring p_384) (&3)`;
    `&b_384:int`;
    `tripled (montgomery_decode (384,p_384)) (x,y,z)`]
   WEIERSTRASS_OF_JACOBIAN_NEG) THEN
  ASM_REWRITE_TAC[jacobian_point; GSYM nistp384; P384_GROUP; tripled] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384] THEN
    REWRITE_TAC[b_384; IN_INTEGER_MOD_RING_CARRIER; p_384;
                INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[GSYM p_384] THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THEN
    MATCH_MP_TAC MONTGOMERY_DECODE THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[jacobian_neg; INTEGER_MOD_RING_CLAUSES; nistp384] THEN
    REWRITE_TAC[PAIR_EQ] THEN REWRITE_TAC[montgomery_decode] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THENL
     [REWRITE_TAC[INT_REM_ZERO; INT_NEG_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
    CONV_TAC INTEGER_RULE]);;

let HMB_REPRESENTS_NEG = prove
 (`!P x y z.
        represents_p384 P (x,y,z) /\
        P IN group_carrier p384_group /\ ~(P = group_id p384_group)
        ==> represents_p384 (group_inv p384_group P) (x,p_384 - y,z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HMB_REPRESENTS_NEGATION_MONT) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_inv p384_group P = P` ASSUME_TAC THENL
   [MATCH_MP_TAC HMB_REPRESENTS_UNIQUE THEN
    EXISTS_TAC `(x,0,z):num#num#num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p384_group`; `P:(int#int)option`] GROUP_MUL_RINV) THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_2] THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID; P384_GROUP_ELEMENT_ORDER] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  REWRITE_TAC[n_384] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the outer loop over positions 5, ..., 0.              *)
(* ------------------------------------------------------------------------- *)

let hmb_outer_inv =
 `\j s. (read SP s = word_add stackpointer (word 464) /\
         read X19 s = word tables /\
         read X20 s = word(6 - j) /\
         read X21 s = res /\
         read X22 s =
         word_add stackpointer (word(848 + 16 * (8 * (j + 1) + 1))) /\
         read X24 s = word(bitval(hmb_even n)) /\
         read X25 s = word(bitval(hmb_fold n)) /\
         read X28 s = word tables /\
         read X29 s = hmb_pmask (hmb_u n) (8 * (j + 1)) /\
         read Q0 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 0 s /\
         read Q1 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 1 s /\
         read Q2 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 2 s /\
         read Q3 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 3 s /\
         read Q4 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 4 s /\
         read Q5 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 5 s /\
         read Q25 s = word_duplicate (word 1:int64) /\
         read (memory :> bytes(word_add stackpointer (word 848),912)) s =
         hmb_digits (hmb_u n) /\
         read (memory :> bytes(word tables,46176)) s =
         num_of_bytelist p384_montjscalarmulbase_table_data /\
         represents_p384
          (group_zpow p384_group G_384 (hmb_acc (hmb_u n) (6 - j) 0))
          (read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s,
           read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s,
           read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s)) /\
        (read ZF s <=> j = 6)`;;

(* ------------------------------------------------------------------------- *)
(* Helpers for the main proof.                                               *)
(* ------------------------------------------------------------------------- *)

(* Rewrite only the assumptions that mention the given state. *)

let HMB_STATE_ASM_REWRITE_TAC sname ths =
  let sv = mk_var(sname,`:armstate`) in
  RULE_ASSUM_TAC(fun th -> if free_in sv (concl th) then REWRITE_RULE ths th
                           else th);;

let hmb_is_tabmem sname th =
  free_in (mk_var(sname,`:armstate`)) (concl th) &&
  free_in `p384_montjscalarmulbase_table_data` (concl th);;

(* ------------------------------------------------------------------------- *)
(* The initialization of the outer loop: the scalar preparation, the digit   *)
(* recoding, the first two lookups, the addition of d(7,6) and d(6,6) as the *)
(* first point and the inner loop for position 6.                            *)
(* ------------------------------------------------------------------------- *)

let HMB_MAIN_INIT_TAC =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(REWRITE_RULE[C_ARGUMENTS; SOME_FLAGS; BIGNUM_FROM_MEMORY_BYTES]
    (SPECL [`res:int64`; `scalar:int64`; `n:num`; `pc:num`; `tables:num`]
           HMB_PREP_A)) THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s1" THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS]
    (SPECL [`res:int64`; `n:num`; `pc:num`; `tables:num`] HMB_PREP_B)) THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s2" THEN

  (*** The digit recoding ***)

  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),r)))
   [("h0",`read X3 s2`); ("h1",`read X4 s2`); ("h2",`read X5 s2`);
    ("h3",`read X6 s2`); ("h4",`read X7 s2`); ("h5",`read X8 s2`)] THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 464):int64`;
            `h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`; `h4:int64`;
            `h5:int64`; `word 1:int64`] HMB_DIGITS)) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s3" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HMB_BIGNUM_TOP1]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `bignum_of_wordlist [h0; h1; h2; h3; h4; h5] = hmb_kf n DIV 2`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM hmb_u]) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (4--5) THEN

  (*** The first two lookups (top row and row 6 at position 6) ***)

  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `hmb_u n`; `s5:armstate`; `0`]
         HMB_DIGITS_READ_SP) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `hmb_u n`; `s5:armstate`; `1`]
         HMB_DIGITS_READ_SP) THEN
  ASM_REWRITE_TAC[HMB_PAIR0; HMB_PAIR1] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `bf0:int64 = word(hmb_idx (hmb_u n) 7 6 + 1)` THEN
  ABBREV_TAC `bf1:int64 = word(hmb_idx (hmb_u n) 6 6 + 1)` THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (6--19) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM BM_DUP_JOIN]) THEN
  MP_TAC(SPECL [`hmb_u n`; `7`; `6`] HMB_VAL_BF) THEN
  MP_TAC(SPECL [`hmb_u n`; `7`; `6`] HMB_IDX_BOUND_ROW) THEN
  MP_TAC(SPECL [`hmb_u n`; `6`; `6`] HMB_VAL_BF) THEN
  MP_TAC(SPECL [`hmb_u n`; `6`; `6`] HMB_IDX_BOUND_ROW) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[BM_DUP1]
   (SPECL [`pc:num`; `tables:num`; `word tables:int64`; `bf0:int64`]
          HMB_SEL_TOP)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s20" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_EQ_0; ARITH_EQ]) THEN
  HMB_STATE_ASM_REWRITE_TAC "s20"
   [ASSUME `val(bf0:int64) = hmb_idx (hmb_u n) 7 6 + 1`; ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(7,6) as the initial accumulator, with z = 1 (Montgomery) ***)

  FIRST_ASSUM(MP_TAC o MATCH_MP P384_MONTJSCALARMULBASE_TABLE_LEMMA o
              check (hmb_is_tabmem "s20")) THEN
  DISCH_THEN(MP_TAC o SPEC `hmb_idx (hmb_u n) 7 6` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  ABBREV_TAC `xe0 = read (memory :> bytes (word_add (word tables)
     (word (96 * hmb_idx (hmb_u n) 7 6)),8 * 6)) s20` THEN
  ABBREV_TAC `ye0 = read (memory :> bytes (word_add (word tables)
     (word (96 * hmb_idx (hmb_u n) 7 6 + 48)),8 * 6)) s20` THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
   (REWRITE_RULE[SOME_FLAGS]
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 464):int64`;
            `word tables:int64`; `hmb_idx (hmb_u n) 7 6`; `xe0:num`; `ye0:num`;
            `hmb_neg (hmb_u n) 7 6`] HMB_STOREENTRY_B68))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `hmb_entry` (concl th))) THEN
      SIMP_TAC[represents2_p384]];
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s21" THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (22--27) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 560),8 * 6)) s27 =
    340282367000166625977638945021017194497`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `represents_p384
     (group_zpow p384_group G_384 (hmb_acc (hmb_u n) 6 7))
     (read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s27,
      read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s27,
      read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s27)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HMB_ACC_FIRST_GROUP; HMB_REPRESENTS_P384_2] THEN
    MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The scan of row 6 for d(6,6) ***)

  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (28--38) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM BM_DUP_JOIN]) THEN
  MP_TAC(REWRITE_RULE[BM_DUP1] (SPECL [`pc:num`; `tables:num`;
         `word_add (word tables) (word 3072):int64`; `bf1:int64`]
         HMB_SEL_ROW6)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s39" THEN
  HMB_STATE_ASM_REWRITE_TAC "s39"
   [ASSUME `val(bf1:int64) = hmb_idx (hmb_u n) 6 6 + 1`; ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(6,6) as the table entry ***)

  FIRST_ASSUM(MP_TAC o MATCH_MP P384_MONTJSCALARMULBASE_TABLE_LEMMA o
              check (hmb_is_tabmem "s39")) THEN
  DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[ARITH_RULE `0 < 7 /\ 3072 + 6144 * 0 = 3072 /\ 6 - 0 = 6`] THEN
  DISCH_THEN(MP_TAC o SPEC `hmb_idx (hmb_u n) 6 6`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  DISCH_TAC THEN
  ABBREV_TAC `xe1 = read (memory :> bytes (word_add (word tables)
     (word (3072 + 96 * hmb_idx (hmb_u n) 6 6)),8 * 6)) s39` THEN
  ABBREV_TAC `ye1 = read (memory :> bytes (word_add (word tables)
     (word (3072 + 96 * hmb_idx (hmb_u n) 6 6 + 48)),8 * 6)) s39` THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
   (REWRITE_RULE[SOME_FLAGS]
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 464):int64`;
            `word_add (word tables) (word 3072):int64`;
            `hmb_idx (hmb_u n) 6 6`; `xe1:num`; `ye1:num`;
            `hmb_neg (hmb_u n) 6 6`] HMB_STOREENTRY_C4C))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `hmb_entry 6` (concl th))) THEN
      SIMP_TAC[represents2_p384]];
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s40" THEN
  SUBGOAL_THEN
   `represents2_p384
     (group_zpow p384_group G_384 (hmb_comb (hmb_u n) 6 6))
     (read (memory :> bytes(word_add stackpointer (word 608),8 * 6)) s40,
      read (memory :> bytes(word_add stackpointer (word 656),8 * 6)) s40)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (41--43) THEN

  (*** The inner loop for position 6 ***)

  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; BM_DUP1;
   ARITH_RULE `6 - 6 = 0 /\ 7 - 6 = 1 /\ 8 * 0 + 2 = 2 /\ 8 * 1 = 8 /\
               8 + 1 = 9 /\ 16 * 2 = 32 /\ 16 * 9 = 144 /\ 848 + 32 = 880 /\
               848 + 144 = 992`]
     (SPECL [`pc:num`; `tables:num`; `stackpointer:int64`; `hmb_u n`; `6`]
       HMB_INNER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s44" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[bm_sel_entry]) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (45--46) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[bm_sel_entry; BM_DUP1] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The outer loop body for j = 0, ..., 5, at position 5 - j: the addition of *)
(* d(7,5-j) after the doubling, with the scan for d(6,5-j), then the inner   *)
(* loop for position 5 - j.                                                  *)
(* ------------------------------------------------------------------------- *)

let HMB_ABBREV_ACC_TAC sname suffix =
  let sv = mk_var(sname,`:armstate`) in
  MAP_EVERY (fun (v,ofs) ->
    ABBREV_TAC (mk_eq(mk_var(v ^ suffix,`:num`),
      subst [mk_small_numeral ofs,`ofs:num`; sv,`s:armstate`]
       `read (memory :> bytes(word_add stackpointer (word ofs),8 * 6)) s`)))
   [("XA",464); ("YA",512); ("ZA",560)];;

let HMB_MAIN_BODY_TAC =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`hmb_u n`; `j:num`] HMB_PAIR_TOP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[HMB_VAL_BF] THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BM_DUP1]) THEN
  HMB_ABBREV_ACC_TAC "s0" "" THEN
  MP_TAC(SPECL [`stackpointer:int64`; `hmb_u n`; `s0:armstate`;
                `8 * (j + 1) + 1`] HMB_DIGITS_READ_SP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`hmb_u n`; `j:num`] HMB_PAIR_ROW6) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN
  ABBREV_TAC `bf:int64 = word(hmb_idx (hmb_u n) 6 (5 - j) + 1)` THEN
  MP_TAC(SPECL [`hmb_u n`; `6`; `5 - j`] HMB_VAL_BF) THEN
  MP_TAC(SPECL [`hmb_u n`; `7`; `5 - j`] HMB_IDX_BOUND_ROW) THEN
  MP_TAC(SPECL [`hmb_u n`; `6`; `5 - j`] HMB_IDX_BOUND_ROW) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN

  (*** Store d(7,5-j) as the table entry ***)

  FIRST_ASSUM(MP_TAC o MATCH_MP P384_MONTJSCALARMULBASE_TABLE_LEMMA o
              check (hmb_is_tabmem "s0")) THEN
  DISCH_THEN(MP_TAC o SPEC `hmb_idx (hmb_u n) 7 (5 - j)` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  ABBREV_TAC `xe = read (memory :> bytes (word_add (word tables)
     (word (96 * hmb_idx (hmb_u n) 7 (5 - j))),8 * 6)) s0` THEN
  ABBREV_TAC `ye = read (memory :> bytes (word_add (word tables)
     (word (96 * hmb_idx (hmb_u n) 7 (5 - j) + 48)),8 * 6)) s0` THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
   (REWRITE_RULE[SOME_FLAGS]
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 464):int64`;
            `word tables:int64`; `hmb_idx (hmb_u n) 7 (5 - j)`;
            `xe:num`; `ye:num`; `hmb_neg (hmb_u n) 7 (5 - j)`]
           HMB_STOREENTRY_CC0))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `hmb_entry 7` (concl th))) THEN
      SIMP_TAC[represents2_p384]];
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s1" THEN

  (*** The doubling ***)

  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (2--4) THEN
  LOCAL_JDOUBLE_TAC 5 THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `group_zpow p384_group G_384 (hmb_acc (hmb_u n) (6 - j) 0)` o
    check (fun th -> is_forall(concl th) &&
                     free_in `s5:armstate` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  HMB_ABBREV_ACC_TAC "s5" "D" THEN

  (*** The addition of d(7,5-j) with the scan of row 6 ***)

  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (6--15) THEN
  SUBGOAL_THEN
   `word_add (word_add stackpointer
               (word (848 + 16 * (8 * (j + 1) + 1))))
             (word 16):int64 =
    word_add stackpointer (word(848 + 16 * (8 * (j + 1) + 2)))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM BM_DUP_JOIN]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BM_DUP1]) THEN
  LOCAL_MIXADD_SCAN_TAC `bf:int64` 16 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
  SUBGOAL_THEN
   `represents_p384
     (group_zpow p384_group G_384 (hmb_acc (hmb_u n) (5 - j) 7))
     (read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s16,
      read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s16,
      read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s16)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`hmb_u n`; `5 - j`] HMB_ACC_DOUBLE_GROUP) THEN
    MP_TAC(SPECL [`hmb_u n`; `5 - j`] HMB_NO_DOUBLING_DOUBLE_GROUP) THEN
    REWRITE_TAC[GSYM HMB_ZPOW_DOUBLE] THEN
    SUBGOAL_THEN `5 - j < 6 /\ 5 - j + 1 = 6 - j` (fun th -> REWRITE_TAC[th])
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** Store d(6,5-j) as the table entry ***)

  FIRST_ASSUM(MP_TAC o MATCH_MP P384_MONTJSCALARMULBASE_TABLE_LEMMA o
              check (hmb_is_tabmem "s16")) THEN
  DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[ARITH_RULE `0 < 7 /\ 3072 + 6144 * 0 = 3072 /\ 6 - 0 = 6`] THEN
  DISCH_THEN(MP_TAC o SPEC `hmb_idx (hmb_u n) 6 (5 - j)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  DISCH_TAC THEN
  ABBREV_TAC `xf = read (memory :> bytes (word_add (word tables)
     (word (3072 + 96 * hmb_idx (hmb_u n) 6 (5 - j))),8 * 6)) s16` THEN
  ABBREV_TAC `yf = read (memory :> bytes (word_add (word tables)
     (word (3072 + 96 * hmb_idx (hmb_u n) 6 (5 - j) + 48)),8 * 6)) s16` THEN
  MP_TAC(HMB_STOREENTRY_INST HMB_STOREENTRY_D5C
   [`pc:num`; `tables:num`; `word_add stackpointer (word 464):int64`;
    `word_add (word tables) (word 3072):int64`;
    `hmb_idx (hmb_u n) 6 (5 - j)`; `xf:num`; `yf:num`;
    `hmb_neg (hmb_u n) 6 (5 - j)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `hmb_entry 6` (concl th))) THEN
      SIMP_TAC[represents2_p384]];
    ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s17" THEN
  SUBGOAL_THEN
   `represents2_p384
     (group_zpow p384_group G_384 (hmb_comb (hmb_u n) 6 (5 - j)))
     (read (memory :> bytes(word_add stackpointer (word 608),8 * 6)) s17,
      read (memory :> bytes(word_add stackpointer (word 656),8 * 6)) s17)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The inner loop for position 5 - j ***)

  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; BM_DUP1;
   MP (ARITH_RULE `j < 6 ==> 6 - (5 - j) = j + 1 /\ 7 - (5 - j) = (j + 1) + 1`)
      (ASSUME `j < 6`)]
     (SPECL [`pc:num`; `tables:num`; `stackpointer:int64`; `hmb_u n`; `5 - j`]
       HMB_INNER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s18" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[bm_sel_entry]) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (19--19) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[bm_sel_entry; BM_DUP1] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[MP (ARITH_RULE `j < 6 ==> 6 - (j + 1) = 5 - j`)
                 (ASSUME `j < 6`)] THEN
  SUBGOAL_THEN `word_sub (word (6 - j)) (word 1):int64 = word(5 - j)`
  SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `6 - j = (5 - j) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64; ARITH_RULE `5 - j < 2 EXP 64`] THEN
  ASM_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The outer loop back edge.                                                 *)
(* ------------------------------------------------------------------------- *)

let HMB_MAIN_BACK_TAC =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[bm_sel_entry] THEN
  SUBGOAL_THEN `~(j = 6)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The postlude: the fixup addition of -G, which is used if the folded       *)
(* scalar is even, and the conditional negation if the scalar was folded.    *)
(* ------------------------------------------------------------------------- *)

(* The mixed addition and scan with the scan index fixed at 1. *)

let LOCAL_MIXADD_SCAN1_TAC =
  let th0 = P384_MONTJSCALARMULBASE_MIXADD_SCAN_SUBROUTINE_LEMMA in
  let vs = fst(strip_forall(concl th0)) in
  let vs' = filter (fun v -> fst(dest_var v) <> "bf") vs in
  let th1 = GENL vs'
    (SPECL (map (fun v -> if fst(dest_var v) = "bf" then `word 1:int64` else v)
                vs) th0) in
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bm_sel_entry; bignum_triple_from_memory;
                    bignum_pair_from_memory; BM_DUP1; VAL_WORD_1; LE_REFL;
                    ARITH_RULE `1 <= 64`] th1) in
  ARM_SUBROUTINE_SIM_TAC
   (hmb_mc,P384_MONTJSCALARMULBASE_EXEC,hmb_mixadd_scan_offset,
    p384_montjscalarmulbase_mixadd_scan_mc,th)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
   `read X2 s`;
   `read(memory :> bytes(read X2 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X2 s) (word 48),8 * 6)) s`;
   `read X28 s`;
   mk_binop `(+):num->num->num` `pc:num`
            (mk_small_numeral hmb_mixadd_scan_offset);
   `read SP s`; `read X30 s`];;

let HMB_TRIPLE_BYTES = prove
 (`!a s. bignum_triple_from_memory (a,6) s =
         (read (memory :> bytes(a,8 * 6)) s,
          read (memory :> bytes(word_add a (word 48),8 * 6)) s,
          read (memory :> bytes(word_add a (word 96),8 * 6)) s)`,
  REWRITE_TAC[bignum_triple_from_memory; BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[]);;

let HMB_ABBREV_ACCB_TAC sname =
  let sv = mk_var(sname,`:armstate`) in
  MAP_EVERY (fun (v,ofs) ->
    ABBREV_TAC (mk_eq(mk_var(v,`:num`),
      subst [mk_small_numeral ofs,`ofs:num`; sv,`s:armstate`]
       `read (memory :> bytes(word_add stackpointer (word ofs),8 * 6)) s`)))
   [("XB",704); ("YB",752); ("ZB",800)];;

let HMB_POST_COMMON_TAC =
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BM_DUP1]) THEN
  HMB_ABBREV_ACC_TAC "s0" "" THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P384_MONTJSCALARMULBASE_TABLE_LEMMA o
              check (hmb_is_tabmem "s0")) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  ABBREV_TAC `gx = read (memory :> bytes (word_add (word tables)
     (word 46080),8 * 6)) s0` THEN
  ABBREV_TAC `gy = read (memory :> bytes (word_add (word tables)
     (word 46128),8 * 6)) s0` THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--8) THEN
  LOCAL_MIXADD_SCAN1_TAC 9 THEN
  SUBGOAL_THEN
   `represents_p384
     (group_mul p384_group
       (group_zpow p384_group G_384 (hmb_acc (hmb_u n) 0 0))
       (group_zpow p384_group G_384 (-- &1)))
     (read (memory :> bytes(word_add stackpointer (word 704),8 * 6)) s9,
      read (memory :> bytes(word_add stackpointer (word 752),8 * 6)) s9,
      read (memory :> bytes(word_add stackpointer (word 800),8 * 6)) s9)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HMB_NO_DOUBLING_FIXUP_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  HMB_ABBREV_ACCB_TAC "s9" THEN
  BIGNUM_LDIGITIZE_TAC "xa_"
   `read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "ya_"
   `read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "za_"
   `read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "xb_"
   `read (memory :> bytes(word_add stackpointer (word 704),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "yb_"
   `read (memory :> bytes(word_add stackpointer (word 752),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "zb_"
   `read (memory :> bytes(word_add stackpointer (word 800),8 * 6)) s9` THEN
  ARM_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_EXEC
    [54;56;58;60;61;62] (10--72) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let HMB_POST_PLAIN_TAC =
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

let HMB_POST_NEG_TAC yv =
  let yname = fst(dest_var yv) in
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN (subst [yv,`y:num`] `y < p_384`) ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      not(is_forall(concl th)) && free_in yv (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "represents_p384"
                               with Failure _ -> false)) (concl th))) THEN
    REWRITE_TAC[represents_p384] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (subst [yv,`y:num`]
   `bignum_of_wordlist [sum_s54; sum_s56; sum_s58; sum_s60; sum_s61; sum_s62] =
    p_384 - y`) SUBST1_TAC THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 384` THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
    REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
    REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
    EXPAND_TAC yname THEN
    REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HMB_REPRESENTS_NEG THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_384];
    MP_TAC(SPEC `n:num` HMB_FIXUP_GROUP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM(ISPECL [`p384_group`; `G_384`] GROUP_ZPOW_0)] THEN
    REWRITE_TAC[HMB_ZPOW_EQ] THEN MATCH_MP_TAC HMB_NOT_CONG THEN
    REWRITE_TAC[INT_SUB_RZERO; INT_OF_NUM_LT; INT_OF_NUM_POW; INT_OF_NUM_LE] THEN
    MP_TAC(SPEC `n:num` HMB_KF_LT) THEN MP_TAC(SPEC `n:num` HMB_KF_EQ_0) THEN
    UNDISCH_TAC `hmb_fold n` THEN REWRITE_TAC[hmb_fold] THEN ARITH_TAC];;

let HMB_MAIN_POST_TAC =
  REWRITE_TAC[ARITH_RULE `6 - 6 = 0`; HMB_TRIPLE_BYTES] THEN
  REWRITE_TAC[GSYM(SPEC `n:num` HMB_FINAL_GROUP)] THEN
  ASM_CASES_TAC `hmb_even n` THEN ASM_CASES_TAC `hmb_fold n` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  HMB_POST_COMMON_TAC THENL
   [HMB_POST_NEG_TAC `YB:num`; HMB_POST_PLAIN_TAC;
    HMB_POST_NEG_TAC `YA:num`; HMB_POST_PLAIN_TAC];;

(* ------------------------------------------------------------------------- *)
(* Correctness of the main body (from after the register pushes and stack   *)
(* allocation to just before the stack deallocation).                       *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
        ALL (nonoverlapping (stackpointer,1760))
            [(word pc,0x8d5c); (word tables,46176); (res,144); (scalar,48)] /\
        nonoverlapping (res,144) (word pc,0x8d5c)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_mc pc tables) /\
                  read PC s = word(pc + 0x1c) /\
                  bytes_loaded s (word tables)
                    p384_montjscalarmulbase_table_data /\
                  read SP s = word_add stackpointer (word 464) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read PC s = word (pc + 0xf9c) /\
                  represents_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,1760)])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MP_TAC(SPEC `n:num` HMB_U_BOUNDS) THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `6` `pc + 0xcc0` `pc + 0xe80` hmb_outer_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; HMB_MAIN_INIT_TAC; HMB_MAIN_BODY_TAC; HMB_MAIN_BACK_TAC;
    HMB_MAIN_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1856),1856))
            [(word pc,0x8d5c); (word tables,46176); (res,144); (scalar,48)] /\
        nonoverlapping (res,144) (word pc,0x8d5c)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p384_montjscalarmulbase_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read PC s = returnaddress /\
                  represents_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(word_sub stackpointer (word 1856),1856)])`,
  REWRITE_TAC[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_EXEC]
      P384_MONTJSCALARMULBASE_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1856);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the mixed addition with the scan. The *)
(* addresses depend only on the pointers: the scan reads [x28, #96e+16k]    *)
(* for fixed e and k. (..._SAFE_SUBROUTINE_LEMMA, not                        *)
(* ..._SUBROUTINE_SAFE, for the same reason as ..._SUBROUTINE_LEMMA.)        *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_MIXADD_SCAN_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,288))
               [(word pc,0x4d34); (p1,144); (p2,96); (p3,144); (row,6144)] /\
           nonoverlapping (p3,144) (word pc,0x4d34) /\
           nonoverlapping (p3,144) (row,6144)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p384_montjscalarmulbase_mixadd_scan_mc /\
                    read PC s = word (pc + 0x14) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X28 s = row /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x4d1c) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 p3 row pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,144; p2,96; p3,144; row,6144; stackpointer,288]
                          [p3,144; stackpointer,288]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17; X19; X20;
                           X21; X22; X23; X24; X25; X26] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q16; Q17; Q18; Q19; Q20;
                           Q21; Q22; Q23] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(p3,144);
                           memory :> bytes(stackpointer,288)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     REWRITE_TAC[MODIFIABLE_SIMD_REGS; SOME_FLAGS] THEN
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC));;

let P384_MONTJSCALARMULBASE_MIXADD_SCAN_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 352),352))
              [(word pc,0x4d34); (p1,144); (p2,96); (p3,144); (row,6144)] /\
          nonoverlapping (p3,144) (word pc,0x4d34) /\
          nonoverlapping (p3,144) (row,6144)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p384_montjscalarmulbase_mixadd_scan_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X28 s = row /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 p3 row pc
                                (word_sub stackpointer (word 352))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,144; p2,96; p3,144; row,6144;
                           word_sub stackpointer (word 352),352]
                          [p3,144; word_sub stackpointer (word 352),352]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,144);
                  memory :> bytes(word_sub stackpointer (word 352),352)])`,
  ARM_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_MIXADD_SCAN_EXEC
   P384_MONTJSCALARMULBASE_MIXADD_SCAN_SAFE
   `[X19; X20; X21; X22; X23; X24; X25; X26]` 352 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* ------------------------------------------------------------------------- *)
(* Safety of the main function. The event trace is split along the control  *)
(* flow: the initialization (straight-line code with the two scan loops and  *)
(* the inner loop for position 6), then the outer loop over the positions    *)
(* 5, ..., 0 with the inner loop nested in each iteration, then the final    *)
(* correction and the copy to the output. Each segment of straight-line code *)
(* contains at most one subroutine call.                                     *)
(* ------------------------------------------------------------------------- *)

let BM_APPEND_REASSOC = prove
 (`!a b l p:(A)list.
    APPEND (APPEND (APPEND a b) l) p = APPEND (APPEND a b) (APPEND l p)`,
  REWRITE_TAC[APPEND_ASSOC]);;

(* The PC after the conditional branch closing a loop counted down in a
   register from k: back to the start unless i + 1 = k. *)

let BM_LOOP_PC_TAC k =
  let tm = subst [k,`k:num`]
    `~(val (word_sub (word (k - i)) (word 1):int64) = 0) <=> i + 1 < k` in
  fun i ->
    let tm' = subst [i,`i:num`] tm in
    SUBGOAL_THEN tm' SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1] THEN
      W(fun (asl,w) ->
        let t = lhand(rand(lhand w)) in
        SUBGOAL_THEN (mk_eq(t,rand(rand t))) SUBST1_TAC) THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN REFL_TAC];;

let BM_COUNTER_TAC =
  IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];;

(* word_add (word_add x (word a)) (word b) = word_add x (word c), a + b = c *)

let HMB_PTR_EQ_TAC =
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;;

(* Rewrite only the postcondition of an ensures goal. *)

let HMB_POST_CONV_TAC conv = CONV_TAC(RATOR_CONV(RAND_CONV conv));;

(* The calls of the two local subroutines. The trace before a call may use *)
(* the public arguments, the loop counters and the f_ev* functions.        *)

let HMB_EXISTS_E2_TAC : tactic =
  fun (asl,w) ->
    let ok v =
      let n = name_of v in
      mem n ["scalar"; "res"; "tables"; "pc"; "stackpointer"; "i"; "j"] ||
      (String.length n >= 4 && String.sub n 0 4 = "f_ev") in
    EXISTS_E2_TAC (ref (filter ok (frees w))) (asl,w);;

let HMB_MIXADD_SAFE_TAC n =
  REMOVE_THEN "H_MIXADD_SAFE" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (hmb_mc,P384_MONTJSCALARMULBASE_EXEC,hmb_mixadd_scan_offset,
       p384_montjscalarmulbase_mixadd_scan_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`; `read X2 s`;
       `read X28 s`;
       mk_binop `(+):num->num->num` `pc:num`
                (mk_small_numeral hmb_mixadd_scan_offset);
       `read SP s`; `read X30 s`] n THENL
     [HMB_EXISTS_E2_TAC; LABEL_TAC "H_MIXADD_SAFE" th]);;

let HMB_JDOUBLE_SAFE_TAC n =
  REMOVE_THEN "H_JDOUBLE_SAFE" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (hmb_mc,P384_MONTJSCALARMULBASE_EXEC,hmb_jdouble_offset,
       p384_montjdouble_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       mk_binop `(+):num->num->num` `pc:num`
                (mk_small_numeral hmb_jdouble_offset);
       `read SP s`; `read X30 s`] n THENL
     [HMB_EXISTS_E2_TAC; LABEL_TAC "H_JDOUBLE_SAFE" th]);;

(* The event trace: f_ev_i1 up to the first scan loop (the scalar        *)
(* preparation and the digit recoding), f_ev_i2 between the two scan     *)
(* loops, f_ev_i4 up to the inner loop for position 6 and f_ev_i5 after   *)
(* it. In an iteration i of the outer loop, f_ev_obpre1 is the code up to *)
(* the doubling, f_ev_obpre2 the code up to the inner loop and          *)
(* f_ev_obpost the code after it; f_ev_post follows the outer loop.     *)

let hmb_safe_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
  APPEND (f_ev_post scalar res tables pc stackpointer)
   (APPEND
     (ENUMERATEL 6 (\i.
        APPEND (f_ev_obpost scalar res tables pc stackpointer i)
         (APPEND
           (ENUMERATEL 6 (\j. f_ev_ib scalar res tables pc stackpointer i j))
           (APPEND (f_ev_obpre2 scalar res tables pc stackpointer i)
                   (f_ev_obpre1 scalar res tables pc stackpointer i)))))
     (APPEND (f_ev_i5 scalar res tables pc stackpointer)
      (APPEND (ENUMERATEL 6 (\j. f_ev_ib0 scalar res tables pc stackpointer j))
       (APPEND (f_ev_i4 scalar res tables pc stackpointer)
        (APPEND
          (ENUMERATEL 64 (\j. f_ev_s64 scalar res tables pc stackpointer j))
         (APPEND (f_ev_i2 scalar res tables pc stackpointer)
          (APPEND
            (ENUMERATEL 32 (\j. f_ev_s32 scalar res tables pc stackpointer j))
            (f_ev_i1 scalar res tables pc stackpointer))))))))
  :(uarch_event)list`;;

(* The invariants: the outer loop, the inner loop for position 6, the two *)
(* scan loops, the inner loop of the outer loop and the point after the  *)
(* doubling in the outer loop.                                           *)

let hmb_safe_outer_inv =
 `\i s. read SP s = word_add stackpointer (word 464) /\
        read X19 s = word tables /\
        read X20 s = word(6 - i) /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(992 + 128 * i)) /\
        read X28 s = word tables`;;

let hmb_safe_ib0_inv =
 `\j s. read SP s = word_add stackpointer (word 464) /\
        read X19 s = word tables /\
        read X20 s = word 7 /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(880 + 16 * j)) /\
        read X23 s = word(6 - j) /\
        read X28 s = word_add (word tables) (word(3072 + 6144 * j))`;;

let hmb_safe_s64_inv =
 `\j s. read SP s = word_add stackpointer (word 464) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 880) /\
        read X0 s = word_add (word tables) (word(3072 + 96 * j)) /\
        read X3 s = word(64 - j)`;;

let hmb_safe_s32_inv =
 `\j s. read SP s = word_add stackpointer (word 464) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 864) /\
        read X0 s = word_add (word tables) (word(96 * j)) /\
        read X3 s = word(32 - j)`;;

let hmb_safe_ib_inv =
  subst [`1008 + 128 * i`,`b:num`]
  `\j s. read SP s = word_add stackpointer (word 464) /\
         read X19 s = word tables /\
         read X20 s = word(6 - i) /\
         read X21 s = res /\
         read X22 s = word_add stackpointer (word(b + 16 * j)) /\
         read X23 s = word(6 - j) /\
         read X28 s = word_add (word tables) (word(3072 + 6144 * j))`;;

let hmb_safe_mid_inv =
 `\s. read SP s = word_add stackpointer (word 464) /\
      read X19 s = word tables /\
      read X20 s = word(6 - i) /\
      read X21 s = res /\
      read X22 s = word_add stackpointer (word(992 + 128 * i))`;;

(* Normalize the X28 and X22 updates of an inner iteration, where the X22 *)
(* offset is base + 16 * j.                                              *)

let HMB_SAFE_IB_NORM_TAC base =
  let tm = subst [base,`b:num`]
   `word_add (word_add (word tables) (word (3072 + 6144 * j)))
             (word 6144):int64 =
    word_add (word tables) (word(3072 + 6144 * (j + 1))) /\
    word_add (word_add stackpointer (word (b + 16 * j))) (word 16):int64 =
    word_add stackpointer (word(b + 16 * (j + 1)))` in
  SUBGOAL_THEN tm (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC];;

(* The scalar preparation, the digit recoding and the setup of the scan of *)
(* the top row: 709 instructions without branches.                        *)

let HMB_SAFE_INIT_S32_TAC =
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--695) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (696--709) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* One step of a scan loop of k iterations: every entry is loaded. *)

let HMB_SAFE_SCAN_BODY_TAC k =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--14) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BM_LOOP_PC_TAC k `j:num`; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  CONJ_TAC THENL [BM_COUNTER_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* Straight-line code of n instructions without calls. *)

let HMB_SAFE_STRAIGHT_TAC n =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* One iteration of an inner loop: the mixed addition with the scan of the *)
(* next row, and the store of the selected entry.                         *)

let HMB_SAFE_IB_BODY_TAC base =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--9) THEN
  HMB_SAFE_IB_NORM_TAC base THEN
  HMB_MIXADD_SAFE_TAC 10 THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (11--38) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BM_LOOP_PC_TAC `6` `j:num`; ALL_TAC] THEN
  CONJ_TAC THENL [BM_COUNTER_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* After the inner loop for position 6: the mixed addition with the scan *)
(* of the top row, then the branch to the outer loop.                    *)

let HMB_SAFE_POST_IB0_TAC =
  CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--8) THEN
  HMB_MIXADD_SAFE_TAC 9 THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (10--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* The initialization, up to the outer loop. *)

let HMB_SAFE_INIT_TAC =
  REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xdc8` `pc + 0xe5c`
    hmb_safe_ib0_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ENSURES_EVENTS_WHILE_UP2_TAC `64` `pc + 0xc14` `pc + 0xc4c`
      hmb_safe_s64_inv THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ENSURES_EVENTS_WHILE_UP2_TAC `32` `pc + 0xb30` `pc + 0xb68`
        hmb_safe_s32_inv THEN
      REPEAT CONJ_TAC THENL
       [ARITH_TAC;
        REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
        HMB_SAFE_INIT_S32_TAC;
        HMB_SAFE_SCAN_BODY_TAC `32`;
        HMB_SAFE_STRAIGHT_TAC 43];
      HMB_SAFE_SCAN_BODY_TAC `64`;
      HMB_SAFE_STRAIGHT_TAC 30];
    HMB_SAFE_IB_BODY_TAC `880`;
    HMB_SAFE_POST_IB0_TAC];;

(* An iteration of the outer loop: the doubling, then the mixed addition *)
(* with the scan of row 6, the inner loop, and the last mixed addition   *)
(* with the scan of the top row.                                         *)

let HMB_SAFE_OBPRE1_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--29) THEN
  HMB_JDOUBLE_SAFE_TAC 30 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let HMB_SAFE_OBPRE2_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--10) THEN
  HMB_MIXADD_SAFE_TAC 11 THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (12--38) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [HMB_PTR_EQ_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let HMB_SAFE_OBPOST_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--8) THEN
  HMB_MIXADD_SAFE_TAC 9 THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (10--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BM_LOOP_PC_TAC `6` `i:num`; ALL_TAC] THEN
  CONJ_TAC THENL [BM_COUNTER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [HMB_PTR_EQ_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let HMB_SAFE_OUTER_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[ENUMERATEL_ADD1] THEN
  HMB_POST_CONV_TAC(ONCE_REWRITE_CONV[BM_APPEND_REASSOC]) THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xdc8` `pc + 0xe5c`
    hmb_safe_ib_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    HMB_POST_CONV_TAC(REWRITE_CONV[ENUMERATEL_APPEND_ZERO] THENC
                      ONCE_REWRITE_CONV[GSYM APPEND_ASSOC]) THEN
    ENSURES_EVENTS_SEQUENCE_TAC `pc + 0xd34` hmb_safe_mid_inv THEN
    CONJ_TAC THENL [HMB_SAFE_OBPRE1_TAC; HMB_SAFE_OBPRE2_TAC];
    HMB_SAFE_IB_BODY_TAC `1008 + 128 * i`;
    HMB_SAFE_OBPOST_TAC];;

(* After the outer loop: the addition of -G for an even scalar, the        *)
(* negation for a folded scalar and the copy to the output.               *)

let HMB_SAFE_POST_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--7) THEN
  HMB_MIXADD_SAFE_TAC 8 THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (9--71) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let full_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`46176`]
    ~keep_maychanges:true
    (assoc "p384_montjscalarmulbase" subroutine_signatures)
    P384_MONTJSCALARMULBASE_CORRECT
    P384_MONTJSCALARMULBASE_EXEC;;

let P384_MONTJSCALARMULBASE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
           ALL (nonoverlapping (stackpointer,1760))
               [(word pc,0x8d5c); (word tables,46176); (res,144);
                (scalar,48)] /\
           nonoverlapping (res,144) (word pc,0x8d5c)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p384_montjscalarmulbase_mc pc tables) /\
                    read PC s = word(pc + 0x1c) /\
                    bytes_loaded s (word tables)
                      p384_montjscalarmulbase_table_data /\
                    read SP s = word_add stackpointer (word 464) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = word(pc + 0xf9c) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                          [scalar,48; res,144; stackpointer,1760;
                           word tables,46176]
                          [res,144; stackpointer,1760]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                           X29; X30] ,,
                MAYCHANGE [memory :> bytes(res,144);
                           memory :> bytes(stackpointer,1760)])`,
  ASSERT_CONCL_TAC full_spec THEN

  (* The safety theorems of the two subroutines, assumed first to keep the
     introduction of metavariables in the right order. *)

  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_MONTJDOUBLE_SUBROUTINE_SAFE
    "H_JDOUBLE_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    P384_MONTJSCALARMULBASE_MIXADD_SCAN_SAFE_SUBROUTINE_LEMMA
    "H_MIXADD_SAFE" THEN

  CONCRETIZE_F_EVENTS_TAC hmb_safe_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL;
              SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA] THEN

  (*** The outer loop over the positions 5, ..., 0 ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xcc0` `pc + 0xe84`
    hmb_safe_outer_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; HMB_SAFE_INIT_TAC; HMB_SAFE_OUTER_BODY_TAC;
    HMB_SAFE_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Safety of the subroutine, including the stack frame.                      *)
(* ------------------------------------------------------------------------- *)

let full_subr_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`46176`]
    ~keep_maychanges:true
    (assoc "p384_montjscalarmulbase" subroutine_signatures)
    P384_MONTJSCALARMULBASE_SUBROUTINE_CORRECT
    P384_MONTJSCALARMULBASE_EXEC;;

let P384_MONTJSCALARMULBASE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
           ALL (nonoverlapping (word_sub stackpointer (word 1856),1856))
               [(word pc,0x8d5c); (word tables,46176); (res,144);
                (scalar,48)] /\
           nonoverlapping (res,144) (word pc,0x8d5c)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p384_montjscalarmulbase_mc pc tables) /\
                    read PC s = word pc /\
                    bytes_loaded s (word tables)
                      p384_montjscalarmulbase_table_data /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc
                                (word_sub stackpointer (word 1856))
                                returnaddress /\
                         memaccess_inbounds e2
                          [scalar,48; res,144;
                           word_sub stackpointer (word 1856),1856;
                           word tables,46176]
                          [res,144; word_sub stackpointer (word 1856),1856]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(res,144);
                  memory :> bytes(word_sub stackpointer (word 1856),1856)])`,
  ASSERT_CONCL_TAC full_subr_spec THEN
  REWRITE_TAC[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_EXEC]
    P384_MONTJSCALARMULBASE_SAFE)
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1856 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
