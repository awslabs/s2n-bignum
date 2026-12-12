(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the NIST P-384 generator by a folded signed      *)
(* multi-comb ("Hamburg comb") with a 46176-byte table of affine multiples,  *)
(* using Jacobian doublings and mixed additions in plain (i.e. non-          *)
(* Montgomery) coordinates. The mathematics of the comb is in                *)
(* common/p384_signed_comb.ml.                                               *)
(*                                                                           *)
(* The code reduces the scalar mod n_384, folds it, and writes the 57        *)
(* (index, mask) pairs of the comb digits to the stack. Then for positions   *)
(* i = 6 downto 0 the accumulator is doubled (if i < 6) and the comb digits  *)
(* d(7,i), d(6,i), ..., d(0,i) are added by mixed additions. Each table      *)
(* lookup is a constant-time scan of a whole table row: the first two by     *)
(* separate loops, the others interleaved with the preceding mixed addition  *)
(* (the local subroutine p384_jmixadd_scan). The doubling is a local copy of *)
(* p384_jdouble. Finally -G is added, the sum being used if the folded       *)
(* scalar is even, and the result is negated if the scalar was folded.       *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/p384_jdouble.ml";;
needs "arm/proofs/p384_jmixadd.ml";;
needs "common/p384_signed_comb.ml";;

(* ARM-side bridging, not part of the common file: the plain affine pair     *)
(* representation represents2_plain_p384 of arm/proofs/p384_jmixadd.ml       *)
(* in terms of the SOME(&x,&y) form of HMB_ENTRY_THM and HMB_NEG_G_THM.      *)

let HMB_REPRESENTS2_PLAIN_P384 = prove
 (`!P x y. represents2_plain_p384 P (x,y) <=>
           x < p_384 /\ y < p_384 /\ P = SOME(&x,&y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents2_plain_p384; paired; modular_decode] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b ==> (c <=> d)) ==> (a /\ b /\ c <=> a /\ b /\ d)`) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&x rem &p_384 = &x /\ &y rem &p_384 = &y`
   (fun th -> REWRITE_TAC[th] THEN MESON_TAC[]) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_REM_LT THEN
  ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]);;

(* From |- P = SOME(&x,&y) with numerals x, y < p_384, prove                 *)
(* |- represents2_plain_p384 P (x,y).                                        *)

let HMB_REPRESENTS2_RULE th =
  let p,r = dest_eq(concl th) in
  let x,y = dest_pair(rand r) in
  let tm = list_mk_comb(`represents2_plain_p384`,
                        [p; mk_pair(rand x,rand y)]) in
  prove(tm,REWRITE_TAC[HMB_REPRESENTS2_PLAIN_P384; th] THEN
           REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

(* |- represents2_plain_p384 (group_zpow p384_group G_384 (hmb_entry m idx)) *)
(*      (x,y) for the table entry, and the same for -G.                      *)

let HMB_ENTRY_REPRESENTS2 m idx = HMB_REPRESENTS2_RULE (HMB_ENTRY_THM m idx);;

let HMB_NEG_G_REPRESENTS2 = HMB_REPRESENTS2_RULE HMB_NEG_G_THM;;

(* The selected, possibly negated, entry represents d(m,i) * G: the form     *)
(* consumed by the mixed addition. The negation p_384 - y needs y <> 0.      *)

let HMB_COMB_REPRESENTS2 = prove
 (`!u m i x y.
        represents2_plain_p384
         (group_zpow p384_group G_384 (hmb_entry m (hmb_idx u m i))) (x,y)
        ==> represents2_plain_p384
             (group_zpow p384_group G_384 (hmb_comb u m i))
             (x,if hmb_neg u m i then p_384 - y else y)`,
  REWRITE_TAC[HMB_REPRESENTS2_PLAIN_P384] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HMB_COMB_AFFINE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&x:int`; `&y:int`] HMB_P384_Y_NONZERO) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_ZPOW THEN
    REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384];
    REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC]);;

(**** print_literal_relocs_from_elf "arm/p384/p384_jscalarmulbase.o";;
 ****)

let p384_jscalarmulbase_mc,p384_jscalarmulbase_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "p384_jscalarmulbase_table"
      | "_p384_jscalarmulbase_table"
        -> "p384_jscalarmulbase_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "p384_jscalarmulbase_mc"
    "arm/p384/p384_jscalarmulbase.o"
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
  ADRP (mk_var("p384_jscalarmulbase_table_data",`:num`),0,2800,19);
  ADD_rri64 (mk_var("p384_jscalarmulbase_table_data",`:num`),0,19,19);
  w 0x910603f6;         (* arm_ADD X22 SP (rvalue (word 384)) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0x4e080c1f;         (* arm_DUP_GEN Q31 X0 64 128 *)
  w 0xa8c10ac1;         (* arm_LDP X1 X2 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0xaa1303e0;         (* arm_MOV X0 X19 *)
  w 0x4e080c3e;         (* arm_DUP_GEN Q30 X1 64 128 *)
  w 0x4f00e41d;         (* arm_MOVI Q29 (word 0) *)
  w 0x4f00e414;         (* arm_MOVI Q20 (word 0) *)
  w 0x4f00e415;         (* arm_MOVI Q21 (word 0) *)
  w 0x4f00e416;         (* arm_MOVI Q22 (word 0) *)
  w 0x4f00e417;         (* arm_MOVI Q23 (word 0) *)
  w 0x4f00e418;         (* arm_MOVI Q24 (word 0) *)
  w 0x4f00e419;         (* arm_MOVI Q25 (word 0) *)
  w 0xd2800403;         (* arm_MOV X3 (rvalue (word 32)) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xad400400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad410c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad421404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&64))) *)
  w 0x91018000;         (* arm_ADD X0 X0 (rvalue (word 96)) *)
  w 0x6ebc1c14;         (* arm_BIT Q20 Q0 Q28 128 *)
  w 0x6ebc1c35;         (* arm_BIT Q21 Q1 Q28 128 *)
  w 0x6ebc1c56;         (* arm_BIT Q22 Q2 Q28 128 *)
  w 0x6ebc1c77;         (* arm_BIT Q23 Q3 Q28 128 *)
  w 0x6ebc1c98;         (* arm_BIT Q24 Q4 Q28 128 *)
  w 0x6ebc1cb9;         (* arm_BIT Q25 Q5 Q28 128 *)
  w 0xf1000463;         (* arm_SUBS X3 X3 (rvalue (word 1)) *)
  w 0x54fffe61;         (* arm_BNE (word 2097100) *)
  w 0xad0057f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&0))) *)
  w 0xad015ff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&32))) *)
  w 0xad0267f8;         (* arm_STP Q24 Q25 SP (Immediate_Offset (iword (&64))) *)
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
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0xa9067fe0;         (* arm_STP X0 XZR SP (Immediate_Offset (iword (&96))) *)
  w 0xa9077fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&112))) *)
  w 0xa9087fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&128))) *)
  w 0xa8c10ac1;         (* arm_LDP X1 X2 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x91300260;         (* arm_ADD X0 X19 (rvalue (word 3072)) *)
  w 0x4e080c3e;         (* arm_DUP_GEN Q30 X1 64 128 *)
  w 0x4f00e41d;         (* arm_MOVI Q29 (word 0) *)
  w 0x4f00e414;         (* arm_MOVI Q20 (word 0) *)
  w 0x4f00e415;         (* arm_MOVI Q21 (word 0) *)
  w 0x4f00e416;         (* arm_MOVI Q22 (word 0) *)
  w 0x4f00e417;         (* arm_MOVI Q23 (word 0) *)
  w 0x4f00e418;         (* arm_MOVI Q24 (word 0) *)
  w 0x4f00e419;         (* arm_MOVI Q25 (word 0) *)
  w 0xd2800803;         (* arm_MOV X3 (rvalue (word 64)) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xad400400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad410c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad421404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&64))) *)
  w 0x91018000;         (* arm_ADD X0 X0 (rvalue (word 96)) *)
  w 0x6ebc1c14;         (* arm_BIT Q20 Q0 Q28 128 *)
  w 0x6ebc1c35;         (* arm_BIT Q21 Q1 Q28 128 *)
  w 0x6ebc1c56;         (* arm_BIT Q22 Q2 Q28 128 *)
  w 0x6ebc1c77;         (* arm_BIT Q23 Q3 Q28 128 *)
  w 0x6ebc1c98;         (* arm_BIT Q24 Q4 Q28 128 *)
  w 0x6ebc1cb9;         (* arm_BIT Q25 Q5 Q28 128 *)
  w 0xf1000463;         (* arm_SUBS X3 X3 (rvalue (word 1)) *)
  w 0x54fffe61;         (* arm_BNE (word 2097100) *)
  w 0xad04d7f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&144))) *)
  w 0xad05dff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&176))) *)
  w 0xad06e7f8;         (* arm_STP Q24 Q25 SP (Immediate_Offset (iword (&208))) *)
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
  w 0x9130027d;         (* arm_ADD X29 X19 (rvalue (word 3072)) *)
  w 0xd28000f4;         (* arm_MOV X20 (rvalue (word 7)) *)
  w 0x14000042;         (* arm_B (word 264) *)
  w 0xad04d7f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&144))) *)
  w 0xad05dff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&176))) *)
  w 0xad06e7f8;         (* arm_STP Q24 Q25 SP (Immediate_Offset (iword (&208))) *)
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
  w 0xeb1f039f;         (* arm_CMP X28 XZR *)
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
  w 0x94001503;         (* arm_BL (word 21516) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0x4e080c1f;         (* arm_DUP_GEN Q31 X0 64 128 *)
  w 0x9130027d;         (* arm_ADD X29 X19 (rvalue (word 3072)) *)
  w 0xa8c172c1;         (* arm_LDP X1 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c3e;         (* arm_DUP_GEN Q30 X1 64 128 *)
  w 0x4ebf1ffd;         (* arm_MOV_VEC Q29 Q31 128 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000099;         (* arm_BL (word 612) *)
  w 0xad04d7f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&144))) *)
  w 0xad05dff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&176))) *)
  w 0xad06e7f8;         (* arm_STP Q24 Q25 SP (Immediate_Offset (iword (&208))) *)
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
  w 0xeb1f039f;         (* arm_CMP X28 XZR *)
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
  w 0x914007bd;         (* arm_ADD X29 X29 (rvalue (word 4096)) *)
  w 0x912003bd;         (* arm_ADD X29 X29 (rvalue (word 2048)) *)
  w 0xa8c172c1;         (* arm_LDP X1 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c3e;         (* arm_DUP_GEN Q30 X1 64 128 *)
  w 0x4ebf1ffd;         (* arm_MOV_VEC Q29 Q31 128 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000075;         (* arm_BL (word 468) *)
  w 0xad04d7f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&144))) *)
  w 0xad05dff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&176))) *)
  w 0xad06e7f8;         (* arm_STP Q24 Q25 SP (Immediate_Offset (iword (&208))) *)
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
  w 0xeb1f039f;         (* arm_CMP X28 XZR *)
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
  w 0xaa1303fd;         (* arm_MOV X29 X19 *)
  w 0xa8c172c1;         (* arm_LDP X1 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c3e;         (* arm_DUP_GEN Q30 X1 64 128 *)
  w 0x4ebf1ffd;         (* arm_MOV_VEC Q29 Q31 128 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000051;         (* arm_BL (word 324) *)
  w 0xf1000694;         (* arm_SUBS X20 X20 (rvalue (word 1)) *)
  w 0x54fff201;         (* arm_BNE (word 2096704) *)
  w 0x4ebf1ffe;         (* arm_MOV_VEC Q30 Q31 128 *)
  w 0x4ebf1ffd;         (* arm_MOV_VEC Q29 Q31 128 *)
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
  w 0xd106c3ff;         (* arm_SUB SP SP (rvalue (word 432)) *)
  w 0xa91653f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9175bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&368))) *)
  w 0xa91863f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9196bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&400))) *)
  w 0xa91a73fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&416))) *)
  w 0xaa0103fb;         (* arm_MOV X27 X1 *)
  w 0xaa0203fc;         (* arm_MOV X28 X2 *)
  w 0x3dc003b4;         (* arm_LDR Q20 X29 (Immediate_Offset (word 0)) *)
  w 0xa9461363;         (* arm_LDP X3 X4 X27 (Immediate_Offset (iword (&96))) *)
  w 0x6f00e5e0;         (* arm_MOVI Q0 (word 4294967295) *)
  w 0xa9471b65;         (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&112))) *)
  w 0xa9482367;         (* arm_LDP X7 X8 X27 (Immediate_Offset (iword (&128))) *)
  w 0xeb060069;         (* arm_SUBS X9 X3 X6 *)
  w 0x3dc01b61;         (* arm_LDR Q1 X27 (Immediate_Offset (word 96)) *)
  w 0xfa07008a;         (* arm_SBCS X10 X4 X7 *)
  w 0xfa0800ab;         (* arm_SBCS X11 X5 X8 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0xca0c0129;         (* arm_EOR X9 X9 X12 *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xda0c016b;         (* arm_SBC X11 X11 X12 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x9b047c6c;         (* arm_MUL X12 X3 X4 *)
  w 0x9bc47c6d;         (* arm_UMULH X13 X3 X4 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x9bc57c63;         (* arm_UMULH X3 X3 X5 *)
  w 0x9b057c8f;         (* arm_MUL X15 X4 X5 *)
  w 0x9bc57c84;         (* arm_UMULH X4 X4 X5 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0xab0e01a5;         (* arm_ADDS X5 X13 X14 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0500a5;         (* arm_ADCS X5 X5 X5 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c2e;         (* arm_UMOV X14 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c4f;         (* arm_UMOV X15 Q2 0 8 *)
  w 0x4e183c30;         (* arm_UMOV X16 Q1 1 8 *)
  w 0x4e183c51;         (* arm_UMOV X17 Q2 1 8 *)
  w 0x3dc01f61;         (* arm_LDR Q1 X27 (Immediate_Offset (word 112)) *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c33;         (* arm_UMOV X19 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c54;         (* arm_UMOV X20 Q2 0 8 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0x3dc02363;         (* arm_LDR Q3 X27 (Immediate_Offset (word 128)) *)
  w 0xba1000a1;         (* arm_ADCS X1 X5 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x6e034064;         (* arm_EXT Q4 Q3 Q3 64 *)
  w 0x9a1401a5;         (* arm_ADC X5 X13 X20 *)
  w 0xab0301cd;         (* arm_ADDS X13 X14 X3 *)
  w 0xba04018f;         (* arm_ADCS X15 X12 X4 *)
  w 0x0f208465;         (* arm_SHRN Q5 Q3 32 32 *)
  w 0xba050030;         (* arm_ADCS X16 X1 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x0e843863;         (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0x9b077cd3;         (* arm_MUL X19 X6 X7 *)
  w 0x2ea5c0a4;         (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0x2ea3c0a5;         (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  w 0x9b087cf6;         (* arm_MUL X22 X7 X8 *)
  w 0x9bc87ce7;         (* arm_UMULH X7 X7 X8 *)
  w 0xab150288;         (* arm_ADDS X8 X20 X21 *)
  w 0x2ea3c063;         (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  w 0xba1600c6;         (* arm_ADCS X6 X6 X22 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0x4ea51ca6;         (* arm_MOV_VEC Q6 Q5 128 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0xba0600c6;         (* arm_ADCS X6 X6 X6 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0x6f601466;         (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x4e183c35;         (* arm_UMOV X21 Q1 1 8 *)
  w 0x4e183c56;         (* arm_UMOV X22 Q2 1 8 *)
  w 0x4e201cc0;         (* arm_AND_VEC Q0 Q6 Q0 128 *)
  w 0x4ee58400;         (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  w 0x6f601404;         (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  w 0x6f605403;         (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  w 0x4e083c77;         (* arm_UMOV X23 Q3 0 8 *)
  w 0x6f6014c4;         (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  w 0x4e083c98;         (* arm_UMOV X24 Q4 0 8 *)
  w 0x4e183c79;         (* arm_UMOV X25 Q3 1 8 *)
  w 0x4e183c9a;         (* arm_UMOV X26 Q4 1 8 *)
  w 0x3dc007b5;         (* arm_LDR Q21 X29 (Immediate_Offset (word 16)) *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0xba1800c6;         (* arm_ADCS X6 X6 X24 *)
  w 0x3dc00bb6;         (* arm_LDR Q22 X29 (Immediate_Offset (word 32)) *)
  w 0xba1900e7;         (* arm_ADCS X7 X7 X25 *)
  w 0x9a1a0294;         (* arm_ADC X20 X20 X26 *)
  w 0x3dc00fb7;         (* arm_LDR Q23 X29 (Immediate_Offset (word 48)) *)
  w 0xab1500d6;         (* arm_ADDS X22 X6 X21 *)
  w 0xba1300f7;         (* arm_ADCS X23 X7 X19 *)
  w 0xba080298;         (* arm_ADCS X24 X20 X8 *)
  w 0x3dc013b8;         (* arm_LDR Q24 X29 (Immediate_Offset (word 64)) *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x3dc017b9;         (* arm_LDR Q25 X29 (Immediate_Offset (word 80)) *)
  w 0x9a1f0294;         (* arm_ADC X20 X20 XZR *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0x3dc01bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 96)) *)
  w 0xba0703e7;         (* arm_ADCS X7 XZR X7 *)
  w 0x9a1403f0;         (* arm_ADC X16 XZR X20 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9b0a7d31;         (* arm_MUL X17 X9 X10 *)
  w 0x9bca7d33;         (* arm_UMULH X19 X9 X10 *)
  w 0x9b0b7d34;         (* arm_MUL X20 X9 X11 *)
  w 0x3dc01fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 112)) *)
  w 0x9bcb7d35;         (* arm_UMULH X21 X9 X11 *)
  w 0x9b0b7d56;         (* arm_MUL X22 X10 X11 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0x9bcb7d57;         (* arm_UMULH X23 X10 X11 *)
  w 0xab140273;         (* arm_ADDS X19 X19 X20 *)
  w 0xba1602b4;         (* arm_ADCS X20 X21 X22 *)
  w 0x3dc023ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 128)) *)
  w 0x9a1f02f5;         (* arm_ADC X21 X23 XZR *)
  w 0xab110231;         (* arm_ADDS X17 X17 X17 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x3dc027bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 144)) *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b097d37;         (* arm_MUL X23 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9b0a7d58;         (* arm_MUL X24 X10 X10 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x3dc02bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 160)) *)
  w 0x9b0b7d79;         (* arm_MUL X25 X11 X11 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab090229;         (* arm_ADDS X9 X17 X9 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba180271;         (* arm_ADCS X17 X19 X24 *)
  w 0xba0a028a;         (* arm_ADCS X10 X20 X10 *)
  w 0x3dc02fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 176)) *)
  w 0xba1902b3;         (* arm_ADCS X19 X21 X25 *)
  w 0x9a0b02cb;         (* arm_ADC X11 X22 X11 *)
  w 0xeb1701ad;         (* arm_SUBS X13 X13 X23 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xfa0901e9;         (* arm_SBCS X9 X15 X9 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa0b00a5;         (* arm_SBCS X5 X5 X11 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x3dc033ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 192)) *)
  w 0xda1f020a;         (* arm_SBC X10 X16 XZR *)
  w 0xd3607c6b;         (* arm_LSL X11 X3 32 *)
  w 0xd360fc6f;         (* arm_LSR X15 X3 32 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xaa0481ef;         (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc90;         (* arm_LSR X16 X4 32 *)
  w 0xaa058210;         (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  w 0x3dc037bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 208)) *)
  w 0xd360fcb1;         (* arm_LSR X17 X5 32 *)
  w 0xaa068231;         (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xd360fcd3;         (* arm_LSR X19 X6 32 *)
  w 0xaa078273;         (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  w 0xd360fcf4;         (* arm_LSR X20 X7 32 *)
  w 0x3dc03bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 224)) *)
  w 0xaa0a8294;         (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  w 0xd360fd55;         (* arm_LSR X21 X10 32 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xab0301ce;         (* arm_ADDS X14 X14 X3 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0x3dc03fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 240)) *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0xba070129;         (* arm_ADCS X9 X9 X7 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba0a0108;         (* arm_ADCS X8 X8 X10 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0301e3;         (* arm_ADDS X3 X15 X3 *)
  w 0x3dc043ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 256)) *)
  w 0xba040204;         (* arm_ADCS X4 X16 X4 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0xba070287;         (* arm_ADCS X7 X20 X7 *)
  w 0xba0a02aa;         (* arm_ADCS X10 X21 X10 *)
  w 0x3dc047bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 272)) *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab0b018c;         (* arm_ADDS X12 X12 X11 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba030021;         (* arm_ADCS X1 X1 X3 *)
  w 0xba0401a3;         (* arm_ADCS X3 X13 X4 *)
  w 0xba050124;         (* arm_ADCS X4 X9 X5 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba060105;         (* arm_ADCS X5 X8 X6 *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0xba1f0147;         (* arm_ADCS X7 X10 XZR *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0x9a1f02e8;         (* arm_ADC X8 X23 XZR *)
  w 0xeb0b01c9;         (* arm_SUBS X9 X14 X11 *)
  w 0x3dc04bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 288)) *)
  w 0xfa0f018a;         (* arm_SBCS X10 X12 X15 *)
  w 0xfa100021;         (* arm_SBCS X1 X1 X16 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa1400a5;         (* arm_SBCS X5 X5 X20 *)
  w 0x3dc04fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 304)) *)
  w 0xfa1500c6;         (* arm_SBCS X6 X6 X21 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xd3607ccb;         (* arm_LSL X11 X6 32 *)
  w 0xd360fccc;         (* arm_LSR X12 X6 32 *)
  w 0x3dc053ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 320)) *)
  w 0xaa07818c;         (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  w 0xd360fced;         (* arm_LSR X13 X7 32 *)
  w 0xaa0881ad;         (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xab0b00ee;         (* arm_ADDS X14 X7 X11 *)
  w 0xba0c00cf;         (* arm_ADCS X15 X6 X12 *)
  w 0x3dc057bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 336)) *)
  w 0xba0d00e7;         (* arm_ADCS X7 X7 X13 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0xcb0801a8;         (* arm_SUB X8 X13 X8 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xeb0b00c6;         (* arm_SUBS X6 X6 X11 *)
  w 0xfa0c01cb;         (* arm_SBCS X11 X14 X12 *)
  w 0x3dc05bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 352)) *)
  w 0xfa0801e8;         (* arm_SBCS X8 X15 X8 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020c;         (* arm_SBC X12 X16 XZR *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xb2407fed;         (* arm_MOV X13 (rvalue (word 4294967295)) *)
  w 0xd280002e;         (* arm_MOV X14 (rvalue (word 1)) *)
  w 0xeb0d00cf;         (* arm_SUBS X15 X6 X13 *)
  w 0x3dc05fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 368)) *)
  w 0xba0d016d;         (* arm_ADCS X13 X11 X13 *)
  w 0xba0e010e;         (* arm_ADCS X14 X8 X14 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba1f00f0;         (* arm_ADCS X16 X7 XZR *)
  w 0x9a1f0191;         (* arm_ADC X17 X12 XZR *)
  w 0xab060126;         (* arm_ADDS X6 X9 X6 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba0b014b;         (* arm_ADCS X11 X10 X11 *)
  w 0xba080028;         (* arm_ADCS X8 X1 X8 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba0c008c;         (* arm_ADCS X12 X4 X12 *)
  w 0x9a1f00b3;         (* arm_ADC X19 X5 XZR *)
  w 0x3dc063ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 384)) *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba0e0021;         (* arm_ADCS X1 X1 X14 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x3dc067bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 400)) *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a862126;         (* arm_CSEL X6 X9 X6 Condition_CS *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0x9a8b2149;         (* arm_CSEL X9 X10 X11 Condition_CS *)
  w 0x9a882021;         (* arm_CSEL X1 X1 X8 Condition_CS *)
  w 0x9a872063;         (* arm_CSEL X3 X3 X7 Condition_CS *)
  w 0x3dc06bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 416)) *)
  w 0x9a8c2084;         (* arm_CSEL X4 X4 X12 Condition_CS *)
  w 0x9a9320a5;         (* arm_CSEL X5 X5 X19 Condition_CS *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xa90427e6;         (* arm_STP X6 X9 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9050fe1;         (* arm_STP X1 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xa90617e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc06fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 432)) *)
  w 0xa9461363;         (* arm_LDP X3 X4 X27 (Immediate_Offset (iword (&96))) *)
  w 0xa9471b65;         (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&112))) *)
  w 0xa9482367;         (* arm_LDP X7 X8 X27 (Immediate_Offset (iword (&128))) *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xa9432b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa944338b;         (* arm_LDP X11 X12 X28 (Immediate_Offset (iword (&64))) *)
  w 0x3dc073ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 448)) *)
  w 0xa9453b8d;         (* arm_LDP X13 X14 X28 (Immediate_Offset (iword (&80))) *)
  w 0xeb0300c3;         (* arm_SUBS X3 X6 X3 *)
  w 0xfa0400e4;         (* arm_SBCS X4 X7 X4 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0x3dc077bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 464)) *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xeb060063;         (* arm_SUBS X3 X3 X6 *)
  w 0xfa060084;         (* arm_SBCS X4 X4 X6 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0xeb0c0127;         (* arm_SUBS X7 X9 X12 *)
  w 0xfa0d0148;         (* arm_SBCS X8 X10 X13 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0x3dc07bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 480)) *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0xca0a0129;         (* arm_EOR X9 X9 X10 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xeb0a00e7;         (* arm_SUBS X7 X7 X10 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x3dc07fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 496)) *)
  w 0xda0a0129;         (* arm_SBC X9 X9 X10 *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0x9b077c6a;         (* arm_MUL X10 X3 X7 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x9b097cac;         (* arm_MUL X12 X5 X9 *)
  w 0x3dc083ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 512)) *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc01b60;         (* arm_LDR Q0 X27 (Immediate_Offset (word 96)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc00f81;         (* arm_LDR Q1 X28 (Immediate_Offset (word 48)) *)
  w 0x9bc97caf;         (* arm_UMULH X15 X5 X9 *)
  w 0x4e805822;         (* arm_UZP2 Q2 Q1 Q0 32 *)
  w 0xab0b01ab;         (* arm_ADDS X11 X13 X11 *)
  w 0x0ea12803;         (* arm_XTN Q3 Q0 32 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0x9a1f01ed;         (* arm_ADC X13 X15 XZR *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0xab0a016e;         (* arm_ADDS X14 X11 X10 *)
  w 0x2ea4c065;         (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  w 0xba0b018f;         (* arm_ADCS X15 X12 X11 *)
  w 0x2ea2c066;         (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  w 0xba0c01b0;         (* arm_ADCS X16 X13 X12 *)
  w 0x4e805807;         (* arm_UZP2 Q7 Q0 Q0 32 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0x4ea09c20;         (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xba0b020b;         (* arm_ADCS X11 X16 X11 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0xba0c022c;         (* arm_ADCS X12 X17 X12 *)
  w 0x2ea2c0e2;         (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6ea02800;         (* arm_UADDLP Q0 Q0 32 *)
  w 0xeb040070;         (* arm_SUBS X16 X3 X4 *)
  w 0x4e211cc1;         (* arm_AND_VEC Q1 Q6 Q1 128 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2ea480e1;         (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x4f605400;         (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  w 0xeb070113;         (* arm_SUBS X19 X8 X7 *)
  w 0x6f6014c2;         (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x2ea48060;         (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x6f601422;         (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0x3dc01f61;         (* arm_LDR Q1 X27 (Immediate_Offset (word 112)) *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0x3dc01383;         (* arm_LDR Q3 X28 (Immediate_Offset (word 64)) *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0x4e815864;         (* arm_UZP2 Q4 Q3 Q1 32 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0x0ea12825;         (* arm_XTN Q5 Q1 32 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x0ea12866;         (* arm_XTN Q6 Q3 32 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x2ea6c0a7;         (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x2ea4c0b0;         (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x4e815831;         (* arm_UZP2 Q17 Q1 Q1 32 *)
  w 0x9a1101ad;         (* arm_ADC X13 X13 X17 *)
  w 0x4ea19c61;         (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  w 0xeb050063;         (* arm_SUBS X3 X3 X5 *)
  w 0x6f00e5e3;         (* arm_MOVI Q3 (word 4294967295) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0x2ea4c224;         (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0x6ea02821;         (* arm_UADDLP Q1 Q1 32 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0x4e231e03;         (* arm_AND_VEC Q3 Q16 Q3 128 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x2ea68223;         (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4f605421;         (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  w 0xda902207;         (* arm_CINV X7 X16 Condition_CC *)
  w 0x6f601604;         (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  w 0xca070063;         (* arm_EOR X3 X3 X7 *)
  w 0x2ea680a1;         (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  w 0xca070230;         (* arm_EOR X16 X17 X7 *)
  w 0x6f601464;         (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x3dc02363;         (* arm_LDR Q3 X27 (Immediate_Offset (word 128)) *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x3dc01785;         (* arm_LDR Q5 X28 (Immediate_Offset (word 80)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x4e8358a6;         (* arm_UZP2 Q6 Q5 Q3 32 *)
  w 0xba07018b;         (* arm_ADCS X11 X12 X7 *)
  w 0x0ea12867;         (* arm_XTN Q7 Q3 32 *)
  w 0x9a0701a7;         (* arm_ADC X7 X13 X7 *)
  w 0x0ea128b0;         (* arm_XTN Q16 Q5 32 *)
  w 0xeb050084;         (* arm_SUBS X4 X4 X5 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0x2eb0c0f1;         (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0x2ea6c0f2;         (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  w 0xeb080128;         (* arm_SUBS X8 X9 X8 *)
  w 0x4e835873;         (* arm_UZP2 Q19 Q3 Q3 32 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0x4ea39ca3;         (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x6f00e5e5;         (* arm_MOVI Q5 (word 4294967295) *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xda8520a5;         (* arm_CINV X5 X5 Condition_CC *)
  w 0x2ea6c266;         (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ea02863;         (* arm_UADDLP Q3 Q3 32 *)
  w 0xca050128;         (* arm_EOR X8 X9 X5 *)
  w 0x4e251e45;         (* arm_AND_VEC Q5 Q18 Q5 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x2eb08265;         (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x4f605463;         (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x6f601646;         (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  w 0x9a0500e5;         (* arm_ADC X5 X7 X5 *)
  w 0x2eb080e3;         (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0x4e083c48;         (* arm_UMOV X8 Q2 0 8 *)
  w 0x4e183c09;         (* arm_UMOV X9 Q0 1 8 *)
  w 0x4e183c4b;         (* arm_UMOV X11 Q2 1 8 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0x4e083c8d;         (* arm_UMOV X13 Q4 0 8 *)
  w 0xab090108;         (* arm_ADDS X8 X8 X9 *)
  w 0xba0c0169;         (* arm_ADCS X9 X11 X12 *)
  w 0x9a1f01ab;         (* arm_ADC X11 X13 XZR *)
  w 0xab07010c;         (* arm_ADDS X12 X8 X7 *)
  w 0xba08012d;         (* arm_ADCS X13 X9 X8 *)
  w 0xba090170;         (* arm_ADCS X16 X11 X9 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba090229;         (* arm_ADCS X9 X17 X9 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xa9464770;         (* arm_LDP X16 X17 X27 (Immediate_Offset (iword (&96))) *)
  w 0xa9435393;         (* arm_LDP X19 X20 X28 (Immediate_Offset (iword (&48))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba13018c;         (* arm_ADCS X12 X12 X19 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xf9403370;         (* arm_LDR X16 X27 (Immediate_Offset (word 96)) *)
  w 0xf9403b71;         (* arm_LDR X17 X27 (Immediate_Offset (word 112)) *)
  w 0xf9401b93;         (* arm_LDR X19 X28 (Immediate_Offset (word 48)) *)
  w 0xf9402394;         (* arm_LDR X20 X28 (Immediate_Offset (word 64)) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa946c770;         (* arm_LDP X16 X17 X27 (Immediate_Offset (iword (&104))) *)
  w 0xa943d393;         (* arm_LDP X19 X20 X28 (Immediate_Offset (iword (&56))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba130108;         (* arm_ADCS X8 X8 X19 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa90233e7;         (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bed;         (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba09018c;         (* arm_ADCS X12 X12 X9 *)
  w 0xba0b01ad;         (* arm_ADCS X13 X13 X11 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xca06014a;         (* arm_EOR X10 X10 X6 *)
  w 0xca0601ce;         (* arm_EOR X14 X14 X6 *)
  w 0xca0601ef;         (* arm_EOR X15 X15 X6 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0xba0e018a;         (* arm_ADCS X10 X12 X14 *)
  w 0xba0f01ac;         (* arm_ADCS X12 X13 X15 *)
  w 0xba030103;         (* arm_ADCS X3 X8 X3 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba050165;         (* arm_ADCS X5 X11 X5 *)
  w 0xba060208;         (* arm_ADCS X8 X16 X6 *)
  w 0x9a0603e6;         (* arm_ADC X6 XZR X6 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0x4e183c8b;         (* arm_UMOV X11 Q4 1 8 *)
  w 0x4e083c6d;         (* arm_UMOV X13 Q3 0 8 *)
  w 0x4e083cce;         (* arm_UMOV X14 Q6 0 8 *)
  w 0x4e183c6f;         (* arm_UMOV X15 Q3 1 8 *)
  w 0x4e183cd0;         (* arm_UMOV X16 Q6 1 8 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba0f01cd;         (* arm_ADCS X13 X14 X15 *)
  w 0x9a1f020e;         (* arm_ADC X14 X16 XZR *)
  w 0xab09016f;         (* arm_ADDS X15 X11 X9 *)
  w 0x3dc087bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 528)) *)
  w 0xba0b01b0;         (* arm_ADCS X16 X13 X11 *)
  w 0xba0d01d1;         (* arm_ADCS X17 X14 X13 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9a1f01d3;         (* arm_ADC X19 X14 XZR *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0xba0b022b;         (* arm_ADCS X11 X17 X11 *)
  w 0x3dc08bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 544)) *)
  w 0xba0d026d;         (* arm_ADCS X13 X19 X13 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xa947cf71;         (* arm_LDP X17 X19 X27 (Immediate_Offset (iword (&120))) *)
  w 0xa944d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&72))) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0x3dc08fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 560)) *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0x3dc093ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 576)) *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba13016b;         (* arm_ADCS X11 X11 X19 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0x3dc097bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 592)) *)
  w 0xf9403f71;         (* arm_LDR X17 X27 (Immediate_Offset (word 120)) *)
  w 0xf9404773;         (* arm_LDR X19 X27 (Immediate_Offset (word 136)) *)
  w 0xf9402794;         (* arm_LDR X20 X28 (Immediate_Offset (word 72)) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xf9402f95;         (* arm_LDR X21 X28 (Immediate_Offset (word 88)) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0x3dc09bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 608)) *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x3dc09fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 624)) *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0x3dc0a3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 640)) *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xa9484761;         (* arm_LDP X1 X17 X27 (Immediate_Offset (iword (&128))) *)
  w 0x3dc0a7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 656)) *)
  w 0xa9454f82;         (* arm_LDP X2 X19 X28 (Immediate_Offset (iword (&80))) *)
  w 0xeb110021;         (* arm_SUBS X1 X1 X17 *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb020262;         (* arm_SUBS X2 X19 X2 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0x9b027c33;         (* arm_MUL X19 X1 X2 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xda912222;         (* arm_CINV X2 X17 Condition_CC *)
  w 0xca020021;         (* arm_EOR X1 X1 X2 *)
  w 0xca020271;         (* arm_EOR X17 X19 X2 *)
  w 0x3dc0abba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 672)) *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba0101a1;         (* arm_ADCS X1 X13 X1 *)
  w 0x9a0201c2;         (* arm_ADC X2 X14 X2 *)
  w 0xab09016d;         (* arm_ADDS X13 X11 X9 *)
  w 0x3dc0afbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 688)) *)
  w 0xba0f002e;         (* arm_ADCS X14 X1 X15 *)
  w 0xba100051;         (* arm_ADCS X17 X2 X16 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0x3dc0b3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 704)) *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0xba0f0149;         (* arm_ADCS X9 X10 X15 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba10018a;         (* arm_ADCS X10 X12 X16 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0x3dc0b7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 720)) *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba0100c1;         (* arm_ADCS X1 X6 X1 *)
  w 0x9a0200c2;         (* arm_ADC X2 X6 X2 *)
  w 0xa9422fe6;         (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc0bbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 736)) *)
  w 0xf9401bec;         (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  w 0xd3607c6d;         (* arm_LSL X13 X3 32 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xd360fc6e;         (* arm_LSR X14 X3 32 *)
  w 0xaa0481ce;         (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc8f;         (* arm_LSR X15 X4 32 *)
  w 0x3dc0bfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 752)) *)
  w 0xaa0581ef;         (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0xaa088210;         (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xaa018231;         (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xd360fc33;         (* arm_LSR X19 X1 32 *)
  w 0xaa028273;         (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc54;         (* arm_LSR X20 X2 32 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xab0300c6;         (* arm_ADDS X6 X6 X3 *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0x3dc0c3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 768)) *)
  w 0xba05018c;         (* arm_ADCS X12 X12 X5 *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x3dc0c7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 784)) *)
  w 0xab0301c3;         (* arm_ADDS X3 X14 X3 *)
  w 0xba0401e4;         (* arm_ADCS X4 X15 X4 *)
  w 0xba050205;         (* arm_ADCS X5 X16 X5 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba080228;         (* arm_ADCS X8 X17 X8 *)
  w 0xba010261;         (* arm_ADCS X1 X19 X1 *)
  w 0x3dc0cbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 800)) *)
  w 0xba020282;         (* arm_ADCS X2 X20 X2 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba030183;         (* arm_ADCS X3 X12 X3 *)
  w 0xba0400e4;         (* arm_ADCS X4 X7 X4 *)
  w 0x3dc0cfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 816)) *)
  w 0xba050125;         (* arm_ADCS X5 X9 X5 *)
  w 0xba080147;         (* arm_ADCS X7 X10 X8 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f02c8;         (* arm_ADC X8 X22 XZR *)
  w 0xeb0d00c6;         (* arm_SUBS X6 X6 X13 *)
  w 0x3dc0d3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 832)) *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xfa0f0063;         (* arm_SBCS X3 X3 X15 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xfa1100a5;         (* arm_SBCS X5 X5 X17 *)
  w 0xfa1300e7;         (* arm_SBCS X7 X7 X19 *)
  w 0x3dc0d7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 848)) *)
  w 0xfa140021;         (* arm_SBCS X1 X1 X20 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607c2a;         (* arm_LSL X10 X1 32 *)
  w 0xd360fc2b;         (* arm_LSR X11 X1 32 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xaa02816b;         (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc4c;         (* arm_LSR X12 X2 32 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xaa08818c;         (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  w 0xab0a004d;         (* arm_ADDS X13 X2 X10 *)
  w 0xba0b002e;         (* arm_ADCS X14 X1 X11 *)
  w 0x3dc0dbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 864)) *)
  w 0xba0c0042;         (* arm_ADCS X2 X2 X12 *)
  w 0x9a1f010f;         (* arm_ADC X15 X8 XZR *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xcb080188;         (* arm_SUB X8 X12 X8 *)
  w 0xeb0a0021;         (* arm_SUBS X1 X1 X10 *)
  w 0xfa0b01aa;         (* arm_SBCS X10 X13 X11 *)
  w 0x3dc0dfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 880)) *)
  w 0xfa0801c8;         (* arm_SBCS X8 X14 X8 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xda1f01eb;         (* arm_SBC X11 X15 XZR *)
  w 0xb2407fec;         (* arm_MOV X12 (rvalue (word 4294967295)) *)
  w 0xd280002d;         (* arm_MOV X13 (rvalue (word 1)) *)
  w 0x3dc0e3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 896)) *)
  w 0xeb0c002e;         (* arm_SUBS X14 X1 X12 *)
  w 0xba0c014c;         (* arm_ADCS X12 X10 X12 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba0d010d;         (* arm_ADCS X13 X8 X13 *)
  w 0xba1f004f;         (* arm_ADCS X15 X2 XZR *)
  w 0x9a1f0170;         (* arm_ADC X16 X11 XZR *)
  w 0x3dc0e7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 912)) *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0xba0a012a;         (* arm_ADCS X10 X9 X10 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0b00ab;         (* arm_ADCS X11 X5 X11 *)
  w 0x3dc0ebba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 928)) *)
  w 0x9a1f00f1;         (* arm_ADC X17 X7 XZR *)
  w 0xab0e00c6;         (* arm_ADDS X6 X6 X14 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x3dc0efbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 944)) *)
  w 0xba1000a5;         (* arm_ADCS X5 X5 X16 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a8120c1;         (* arm_CSEL X1 X6 X1 Condition_CS *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0x9a8a2126;         (* arm_CSEL X6 X9 X10 Condition_CS *)
  w 0x9a882063;         (* arm_CSEL X3 X3 X8 Condition_CS *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9a822082;         (* arm_CSEL X2 X4 X2 Condition_CS *)
  w 0x9a8b20a4;         (* arm_CSEL X4 X5 X11 Condition_CS *)
  w 0x9a9120e5;         (* arm_CSEL X5 X7 X17 Condition_CS *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xa9071be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9080be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc0f3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 960)) *)
  w 0xa90917e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94413e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9451be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&80))) *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xa94623e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9402b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&0))) *)
  w 0x3dc0f7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 976)) *)
  w 0xa941338b;         (* arm_LDP X11 X12 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9423b8d;         (* arm_LDP X13 X14 X28 (Immediate_Offset (iword (&32))) *)
  w 0xeb0300c3;         (* arm_SUBS X3 X6 X3 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xfa0400e4;         (* arm_SBCS X4 X7 X4 *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0x3dc0fbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 992)) *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xeb060063;         (* arm_SUBS X3 X3 X6 *)
  w 0xfa060084;         (* arm_SBCS X4 X4 X6 *)
  w 0x3dc0ffbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1008)) *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0xeb0c0127;         (* arm_SUBS X7 X9 X12 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xfa0d0148;         (* arm_SBCS X8 X10 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0x3dc103ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1024)) *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xca0a0129;         (* arm_EOR X9 X9 X10 *)
  w 0xeb0a00e7;         (* arm_SUBS X7 X7 X10 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x3dc107bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1040)) *)
  w 0xda0a0129;         (* arm_SBC X9 X9 X10 *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0x9b077c6a;         (* arm_MUL X10 X3 X7 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x9b097cac;         (* arm_MUL X12 X5 X9 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc013e0;         (* arm_LDR Q0 SP (Immediate_Offset (word 64)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc00381;         (* arm_LDR Q1 X28 (Immediate_Offset (word 0)) *)
  w 0x9bc97caf;         (* arm_UMULH X15 X5 X9 *)
  w 0x4e805822;         (* arm_UZP2 Q2 Q1 Q0 32 *)
  w 0xab0b01ab;         (* arm_ADDS X11 X13 X11 *)
  w 0x0ea12803;         (* arm_XTN Q3 Q0 32 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0x9a1f01ed;         (* arm_ADC X13 X15 XZR *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0xab0a016e;         (* arm_ADDS X14 X11 X10 *)
  w 0x2ea4c065;         (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  w 0xba0b018f;         (* arm_ADCS X15 X12 X11 *)
  w 0x2ea2c066;         (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  w 0xba0c01b0;         (* arm_ADCS X16 X13 X12 *)
  w 0x4e805807;         (* arm_UZP2 Q7 Q0 Q0 32 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0x4ea09c20;         (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xba0b020b;         (* arm_ADCS X11 X16 X11 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0xba0c022c;         (* arm_ADCS X12 X17 X12 *)
  w 0x2ea2c0e2;         (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6ea02800;         (* arm_UADDLP Q0 Q0 32 *)
  w 0xeb040070;         (* arm_SUBS X16 X3 X4 *)
  w 0x4e211cc1;         (* arm_AND_VEC Q1 Q6 Q1 128 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2ea480e1;         (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x4f605400;         (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  w 0xeb070113;         (* arm_SUBS X19 X8 X7 *)
  w 0x6f6014c2;         (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x2ea48060;         (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x6f601422;         (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0x3dc017e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 80)) *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0x3dc00783;         (* arm_LDR Q3 X28 (Immediate_Offset (word 16)) *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0x4e815864;         (* arm_UZP2 Q4 Q3 Q1 32 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0x0ea12825;         (* arm_XTN Q5 Q1 32 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x0ea12866;         (* arm_XTN Q6 Q3 32 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x2ea6c0a7;         (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x2ea4c0b0;         (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x4e815831;         (* arm_UZP2 Q17 Q1 Q1 32 *)
  w 0x9a1101ad;         (* arm_ADC X13 X13 X17 *)
  w 0x4ea19c61;         (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  w 0xeb050063;         (* arm_SUBS X3 X3 X5 *)
  w 0x6f00e5e3;         (* arm_MOVI Q3 (word 4294967295) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0x2ea4c224;         (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0x6ea02821;         (* arm_UADDLP Q1 Q1 32 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0x4e231e03;         (* arm_AND_VEC Q3 Q16 Q3 128 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x2ea68223;         (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4f605421;         (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  w 0xda902207;         (* arm_CINV X7 X16 Condition_CC *)
  w 0x6f601604;         (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  w 0xca070063;         (* arm_EOR X3 X3 X7 *)
  w 0x2ea680a1;         (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  w 0xca070230;         (* arm_EOR X16 X17 X7 *)
  w 0x6f601464;         (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x3dc01be3;         (* arm_LDR Q3 SP (Immediate_Offset (word 96)) *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x3dc00b85;         (* arm_LDR Q5 X28 (Immediate_Offset (word 32)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x4e8358a6;         (* arm_UZP2 Q6 Q5 Q3 32 *)
  w 0xba07018b;         (* arm_ADCS X11 X12 X7 *)
  w 0x0ea12867;         (* arm_XTN Q7 Q3 32 *)
  w 0x9a0701a7;         (* arm_ADC X7 X13 X7 *)
  w 0x0ea128b0;         (* arm_XTN Q16 Q5 32 *)
  w 0xeb050084;         (* arm_SUBS X4 X4 X5 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0x2eb0c0f1;         (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0x2ea6c0f2;         (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  w 0xeb080128;         (* arm_SUBS X8 X9 X8 *)
  w 0x4e835873;         (* arm_UZP2 Q19 Q3 Q3 32 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0x4ea39ca3;         (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x6f00e5e5;         (* arm_MOVI Q5 (word 4294967295) *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xda8520a5;         (* arm_CINV X5 X5 Condition_CC *)
  w 0x2ea6c266;         (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ea02863;         (* arm_UADDLP Q3 Q3 32 *)
  w 0xca050128;         (* arm_EOR X8 X9 X5 *)
  w 0x4e251e45;         (* arm_AND_VEC Q5 Q18 Q5 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x2eb08265;         (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x4f605463;         (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x6f601646;         (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  w 0x9a0500e5;         (* arm_ADC X5 X7 X5 *)
  w 0x2eb080e3;         (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0x4e083c48;         (* arm_UMOV X8 Q2 0 8 *)
  w 0x4e183c09;         (* arm_UMOV X9 Q0 1 8 *)
  w 0x4e183c4b;         (* arm_UMOV X11 Q2 1 8 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0x4e083c8d;         (* arm_UMOV X13 Q4 0 8 *)
  w 0xab090108;         (* arm_ADDS X8 X8 X9 *)
  w 0xba0c0169;         (* arm_ADCS X9 X11 X12 *)
  w 0x9a1f01ab;         (* arm_ADC X11 X13 XZR *)
  w 0xab07010c;         (* arm_ADDS X12 X8 X7 *)
  w 0xba08012d;         (* arm_ADCS X13 X9 X8 *)
  w 0xba090170;         (* arm_ADCS X16 X11 X9 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba090229;         (* arm_ADCS X9 X17 X9 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xa94447f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9405393;         (* arm_LDP X19 X20 X28 (Immediate_Offset (iword (&0))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba13018c;         (* arm_ADCS X12 X12 X19 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xf94023f0;         (* arm_LDR X16 SP (Immediate_Offset (word 64)) *)
  w 0xf9402bf1;         (* arm_LDR X17 SP (Immediate_Offset (word 80)) *)
  w 0xf9400393;         (* arm_LDR X19 X28 (Immediate_Offset (word 0)) *)
  w 0xf9400b94;         (* arm_LDR X20 X28 (Immediate_Offset (word 16)) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa944c7f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&72))) *)
  w 0xa940d393;         (* arm_LDP X19 X20 X28 (Immediate_Offset (iword (&8))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba130108;         (* arm_ADCS X8 X8 X19 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa90233e7;         (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bed;         (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba09018c;         (* arm_ADCS X12 X12 X9 *)
  w 0xba0b01ad;         (* arm_ADCS X13 X13 X11 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xca06014a;         (* arm_EOR X10 X10 X6 *)
  w 0xca0601ce;         (* arm_EOR X14 X14 X6 *)
  w 0xca0601ef;         (* arm_EOR X15 X15 X6 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0xba0e018a;         (* arm_ADCS X10 X12 X14 *)
  w 0xba0f01ac;         (* arm_ADCS X12 X13 X15 *)
  w 0xba030103;         (* arm_ADCS X3 X8 X3 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba050165;         (* arm_ADCS X5 X11 X5 *)
  w 0xba060208;         (* arm_ADCS X8 X16 X6 *)
  w 0x9a0603e6;         (* arm_ADC X6 XZR X6 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0x4e183c8b;         (* arm_UMOV X11 Q4 1 8 *)
  w 0x4e083c6d;         (* arm_UMOV X13 Q3 0 8 *)
  w 0x4e083cce;         (* arm_UMOV X14 Q6 0 8 *)
  w 0x4e183c6f;         (* arm_UMOV X15 Q3 1 8 *)
  w 0x4e183cd0;         (* arm_UMOV X16 Q6 1 8 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba0f01cd;         (* arm_ADCS X13 X14 X15 *)
  w 0x9a1f020e;         (* arm_ADC X14 X16 XZR *)
  w 0x3dc10bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1056)) *)
  w 0xab09016f;         (* arm_ADDS X15 X11 X9 *)
  w 0xba0b01b0;         (* arm_ADCS X16 X13 X11 *)
  w 0xba0d01d1;         (* arm_ADCS X17 X14 X13 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9a1f01d3;         (* arm_ADC X19 X14 XZR *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0x3dc10fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1072)) *)
  w 0xba0b022b;         (* arm_ADCS X11 X17 X11 *)
  w 0xba0d026d;         (* arm_ADCS X13 X19 X13 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xa945cff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&88))) *)
  w 0xa941d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&24))) *)
  w 0x3dc113ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1088)) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x3dc117bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1104)) *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0x3dc11bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1120)) *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba13016b;         (* arm_ADCS X11 X11 X19 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x3dc11fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1136)) *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xf9402ff1;         (* arm_LDR X17 SP (Immediate_Offset (word 88)) *)
  w 0xf94037f3;         (* arm_LDR X19 SP (Immediate_Offset (word 104)) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xf9400f94;         (* arm_LDR X20 X28 (Immediate_Offset (word 24)) *)
  w 0xf9401795;         (* arm_LDR X21 X28 (Immediate_Offset (word 40)) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x3dc123ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1152)) *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0x3dc127bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1168)) *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xa94647e1;         (* arm_LDP X1 X17 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc12bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1184)) *)
  w 0xa9424f82;         (* arm_LDP X2 X19 X28 (Immediate_Offset (iword (&32))) *)
  w 0xeb110021;         (* arm_SUBS X1 X1 X17 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb020262;         (* arm_SUBS X2 X19 X2 *)
  w 0x3dc12fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1200)) *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0x9b027c33;         (* arm_MUL X19 X1 X2 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xda912222;         (* arm_CINV X2 X17 Condition_CC *)
  w 0xca020021;         (* arm_EOR X1 X1 X2 *)
  w 0x3dc133ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1216)) *)
  w 0xca020271;         (* arm_EOR X17 X19 X2 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0101a1;         (* arm_ADCS X1 X13 X1 *)
  w 0x9a0201c2;         (* arm_ADC X2 X14 X2 *)
  w 0x3dc137bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1232)) *)
  w 0xab09016d;         (* arm_ADDS X13 X11 X9 *)
  w 0xba0f002e;         (* arm_ADCS X14 X1 X15 *)
  w 0xba100051;         (* arm_ADCS X17 X2 X16 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0xba0f0149;         (* arm_ADCS X9 X10 X15 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba10018a;         (* arm_ADCS X10 X12 X16 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0x3dc13bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1248)) *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba0100c1;         (* arm_ADCS X1 X6 X1 *)
  w 0x9a0200c2;         (* arm_ADC X2 X6 X2 *)
  w 0x3dc13fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1264)) *)
  w 0xa9422fe6;         (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9401bec;         (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  w 0xd3607c6d;         (* arm_LSL X13 X3 32 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xd360fc6e;         (* arm_LSR X14 X3 32 *)
  w 0xaa0481ce;         (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  w 0x3dc143ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1280)) *)
  w 0xd360fc8f;         (* arm_LSR X15 X4 32 *)
  w 0xaa0581ef;         (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xaa088210;         (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0x3dc147bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1296)) *)
  w 0xaa018231;         (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  w 0xd360fc33;         (* arm_LSR X19 X1 32 *)
  w 0xaa028273;         (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xd360fc54;         (* arm_LSR X20 X2 32 *)
  w 0xab0300c6;         (* arm_ADDS X6 X6 X3 *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0x3dc14bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1312)) *)
  w 0xba05018c;         (* arm_ADCS X12 X12 X5 *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x3dc14fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1328)) *)
  w 0xab0301c3;         (* arm_ADDS X3 X14 X3 *)
  w 0xba0401e4;         (* arm_ADCS X4 X15 X4 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba050205;         (* arm_ADCS X5 X16 X5 *)
  w 0xba080228;         (* arm_ADCS X8 X17 X8 *)
  w 0xba010261;         (* arm_ADCS X1 X19 X1 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba020282;         (* arm_ADCS X2 X20 X2 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba030183;         (* arm_ADCS X3 X12 X3 *)
  w 0xba0400e4;         (* arm_ADCS X4 X7 X4 *)
  w 0x3dc153ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1344)) *)
  w 0xba050125;         (* arm_ADCS X5 X9 X5 *)
  w 0xba080147;         (* arm_ADCS X7 X10 X8 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f02c8;         (* arm_ADC X8 X22 XZR *)
  w 0x3dc157bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1360)) *)
  w 0xeb0d00c6;         (* arm_SUBS X6 X6 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xfa0f0063;         (* arm_SBCS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xfa1100a5;         (* arm_SBCS X5 X5 X17 *)
  w 0x3dc15bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1376)) *)
  w 0xfa1300e7;         (* arm_SBCS X7 X7 X19 *)
  w 0xfa140021;         (* arm_SBCS X1 X1 X20 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607c2a;         (* arm_LSL X10 X1 32 *)
  w 0x3dc15fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1392)) *)
  w 0xd360fc2b;         (* arm_LSR X11 X1 32 *)
  w 0xaa02816b;         (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc4c;         (* arm_LSR X12 X2 32 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xaa08818c;         (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  w 0xab0a004d;         (* arm_ADDS X13 X2 X10 *)
  w 0x3dc163ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1408)) *)
  w 0xba0b002e;         (* arm_ADCS X14 X1 X11 *)
  w 0xba0c0042;         (* arm_ADCS X2 X2 X12 *)
  w 0x9a1f010f;         (* arm_ADC X15 X8 XZR *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xcb080188;         (* arm_SUB X8 X12 X8 *)
  w 0xeb0a0021;         (* arm_SUBS X1 X1 X10 *)
  w 0x3dc167bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1424)) *)
  w 0xfa0b01aa;         (* arm_SBCS X10 X13 X11 *)
  w 0xfa0801c8;         (* arm_SBCS X8 X14 X8 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xda1f01eb;         (* arm_SBC X11 X15 XZR *)
  w 0xb2407fec;         (* arm_MOV X12 (rvalue (word 4294967295)) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xd280002d;         (* arm_MOV X13 (rvalue (word 1)) *)
  w 0xeb0c002e;         (* arm_SUBS X14 X1 X12 *)
  w 0xba0c014c;         (* arm_ADCS X12 X10 X12 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba0d010d;         (* arm_ADCS X13 X8 X13 *)
  w 0xba1f004f;         (* arm_ADCS X15 X2 XZR *)
  w 0x3dc16bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1440)) *)
  w 0x9a1f0170;         (* arm_ADC X16 X11 XZR *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0xba0a012a;         (* arm_ADCS X10 X9 X10 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0b00ab;         (* arm_ADCS X11 X5 X11 *)
  w 0x3dc16fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1456)) *)
  w 0x9a1f00f1;         (* arm_ADC X17 X7 XZR *)
  w 0xab0e00c6;         (* arm_ADDS X6 X6 X14 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x3dc173ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1472)) *)
  w 0xba1000a5;         (* arm_ADCS X5 X5 X16 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9a8120c1;         (* arm_CSEL X1 X6 X1 Condition_CS *)
  w 0x9a8a2126;         (* arm_CSEL X6 X9 X10 Condition_CS *)
  w 0x9a882063;         (* arm_CSEL X3 X3 X8 Condition_CS *)
  w 0x3dc177bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1488)) *)
  w 0x9a822082;         (* arm_CSEL X2 X4 X2 Condition_CS *)
  w 0x9a8b20a4;         (* arm_CSEL X4 X5 X11 Condition_CS *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9a9120e5;         (* arm_CSEL X5 X7 X17 Condition_CS *)
  w 0xa90a1be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b0be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&176))) *)
  w 0x3dc17bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1504)) *)
  w 0xa90c17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94413e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&64))) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xa9451be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94623e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9472be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc17fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1520)) *)
  w 0xa94833eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9493bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&144))) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xeb0300c3;         (* arm_SUBS X3 X6 X3 *)
  w 0xfa0400e4;         (* arm_SBCS X4 X7 X4 *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xeb060063;         (* arm_SUBS X3 X3 X6 *)
  w 0x3dc183ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1536)) *)
  w 0xfa060084;         (* arm_SBCS X4 X4 X6 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0xeb0c0127;         (* arm_SUBS X7 X9 X12 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xfa0d0148;         (* arm_SBCS X8 X10 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0x3dc187bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1552)) *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xca0a0129;         (* arm_EOR X9 X9 X10 *)
  w 0xeb0a00e7;         (* arm_SUBS X7 X7 X10 *)
  w 0x3dc18bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1568)) *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda0a0129;         (* arm_SBC X9 X9 X10 *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9b077c6a;         (* arm_MUL X10 X3 X7 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x3dc18fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1584)) *)
  w 0x9b097cac;         (* arm_MUL X12 X5 X9 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc013e0;         (* arm_LDR Q0 SP (Immediate_Offset (word 64)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc01fe1;         (* arm_LDR Q1 SP (Immediate_Offset (word 112)) *)
  w 0x9bc97caf;         (* arm_UMULH X15 X5 X9 *)
  w 0x4e805822;         (* arm_UZP2 Q2 Q1 Q0 32 *)
  w 0xab0b01ab;         (* arm_ADDS X11 X13 X11 *)
  w 0x0ea12803;         (* arm_XTN Q3 Q0 32 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0x9a1f01ed;         (* arm_ADC X13 X15 XZR *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0xab0a016e;         (* arm_ADDS X14 X11 X10 *)
  w 0x2ea4c065;         (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  w 0xba0b018f;         (* arm_ADCS X15 X12 X11 *)
  w 0x2ea2c066;         (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  w 0xba0c01b0;         (* arm_ADCS X16 X13 X12 *)
  w 0x4e805807;         (* arm_UZP2 Q7 Q0 Q0 32 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0x4ea09c20;         (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xba0b020b;         (* arm_ADCS X11 X16 X11 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0xba0c022c;         (* arm_ADCS X12 X17 X12 *)
  w 0x2ea2c0e2;         (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6ea02800;         (* arm_UADDLP Q0 Q0 32 *)
  w 0xeb040070;         (* arm_SUBS X16 X3 X4 *)
  w 0x4e211cc1;         (* arm_AND_VEC Q1 Q6 Q1 128 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2ea480e1;         (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x4f605400;         (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  w 0xeb070113;         (* arm_SUBS X19 X8 X7 *)
  w 0x6f6014c2;         (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x2ea48060;         (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x6f601422;         (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0x3dc017e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 80)) *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0x3dc023e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 128)) *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0x4e815864;         (* arm_UZP2 Q4 Q3 Q1 32 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0x0ea12825;         (* arm_XTN Q5 Q1 32 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x0ea12866;         (* arm_XTN Q6 Q3 32 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x2ea6c0a7;         (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x2ea4c0b0;         (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x4e815831;         (* arm_UZP2 Q17 Q1 Q1 32 *)
  w 0x9a1101ad;         (* arm_ADC X13 X13 X17 *)
  w 0x4ea19c61;         (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  w 0xeb050063;         (* arm_SUBS X3 X3 X5 *)
  w 0x6f00e5e3;         (* arm_MOVI Q3 (word 4294967295) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0x2ea4c224;         (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0x6ea02821;         (* arm_UADDLP Q1 Q1 32 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0x4e231e03;         (* arm_AND_VEC Q3 Q16 Q3 128 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x2ea68223;         (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4f605421;         (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  w 0xda902207;         (* arm_CINV X7 X16 Condition_CC *)
  w 0x6f601604;         (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  w 0xca070063;         (* arm_EOR X3 X3 X7 *)
  w 0x2ea680a1;         (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  w 0xca070230;         (* arm_EOR X16 X17 X7 *)
  w 0x6f601464;         (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x3dc01be3;         (* arm_LDR Q3 SP (Immediate_Offset (word 96)) *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x3dc027e5;         (* arm_LDR Q5 SP (Immediate_Offset (word 144)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x4e8358a6;         (* arm_UZP2 Q6 Q5 Q3 32 *)
  w 0xba07018b;         (* arm_ADCS X11 X12 X7 *)
  w 0x0ea12867;         (* arm_XTN Q7 Q3 32 *)
  w 0x9a0701a7;         (* arm_ADC X7 X13 X7 *)
  w 0x0ea128b0;         (* arm_XTN Q16 Q5 32 *)
  w 0xeb050084;         (* arm_SUBS X4 X4 X5 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0x2eb0c0f1;         (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0x2ea6c0f2;         (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  w 0xeb080128;         (* arm_SUBS X8 X9 X8 *)
  w 0x4e835873;         (* arm_UZP2 Q19 Q3 Q3 32 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0x4ea39ca3;         (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x6f00e5e5;         (* arm_MOVI Q5 (word 4294967295) *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xda8520a5;         (* arm_CINV X5 X5 Condition_CC *)
  w 0x2ea6c266;         (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ea02863;         (* arm_UADDLP Q3 Q3 32 *)
  w 0xca050128;         (* arm_EOR X8 X9 X5 *)
  w 0x4e251e45;         (* arm_AND_VEC Q5 Q18 Q5 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x2eb08265;         (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x4f605463;         (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x6f601646;         (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  w 0x9a0500e5;         (* arm_ADC X5 X7 X5 *)
  w 0x2eb080e3;         (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0x4e083c48;         (* arm_UMOV X8 Q2 0 8 *)
  w 0x4e183c09;         (* arm_UMOV X9 Q0 1 8 *)
  w 0x4e183c4b;         (* arm_UMOV X11 Q2 1 8 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0x4e083c8d;         (* arm_UMOV X13 Q4 0 8 *)
  w 0xab090108;         (* arm_ADDS X8 X8 X9 *)
  w 0xba0c0169;         (* arm_ADCS X9 X11 X12 *)
  w 0x9a1f01ab;         (* arm_ADC X11 X13 XZR *)
  w 0xab07010c;         (* arm_ADDS X12 X8 X7 *)
  w 0xba08012d;         (* arm_ADCS X13 X9 X8 *)
  w 0xba090170;         (* arm_ADCS X16 X11 X9 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba090229;         (* arm_ADCS X9 X17 X9 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xa94447f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94753f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&112))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba13018c;         (* arm_ADCS X12 X12 X19 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xf94023f0;         (* arm_LDR X16 SP (Immediate_Offset (word 64)) *)
  w 0xf9402bf1;         (* arm_LDR X17 SP (Immediate_Offset (word 80)) *)
  w 0xf9403bf3;         (* arm_LDR X19 SP (Immediate_Offset (word 112)) *)
  w 0xf94043f4;         (* arm_LDR X20 SP (Immediate_Offset (word 128)) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa944c7f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&72))) *)
  w 0xa947d3f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&120))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba130108;         (* arm_ADCS X8 X8 X19 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa90233e7;         (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bed;         (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba09018c;         (* arm_ADCS X12 X12 X9 *)
  w 0xba0b01ad;         (* arm_ADCS X13 X13 X11 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xca06014a;         (* arm_EOR X10 X10 X6 *)
  w 0xca0601ce;         (* arm_EOR X14 X14 X6 *)
  w 0xca0601ef;         (* arm_EOR X15 X15 X6 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0xba0e018a;         (* arm_ADCS X10 X12 X14 *)
  w 0xba0f01ac;         (* arm_ADCS X12 X13 X15 *)
  w 0xba030103;         (* arm_ADCS X3 X8 X3 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba050165;         (* arm_ADCS X5 X11 X5 *)
  w 0xba060208;         (* arm_ADCS X8 X16 X6 *)
  w 0x9a0603e6;         (* arm_ADC X6 XZR X6 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0x4e183c8b;         (* arm_UMOV X11 Q4 1 8 *)
  w 0x4e083c6d;         (* arm_UMOV X13 Q3 0 8 *)
  w 0x4e083cce;         (* arm_UMOV X14 Q6 0 8 *)
  w 0x4e183c6f;         (* arm_UMOV X15 Q3 1 8 *)
  w 0x4e183cd0;         (* arm_UMOV X16 Q6 1 8 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba0f01cd;         (* arm_ADCS X13 X14 X15 *)
  w 0x3dc193ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1600)) *)
  w 0x9a1f020e;         (* arm_ADC X14 X16 XZR *)
  w 0xab09016f;         (* arm_ADDS X15 X11 X9 *)
  w 0xba0b01b0;         (* arm_ADCS X16 X13 X11 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0d01d1;         (* arm_ADCS X17 X14 X13 *)
  w 0x9a1f01d3;         (* arm_ADC X19 X14 XZR *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0x3dc197bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1616)) *)
  w 0xba0b022b;         (* arm_ADCS X11 X17 X11 *)
  w 0xba0d026d;         (* arm_ADCS X13 X19 X13 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xa945cff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&88))) *)
  w 0xa948d7f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&136))) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x3dc19bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1632)) *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0x3dc19fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1648)) *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba13016b;         (* arm_ADCS X11 X11 X19 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x3dc1a3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1664)) *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xf9402ff1;         (* arm_LDR X17 SP (Immediate_Offset (word 88)) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xf94037f3;         (* arm_LDR X19 SP (Immediate_Offset (word 104)) *)
  w 0xf94047f4;         (* arm_LDR X20 SP (Immediate_Offset (word 136)) *)
  w 0xf9404ff5;         (* arm_LDR X21 SP (Immediate_Offset (word 152)) *)
  w 0x3dc1a7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1680)) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x3dc1abba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1696)) *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0x3dc1afbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1712)) *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xa94647e1;         (* arm_LDP X1 X17 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9494fe2;         (* arm_LDP X2 X19 SP (Immediate_Offset (iword (&144))) *)
  w 0xeb110021;         (* arm_SUBS X1 X1 X17 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x3dc1b3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1728)) *)
  w 0xeb020262;         (* arm_SUBS X2 X19 X2 *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0x9b027c33;         (* arm_MUL X19 X1 X2 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xda912222;         (* arm_CINV X2 X17 Condition_CC *)
  w 0x3dc1b7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1744)) *)
  w 0xca020021;         (* arm_EOR X1 X1 X2 *)
  w 0xca020271;         (* arm_EOR X17 X19 X2 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba0101a1;         (* arm_ADCS X1 X13 X1 *)
  w 0x3dc1bbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1760)) *)
  w 0x9a0201c2;         (* arm_ADC X2 X14 X2 *)
  w 0xab09016d;         (* arm_ADDS X13 X11 X9 *)
  w 0xba0f002e;         (* arm_ADCS X14 X1 X15 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba100051;         (* arm_ADCS X17 X2 X16 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0x3dc1bfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1776)) *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba0f0149;         (* arm_ADCS X9 X10 X15 *)
  w 0xba10018a;         (* arm_ADCS X10 X12 X16 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0x3dc1c3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1792)) *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xba0100c1;         (* arm_ADCS X1 X6 X1 *)
  w 0x9a0200c2;         (* arm_ADC X2 X6 X2 *)
  w 0x3dc1c7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1808)) *)
  w 0xa9422fe6;         (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9401bec;         (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xd3607c6d;         (* arm_LSL X13 X3 32 *)
  w 0xd360fc6e;         (* arm_LSR X14 X3 32 *)
  w 0xaa0481ce;         (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xd360fc8f;         (* arm_LSR X15 X4 32 *)
  w 0xaa0581ef;         (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0xaa088210;         (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0x3dc1cbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1824)) *)
  w 0xaa018231;         (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  w 0xd360fc33;         (* arm_LSR X19 X1 32 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xaa028273;         (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc54;         (* arm_LSR X20 X2 32 *)
  w 0xab0300c6;         (* arm_ADDS X6 X6 X3 *)
  w 0x3dc1cfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1840)) *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0xba05018c;         (* arm_ADCS X12 X12 X5 *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x3dc1d3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1856)) *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xab0301c3;         (* arm_ADDS X3 X14 X3 *)
  w 0xba0401e4;         (* arm_ADCS X4 X15 X4 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba050205;         (* arm_ADCS X5 X16 X5 *)
  w 0xba080228;         (* arm_ADCS X8 X17 X8 *)
  w 0x3dc1d7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1872)) *)
  w 0xba010261;         (* arm_ADCS X1 X19 X1 *)
  w 0xba020282;         (* arm_ADCS X2 X20 X2 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba030183;         (* arm_ADCS X3 X12 X3 *)
  w 0x3dc1dbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1888)) *)
  w 0xba0400e4;         (* arm_ADCS X4 X7 X4 *)
  w 0xba050125;         (* arm_ADCS X5 X9 X5 *)
  w 0xba080147;         (* arm_ADCS X7 X10 X8 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x3dc1dfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1904)) *)
  w 0x9a1f02c8;         (* arm_ADC X8 X22 XZR *)
  w 0xeb0d00c6;         (* arm_SUBS X6 X6 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xfa0f0063;         (* arm_SBCS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xfa1100a5;         (* arm_SBCS X5 X5 X17 *)
  w 0xfa1300e7;         (* arm_SBCS X7 X7 X19 *)
  w 0xfa140021;         (* arm_SBCS X1 X1 X20 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607c2a;         (* arm_LSL X10 X1 32 *)
  w 0x3dc1e3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1920)) *)
  w 0xd360fc2b;         (* arm_LSR X11 X1 32 *)
  w 0xaa02816b;         (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xd360fc4c;         (* arm_LSR X12 X2 32 *)
  w 0xaa08818c;         (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  w 0xab0a004d;         (* arm_ADDS X13 X2 X10 *)
  w 0x3dc1e7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1936)) *)
  w 0xba0b002e;         (* arm_ADCS X14 X1 X11 *)
  w 0xba0c0042;         (* arm_ADCS X2 X2 X12 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0x9a1f010f;         (* arm_ADC X15 X8 XZR *)
  w 0xcb080188;         (* arm_SUB X8 X12 X8 *)
  w 0xeb0a0021;         (* arm_SUBS X1 X1 X10 *)
  w 0x3dc1ebba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1952)) *)
  w 0xfa0b01aa;         (* arm_SBCS X10 X13 X11 *)
  w 0xfa0801c8;         (* arm_SBCS X8 X14 X8 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f01eb;         (* arm_SBC X11 X15 XZR *)
  w 0xb2407fec;         (* arm_MOV X12 (rvalue (word 4294967295)) *)
  w 0x3dc1efbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 1968)) *)
  w 0xd280002d;         (* arm_MOV X13 (rvalue (word 1)) *)
  w 0xeb0c002e;         (* arm_SUBS X14 X1 X12 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba0c014c;         (* arm_ADCS X12 X10 X12 *)
  w 0xba0d010d;         (* arm_ADCS X13 X8 X13 *)
  w 0xba1f004f;         (* arm_ADCS X15 X2 XZR *)
  w 0x3dc1f3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 1984)) *)
  w 0x9a1f0170;         (* arm_ADC X16 X11 XZR *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0a012a;         (* arm_ADCS X10 X9 X10 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0x3dc1f7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2000)) *)
  w 0xba0b00ab;         (* arm_ADCS X11 X5 X11 *)
  w 0x9a1f00f1;         (* arm_ADC X17 X7 XZR *)
  w 0xab0e00c6;         (* arm_ADDS X6 X6 X14 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0xba1000a5;         (* arm_ADCS X5 X5 X16 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0x9a8120c1;         (* arm_CSEL X1 X6 X1 Condition_CS *)
  w 0x9a8a2126;         (* arm_CSEL X6 X9 X10 Condition_CS *)
  w 0x3dc1fbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2016)) *)
  w 0x9a882063;         (* arm_CSEL X3 X3 X8 Condition_CS *)
  w 0x9a822082;         (* arm_CSEL X2 X4 X2 Condition_CS *)
  w 0x9a8b20a4;         (* arm_CSEL X4 X5 X11 Condition_CS *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9a9120e5;         (* arm_CSEL X5 X7 X17 Condition_CS *)
  w 0xa9071be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc1ffbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2032)) *)
  w 0xa9080be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90917e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xa9400f64;         (* arm_LDP X4 X3 X27 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc203ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2048)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9410f64;         (* arm_LDP X4 X3 X27 (Immediate_Offset (iword (&16))) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc207bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2064)) *)
  w 0xa94c2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9420f64;         (* arm_LDP X4 X3 X27 (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x3dc20bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2080)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x3dc20fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2096)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xa9131be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa91423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xa9152be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9430f64;         (* arm_LDP X4 X3 X27 (Immediate_Offset (iword (&48))) *)
  w 0x3dc213ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2112)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xa94823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9440f64;         (* arm_LDP X4 X3 X27 (Immediate_Offset (iword (&64))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x3dc217bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2128)) *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9492be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&144))) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xa9450f64;         (* arm_LDP X4 X3 X27 (Immediate_Offset (iword (&80))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x3dc21bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2144)) *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0x3dc21fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2160)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x3dc223ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2176)) *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9071be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xa90823e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9092be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc227bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2192)) *)
  w 0xa95313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&304))) *)
  w 0x6f00e5e0;         (* arm_MOVI Q0 (word 4294967295) *)
  w 0xa9541be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xeb060069;         (* arm_SUBS X9 X3 X6 *)
  w 0x3dc04fe1;         (* arm_LDR Q1 SP (Immediate_Offset (word 304)) *)
  w 0xfa07008a;         (* arm_SBCS X10 X4 X7 *)
  w 0xfa0800ab;         (* arm_SBCS X11 X5 X8 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0xca0c0129;         (* arm_EOR X9 X9 X12 *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xda0c016b;         (* arm_SBC X11 X11 X12 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x9b047c6c;         (* arm_MUL X12 X3 X4 *)
  w 0x9bc47c6d;         (* arm_UMULH X13 X3 X4 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x9bc57c63;         (* arm_UMULH X3 X3 X5 *)
  w 0x9b057c8f;         (* arm_MUL X15 X4 X5 *)
  w 0x9bc57c84;         (* arm_UMULH X4 X4 X5 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0xab0e01a5;         (* arm_ADDS X5 X13 X14 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0500a5;         (* arm_ADCS X5 X5 X5 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c2e;         (* arm_UMOV X14 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c4f;         (* arm_UMOV X15 Q2 0 8 *)
  w 0x4e183c30;         (* arm_UMOV X16 Q1 1 8 *)
  w 0x4e183c51;         (* arm_UMOV X17 Q2 1 8 *)
  w 0x3dc053e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 320)) *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c33;         (* arm_UMOV X19 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c54;         (* arm_UMOV X20 Q2 0 8 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0x3dc057e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 336)) *)
  w 0xba1000a1;         (* arm_ADCS X1 X5 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x6e034064;         (* arm_EXT Q4 Q3 Q3 64 *)
  w 0x9a1401a5;         (* arm_ADC X5 X13 X20 *)
  w 0xab0301cd;         (* arm_ADDS X13 X14 X3 *)
  w 0xba04018f;         (* arm_ADCS X15 X12 X4 *)
  w 0x0f208465;         (* arm_SHRN Q5 Q3 32 32 *)
  w 0xba050030;         (* arm_ADCS X16 X1 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x0e843863;         (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0x9b077cd3;         (* arm_MUL X19 X6 X7 *)
  w 0x2ea5c0a4;         (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0x2ea3c0a5;         (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  w 0x9b087cf6;         (* arm_MUL X22 X7 X8 *)
  w 0x9bc87ce7;         (* arm_UMULH X7 X7 X8 *)
  w 0xab150288;         (* arm_ADDS X8 X20 X21 *)
  w 0x2ea3c063;         (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  w 0xba1600c6;         (* arm_ADCS X6 X6 X22 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0x4ea51ca6;         (* arm_MOV_VEC Q6 Q5 128 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0xba0600c6;         (* arm_ADCS X6 X6 X6 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0x6f601466;         (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x4e183c35;         (* arm_UMOV X21 Q1 1 8 *)
  w 0x4e183c56;         (* arm_UMOV X22 Q2 1 8 *)
  w 0x4e201cc0;         (* arm_AND_VEC Q0 Q6 Q0 128 *)
  w 0x4ee58400;         (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  w 0x6f601404;         (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  w 0x6f605403;         (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  w 0x4e083c77;         (* arm_UMOV X23 Q3 0 8 *)
  w 0x6f6014c4;         (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  w 0x4e083c98;         (* arm_UMOV X24 Q4 0 8 *)
  w 0x4e183c79;         (* arm_UMOV X25 Q3 1 8 *)
  w 0x4e183c9a;         (* arm_UMOV X26 Q4 1 8 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0xba1800c6;         (* arm_ADCS X6 X6 X24 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba1900e7;         (* arm_ADCS X7 X7 X25 *)
  w 0x9a1a0294;         (* arm_ADC X20 X20 X26 *)
  w 0xab1500d6;         (* arm_ADDS X22 X6 X21 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba1300f7;         (* arm_ADCS X23 X7 X19 *)
  w 0xba080298;         (* arm_ADCS X24 X20 X8 *)
  w 0x3dc22bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2208)) *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a1f0294;         (* arm_ADC X20 X20 XZR *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x3dc22fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2224)) *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0xba0703e7;         (* arm_ADCS X7 XZR X7 *)
  w 0x3dc233ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2240)) *)
  w 0x9a1403f0;         (* arm_ADC X16 XZR X20 *)
  w 0x9b0a7d31;         (* arm_MUL X17 X9 X10 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9bca7d33;         (* arm_UMULH X19 X9 X10 *)
  w 0x9b0b7d34;         (* arm_MUL X20 X9 X11 *)
  w 0x9bcb7d35;         (* arm_UMULH X21 X9 X11 *)
  w 0x3dc237bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2256)) *)
  w 0x9b0b7d56;         (* arm_MUL X22 X10 X11 *)
  w 0x9bcb7d57;         (* arm_UMULH X23 X10 X11 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xab140273;         (* arm_ADDS X19 X19 X20 *)
  w 0xba1602b4;         (* arm_ADCS X20 X21 X22 *)
  w 0x9a1f02f5;         (* arm_ADC X21 X23 XZR *)
  w 0x3dc23bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2272)) *)
  w 0xab110231;         (* arm_ADDS X17 X17 X17 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x3dc23fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2288)) *)
  w 0x9b097d37;         (* arm_MUL X23 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0x9b0a7d58;         (* arm_MUL X24 X10 X10 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x9b0b7d79;         (* arm_MUL X25 X11 X11 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab090229;         (* arm_ADDS X9 X17 X9 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba180271;         (* arm_ADCS X17 X19 X24 *)
  w 0xba0a028a;         (* arm_ADCS X10 X20 X10 *)
  w 0xba1902b3;         (* arm_ADCS X19 X21 X25 *)
  w 0x3dc243ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2304)) *)
  w 0x9a0b02cb;         (* arm_ADC X11 X22 X11 *)
  w 0xeb1701ad;         (* arm_SUBS X13 X13 X23 *)
  w 0xfa0901e9;         (* arm_SBCS X9 X15 X9 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x3dc247bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2320)) *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa0b00a5;         (* arm_SBCS X5 X5 X11 *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020a;         (* arm_SBC X10 X16 XZR *)
  w 0x3dc24bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2336)) *)
  w 0xd3607c6b;         (* arm_LSL X11 X3 32 *)
  w 0xd360fc6f;         (* arm_LSR X15 X3 32 *)
  w 0xaa0481ef;         (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xd360fc90;         (* arm_LSR X16 X4 32 *)
  w 0xaa058210;         (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  w 0x3dc24fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2352)) *)
  w 0xd360fcb1;         (* arm_LSR X17 X5 32 *)
  w 0xaa068231;         (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  w 0xd360fcd3;         (* arm_LSR X19 X6 32 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xaa078273;         (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  w 0xd360fcf4;         (* arm_LSR X20 X7 32 *)
  w 0x3dc253ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2368)) *)
  w 0xaa0a8294;         (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  w 0xd360fd55;         (* arm_LSR X21 X10 32 *)
  w 0xab0301ce;         (* arm_ADDS X14 X14 X3 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0x3dc257bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2384)) *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0xba070129;         (* arm_ADCS X9 X9 X7 *)
  w 0xba0a0108;         (* arm_ADCS X8 X8 X10 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0301e3;         (* arm_ADDS X3 X15 X3 *)
  w 0xba040204;         (* arm_ADCS X4 X16 X4 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba070287;         (* arm_ADCS X7 X20 X7 *)
  w 0xba0a02aa;         (* arm_ADCS X10 X21 X10 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x3dc25bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2400)) *)
  w 0xab0b018c;         (* arm_ADDS X12 X12 X11 *)
  w 0xba030021;         (* arm_ADCS X1 X1 X3 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba0401a3;         (* arm_ADCS X3 X13 X4 *)
  w 0xba050124;         (* arm_ADCS X4 X9 X5 *)
  w 0xba060105;         (* arm_ADCS X5 X8 X6 *)
  w 0x3dc25fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2416)) *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0xba1f0147;         (* arm_ADCS X7 X10 XZR *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0x9a1f02e8;         (* arm_ADC X8 X23 XZR *)
  w 0xeb0b01c9;         (* arm_SUBS X9 X14 X11 *)
  w 0xfa0f018a;         (* arm_SBCS X10 X12 X15 *)
  w 0x3dc263ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2432)) *)
  w 0xfa100021;         (* arm_SBCS X1 X1 X16 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa1400a5;         (* arm_SBCS X5 X5 X20 *)
  w 0xfa1500c6;         (* arm_SBCS X6 X6 X21 *)
  w 0x3dc267bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2448)) *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xd3607ccb;         (* arm_LSL X11 X6 32 *)
  w 0xd360fccc;         (* arm_LSR X12 X6 32 *)
  w 0xaa07818c;         (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  w 0x3dc26bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2464)) *)
  w 0xd360fced;         (* arm_LSR X13 X7 32 *)
  w 0xaa0881ad;         (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  w 0xab0b00ee;         (* arm_ADDS X14 X7 X11 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0c00cf;         (* arm_ADCS X15 X6 X12 *)
  w 0xba0d00e7;         (* arm_ADCS X7 X7 X13 *)
  w 0x3dc26fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2480)) *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0xcb0801a8;         (* arm_SUB X8 X13 X8 *)
  w 0xeb0b00c6;         (* arm_SUBS X6 X6 X11 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xfa0c01cb;         (* arm_SBCS X11 X14 X12 *)
  w 0xfa0801e8;         (* arm_SBCS X8 X15 X8 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020c;         (* arm_SBC X12 X16 XZR *)
  w 0xb2407fed;         (* arm_MOV X13 (rvalue (word 4294967295)) *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xd280002e;         (* arm_MOV X14 (rvalue (word 1)) *)
  w 0xeb0d00cf;         (* arm_SUBS X15 X6 X13 *)
  w 0x3dc273ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2496)) *)
  w 0xba0d016d;         (* arm_ADCS X13 X11 X13 *)
  w 0xba0e010e;         (* arm_ADCS X14 X8 X14 *)
  w 0xba1f00f0;         (* arm_ADCS X16 X7 XZR *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9a1f0191;         (* arm_ADC X17 X12 XZR *)
  w 0xab060126;         (* arm_ADDS X6 X9 X6 *)
  w 0x3dc277bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2512)) *)
  w 0xba0b014b;         (* arm_ADCS X11 X10 X11 *)
  w 0xba080028;         (* arm_ADCS X8 X1 X8 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba0c008c;         (* arm_ADCS X12 X4 X12 *)
  w 0x9a1f00b3;         (* arm_ADC X19 X5 XZR *)
  w 0x3dc27bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2528)) *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba0e0021;         (* arm_ADCS X1 X1 X14 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x3dc27fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2544)) *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a862126;         (* arm_CSEL X6 X9 X6 Condition_CS *)
  w 0x9a8b2149;         (* arm_CSEL X9 X10 X11 Condition_CS *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9a882021;         (* arm_CSEL X1 X1 X8 Condition_CS *)
  w 0x9a872063;         (* arm_CSEL X3 X3 X7 Condition_CS *)
  w 0x9a8c2084;         (* arm_CSEL X4 X4 X12 Condition_CS *)
  w 0x3dc283ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2560)) *)
  w 0x9a9320a5;         (* arm_CSEL X5 X5 X19 Condition_CS *)
  w 0xa90d27e6;         (* arm_STP X6 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xa90e0fe1;         (* arm_STP X1 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94713e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc287bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2576)) *)
  w 0x6f00e5e0;         (* arm_MOVI Q0 (word 4294967295) *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0xeb060069;         (* arm_SUBS X9 X3 X6 *)
  w 0x3dc01fe1;         (* arm_LDR Q1 SP (Immediate_Offset (word 112)) *)
  w 0xfa07008a;         (* arm_SBCS X10 X4 X7 *)
  w 0xfa0800ab;         (* arm_SBCS X11 X5 X8 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0xca0c0129;         (* arm_EOR X9 X9 X12 *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xda0c016b;         (* arm_SBC X11 X11 X12 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x9b047c6c;         (* arm_MUL X12 X3 X4 *)
  w 0x9bc47c6d;         (* arm_UMULH X13 X3 X4 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x9bc57c63;         (* arm_UMULH X3 X3 X5 *)
  w 0x9b057c8f;         (* arm_MUL X15 X4 X5 *)
  w 0x9bc57c84;         (* arm_UMULH X4 X4 X5 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0xab0e01a5;         (* arm_ADDS X5 X13 X14 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0500a5;         (* arm_ADCS X5 X5 X5 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c2e;         (* arm_UMOV X14 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c4f;         (* arm_UMOV X15 Q2 0 8 *)
  w 0x4e183c30;         (* arm_UMOV X16 Q1 1 8 *)
  w 0x4e183c51;         (* arm_UMOV X17 Q2 1 8 *)
  w 0x3dc023e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 128)) *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c33;         (* arm_UMOV X19 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c54;         (* arm_UMOV X20 Q2 0 8 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0x3dc027e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 144)) *)
  w 0xba1000a1;         (* arm_ADCS X1 X5 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x6e034064;         (* arm_EXT Q4 Q3 Q3 64 *)
  w 0x9a1401a5;         (* arm_ADC X5 X13 X20 *)
  w 0xab0301cd;         (* arm_ADDS X13 X14 X3 *)
  w 0xba04018f;         (* arm_ADCS X15 X12 X4 *)
  w 0x0f208465;         (* arm_SHRN Q5 Q3 32 32 *)
  w 0xba050030;         (* arm_ADCS X16 X1 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x0e843863;         (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0x9b077cd3;         (* arm_MUL X19 X6 X7 *)
  w 0x2ea5c0a4;         (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0x2ea3c0a5;         (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  w 0x9b087cf6;         (* arm_MUL X22 X7 X8 *)
  w 0x9bc87ce7;         (* arm_UMULH X7 X7 X8 *)
  w 0xab150288;         (* arm_ADDS X8 X20 X21 *)
  w 0x2ea3c063;         (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  w 0xba1600c6;         (* arm_ADCS X6 X6 X22 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0x4ea51ca6;         (* arm_MOV_VEC Q6 Q5 128 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0xba0600c6;         (* arm_ADCS X6 X6 X6 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0x6f601466;         (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x4e183c35;         (* arm_UMOV X21 Q1 1 8 *)
  w 0x4e183c56;         (* arm_UMOV X22 Q2 1 8 *)
  w 0x4e201cc0;         (* arm_AND_VEC Q0 Q6 Q0 128 *)
  w 0x4ee58400;         (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  w 0x6f601404;         (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  w 0x6f605403;         (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  w 0x4e083c77;         (* arm_UMOV X23 Q3 0 8 *)
  w 0x6f6014c4;         (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  w 0x4e083c98;         (* arm_UMOV X24 Q4 0 8 *)
  w 0x4e183c79;         (* arm_UMOV X25 Q3 1 8 *)
  w 0x4e183c9a;         (* arm_UMOV X26 Q4 1 8 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0xba1800c6;         (* arm_ADCS X6 X6 X24 *)
  w 0xba1900e7;         (* arm_ADCS X7 X7 X25 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9a1a0294;         (* arm_ADC X20 X20 X26 *)
  w 0xab1500d6;         (* arm_ADDS X22 X6 X21 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba1300f7;         (* arm_ADCS X23 X7 X19 *)
  w 0xba080298;         (* arm_ADCS X24 X20 X8 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0x3dc28bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2592)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a1f0294;         (* arm_ADC X20 X20 XZR *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0x3dc28fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2608)) *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0xba0703e7;         (* arm_ADCS X7 XZR X7 *)
  w 0x3dc293ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2624)) *)
  w 0x9a1403f0;         (* arm_ADC X16 XZR X20 *)
  w 0x9b0a7d31;         (* arm_MUL X17 X9 X10 *)
  w 0x9bca7d33;         (* arm_UMULH X19 X9 X10 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9b0b7d34;         (* arm_MUL X20 X9 X11 *)
  w 0x9bcb7d35;         (* arm_UMULH X21 X9 X11 *)
  w 0x3dc297bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2640)) *)
  w 0x9b0b7d56;         (* arm_MUL X22 X10 X11 *)
  w 0x9bcb7d57;         (* arm_UMULH X23 X10 X11 *)
  w 0xab140273;         (* arm_ADDS X19 X19 X20 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba1602b4;         (* arm_ADCS X20 X21 X22 *)
  w 0x9a1f02f5;         (* arm_ADC X21 X23 XZR *)
  w 0x3dc29bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2656)) *)
  w 0xab110231;         (* arm_ADDS X17 X17 X17 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x3dc29fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2672)) *)
  w 0x9b097d37;         (* arm_MUL X23 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0x9b0a7d58;         (* arm_MUL X24 X10 X10 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x9b0b7d79;         (* arm_MUL X25 X11 X11 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab090229;         (* arm_ADDS X9 X17 X9 *)
  w 0xba180271;         (* arm_ADCS X17 X19 X24 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba0a028a;         (* arm_ADCS X10 X20 X10 *)
  w 0xba1902b3;         (* arm_ADCS X19 X21 X25 *)
  w 0x3dc2a3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2688)) *)
  w 0x9a0b02cb;         (* arm_ADC X11 X22 X11 *)
  w 0xeb1701ad;         (* arm_SUBS X13 X13 X23 *)
  w 0xfa0901e9;         (* arm_SBCS X9 X15 X9 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0x3dc2a7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2704)) *)
  w 0xfa0b00a5;         (* arm_SBCS X5 X5 X11 *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020a;         (* arm_SBC X10 X16 XZR *)
  w 0xd3607c6b;         (* arm_LSL X11 X3 32 *)
  w 0x3dc2abba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2720)) *)
  w 0xd360fc6f;         (* arm_LSR X15 X3 32 *)
  w 0xaa0481ef;         (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xd360fc90;         (* arm_LSR X16 X4 32 *)
  w 0xaa058210;         (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb1;         (* arm_LSR X17 X5 32 *)
  w 0x3dc2afbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2736)) *)
  w 0xaa068231;         (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  w 0xd360fcd3;         (* arm_LSR X19 X6 32 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xaa078273;         (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  w 0xd360fcf4;         (* arm_LSR X20 X7 32 *)
  w 0xaa0a8294;         (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  w 0x3dc2b3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2752)) *)
  w 0xd360fd55;         (* arm_LSR X21 X10 32 *)
  w 0xab0301ce;         (* arm_ADDS X14 X14 X3 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x3dc2b7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2768)) *)
  w 0xba070129;         (* arm_ADCS X9 X9 X7 *)
  w 0xba0a0108;         (* arm_ADCS X8 X8 X10 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0301e3;         (* arm_ADDS X3 X15 X3 *)
  w 0xba040204;         (* arm_ADCS X4 X16 X4 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0xba070287;         (* arm_ADCS X7 X20 X7 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba0a02aa;         (* arm_ADCS X10 X21 X10 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x3dc2bbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2784)) *)
  w 0xab0b018c;         (* arm_ADDS X12 X12 X11 *)
  w 0xba030021;         (* arm_ADCS X1 X1 X3 *)
  w 0xba0401a3;         (* arm_ADCS X3 X13 X4 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba050124;         (* arm_ADCS X4 X9 X5 *)
  w 0xba060105;         (* arm_ADCS X5 X8 X6 *)
  w 0x3dc2bfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2800)) *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0xba1f0147;         (* arm_ADCS X7 X10 XZR *)
  w 0x9a1f02e8;         (* arm_ADC X8 X23 XZR *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xeb0b01c9;         (* arm_SUBS X9 X14 X11 *)
  w 0xfa0f018a;         (* arm_SBCS X10 X12 X15 *)
  w 0x3dc2c3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2816)) *)
  w 0xfa100021;         (* arm_SBCS X1 X1 X16 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xfa1400a5;         (* arm_SBCS X5 X5 X20 *)
  w 0xfa1500c6;         (* arm_SBCS X6 X6 X21 *)
  w 0x3dc2c7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2832)) *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607ccb;         (* arm_LSL X11 X6 32 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xd360fccc;         (* arm_LSR X12 X6 32 *)
  w 0xaa07818c;         (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  w 0x3dc2cbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2848)) *)
  w 0xd360fced;         (* arm_LSR X13 X7 32 *)
  w 0xaa0881ad;         (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  w 0xab0b00ee;         (* arm_ADDS X14 X7 X11 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0c00cf;         (* arm_ADCS X15 X6 X12 *)
  w 0xba0d00e7;         (* arm_ADCS X7 X7 X13 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0x3dc2cfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2864)) *)
  w 0xcb0801a8;         (* arm_SUB X8 X13 X8 *)
  w 0xeb0b00c6;         (* arm_SUBS X6 X6 X11 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xfa0c01cb;         (* arm_SBCS X11 X14 X12 *)
  w 0xfa0801e8;         (* arm_SBCS X8 X15 X8 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xda1f020c;         (* arm_SBC X12 X16 XZR *)
  w 0xb2407fed;         (* arm_MOV X13 (rvalue (word 4294967295)) *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xd280002e;         (* arm_MOV X14 (rvalue (word 1)) *)
  w 0xeb0d00cf;         (* arm_SUBS X15 X6 X13 *)
  w 0xba0d016d;         (* arm_ADCS X13 X11 X13 *)
  w 0x3dc2d3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2880)) *)
  w 0xba0e010e;         (* arm_ADCS X14 X8 X14 *)
  w 0xba1f00f0;         (* arm_ADCS X16 X7 XZR *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9a1f0191;         (* arm_ADC X17 X12 XZR *)
  w 0xab060126;         (* arm_ADDS X6 X9 X6 *)
  w 0xba0b014b;         (* arm_ADCS X11 X10 X11 *)
  w 0x3dc2d7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2896)) *)
  w 0xba080028;         (* arm_ADCS X8 X1 X8 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba0c008c;         (* arm_ADCS X12 X4 X12 *)
  w 0x9a1f00b3;         (* arm_ADC X19 X5 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0x3dc2dbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2912)) *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba0e0021;         (* arm_ADCS X1 X1 X14 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x3dc2dfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2928)) *)
  w 0x9a862126;         (* arm_CSEL X6 X9 X6 Condition_CS *)
  w 0x9a8b2149;         (* arm_CSEL X9 X10 X11 Condition_CS *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9a882021;         (* arm_CSEL X1 X1 X8 Condition_CS *)
  w 0x9a872063;         (* arm_CSEL X3 X3 X7 Condition_CS *)
  w 0x9a8c2084;         (* arm_CSEL X4 X4 X12 Condition_CS *)
  w 0x3dc2e3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2944)) *)
  w 0x9a9320a5;         (* arm_CSEL X5 X5 X19 Condition_CS *)
  w 0xa90427e6;         (* arm_STP X6 X9 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9050fe1;         (* arm_STP X1 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xa90617e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94d13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&208))) *)
  w 0x3dc2e7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2960)) *)
  w 0xa94e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9402b69;         (* arm_LDP X9 X10 X27 (Immediate_Offset (iword (&0))) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xa941336b;         (* arm_LDP X11 X12 X27 (Immediate_Offset (iword (&16))) *)
  w 0xa9423b6d;         (* arm_LDP X13 X14 X27 (Immediate_Offset (iword (&32))) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xeb0300c3;         (* arm_SUBS X3 X6 X3 *)
  w 0xfa0400e4;         (* arm_SBCS X4 X7 X4 *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0x3dc2ebba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 2976)) *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xeb060063;         (* arm_SUBS X3 X3 X6 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xfa060084;         (* arm_SBCS X4 X4 X6 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0x3dc2efbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 2992)) *)
  w 0xeb0c0127;         (* arm_SUBS X7 X9 X12 *)
  w 0xfa0d0148;         (* arm_SBCS X8 X10 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0x3dc2f3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3008)) *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0xca0a0129;         (* arm_EOR X9 X9 X10 *)
  w 0xeb0a00e7;         (* arm_SUBS X7 X7 X10 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda0a0129;         (* arm_SBC X9 X9 X10 *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0x3dc2f7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3024)) *)
  w 0x9b077c6a;         (* arm_MUL X10 X3 X7 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9b097cac;         (* arm_MUL X12 X5 X9 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc037e0;         (* arm_LDR Q0 SP (Immediate_Offset (word 208)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc00361;         (* arm_LDR Q1 X27 (Immediate_Offset (word 0)) *)
  w 0x9bc97caf;         (* arm_UMULH X15 X5 X9 *)
  w 0x4e805822;         (* arm_UZP2 Q2 Q1 Q0 32 *)
  w 0xab0b01ab;         (* arm_ADDS X11 X13 X11 *)
  w 0x0ea12803;         (* arm_XTN Q3 Q0 32 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0x9a1f01ed;         (* arm_ADC X13 X15 XZR *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0xab0a016e;         (* arm_ADDS X14 X11 X10 *)
  w 0x2ea4c065;         (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  w 0xba0b018f;         (* arm_ADCS X15 X12 X11 *)
  w 0x2ea2c066;         (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  w 0xba0c01b0;         (* arm_ADCS X16 X13 X12 *)
  w 0x4e805807;         (* arm_UZP2 Q7 Q0 Q0 32 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0x4ea09c20;         (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xba0b020b;         (* arm_ADCS X11 X16 X11 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0xba0c022c;         (* arm_ADCS X12 X17 X12 *)
  w 0x2ea2c0e2;         (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6ea02800;         (* arm_UADDLP Q0 Q0 32 *)
  w 0xeb040070;         (* arm_SUBS X16 X3 X4 *)
  w 0x4e211cc1;         (* arm_AND_VEC Q1 Q6 Q1 128 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2ea480e1;         (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x4f605400;         (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  w 0xeb070113;         (* arm_SUBS X19 X8 X7 *)
  w 0x6f6014c2;         (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x2ea48060;         (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x6f601422;         (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0x3dc03be1;         (* arm_LDR Q1 SP (Immediate_Offset (word 224)) *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0x3dc00763;         (* arm_LDR Q3 X27 (Immediate_Offset (word 16)) *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0x4e815864;         (* arm_UZP2 Q4 Q3 Q1 32 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0x0ea12825;         (* arm_XTN Q5 Q1 32 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x0ea12866;         (* arm_XTN Q6 Q3 32 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x2ea6c0a7;         (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x2ea4c0b0;         (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x4e815831;         (* arm_UZP2 Q17 Q1 Q1 32 *)
  w 0x9a1101ad;         (* arm_ADC X13 X13 X17 *)
  w 0x4ea19c61;         (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  w 0xeb050063;         (* arm_SUBS X3 X3 X5 *)
  w 0x6f00e5e3;         (* arm_MOVI Q3 (word 4294967295) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0x2ea4c224;         (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0x6ea02821;         (* arm_UADDLP Q1 Q1 32 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0x4e231e03;         (* arm_AND_VEC Q3 Q16 Q3 128 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x2ea68223;         (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4f605421;         (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  w 0xda902207;         (* arm_CINV X7 X16 Condition_CC *)
  w 0x6f601604;         (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  w 0xca070063;         (* arm_EOR X3 X3 X7 *)
  w 0x2ea680a1;         (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  w 0xca070230;         (* arm_EOR X16 X17 X7 *)
  w 0x6f601464;         (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x3dc03fe3;         (* arm_LDR Q3 SP (Immediate_Offset (word 240)) *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x3dc00b65;         (* arm_LDR Q5 X27 (Immediate_Offset (word 32)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x4e8358a6;         (* arm_UZP2 Q6 Q5 Q3 32 *)
  w 0xba07018b;         (* arm_ADCS X11 X12 X7 *)
  w 0x0ea12867;         (* arm_XTN Q7 Q3 32 *)
  w 0x9a0701a7;         (* arm_ADC X7 X13 X7 *)
  w 0x0ea128b0;         (* arm_XTN Q16 Q5 32 *)
  w 0xeb050084;         (* arm_SUBS X4 X4 X5 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0x2eb0c0f1;         (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0x2ea6c0f2;         (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  w 0xeb080128;         (* arm_SUBS X8 X9 X8 *)
  w 0x4e835873;         (* arm_UZP2 Q19 Q3 Q3 32 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0x4ea39ca3;         (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x6f00e5e5;         (* arm_MOVI Q5 (word 4294967295) *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xda8520a5;         (* arm_CINV X5 X5 Condition_CC *)
  w 0x2ea6c266;         (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ea02863;         (* arm_UADDLP Q3 Q3 32 *)
  w 0xca050128;         (* arm_EOR X8 X9 X5 *)
  w 0x4e251e45;         (* arm_AND_VEC Q5 Q18 Q5 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x2eb08265;         (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x4f605463;         (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x6f601646;         (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  w 0x9a0500e5;         (* arm_ADC X5 X7 X5 *)
  w 0x2eb080e3;         (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0x4e083c48;         (* arm_UMOV X8 Q2 0 8 *)
  w 0x4e183c09;         (* arm_UMOV X9 Q0 1 8 *)
  w 0x4e183c4b;         (* arm_UMOV X11 Q2 1 8 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0x4e083c8d;         (* arm_UMOV X13 Q4 0 8 *)
  w 0xab090108;         (* arm_ADDS X8 X8 X9 *)
  w 0xba0c0169;         (* arm_ADCS X9 X11 X12 *)
  w 0x9a1f01ab;         (* arm_ADC X11 X13 XZR *)
  w 0xab07010c;         (* arm_ADDS X12 X8 X7 *)
  w 0xba08012d;         (* arm_ADCS X13 X9 X8 *)
  w 0xba090170;         (* arm_ADCS X16 X11 X9 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba090229;         (* arm_ADCS X9 X17 X9 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xa94d47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9405373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&0))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba13018c;         (* arm_ADCS X12 X12 X19 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xf9406bf0;         (* arm_LDR X16 SP (Immediate_Offset (word 208)) *)
  w 0xf94073f1;         (* arm_LDR X17 SP (Immediate_Offset (word 224)) *)
  w 0xf9400373;         (* arm_LDR X19 X27 (Immediate_Offset (word 0)) *)
  w 0xf9400b74;         (* arm_LDR X20 X27 (Immediate_Offset (word 16)) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa94dc7f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&216))) *)
  w 0xa940d373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&8))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba130108;         (* arm_ADCS X8 X8 X19 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa90233e7;         (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bed;         (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba09018c;         (* arm_ADCS X12 X12 X9 *)
  w 0xba0b01ad;         (* arm_ADCS X13 X13 X11 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xca06014a;         (* arm_EOR X10 X10 X6 *)
  w 0xca0601ce;         (* arm_EOR X14 X14 X6 *)
  w 0xca0601ef;         (* arm_EOR X15 X15 X6 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0xba0e018a;         (* arm_ADCS X10 X12 X14 *)
  w 0xba0f01ac;         (* arm_ADCS X12 X13 X15 *)
  w 0xba030103;         (* arm_ADCS X3 X8 X3 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba050165;         (* arm_ADCS X5 X11 X5 *)
  w 0xba060208;         (* arm_ADCS X8 X16 X6 *)
  w 0x9a0603e6;         (* arm_ADC X6 XZR X6 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0x4e183c8b;         (* arm_UMOV X11 Q4 1 8 *)
  w 0x4e083c6d;         (* arm_UMOV X13 Q3 0 8 *)
  w 0x4e083cce;         (* arm_UMOV X14 Q6 0 8 *)
  w 0x4e183c6f;         (* arm_UMOV X15 Q3 1 8 *)
  w 0x4e183cd0;         (* arm_UMOV X16 Q6 1 8 *)
  w 0x3dc2fbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3040)) *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba0f01cd;         (* arm_ADCS X13 X14 X15 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0x9a1f020e;         (* arm_ADC X14 X16 XZR *)
  w 0xab09016f;         (* arm_ADDS X15 X11 X9 *)
  w 0xba0b01b0;         (* arm_ADCS X16 X13 X11 *)
  w 0x3dc2ffbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3056)) *)
  w 0xba0d01d1;         (* arm_ADCS X17 X14 X13 *)
  w 0x9a1f01d3;         (* arm_ADC X19 X14 XZR *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0xba0b022b;         (* arm_ADCS X11 X17 X11 *)
  w 0xba0d026d;         (* arm_ADCS X13 X19 X13 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xa94ecff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&232))) *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xa941d774;         (* arm_LDP X20 X21 X27 (Immediate_Offset (iword (&24))) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0x3dc303ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3072)) *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0x3dc307bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3088)) *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x3dc30bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3104)) *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba13016b;         (* arm_ADCS X11 X11 X19 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xf94077f1;         (* arm_LDR X17 SP (Immediate_Offset (word 232)) *)
  w 0x3dc30fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3120)) *)
  w 0xf9407ff3;         (* arm_LDR X19 SP (Immediate_Offset (word 248)) *)
  w 0xf9400f74;         (* arm_LDR X20 X27 (Immediate_Offset (word 24)) *)
  w 0xf9401775;         (* arm_LDR X21 X27 (Immediate_Offset (word 40)) *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0x3dc313ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3136)) *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0x3dc317bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3152)) *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xa94f47e1;         (* arm_LDP X1 X17 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9424f62;         (* arm_LDP X2 X19 X27 (Immediate_Offset (iword (&32))) *)
  w 0xeb110021;         (* arm_SUBS X1 X1 X17 *)
  w 0x3dc31bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3168)) *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xeb020262;         (* arm_SUBS X2 X19 X2 *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0x9b027c33;         (* arm_MUL X19 X1 X2 *)
  w 0x3dc31fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3184)) *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xda912222;         (* arm_CINV X2 X17 Condition_CC *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xca020021;         (* arm_EOR X1 X1 X2 *)
  w 0xca020271;         (* arm_EOR X17 X19 X2 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0x3dc323ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3200)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba0101a1;         (* arm_ADCS X1 X13 X1 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9a0201c2;         (* arm_ADC X2 X14 X2 *)
  w 0xab09016d;         (* arm_ADDS X13 X11 X9 *)
  w 0xba0f002e;         (* arm_ADCS X14 X1 X15 *)
  w 0x3dc327bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3216)) *)
  w 0xba100051;         (* arm_ADCS X17 X2 X16 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0x3dc32bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3232)) *)
  w 0xba0f0149;         (* arm_ADCS X9 X10 X15 *)
  w 0xba10018a;         (* arm_ADCS X10 X12 X16 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x3dc32fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3248)) *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xba0100c1;         (* arm_ADCS X1 X6 X1 *)
  w 0x9a0200c2;         (* arm_ADC X2 X6 X2 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xa9422fe6;         (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9401bec;         (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xd3607c6d;         (* arm_LSL X13 X3 32 *)
  w 0xd360fc6e;         (* arm_LSR X14 X3 32 *)
  w 0xaa0481ce;         (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xd360fc8f;         (* arm_LSR X15 X4 32 *)
  w 0xaa0581ef;         (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  w 0x3dc333ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3264)) *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0xaa088210;         (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xaa018231;         (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  w 0xd360fc33;         (* arm_LSR X19 X1 32 *)
  w 0x3dc337bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3280)) *)
  w 0xaa028273;         (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc54;         (* arm_LSR X20 X2 32 *)
  w 0xab0300c6;         (* arm_ADDS X6 X6 X3 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0xba05018c;         (* arm_ADCS X12 X12 X5 *)
  w 0x3dc33bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3296)) *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xab0301c3;         (* arm_ADDS X3 X14 X3 *)
  w 0x3dc33fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3312)) *)
  w 0xba0401e4;         (* arm_ADCS X4 X15 X4 *)
  w 0xba050205;         (* arm_ADCS X5 X16 X5 *)
  w 0xba080228;         (* arm_ADCS X8 X17 X8 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba010261;         (* arm_ADCS X1 X19 X1 *)
  w 0xba020282;         (* arm_ADCS X2 X20 X2 *)
  w 0x3dc343ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3328)) *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba030183;         (* arm_ADCS X3 X12 X3 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0400e4;         (* arm_ADCS X4 X7 X4 *)
  w 0xba050125;         (* arm_ADCS X5 X9 X5 *)
  w 0xba080147;         (* arm_ADCS X7 X10 X8 *)
  w 0x3dc347bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3344)) *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0x9a1f02c8;         (* arm_ADC X8 X22 XZR *)
  w 0xeb0d00c6;         (* arm_SUBS X6 X6 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xfa0f0063;         (* arm_SBCS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xfa1100a5;         (* arm_SBCS X5 X5 X17 *)
  w 0xfa1300e7;         (* arm_SBCS X7 X7 X19 *)
  w 0xfa140021;         (* arm_SBCS X1 X1 X20 *)
  w 0x3dc34bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3360)) *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xd3607c2a;         (* arm_LSL X10 X1 32 *)
  w 0xd360fc2b;         (* arm_LSR X11 X1 32 *)
  w 0xaa02816b;         (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  w 0x3dc34fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3376)) *)
  w 0xd360fc4c;         (* arm_LSR X12 X2 32 *)
  w 0xaa08818c;         (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xab0a004d;         (* arm_ADDS X13 X2 X10 *)
  w 0xba0b002e;         (* arm_ADCS X14 X1 X11 *)
  w 0xba0c0042;         (* arm_ADCS X2 X2 X12 *)
  w 0x3dc353ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3392)) *)
  w 0x9a1f010f;         (* arm_ADC X15 X8 XZR *)
  w 0xcb080188;         (* arm_SUB X8 X12 X8 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xeb0a0021;         (* arm_SUBS X1 X1 X10 *)
  w 0xfa0b01aa;         (* arm_SBCS X10 X13 X11 *)
  w 0xfa0801c8;         (* arm_SBCS X8 X14 X8 *)
  w 0x3dc357bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3408)) *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f01eb;         (* arm_SBC X11 X15 XZR *)
  w 0xb2407fec;         (* arm_MOV X12 (rvalue (word 4294967295)) *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xd280002d;         (* arm_MOV X13 (rvalue (word 1)) *)
  w 0xeb0c002e;         (* arm_SUBS X14 X1 X12 *)
  w 0x3dc35bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3424)) *)
  w 0xba0c014c;         (* arm_ADCS X12 X10 X12 *)
  w 0xba0d010d;         (* arm_ADCS X13 X8 X13 *)
  w 0xba1f004f;         (* arm_ADCS X15 X2 XZR *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0x9a1f0170;         (* arm_ADC X16 X11 XZR *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0x3dc35fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3440)) *)
  w 0xba0a012a;         (* arm_ADCS X10 X9 X10 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba0b00ab;         (* arm_ADCS X11 X5 X11 *)
  w 0x9a1f00f1;         (* arm_ADC X17 X7 XZR *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xab0e00c6;         (* arm_ADDS X6 X6 X14 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0xba1000a5;         (* arm_ADCS X5 X5 X16 *)
  w 0x3dc363ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3456)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a8120c1;         (* arm_CSEL X1 X6 X1 Condition_CS *)
  w 0x9a8a2126;         (* arm_CSEL X6 X9 X10 Condition_CS *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9a882063;         (* arm_CSEL X3 X3 X8 Condition_CS *)
  w 0x9a822082;         (* arm_CSEL X2 X4 X2 Condition_CS *)
  w 0x3dc367bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3472)) *)
  w 0x9a8b20a4;         (* arm_CSEL X4 X5 X11 Condition_CS *)
  w 0x9a9120e5;         (* arm_CSEL X5 X7 X17 Condition_CS *)
  w 0xa9101be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xa9110be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&272))) *)
  w 0xa91217e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&288))) *)
  w 0xa94d13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&208))) *)
  w 0x3dc36bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3488)) *)
  w 0xa94e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&240))) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&192))) *)
  w 0x3dc36fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3504)) *)
  w 0xeb0300c3;         (* arm_SUBS X3 X6 X3 *)
  w 0xfa0400e4;         (* arm_SBCS X4 X7 X4 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0x3dc373ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3520)) *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xeb060063;         (* arm_SUBS X3 X3 X6 *)
  w 0xfa060084;         (* arm_SBCS X4 X4 X6 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0x3dc377bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3536)) *)
  w 0xeb0c0127;         (* arm_SUBS X7 X9 X12 *)
  w 0xfa0d0148;         (* arm_SBCS X8 X10 X13 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0xca0a0129;         (* arm_EOR X9 X9 X10 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xeb0a00e7;         (* arm_SUBS X7 X7 X10 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda0a0129;         (* arm_SBC X9 X9 X10 *)
  w 0x3dc37bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3552)) *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0x9b077c6a;         (* arm_MUL X10 X3 X7 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9b097cac;         (* arm_MUL X12 X5 X9 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc37fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3568)) *)
  w 0x3dc037e0;         (* arm_LDR Q0 SP (Immediate_Offset (word 208)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc02be1;         (* arm_LDR Q1 SP (Immediate_Offset (word 160)) *)
  w 0x9bc97caf;         (* arm_UMULH X15 X5 X9 *)
  w 0x4e805822;         (* arm_UZP2 Q2 Q1 Q0 32 *)
  w 0xab0b01ab;         (* arm_ADDS X11 X13 X11 *)
  w 0x0ea12803;         (* arm_XTN Q3 Q0 32 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0x9a1f01ed;         (* arm_ADC X13 X15 XZR *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0xab0a016e;         (* arm_ADDS X14 X11 X10 *)
  w 0x2ea4c065;         (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  w 0xba0b018f;         (* arm_ADCS X15 X12 X11 *)
  w 0x2ea2c066;         (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  w 0xba0c01b0;         (* arm_ADCS X16 X13 X12 *)
  w 0x4e805807;         (* arm_UZP2 Q7 Q0 Q0 32 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0x4ea09c20;         (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xba0b020b;         (* arm_ADCS X11 X16 X11 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0xba0c022c;         (* arm_ADCS X12 X17 X12 *)
  w 0x2ea2c0e2;         (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6ea02800;         (* arm_UADDLP Q0 Q0 32 *)
  w 0xeb040070;         (* arm_SUBS X16 X3 X4 *)
  w 0x4e211cc1;         (* arm_AND_VEC Q1 Q6 Q1 128 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2ea480e1;         (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x4f605400;         (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  w 0xeb070113;         (* arm_SUBS X19 X8 X7 *)
  w 0x6f6014c2;         (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x2ea48060;         (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x6f601422;         (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0x3dc03be1;         (* arm_LDR Q1 SP (Immediate_Offset (word 224)) *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0x3dc02fe3;         (* arm_LDR Q3 SP (Immediate_Offset (word 176)) *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0x4e815864;         (* arm_UZP2 Q4 Q3 Q1 32 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0x0ea12825;         (* arm_XTN Q5 Q1 32 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x0ea12866;         (* arm_XTN Q6 Q3 32 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x2ea6c0a7;         (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x2ea4c0b0;         (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x4e815831;         (* arm_UZP2 Q17 Q1 Q1 32 *)
  w 0x9a1101ad;         (* arm_ADC X13 X13 X17 *)
  w 0x4ea19c61;         (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  w 0xeb050063;         (* arm_SUBS X3 X3 X5 *)
  w 0x6f00e5e3;         (* arm_MOVI Q3 (word 4294967295) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0x2ea4c224;         (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0x6ea02821;         (* arm_UADDLP Q1 Q1 32 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0x4e231e03;         (* arm_AND_VEC Q3 Q16 Q3 128 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x2ea68223;         (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4f605421;         (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  w 0xda902207;         (* arm_CINV X7 X16 Condition_CC *)
  w 0x6f601604;         (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  w 0xca070063;         (* arm_EOR X3 X3 X7 *)
  w 0x2ea680a1;         (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  w 0xca070230;         (* arm_EOR X16 X17 X7 *)
  w 0x6f601464;         (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x3dc03fe3;         (* arm_LDR Q3 SP (Immediate_Offset (word 240)) *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x3dc033e5;         (* arm_LDR Q5 SP (Immediate_Offset (word 192)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x4e8358a6;         (* arm_UZP2 Q6 Q5 Q3 32 *)
  w 0xba07018b;         (* arm_ADCS X11 X12 X7 *)
  w 0x0ea12867;         (* arm_XTN Q7 Q3 32 *)
  w 0x9a0701a7;         (* arm_ADC X7 X13 X7 *)
  w 0x0ea128b0;         (* arm_XTN Q16 Q5 32 *)
  w 0xeb050084;         (* arm_SUBS X4 X4 X5 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0x2eb0c0f1;         (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0x2ea6c0f2;         (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  w 0xeb080128;         (* arm_SUBS X8 X9 X8 *)
  w 0x4e835873;         (* arm_UZP2 Q19 Q3 Q3 32 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0x4ea39ca3;         (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x6f00e5e5;         (* arm_MOVI Q5 (word 4294967295) *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xda8520a5;         (* arm_CINV X5 X5 Condition_CC *)
  w 0x2ea6c266;         (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ea02863;         (* arm_UADDLP Q3 Q3 32 *)
  w 0xca050128;         (* arm_EOR X8 X9 X5 *)
  w 0x4e251e45;         (* arm_AND_VEC Q5 Q18 Q5 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x2eb08265;         (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x4f605463;         (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x6f601646;         (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  w 0x9a0500e5;         (* arm_ADC X5 X7 X5 *)
  w 0x2eb080e3;         (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0x4e083c48;         (* arm_UMOV X8 Q2 0 8 *)
  w 0x4e183c09;         (* arm_UMOV X9 Q0 1 8 *)
  w 0x4e183c4b;         (* arm_UMOV X11 Q2 1 8 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0x4e083c8d;         (* arm_UMOV X13 Q4 0 8 *)
  w 0xab090108;         (* arm_ADDS X8 X8 X9 *)
  w 0xba0c0169;         (* arm_ADCS X9 X11 X12 *)
  w 0x9a1f01ab;         (* arm_ADC X11 X13 XZR *)
  w 0xab07010c;         (* arm_ADDS X12 X8 X7 *)
  w 0xba08012d;         (* arm_ADCS X13 X9 X8 *)
  w 0xba090170;         (* arm_ADCS X16 X11 X9 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba090229;         (* arm_ADCS X9 X17 X9 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xa94d47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba13018c;         (* arm_ADCS X12 X12 X19 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xf9406bf0;         (* arm_LDR X16 SP (Immediate_Offset (word 208)) *)
  w 0xf94073f1;         (* arm_LDR X17 SP (Immediate_Offset (word 224)) *)
  w 0xf94053f3;         (* arm_LDR X19 SP (Immediate_Offset (word 160)) *)
  w 0xf9405bf4;         (* arm_LDR X20 SP (Immediate_Offset (word 176)) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa94dc7f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&216))) *)
  w 0xa94ad3f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&168))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba130108;         (* arm_ADCS X8 X8 X19 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa90233e7;         (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bed;         (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba09018c;         (* arm_ADCS X12 X12 X9 *)
  w 0xba0b01ad;         (* arm_ADCS X13 X13 X11 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xca06014a;         (* arm_EOR X10 X10 X6 *)
  w 0xca0601ce;         (* arm_EOR X14 X14 X6 *)
  w 0xca0601ef;         (* arm_EOR X15 X15 X6 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0xba0e018a;         (* arm_ADCS X10 X12 X14 *)
  w 0xba0f01ac;         (* arm_ADCS X12 X13 X15 *)
  w 0xba030103;         (* arm_ADCS X3 X8 X3 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba050165;         (* arm_ADCS X5 X11 X5 *)
  w 0xba060208;         (* arm_ADCS X8 X16 X6 *)
  w 0x9a0603e6;         (* arm_ADC X6 XZR X6 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0x4e183c8b;         (* arm_UMOV X11 Q4 1 8 *)
  w 0x4e083c6d;         (* arm_UMOV X13 Q3 0 8 *)
  w 0x4e083cce;         (* arm_UMOV X14 Q6 0 8 *)
  w 0x4e183c6f;         (* arm_UMOV X15 Q3 1 8 *)
  w 0x4e183cd0;         (* arm_UMOV X16 Q6 1 8 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba0f01cd;         (* arm_ADCS X13 X14 X15 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0x9a1f020e;         (* arm_ADC X14 X16 XZR *)
  w 0xab09016f;         (* arm_ADDS X15 X11 X9 *)
  w 0x3dc383ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3584)) *)
  w 0xba0b01b0;         (* arm_ADCS X16 X13 X11 *)
  w 0xba0d01d1;         (* arm_ADCS X17 X14 X13 *)
  w 0x9a1f01d3;         (* arm_ADC X19 X14 XZR *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0xba0b022b;         (* arm_ADCS X11 X17 X11 *)
  w 0x3dc387bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3600)) *)
  w 0xba0d026d;         (* arm_ADCS X13 X19 X13 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xa94ecff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&232))) *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xa94bd7f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&184))) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0x3dc38bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3616)) *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x3dc38fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3632)) *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba13016b;         (* arm_ADCS X11 X11 X19 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xf94077f1;         (* arm_LDR X17 SP (Immediate_Offset (word 232)) *)
  w 0x3dc393ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3648)) *)
  w 0xf9407ff3;         (* arm_LDR X19 SP (Immediate_Offset (word 248)) *)
  w 0xf9405ff4;         (* arm_LDR X20 SP (Immediate_Offset (word 184)) *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xf94067f5;         (* arm_LDR X21 SP (Immediate_Offset (word 200)) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0x3dc397bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3664)) *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0x3dc39bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3680)) *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x3dc39fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3696)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xa94f47e1;         (* arm_LDP X1 X17 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94c4fe2;         (* arm_LDP X2 X19 SP (Immediate_Offset (iword (&192))) *)
  w 0x3dc3a3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3712)) *)
  w 0xeb110021;         (* arm_SUBS X1 X1 X17 *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb020262;         (* arm_SUBS X2 X19 X2 *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0x3dc3a7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3728)) *)
  w 0x9b027c33;         (* arm_MUL X19 X1 X2 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xda912222;         (* arm_CINV X2 X17 Condition_CC *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xca020021;         (* arm_EOR X1 X1 X2 *)
  w 0xca020271;         (* arm_EOR X17 X19 X2 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba0101a1;         (* arm_ADCS X1 X13 X1 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0x9a0201c2;         (* arm_ADC X2 X14 X2 *)
  w 0xab09016d;         (* arm_ADDS X13 X11 X9 *)
  w 0x3dc3abba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3744)) *)
  w 0xba0f002e;         (* arm_ADCS X14 X1 X15 *)
  w 0xba100051;         (* arm_ADCS X17 X2 X16 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0x3dc3afbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3760)) *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0xba0f0149;         (* arm_ADCS X9 X10 X15 *)
  w 0xba10018a;         (* arm_ADCS X10 X12 X16 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0x3dc3b3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3776)) *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xba0100c1;         (* arm_ADCS X1 X6 X1 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9a0200c2;         (* arm_ADC X2 X6 X2 *)
  w 0xa9422fe6;         (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc3b7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3792)) *)
  w 0xf9401bec;         (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  w 0xd3607c6d;         (* arm_LSL X13 X3 32 *)
  w 0xd360fc6e;         (* arm_LSR X14 X3 32 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xaa0481ce;         (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc8f;         (* arm_LSR X15 X4 32 *)
  w 0xaa0581ef;         (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  w 0x3dc3bbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3808)) *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0xaa088210;         (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xaa018231;         (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  w 0xd360fc33;         (* arm_LSR X19 X1 32 *)
  w 0x3dc3bfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3824)) *)
  w 0xaa028273;         (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc54;         (* arm_LSR X20 X2 32 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xab0300c6;         (* arm_ADDS X6 X6 X3 *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0xba05018c;         (* arm_ADCS X12 X12 X5 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xab0301c3;         (* arm_ADDS X3 X14 X3 *)
  w 0x3dc3c3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3840)) *)
  w 0xba0401e4;         (* arm_ADCS X4 X15 X4 *)
  w 0xba050205;         (* arm_ADCS X5 X16 X5 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba080228;         (* arm_ADCS X8 X17 X8 *)
  w 0xba010261;         (* arm_ADCS X1 X19 X1 *)
  w 0xba020282;         (* arm_ADCS X2 X20 X2 *)
  w 0x3dc3c7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3856)) *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba030183;         (* arm_ADCS X3 X12 X3 *)
  w 0xba0400e4;         (* arm_ADCS X4 X7 X4 *)
  w 0xba050125;         (* arm_ADCS X5 X9 X5 *)
  w 0x3dc3cbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3872)) *)
  w 0xba080147;         (* arm_ADCS X7 X10 X8 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9a1f02c8;         (* arm_ADC X8 X22 XZR *)
  w 0xeb0d00c6;         (* arm_SUBS X6 X6 X13 *)
  w 0x3dc3cfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3888)) *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xfa0f0063;         (* arm_SBCS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xfa1100a5;         (* arm_SBCS X5 X5 X17 *)
  w 0xfa1300e7;         (* arm_SBCS X7 X7 X19 *)
  w 0x3dc3d3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3904)) *)
  w 0xfa140021;         (* arm_SBCS X1 X1 X20 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xd3607c2a;         (* arm_LSL X10 X1 32 *)
  w 0xd360fc2b;         (* arm_LSR X11 X1 32 *)
  w 0x3dc3d7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3920)) *)
  w 0xaa02816b;         (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc4c;         (* arm_LSR X12 X2 32 *)
  w 0xaa08818c;         (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xab0a004d;         (* arm_ADDS X13 X2 X10 *)
  w 0xba0b002e;         (* arm_ADCS X14 X1 X11 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba0c0042;         (* arm_ADCS X2 X2 X12 *)
  w 0x9a1f010f;         (* arm_ADC X15 X8 XZR *)
  w 0xcb080188;         (* arm_SUB X8 X12 X8 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xeb0a0021;         (* arm_SUBS X1 X1 X10 *)
  w 0xfa0b01aa;         (* arm_SBCS X10 X13 X11 *)
  w 0x3dc3dbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3936)) *)
  w 0xfa0801c8;         (* arm_SBCS X8 X14 X8 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f01eb;         (* arm_SBC X11 X15 XZR *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xb2407fec;         (* arm_MOV X12 (rvalue (word 4294967295)) *)
  w 0xd280002d;         (* arm_MOV X13 (rvalue (word 1)) *)
  w 0xeb0c002e;         (* arm_SUBS X14 X1 X12 *)
  w 0x3dc3dfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3952)) *)
  w 0xba0c014c;         (* arm_ADCS X12 X10 X12 *)
  w 0xba0d010d;         (* arm_ADCS X13 X8 X13 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba1f004f;         (* arm_ADCS X15 X2 XZR *)
  w 0x9a1f0170;         (* arm_ADC X16 X11 XZR *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0x3dc3e3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 3968)) *)
  w 0xba0a012a;         (* arm_ADCS X10 X9 X10 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0b00ab;         (* arm_ADCS X11 X5 X11 *)
  w 0x9a1f00f1;         (* arm_ADC X17 X7 XZR *)
  w 0x3dc3e7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 3984)) *)
  w 0xab0e00c6;         (* arm_ADDS X6 X6 X14 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0xba1000a5;         (* arm_ADCS X5 X5 X16 *)
  w 0x3dc3ebba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4000)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a8120c1;         (* arm_CSEL X1 X6 X1 Condition_CS *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0x9a8a2126;         (* arm_CSEL X6 X9 X10 Condition_CS *)
  w 0x9a882063;         (* arm_CSEL X3 X3 X8 Condition_CS *)
  w 0x9a822082;         (* arm_CSEL X2 X4 X2 Condition_CS *)
  w 0x3dc3efbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4016)) *)
  w 0x9a8b20a4;         (* arm_CSEL X4 X5 X11 Condition_CS *)
  w 0x9a9120e5;         (* arm_CSEL X5 X7 X17 Condition_CS *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xa90a1be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b0be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&176))) *)
  w 0xa90c17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9500fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&256))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc3f3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4032)) *)
  w 0xa9510fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&272))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xa9462be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9520fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0x3dc3f7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4048)) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc3fbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4064)) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc3ffbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4080)) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9041be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc403ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4096)) *)
  w 0xa90523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9062be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xa9500fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&256))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc407bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4112)) *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9510fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&272))) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa94c2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&192))) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xa9520fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x3dc40bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4128)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x3dc40fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4144)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0x3dc413ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4160)) *)
  w 0xa90d1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&224))) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xa90f2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&240))) *)
  w 0xa95313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9541be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0x3dc417bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4176)) *)
  w 0xa95523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9462b69;         (* arm_LDP X9 X10 X27 (Immediate_Offset (iword (&96))) *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xa947336b;         (* arm_LDP X11 X12 X27 (Immediate_Offset (iword (&112))) *)
  w 0xa9483b6d;         (* arm_LDP X13 X14 X27 (Immediate_Offset (iword (&128))) *)
  w 0xeb0300c3;         (* arm_SUBS X3 X6 X3 *)
  w 0x3dc41bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4192)) *)
  w 0xfa0400e4;         (* arm_SBCS X4 X7 X4 *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0x3dc41fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4208)) *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xeb060063;         (* arm_SUBS X3 X3 X6 *)
  w 0xfa060084;         (* arm_SBCS X4 X4 X6 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0xeb0c0127;         (* arm_SUBS X7 X9 X12 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xfa0d0148;         (* arm_SBCS X8 X10 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0x3dc423ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4224)) *)
  w 0xca0a0129;         (* arm_EOR X9 X9 X10 *)
  w 0xeb0a00e7;         (* arm_SUBS X7 X7 X10 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xda0a0129;         (* arm_SBC X9 X9 X10 *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0x3dc427bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4240)) *)
  w 0x9b077c6a;         (* arm_MUL X10 X3 X7 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x9b097cac;         (* arm_MUL X12 X5 X9 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc04fe0;         (* arm_LDR Q0 SP (Immediate_Offset (word 304)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc01b61;         (* arm_LDR Q1 X27 (Immediate_Offset (word 96)) *)
  w 0x9bc97caf;         (* arm_UMULH X15 X5 X9 *)
  w 0x4e805822;         (* arm_UZP2 Q2 Q1 Q0 32 *)
  w 0xab0b01ab;         (* arm_ADDS X11 X13 X11 *)
  w 0x0ea12803;         (* arm_XTN Q3 Q0 32 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0x9a1f01ed;         (* arm_ADC X13 X15 XZR *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0xab0a016e;         (* arm_ADDS X14 X11 X10 *)
  w 0x2ea4c065;         (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  w 0xba0b018f;         (* arm_ADCS X15 X12 X11 *)
  w 0x2ea2c066;         (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  w 0xba0c01b0;         (* arm_ADCS X16 X13 X12 *)
  w 0x4e805807;         (* arm_UZP2 Q7 Q0 Q0 32 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0x4ea09c20;         (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xba0b020b;         (* arm_ADCS X11 X16 X11 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0xba0c022c;         (* arm_ADCS X12 X17 X12 *)
  w 0x2ea2c0e2;         (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6ea02800;         (* arm_UADDLP Q0 Q0 32 *)
  w 0xeb040070;         (* arm_SUBS X16 X3 X4 *)
  w 0x4e211cc1;         (* arm_AND_VEC Q1 Q6 Q1 128 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2ea480e1;         (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x4f605400;         (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  w 0xeb070113;         (* arm_SUBS X19 X8 X7 *)
  w 0x6f6014c2;         (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x2ea48060;         (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x6f601422;         (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0x3dc053e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 320)) *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0x3dc01f63;         (* arm_LDR Q3 X27 (Immediate_Offset (word 112)) *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0x4e815864;         (* arm_UZP2 Q4 Q3 Q1 32 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0x0ea12825;         (* arm_XTN Q5 Q1 32 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x0ea12866;         (* arm_XTN Q6 Q3 32 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x2ea6c0a7;         (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x2ea4c0b0;         (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x4e815831;         (* arm_UZP2 Q17 Q1 Q1 32 *)
  w 0x9a1101ad;         (* arm_ADC X13 X13 X17 *)
  w 0x4ea19c61;         (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  w 0xeb050063;         (* arm_SUBS X3 X3 X5 *)
  w 0x6f00e5e3;         (* arm_MOVI Q3 (word 4294967295) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0x2ea4c224;         (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0x6ea02821;         (* arm_UADDLP Q1 Q1 32 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0x4e231e03;         (* arm_AND_VEC Q3 Q16 Q3 128 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x2ea68223;         (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4f605421;         (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  w 0xda902207;         (* arm_CINV X7 X16 Condition_CC *)
  w 0x6f601604;         (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  w 0xca070063;         (* arm_EOR X3 X3 X7 *)
  w 0x2ea680a1;         (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  w 0xca070230;         (* arm_EOR X16 X17 X7 *)
  w 0x6f601464;         (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x3dc057e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 336)) *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x3dc02365;         (* arm_LDR Q5 X27 (Immediate_Offset (word 128)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x4e8358a6;         (* arm_UZP2 Q6 Q5 Q3 32 *)
  w 0xba07018b;         (* arm_ADCS X11 X12 X7 *)
  w 0x0ea12867;         (* arm_XTN Q7 Q3 32 *)
  w 0x9a0701a7;         (* arm_ADC X7 X13 X7 *)
  w 0x0ea128b0;         (* arm_XTN Q16 Q5 32 *)
  w 0xeb050084;         (* arm_SUBS X4 X4 X5 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0x2eb0c0f1;         (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0x2ea6c0f2;         (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  w 0xeb080128;         (* arm_SUBS X8 X9 X8 *)
  w 0x4e835873;         (* arm_UZP2 Q19 Q3 Q3 32 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0x4ea39ca3;         (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x6f00e5e5;         (* arm_MOVI Q5 (word 4294967295) *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xda8520a5;         (* arm_CINV X5 X5 Condition_CC *)
  w 0x2ea6c266;         (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ea02863;         (* arm_UADDLP Q3 Q3 32 *)
  w 0xca050128;         (* arm_EOR X8 X9 X5 *)
  w 0x4e251e45;         (* arm_AND_VEC Q5 Q18 Q5 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x2eb08265;         (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x4f605463;         (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x6f601646;         (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  w 0x9a0500e5;         (* arm_ADC X5 X7 X5 *)
  w 0x2eb080e3;         (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0x4e083c48;         (* arm_UMOV X8 Q2 0 8 *)
  w 0x4e183c09;         (* arm_UMOV X9 Q0 1 8 *)
  w 0x4e183c4b;         (* arm_UMOV X11 Q2 1 8 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0x4e083c8d;         (* arm_UMOV X13 Q4 0 8 *)
  w 0xab090108;         (* arm_ADDS X8 X8 X9 *)
  w 0xba0c0169;         (* arm_ADCS X9 X11 X12 *)
  w 0x9a1f01ab;         (* arm_ADC X11 X13 XZR *)
  w 0xab07010c;         (* arm_ADDS X12 X8 X7 *)
  w 0xba08012d;         (* arm_ADCS X13 X9 X8 *)
  w 0xba090170;         (* arm_ADCS X16 X11 X9 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba090229;         (* arm_ADCS X9 X17 X9 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xa95347f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9465373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&96))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba13018c;         (* arm_ADCS X12 X12 X19 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xf9409bf0;         (* arm_LDR X16 SP (Immediate_Offset (word 304)) *)
  w 0xf940a3f1;         (* arm_LDR X17 SP (Immediate_Offset (word 320)) *)
  w 0xf9403373;         (* arm_LDR X19 X27 (Immediate_Offset (word 96)) *)
  w 0xf9403b74;         (* arm_LDR X20 X27 (Immediate_Offset (word 112)) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa953c7f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&312))) *)
  w 0xa946d373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&104))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba130108;         (* arm_ADCS X8 X8 X19 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa90233e7;         (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bed;         (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba09018c;         (* arm_ADCS X12 X12 X9 *)
  w 0xba0b01ad;         (* arm_ADCS X13 X13 X11 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xca06014a;         (* arm_EOR X10 X10 X6 *)
  w 0xca0601ce;         (* arm_EOR X14 X14 X6 *)
  w 0xca0601ef;         (* arm_EOR X15 X15 X6 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0xba0e018a;         (* arm_ADCS X10 X12 X14 *)
  w 0xba0f01ac;         (* arm_ADCS X12 X13 X15 *)
  w 0xba030103;         (* arm_ADCS X3 X8 X3 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba050165;         (* arm_ADCS X5 X11 X5 *)
  w 0xba060208;         (* arm_ADCS X8 X16 X6 *)
  w 0x9a0603e6;         (* arm_ADC X6 XZR X6 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0x4e183c8b;         (* arm_UMOV X11 Q4 1 8 *)
  w 0x4e083c6d;         (* arm_UMOV X13 Q3 0 8 *)
  w 0x4e083cce;         (* arm_UMOV X14 Q6 0 8 *)
  w 0x4e183c6f;         (* arm_UMOV X15 Q3 1 8 *)
  w 0x4e183cd0;         (* arm_UMOV X16 Q6 1 8 *)
  w 0x3dc42bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4256)) *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba0f01cd;         (* arm_ADCS X13 X14 X15 *)
  w 0x9a1f020e;         (* arm_ADC X14 X16 XZR *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xab09016f;         (* arm_ADDS X15 X11 X9 *)
  w 0xba0b01b0;         (* arm_ADCS X16 X13 X11 *)
  w 0xba0d01d1;         (* arm_ADCS X17 X14 X13 *)
  w 0x3dc42fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4272)) *)
  w 0x9a1f01d3;         (* arm_ADC X19 X14 XZR *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba0b022b;         (* arm_ADCS X11 X17 X11 *)
  w 0xba0d026d;         (* arm_ADCS X13 X19 X13 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x3dc433ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4288)) *)
  w 0xa954cff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&328))) *)
  w 0xa947d774;         (* arm_LDP X20 X21 X27 (Immediate_Offset (iword (&120))) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0x3dc437bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4304)) *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0x3dc43bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4320)) *)
  w 0xba13016b;         (* arm_ADCS X11 X11 X19 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xf940a7f1;         (* arm_LDR X17 SP (Immediate_Offset (word 328)) *)
  w 0xf940aff3;         (* arm_LDR X19 SP (Immediate_Offset (word 344)) *)
  w 0x3dc43fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4336)) *)
  w 0xf9403f74;         (* arm_LDR X20 X27 (Immediate_Offset (word 120)) *)
  w 0xf9404775;         (* arm_LDR X21 X27 (Immediate_Offset (word 136)) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0x3dc443ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4352)) *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0x3dc447bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4368)) *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x3dc44bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4384)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xa95547e1;         (* arm_LDP X1 X17 SP (Immediate_Offset (iword (&336))) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xa9484f62;         (* arm_LDP X2 X19 X27 (Immediate_Offset (iword (&128))) *)
  w 0xeb110021;         (* arm_SUBS X1 X1 X17 *)
  w 0x3dc44fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4400)) *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb020262;         (* arm_SUBS X2 X19 X2 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0x9b027c33;         (* arm_MUL X19 X1 X2 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xda912222;         (* arm_CINV X2 X17 Condition_CC *)
  w 0xca020021;         (* arm_EOR X1 X1 X2 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xca020271;         (* arm_EOR X17 X19 X2 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x3dc453ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4416)) *)
  w 0xba0101a1;         (* arm_ADCS X1 X13 X1 *)
  w 0x9a0201c2;         (* arm_ADC X2 X14 X2 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xab09016d;         (* arm_ADDS X13 X11 X9 *)
  w 0xba0f002e;         (* arm_ADCS X14 X1 X15 *)
  w 0xba100051;         (* arm_ADCS X17 X2 X16 *)
  w 0x3dc457bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4432)) *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0xba0f0149;         (* arm_ADCS X9 X10 X15 *)
  w 0x3dc45bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4448)) *)
  w 0xba10018a;         (* arm_ADCS X10 X12 X16 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0x3dc45fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4464)) *)
  w 0xba0100c1;         (* arm_ADCS X1 X6 X1 *)
  w 0x9a0200c2;         (* arm_ADC X2 X6 X2 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xa9422fe6;         (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9401bec;         (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  w 0xd3607c6d;         (* arm_LSL X13 X3 32 *)
  w 0x3dc463ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4480)) *)
  w 0xd360fc6e;         (* arm_LSR X14 X3 32 *)
  w 0xaa0481ce;         (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xd360fc8f;         (* arm_LSR X15 X4 32 *)
  w 0xaa0581ef;         (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x3dc467bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4496)) *)
  w 0xaa088210;         (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xaa018231;         (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xd360fc33;         (* arm_LSR X19 X1 32 *)
  w 0xaa028273;         (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xd360fc54;         (* arm_LSR X20 X2 32 *)
  w 0xab0300c6;         (* arm_ADDS X6 X6 X3 *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba05018c;         (* arm_ADCS X12 X12 X5 *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0x3dc46bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4512)) *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xab0301c3;         (* arm_ADDS X3 X14 X3 *)
  w 0xba0401e4;         (* arm_ADCS X4 X15 X4 *)
  w 0x3dc46fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4528)) *)
  w 0xba050205;         (* arm_ADCS X5 X16 X5 *)
  w 0xba080228;         (* arm_ADCS X8 X17 X8 *)
  w 0xba010261;         (* arm_ADCS X1 X19 X1 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba020282;         (* arm_ADCS X2 X20 X2 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x3dc473ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4544)) *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba030183;         (* arm_ADCS X3 X12 X3 *)
  w 0xba0400e4;         (* arm_ADCS X4 X7 X4 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba050125;         (* arm_ADCS X5 X9 X5 *)
  w 0xba080147;         (* arm_ADCS X7 X10 X8 *)
  w 0x3dc477bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4560)) *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f02c8;         (* arm_ADC X8 X22 XZR *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xeb0d00c6;         (* arm_SUBS X6 X6 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0x3dc47bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4576)) *)
  w 0xfa0f0063;         (* arm_SBCS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xfa1100a5;         (* arm_SBCS X5 X5 X17 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xfa1300e7;         (* arm_SBCS X7 X7 X19 *)
  w 0xfa140021;         (* arm_SBCS X1 X1 X20 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x3dc47fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4592)) *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607c2a;         (* arm_LSL X10 X1 32 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xd360fc2b;         (* arm_LSR X11 X1 32 *)
  w 0xaa02816b;         (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc4c;         (* arm_LSR X12 X2 32 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xaa08818c;         (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  w 0xab0a004d;         (* arm_ADDS X13 X2 X10 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xba0b002e;         (* arm_ADCS X14 X1 X11 *)
  w 0xba0c0042;         (* arm_ADCS X2 X2 X12 *)
  w 0x9a1f010f;         (* arm_ADC X15 X8 XZR *)
  w 0x3dc483ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4608)) *)
  w 0xcb080188;         (* arm_SUB X8 X12 X8 *)
  w 0xeb0a0021;         (* arm_SUBS X1 X1 X10 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xfa0b01aa;         (* arm_SBCS X10 X13 X11 *)
  w 0xfa0801c8;         (* arm_SBCS X8 X14 X8 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x3dc487bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4624)) *)
  w 0xda1f01eb;         (* arm_SBC X11 X15 XZR *)
  w 0xb2407fec;         (* arm_MOV X12 (rvalue (word 4294967295)) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xd280002d;         (* arm_MOV X13 (rvalue (word 1)) *)
  w 0xeb0c002e;         (* arm_SUBS X14 X1 X12 *)
  w 0xba0c014c;         (* arm_ADCS X12 X10 X12 *)
  w 0x3dc48bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4640)) *)
  w 0xba0d010d;         (* arm_ADCS X13 X8 X13 *)
  w 0xba1f004f;         (* arm_ADCS X15 X2 XZR *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9a1f0170;         (* arm_ADC X16 X11 XZR *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0xba0a012a;         (* arm_ADCS X10 X9 X10 *)
  w 0x3dc48fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4656)) *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0b00ab;         (* arm_ADCS X11 X5 X11 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9a1f00f1;         (* arm_ADC X17 X7 XZR *)
  w 0xab0e00c6;         (* arm_ADDS X6 X6 X14 *)
  w 0x3dc493ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4672)) *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba1000a5;         (* arm_ADCS X5 X5 X16 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x3dc497bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4688)) *)
  w 0x9a8120c1;         (* arm_CSEL X1 X6 X1 Condition_CS *)
  w 0x9a8a2126;         (* arm_CSEL X6 X9 X10 Condition_CS *)
  w 0x9a882063;         (* arm_CSEL X3 X3 X8 Condition_CS *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0x9a822082;         (* arm_CSEL X2 X4 X2 Condition_CS *)
  w 0x9a8b20a4;         (* arm_CSEL X4 X5 X11 Condition_CS *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9a9120e5;         (* arm_CSEL X5 X7 X17 Condition_CS *)
  w 0xa9131be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9140be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&320))) *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xa91517e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc49bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4704)) *)
  w 0xa94a0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94b0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0x3dc49fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4720)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9462be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&96))) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x3dc4a3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4736)) *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0x3dc4a7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4752)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x3dc4abba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4768)) *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xa9041be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9062be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc4afbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4784)) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9522be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc4b3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4800)) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc4b7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4816)) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc4bbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4832)) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9101be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0x3dc4bfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4848)) *)
  w 0xa91123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9122be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  w 0xa94d13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&208))) *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xa94e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&240))) *)
  w 0x3dc4c3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4864)) *)
  w 0xa9432b69;         (* arm_LDP X9 X10 X27 (Immediate_Offset (iword (&48))) *)
  w 0xa944336b;         (* arm_LDP X11 X12 X27 (Immediate_Offset (iword (&64))) *)
  w 0xa9453b6d;         (* arm_LDP X13 X14 X27 (Immediate_Offset (iword (&80))) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xeb0300c3;         (* arm_SUBS X3 X6 X3 *)
  w 0xfa0400e4;         (* arm_SBCS X4 X7 X4 *)
  w 0x3dc4c7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4880)) *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xeb060063;         (* arm_SUBS X3 X3 X6 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xfa060084;         (* arm_SBCS X4 X4 X6 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xeb0c0127;         (* arm_SUBS X7 X9 X12 *)
  w 0xfa0d0148;         (* arm_SBCS X8 X10 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0x3dc4cbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4896)) *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0xca0a0129;         (* arm_EOR X9 X9 X10 *)
  w 0xeb0a00e7;         (* arm_SUBS X7 X7 X10 *)
  w 0x3dc4cfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4912)) *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda0a0129;         (* arm_SBC X9 X9 X10 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0x9b077c6a;         (* arm_MUL X10 X3 X7 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x3dc4d3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4928)) *)
  w 0x9b097cac;         (* arm_MUL X12 X5 X9 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x3dc037e0;         (* arm_LDR Q0 SP (Immediate_Offset (word 208)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc00f61;         (* arm_LDR Q1 X27 (Immediate_Offset (word 48)) *)
  w 0x9bc97caf;         (* arm_UMULH X15 X5 X9 *)
  w 0x4e805822;         (* arm_UZP2 Q2 Q1 Q0 32 *)
  w 0xab0b01ab;         (* arm_ADDS X11 X13 X11 *)
  w 0x0ea12803;         (* arm_XTN Q3 Q0 32 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0x9a1f01ed;         (* arm_ADC X13 X15 XZR *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0xab0a016e;         (* arm_ADDS X14 X11 X10 *)
  w 0x2ea4c065;         (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  w 0xba0b018f;         (* arm_ADCS X15 X12 X11 *)
  w 0x2ea2c066;         (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  w 0xba0c01b0;         (* arm_ADCS X16 X13 X12 *)
  w 0x4e805807;         (* arm_UZP2 Q7 Q0 Q0 32 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0x4ea09c20;         (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xba0b020b;         (* arm_ADCS X11 X16 X11 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0xba0c022c;         (* arm_ADCS X12 X17 X12 *)
  w 0x2ea2c0e2;         (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6ea02800;         (* arm_UADDLP Q0 Q0 32 *)
  w 0xeb040070;         (* arm_SUBS X16 X3 X4 *)
  w 0x4e211cc1;         (* arm_AND_VEC Q1 Q6 Q1 128 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2ea480e1;         (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x4f605400;         (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  w 0xeb070113;         (* arm_SUBS X19 X8 X7 *)
  w 0x6f6014c2;         (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x2ea48060;         (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x6f601422;         (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0x3dc03be1;         (* arm_LDR Q1 SP (Immediate_Offset (word 224)) *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0x3dc01363;         (* arm_LDR Q3 X27 (Immediate_Offset (word 64)) *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0x4e815864;         (* arm_UZP2 Q4 Q3 Q1 32 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0x0ea12825;         (* arm_XTN Q5 Q1 32 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x0ea12866;         (* arm_XTN Q6 Q3 32 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x2ea6c0a7;         (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x2ea4c0b0;         (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x4e815831;         (* arm_UZP2 Q17 Q1 Q1 32 *)
  w 0x9a1101ad;         (* arm_ADC X13 X13 X17 *)
  w 0x4ea19c61;         (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  w 0xeb050063;         (* arm_SUBS X3 X3 X5 *)
  w 0x6f00e5e3;         (* arm_MOVI Q3 (word 4294967295) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0x2ea4c224;         (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0x6ea02821;         (* arm_UADDLP Q1 Q1 32 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0x4e231e03;         (* arm_AND_VEC Q3 Q16 Q3 128 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x2ea68223;         (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4f605421;         (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  w 0xda902207;         (* arm_CINV X7 X16 Condition_CC *)
  w 0x6f601604;         (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  w 0xca070063;         (* arm_EOR X3 X3 X7 *)
  w 0x2ea680a1;         (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  w 0xca070230;         (* arm_EOR X16 X17 X7 *)
  w 0x6f601464;         (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x3dc03fe3;         (* arm_LDR Q3 SP (Immediate_Offset (word 240)) *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x3dc01765;         (* arm_LDR Q5 X27 (Immediate_Offset (word 80)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x4e8358a6;         (* arm_UZP2 Q6 Q5 Q3 32 *)
  w 0xba07018b;         (* arm_ADCS X11 X12 X7 *)
  w 0x0ea12867;         (* arm_XTN Q7 Q3 32 *)
  w 0x9a0701a7;         (* arm_ADC X7 X13 X7 *)
  w 0x0ea128b0;         (* arm_XTN Q16 Q5 32 *)
  w 0xeb050084;         (* arm_SUBS X4 X4 X5 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0x2eb0c0f1;         (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0x2ea6c0f2;         (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  w 0xeb080128;         (* arm_SUBS X8 X9 X8 *)
  w 0x4e835873;         (* arm_UZP2 Q19 Q3 Q3 32 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0x4ea39ca3;         (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x6f00e5e5;         (* arm_MOVI Q5 (word 4294967295) *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xda8520a5;         (* arm_CINV X5 X5 Condition_CC *)
  w 0x2ea6c266;         (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ea02863;         (* arm_UADDLP Q3 Q3 32 *)
  w 0xca050128;         (* arm_EOR X8 X9 X5 *)
  w 0x4e251e45;         (* arm_AND_VEC Q5 Q18 Q5 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x2eb08265;         (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x4f605463;         (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x6f601646;         (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  w 0x9a0500e5;         (* arm_ADC X5 X7 X5 *)
  w 0x2eb080e3;         (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0x4e083c48;         (* arm_UMOV X8 Q2 0 8 *)
  w 0x4e183c09;         (* arm_UMOV X9 Q0 1 8 *)
  w 0x4e183c4b;         (* arm_UMOV X11 Q2 1 8 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0x4e083c8d;         (* arm_UMOV X13 Q4 0 8 *)
  w 0xab090108;         (* arm_ADDS X8 X8 X9 *)
  w 0xba0c0169;         (* arm_ADCS X9 X11 X12 *)
  w 0x9a1f01ab;         (* arm_ADC X11 X13 XZR *)
  w 0xab07010c;         (* arm_ADDS X12 X8 X7 *)
  w 0xba08012d;         (* arm_ADCS X13 X9 X8 *)
  w 0xba090170;         (* arm_ADCS X16 X11 X9 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba090229;         (* arm_ADCS X9 X17 X9 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xa94d47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9435373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&48))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba13018c;         (* arm_ADCS X12 X12 X19 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xf9406bf0;         (* arm_LDR X16 SP (Immediate_Offset (word 208)) *)
  w 0xf94073f1;         (* arm_LDR X17 SP (Immediate_Offset (word 224)) *)
  w 0xf9401b73;         (* arm_LDR X19 X27 (Immediate_Offset (word 48)) *)
  w 0xf9402374;         (* arm_LDR X20 X27 (Immediate_Offset (word 64)) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa94dc7f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&216))) *)
  w 0xa943d373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&56))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba130108;         (* arm_ADCS X8 X8 X19 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa90233e7;         (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bed;         (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba09018c;         (* arm_ADCS X12 X12 X9 *)
  w 0xba0b01ad;         (* arm_ADCS X13 X13 X11 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xca06014a;         (* arm_EOR X10 X10 X6 *)
  w 0xca0601ce;         (* arm_EOR X14 X14 X6 *)
  w 0xca0601ef;         (* arm_EOR X15 X15 X6 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0xba0e018a;         (* arm_ADCS X10 X12 X14 *)
  w 0xba0f01ac;         (* arm_ADCS X12 X13 X15 *)
  w 0xba030103;         (* arm_ADCS X3 X8 X3 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba050165;         (* arm_ADCS X5 X11 X5 *)
  w 0xba060208;         (* arm_ADCS X8 X16 X6 *)
  w 0x9a0603e6;         (* arm_ADC X6 XZR X6 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0x4e183c8b;         (* arm_UMOV X11 Q4 1 8 *)
  w 0x4e083c6d;         (* arm_UMOV X13 Q3 0 8 *)
  w 0x4e083cce;         (* arm_UMOV X14 Q6 0 8 *)
  w 0x4e183c6f;         (* arm_UMOV X15 Q3 1 8 *)
  w 0x4e183cd0;         (* arm_UMOV X16 Q6 1 8 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba0f01cd;         (* arm_ADCS X13 X14 X15 *)
  w 0x3dc4d7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4944)) *)
  w 0x9a1f020e;         (* arm_ADC X14 X16 XZR *)
  w 0xab09016f;         (* arm_ADDS X15 X11 X9 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba0b01b0;         (* arm_ADCS X16 X13 X11 *)
  w 0xba0d01d1;         (* arm_ADCS X17 X14 X13 *)
  w 0x9a1f01d3;         (* arm_ADC X19 X14 XZR *)
  w 0x3dc4dbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4960)) *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0xba0b022b;         (* arm_ADCS X11 X17 X11 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0d026d;         (* arm_ADCS X13 X19 X13 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xa94ecff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&232))) *)
  w 0x3dc4dfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 4976)) *)
  w 0xa944d774;         (* arm_LDP X20 X21 X27 (Immediate_Offset (iword (&72))) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0x3dc4e3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 4992)) *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba13016b;         (* arm_ADCS X11 X11 X19 *)
  w 0x3dc4e7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5008)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xf94077f1;         (* arm_LDR X17 SP (Immediate_Offset (word 232)) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xf9407ff3;         (* arm_LDR X19 SP (Immediate_Offset (word 248)) *)
  w 0xf9402774;         (* arm_LDR X20 X27 (Immediate_Offset (word 72)) *)
  w 0x3dc4ebba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5024)) *)
  w 0xf9402f75;         (* arm_LDR X21 X27 (Immediate_Offset (word 88)) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0x3dc4efbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5040)) *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0x3dc4f3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5056)) *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0x3dc4f7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5072)) *)
  w 0xa94f47e1;         (* arm_LDP X1 X17 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9454f62;         (* arm_LDP X2 X19 X27 (Immediate_Offset (iword (&80))) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xeb110021;         (* arm_SUBS X1 X1 X17 *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xeb020262;         (* arm_SUBS X2 X19 X2 *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0x9b027c33;         (* arm_MUL X19 X1 X2 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xda912222;         (* arm_CINV X2 X17 Condition_CC *)
  w 0x3dc4fbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5088)) *)
  w 0xca020021;         (* arm_EOR X1 X1 X2 *)
  w 0xca020271;         (* arm_EOR X17 X19 X2 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba0101a1;         (* arm_ADCS X1 X13 X1 *)
  w 0x3dc4ffbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5104)) *)
  w 0x9a0201c2;         (* arm_ADC X2 X14 X2 *)
  w 0xab09016d;         (* arm_ADDS X13 X11 X9 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba0f002e;         (* arm_ADCS X14 X1 X15 *)
  w 0xba100051;         (* arm_ADCS X17 X2 X16 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x3dc503ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5120)) *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba0f0149;         (* arm_ADCS X9 X10 X15 *)
  w 0xba10018a;         (* arm_ADCS X10 X12 X16 *)
  w 0x3dc507bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5136)) *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xba0100c1;         (* arm_ADCS X1 X6 X1 *)
  w 0x3dc50bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5152)) *)
  w 0x9a0200c2;         (* arm_ADC X2 X6 X2 *)
  w 0xa9422fe6;         (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9401bec;         (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xd3607c6d;         (* arm_LSL X13 X3 32 *)
  w 0xd360fc6e;         (* arm_LSR X14 X3 32 *)
  w 0x3dc50fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5168)) *)
  w 0xaa0481ce;         (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc8f;         (* arm_LSR X15 X4 32 *)
  w 0xaa0581ef;         (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0xaa088210;         (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xaa018231;         (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  w 0xd360fc33;         (* arm_LSR X19 X1 32 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xaa028273;         (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc54;         (* arm_LSR X20 X2 32 *)
  w 0x3dc513ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5184)) *)
  w 0xab0300c6;         (* arm_ADDS X6 X6 X3 *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0xba05018c;         (* arm_ADCS X12 X12 X5 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x3dc517bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5200)) *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xab0301c3;         (* arm_ADDS X3 X14 X3 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba0401e4;         (* arm_ADCS X4 X15 X4 *)
  w 0xba050205;         (* arm_ADCS X5 X16 X5 *)
  w 0xba080228;         (* arm_ADCS X8 X17 X8 *)
  w 0x3dc51bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5216)) *)
  w 0xba010261;         (* arm_ADCS X1 X19 X1 *)
  w 0xba020282;         (* arm_ADCS X2 X20 X2 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba030183;         (* arm_ADCS X3 X12 X3 *)
  w 0x3dc51fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5232)) *)
  w 0xba0400e4;         (* arm_ADCS X4 X7 X4 *)
  w 0xba050125;         (* arm_ADCS X5 X9 X5 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba080147;         (* arm_ADCS X7 X10 X8 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x3dc523ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5248)) *)
  w 0x9a1f02c8;         (* arm_ADC X8 X22 XZR *)
  w 0xeb0d00c6;         (* arm_SUBS X6 X6 X13 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xfa0f0063;         (* arm_SBCS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0x3dc527bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5264)) *)
  w 0xfa1100a5;         (* arm_SBCS X5 X5 X17 *)
  w 0xfa1300e7;         (* arm_SBCS X7 X7 X19 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xfa140021;         (* arm_SBCS X1 X1 X20 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xd3607c2a;         (* arm_LSL X10 X1 32 *)
  w 0xd360fc2b;         (* arm_LSR X11 X1 32 *)
  w 0xaa02816b;         (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xd360fc4c;         (* arm_LSR X12 X2 32 *)
  w 0xaa08818c;         (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  w 0x3dc52bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5280)) *)
  w 0xab0a004d;         (* arm_ADDS X13 X2 X10 *)
  w 0xba0b002e;         (* arm_ADCS X14 X1 X11 *)
  w 0xba0c0042;         (* arm_ADCS X2 X2 X12 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9a1f010f;         (* arm_ADC X15 X8 XZR *)
  w 0xcb080188;         (* arm_SUB X8 X12 X8 *)
  w 0x3dc52fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5296)) *)
  w 0xeb0a0021;         (* arm_SUBS X1 X1 X10 *)
  w 0xfa0b01aa;         (* arm_SBCS X10 X13 X11 *)
  w 0xfa0801c8;         (* arm_SBCS X8 X14 X8 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f01eb;         (* arm_SBC X11 X15 XZR *)
  w 0x3dc533ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5312)) *)
  w 0xb2407fec;         (* arm_MOV X12 (rvalue (word 4294967295)) *)
  w 0xd280002d;         (* arm_MOV X13 (rvalue (word 1)) *)
  w 0xeb0c002e;         (* arm_SUBS X14 X1 X12 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba0c014c;         (* arm_ADCS X12 X10 X12 *)
  w 0xba0d010d;         (* arm_ADCS X13 X8 X13 *)
  w 0x3dc537bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5328)) *)
  w 0xba1f004f;         (* arm_ADCS X15 X2 XZR *)
  w 0x9a1f0170;         (* arm_ADC X16 X11 XZR *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xba0a012a;         (* arm_ADCS X10 X9 X10 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0x3dc53bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5344)) *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0b00ab;         (* arm_ADCS X11 X5 X11 *)
  w 0x9a1f00f1;         (* arm_ADC X17 X7 XZR *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xab0e00c6;         (* arm_ADDS X6 X6 X14 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0x3dc53fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5360)) *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0xba1000a5;         (* arm_ADCS X5 X5 X16 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a8120c1;         (* arm_CSEL X1 X6 X1 Condition_CS *)
  w 0x9a8a2126;         (* arm_CSEL X6 X9 X10 Condition_CS *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9a882063;         (* arm_CSEL X3 X3 X8 Condition_CS *)
  w 0x9a822082;         (* arm_CSEL X2 X4 X2 Condition_CS *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0x9a8b20a4;         (* arm_CSEL X4 X5 X11 Condition_CS *)
  w 0x9a9120e5;         (* arm_CSEL X5 X7 X17 Condition_CS *)
  w 0xa90d1be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0x3dc543ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5376)) *)
  w 0xa90e0be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xa94713e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc547bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5392)) *)
  w 0xa9502be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95133eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&272))) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xa9523bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&288))) *)
  w 0xeb0300c3;         (* arm_SUBS X3 X6 X3 *)
  w 0xfa0400e4;         (* arm_SBCS X4 X7 X4 *)
  w 0x3dc54bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5408)) *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0x3dc54fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5424)) *)
  w 0xeb060063;         (* arm_SUBS X3 X3 X6 *)
  w 0xfa060084;         (* arm_SBCS X4 X4 X6 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0xeb0c0127;         (* arm_SUBS X7 X9 X12 *)
  w 0xfa0d0148;         (* arm_SBCS X8 X10 X13 *)
  w 0x3dc553ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5440)) *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0xca0a0129;         (* arm_EOR X9 X9 X10 *)
  w 0x3dc557bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5456)) *)
  w 0xeb0a00e7;         (* arm_SUBS X7 X7 X10 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda0a0129;         (* arm_SBC X9 X9 X10 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0x9b077c6a;         (* arm_MUL X10 X3 X7 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x9b097cac;         (* arm_MUL X12 X5 X9 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0x3dc01fe0;         (* arm_LDR Q0 SP (Immediate_Offset (word 112)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc043e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 256)) *)
  w 0x9bc97caf;         (* arm_UMULH X15 X5 X9 *)
  w 0x4e805822;         (* arm_UZP2 Q2 Q1 Q0 32 *)
  w 0xab0b01ab;         (* arm_ADDS X11 X13 X11 *)
  w 0x0ea12803;         (* arm_XTN Q3 Q0 32 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0x9a1f01ed;         (* arm_ADC X13 X15 XZR *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0xab0a016e;         (* arm_ADDS X14 X11 X10 *)
  w 0x2ea4c065;         (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  w 0xba0b018f;         (* arm_ADCS X15 X12 X11 *)
  w 0x2ea2c066;         (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  w 0xba0c01b0;         (* arm_ADCS X16 X13 X12 *)
  w 0x4e805807;         (* arm_UZP2 Q7 Q0 Q0 32 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0x4ea09c20;         (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xba0b020b;         (* arm_ADCS X11 X16 X11 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0xba0c022c;         (* arm_ADCS X12 X17 X12 *)
  w 0x2ea2c0e2;         (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6ea02800;         (* arm_UADDLP Q0 Q0 32 *)
  w 0xeb040070;         (* arm_SUBS X16 X3 X4 *)
  w 0x4e211cc1;         (* arm_AND_VEC Q1 Q6 Q1 128 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2ea480e1;         (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x4f605400;         (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  w 0xeb070113;         (* arm_SUBS X19 X8 X7 *)
  w 0x6f6014c2;         (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x2ea48060;         (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x6f601422;         (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0x3dc023e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 128)) *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0x3dc047e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 272)) *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0x4e815864;         (* arm_UZP2 Q4 Q3 Q1 32 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0x0ea12825;         (* arm_XTN Q5 Q1 32 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x0ea12866;         (* arm_XTN Q6 Q3 32 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x2ea6c0a7;         (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x2ea4c0b0;         (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x4e815831;         (* arm_UZP2 Q17 Q1 Q1 32 *)
  w 0x9a1101ad;         (* arm_ADC X13 X13 X17 *)
  w 0x4ea19c61;         (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  w 0xeb050063;         (* arm_SUBS X3 X3 X5 *)
  w 0x6f00e5e3;         (* arm_MOVI Q3 (word 4294967295) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0x2ea4c224;         (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0x6ea02821;         (* arm_UADDLP Q1 Q1 32 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0x4e231e03;         (* arm_AND_VEC Q3 Q16 Q3 128 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x2ea68223;         (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4f605421;         (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  w 0xda902207;         (* arm_CINV X7 X16 Condition_CC *)
  w 0x6f601604;         (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  w 0xca070063;         (* arm_EOR X3 X3 X7 *)
  w 0x2ea680a1;         (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  w 0xca070230;         (* arm_EOR X16 X17 X7 *)
  w 0x6f601464;         (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x3dc027e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 144)) *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x3dc04be5;         (* arm_LDR Q5 SP (Immediate_Offset (word 288)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x4e8358a6;         (* arm_UZP2 Q6 Q5 Q3 32 *)
  w 0xba07018b;         (* arm_ADCS X11 X12 X7 *)
  w 0x0ea12867;         (* arm_XTN Q7 Q3 32 *)
  w 0x9a0701a7;         (* arm_ADC X7 X13 X7 *)
  w 0x0ea128b0;         (* arm_XTN Q16 Q5 32 *)
  w 0xeb050084;         (* arm_SUBS X4 X4 X5 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0x2eb0c0f1;         (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0x2ea6c0f2;         (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  w 0xeb080128;         (* arm_SUBS X8 X9 X8 *)
  w 0x4e835873;         (* arm_UZP2 Q19 Q3 Q3 32 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0x4ea39ca3;         (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x6f00e5e5;         (* arm_MOVI Q5 (word 4294967295) *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xda8520a5;         (* arm_CINV X5 X5 Condition_CC *)
  w 0x2ea6c266;         (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ea02863;         (* arm_UADDLP Q3 Q3 32 *)
  w 0xca050128;         (* arm_EOR X8 X9 X5 *)
  w 0x4e251e45;         (* arm_AND_VEC Q5 Q18 Q5 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x2eb08265;         (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x4f605463;         (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x6f601646;         (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  w 0x9a0500e5;         (* arm_ADC X5 X7 X5 *)
  w 0x2eb080e3;         (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0x4e083c48;         (* arm_UMOV X8 Q2 0 8 *)
  w 0x4e183c09;         (* arm_UMOV X9 Q0 1 8 *)
  w 0x4e183c4b;         (* arm_UMOV X11 Q2 1 8 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0x4e083c8d;         (* arm_UMOV X13 Q4 0 8 *)
  w 0xab090108;         (* arm_ADDS X8 X8 X9 *)
  w 0xba0c0169;         (* arm_ADCS X9 X11 X12 *)
  w 0x9a1f01ab;         (* arm_ADC X11 X13 XZR *)
  w 0xab07010c;         (* arm_ADDS X12 X8 X7 *)
  w 0xba08012d;         (* arm_ADCS X13 X9 X8 *)
  w 0xba090170;         (* arm_ADCS X16 X11 X9 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba090229;         (* arm_ADCS X9 X17 X9 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xa94747f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&112))) *)
  w 0xa95053f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&256))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba13018c;         (* arm_ADCS X12 X12 X19 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xf9403bf0;         (* arm_LDR X16 SP (Immediate_Offset (word 112)) *)
  w 0xf94043f1;         (* arm_LDR X17 SP (Immediate_Offset (word 128)) *)
  w 0xf94083f3;         (* arm_LDR X19 SP (Immediate_Offset (word 256)) *)
  w 0xf9408bf4;         (* arm_LDR X20 SP (Immediate_Offset (word 272)) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa947c7f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&120))) *)
  w 0xa950d3f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&264))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba130108;         (* arm_ADCS X8 X8 X19 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa90233e7;         (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bed;         (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba09018c;         (* arm_ADCS X12 X12 X9 *)
  w 0xba0b01ad;         (* arm_ADCS X13 X13 X11 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xca06014a;         (* arm_EOR X10 X10 X6 *)
  w 0xca0601ce;         (* arm_EOR X14 X14 X6 *)
  w 0xca0601ef;         (* arm_EOR X15 X15 X6 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0xba0e018a;         (* arm_ADCS X10 X12 X14 *)
  w 0xba0f01ac;         (* arm_ADCS X12 X13 X15 *)
  w 0xba030103;         (* arm_ADCS X3 X8 X3 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba050165;         (* arm_ADCS X5 X11 X5 *)
  w 0xba060208;         (* arm_ADCS X8 X16 X6 *)
  w 0x9a0603e6;         (* arm_ADC X6 XZR X6 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0x4e183c8b;         (* arm_UMOV X11 Q4 1 8 *)
  w 0x4e083c6d;         (* arm_UMOV X13 Q3 0 8 *)
  w 0x4e083cce;         (* arm_UMOV X14 Q6 0 8 *)
  w 0x4e183c6f;         (* arm_UMOV X15 Q3 1 8 *)
  w 0x4e183cd0;         (* arm_UMOV X16 Q6 1 8 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0x3dc55bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5472)) *)
  w 0xba0f01cd;         (* arm_ADCS X13 X14 X15 *)
  w 0x9a1f020e;         (* arm_ADC X14 X16 XZR *)
  w 0xab09016f;         (* arm_ADDS X15 X11 X9 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba0b01b0;         (* arm_ADCS X16 X13 X11 *)
  w 0xba0d01d1;         (* arm_ADCS X17 X14 X13 *)
  w 0x3dc55fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5488)) *)
  w 0x9a1f01d3;         (* arm_ADC X19 X14 XZR *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0xba0b022b;         (* arm_ADCS X11 X17 X11 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba0d026d;         (* arm_ADCS X13 X19 X13 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x3dc563ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5504)) *)
  w 0xa948cff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&136))) *)
  w 0xa951d7f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&280))) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0x3dc567bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5520)) *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0x3dc56bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5536)) *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba13016b;         (* arm_ADCS X11 X11 X19 *)
  w 0x3dc56fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5552)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xf94047f1;         (* arm_LDR X17 SP (Immediate_Offset (word 136)) *)
  w 0xf9404ff3;         (* arm_LDR X19 SP (Immediate_Offset (word 152)) *)
  w 0xf9408ff4;         (* arm_LDR X20 SP (Immediate_Offset (word 280)) *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xf94097f5;         (* arm_LDR X21 SP (Immediate_Offset (word 296)) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0x3dc573ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5568)) *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0x3dc577bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5584)) *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x3dc57bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5600)) *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xa94947e1;         (* arm_LDP X1 X17 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9524fe2;         (* arm_LDP X2 X19 SP (Immediate_Offset (iword (&288))) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xeb110021;         (* arm_SUBS X1 X1 X17 *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0x3dc57fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5616)) *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb020262;         (* arm_SUBS X2 X19 X2 *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9b027c33;         (* arm_MUL X19 X1 X2 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0x3dc583ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5632)) *)
  w 0xda912222;         (* arm_CINV X2 X17 Condition_CC *)
  w 0xca020021;         (* arm_EOR X1 X1 X2 *)
  w 0xca020271;         (* arm_EOR X17 X19 X2 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x3dc587bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5648)) *)
  w 0xba0101a1;         (* arm_ADCS X1 X13 X1 *)
  w 0x9a0201c2;         (* arm_ADC X2 X14 X2 *)
  w 0xab09016d;         (* arm_ADDS X13 X11 X9 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xba0f002e;         (* arm_ADCS X14 X1 X15 *)
  w 0xba100051;         (* arm_ADCS X17 X2 X16 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0xba0f0149;         (* arm_ADCS X9 X10 X15 *)
  w 0xba10018a;         (* arm_ADCS X10 X12 X16 *)
  w 0x3dc58bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5664)) *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xba0100c1;         (* arm_ADCS X1 X6 X1 *)
  w 0x3dc58fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5680)) *)
  w 0x9a0200c2;         (* arm_ADC X2 X6 X2 *)
  w 0xa9422fe6;         (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xf9401bec;         (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  w 0xd3607c6d;         (* arm_LSL X13 X3 32 *)
  w 0xd360fc6e;         (* arm_LSR X14 X3 32 *)
  w 0x3dc593ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5696)) *)
  w 0xaa0481ce;         (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc8f;         (* arm_LSR X15 X4 32 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xaa0581ef;         (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0xaa088210;         (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  w 0x3dc597bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5712)) *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xaa018231;         (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xd360fc33;         (* arm_LSR X19 X1 32 *)
  w 0xaa028273;         (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc54;         (* arm_LSR X20 X2 32 *)
  w 0x3dc59bba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5728)) *)
  w 0xab0300c6;         (* arm_ADDS X6 X6 X3 *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba05018c;         (* arm_ADCS X12 X12 X5 *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0x3dc59fbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5744)) *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xab0301c3;         (* arm_ADDS X3 X14 X3 *)
  w 0xba0401e4;         (* arm_ADCS X4 X15 X4 *)
  w 0xba050205;         (* arm_ADCS X5 X16 X5 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xba080228;         (* arm_ADCS X8 X17 X8 *)
  w 0xba010261;         (* arm_ADCS X1 X19 X1 *)
  w 0xba020282;         (* arm_ADCS X2 X20 X2 *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0x3dc5a3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5760)) *)
  w 0xba030183;         (* arm_ADCS X3 X12 X3 *)
  w 0xba0400e4;         (* arm_ADCS X4 X7 X4 *)
  w 0xba050125;         (* arm_ADCS X5 X9 X5 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xba080147;         (* arm_ADCS X7 X10 X8 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x3dc5a7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5776)) *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f02c8;         (* arm_ADC X8 X22 XZR *)
  w 0xeb0d00c6;         (* arm_SUBS X6 X6 X13 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xfa0f0063;         (* arm_SBCS X3 X3 X15 *)
  w 0x3dc5abba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5792)) *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xfa1100a5;         (* arm_SBCS X5 X5 X17 *)
  w 0xfa1300e7;         (* arm_SBCS X7 X7 X19 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xfa140021;         (* arm_SBCS X1 X1 X20 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x3dc5afbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5808)) *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607c2a;         (* arm_LSL X10 X1 32 *)
  w 0xd360fc2b;         (* arm_LSR X11 X1 32 *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xaa02816b;         (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc4c;         (* arm_LSR X12 X2 32 *)
  w 0x3dc5b3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5824)) *)
  w 0xaa08818c;         (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  w 0xab0a004d;         (* arm_ADDS X13 X2 X10 *)
  w 0xba0b002e;         (* arm_ADCS X14 X1 X11 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xba0c0042;         (* arm_ADCS X2 X2 X12 *)
  w 0x9a1f010f;         (* arm_ADC X15 X8 XZR *)
  w 0xcb080188;         (* arm_SUB X8 X12 X8 *)
  w 0x3dc5b7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5840)) *)
  w 0xeb0a0021;         (* arm_SUBS X1 X1 X10 *)
  w 0xfa0b01aa;         (* arm_SBCS X10 X13 X11 *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xfa0801c8;         (* arm_SBCS X8 X14 X8 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f01eb;         (* arm_SBC X11 X15 XZR *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xb2407fec;         (* arm_MOV X12 (rvalue (word 4294967295)) *)
  w 0xd280002d;         (* arm_MOV X13 (rvalue (word 1)) *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xeb0c002e;         (* arm_SUBS X14 X1 X12 *)
  w 0xba0c014c;         (* arm_ADCS X12 X10 X12 *)
  w 0xba0d010d;         (* arm_ADCS X13 X8 X13 *)
  w 0x3dc5bbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5856)) *)
  w 0xba1f004f;         (* arm_ADCS X15 X2 XZR *)
  w 0x9a1f0170;         (* arm_ADC X16 X11 XZR *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0xba0a012a;         (* arm_ADCS X10 X9 X10 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0x3dc5bfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5872)) *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0b00ab;         (* arm_ADCS X11 X5 X11 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0x9a1f00f1;         (* arm_ADC X17 X7 XZR *)
  w 0xab0e00c6;         (* arm_ADDS X6 X6 X14 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0x3dc5c3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5888)) *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xba1000a5;         (* arm_ADCS X5 X5 X16 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a8120c1;         (* arm_CSEL X1 X6 X1 Condition_CS *)
  w 0x3dc5c7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5904)) *)
  w 0x9a8a2126;         (* arm_CSEL X6 X9 X10 Condition_CS *)
  w 0x9a882063;         (* arm_CSEL X3 X3 X8 Condition_CS *)
  w 0x9a822082;         (* arm_CSEL X2 X4 X2 Condition_CS *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9a8b20a4;         (* arm_CSEL X4 X5 X11 Condition_CS *)
  w 0x9a9120e5;         (* arm_CSEL X5 X7 X17 Condition_CS *)
  w 0x3dc5cbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5920)) *)
  w 0xa9101be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9110be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&272))) *)
  w 0xa91217e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&288))) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0x3dc5cfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5936)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9522be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  w 0xa94f0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x3dc5d3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5952)) *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0x3dc5d7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 5968)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x3dc5dbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 5984)) *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9101be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xa91123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9122be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9460778;         (* arm_LDP X24 X1 X27 (Immediate_Offset (iword (&96))) *)
  w 0x3dc5dfbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 6000)) *)
  w 0xa9470f62;         (* arm_LDP X2 X3 X27 (Immediate_Offset (iword (&112))) *)
  w 0xa9481764;         (* arm_LDP X4 X5 X27 (Immediate_Offset (iword (&128))) *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0xaa010306;         (* arm_ORR X6 X24 X1 *)
  w 0xaa030047;         (* arm_ORR X7 X2 X3 *)
  w 0xaa050088;         (* arm_ORR X8 X4 X5 *)
  w 0x3dc5e3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 6016)) *)
  w 0xaa0700c6;         (* arm_ORR X6 X6 X7 *)
  w 0xaa0800c6;         (* arm_ORR X6 X6 X8 *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xeb1f00df;         (* arm_CMP X6 XZR *)
  w 0xa94407f8;         (* arm_LDP X24 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9405393;         (* arm_LDP X19 X20 X28 (Immediate_Offset (iword (&0))) *)
  w 0x3dc5e7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 6032)) *)
  w 0x9a931318;         (* arm_CSEL X24 X24 X19 Condition_NE *)
  w 0x9a941021;         (* arm_CSEL X1 X1 X20 Condition_NE *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xa9450fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9415393;         (* arm_LDP X19 X20 X28 (Immediate_Offset (iword (&16))) *)
  w 0x9a931042;         (* arm_CSEL X2 X2 X19 Condition_NE *)
  w 0x6efd37dc;         (* arm_CMHI_VEC Q28 Q30 Q29 64 128 *)
  w 0x9a941063;         (* arm_CSEL X3 X3 X20 Condition_NE *)
  w 0xa94617e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&96))) *)
  w 0x4eff87bd;         (* arm_ADD_VEC Q29 Q29 Q31 64 128 *)
  w 0xa9425393;         (* arm_LDP X19 X20 X28 (Immediate_Offset (iword (&32))) *)
  w 0x9a931084;         (* arm_CSEL X4 X4 X19 Condition_NE *)
  w 0x9a9410a5;         (* arm_CSEL X5 X5 X20 Condition_NE *)
  w 0x3dc5ebba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 6048)) *)
  w 0xa9501fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9435393;         (* arm_LDP X19 X20 X28 (Immediate_Offset (iword (&48))) *)
  w 0x9a9310c6;         (* arm_CSEL X6 X6 X19 Condition_NE *)
  w 0x6ebc1f54;         (* arm_BIT Q20 Q26 Q28 128 *)
  w 0x9a9410e7;         (* arm_CSEL X7 X7 X20 Condition_NE *)
  w 0xa95127e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&272))) *)
  w 0x3dc5efbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 6064)) *)
  w 0xa9445393;         (* arm_LDP X19 X20 X28 (Immediate_Offset (iword (&64))) *)
  w 0x9a931108;         (* arm_CSEL X8 X8 X19 Condition_NE *)
  w 0x9a941129;         (* arm_CSEL X9 X9 X20 Condition_NE *)
  w 0x6ebc1f75;         (* arm_BIT Q21 Q27 Q28 128 *)
  w 0xa9522fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9455393;         (* arm_LDP X19 X20 X28 (Immediate_Offset (iword (&80))) *)
  w 0x3dc5f3ba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 6080)) *)
  w 0x9a93114a;         (* arm_CSEL X10 X10 X19 Condition_NE *)
  w 0x9a94116b;         (* arm_CSEL X11 X11 X20 Condition_NE *)
  w 0xa95337ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&304))) *)
  w 0x6ebc1f56;         (* arm_BIT Q22 Q26 Q28 128 *)
  w 0xd2800033;         (* arm_MOV X19 (rvalue (word 1)) *)
  w 0x9a93118c;         (* arm_CSEL X12 X12 X19 Condition_NE *)
  w 0x3dc5f7bb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 6096)) *)
  w 0x9a9f11ad;         (* arm_CSEL X13 X13 XZR Condition_NE *)
  w 0xa9543fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&320))) *)
  w 0x9a9f11ce;         (* arm_CSEL X14 X14 XZR Condition_NE *)
  w 0x6ebc1f77;         (* arm_BIT Q23 Q27 Q28 128 *)
  w 0x9a9f11ef;         (* arm_CSEL X15 X15 XZR Condition_NE *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
  w 0x3dc5fbba;         (* arm_LDR Q26 X29 (Immediate_Offset (word 6112)) *)
  w 0x9a9f1210;         (* arm_CSEL X16 X16 XZR Condition_NE *)
  w 0x9a9f1231;         (* arm_CSEL X17 X17 XZR Condition_NE *)
  w 0xa9000418;         (* arm_STP X24 X1 X0 (Immediate_Offset (iword (&0))) *)
  w 0x6ebc1f58;         (* arm_BIT Q24 Q26 Q28 128 *)
  w 0xa9010c02;         (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9021404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0x3dc5ffbb;         (* arm_LDR Q27 X29 (Immediate_Offset (word 6128)) *)
  w 0xa9031c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9042408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9052c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&80))) *)
  w 0x6ebc1f79;         (* arm_BIT Q25 Q27 Q28 128 *)
  w 0xa906340c;         (* arm_STP X12 X13 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9073c0e;         (* arm_STP X14 X15 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9084410;         (* arm_STP X16 X17 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa95653f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9575bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95863f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9596bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a73fb;         (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&416))) *)
  w 0x9106c3ff;         (* arm_ADD SP SP (rvalue (word 432)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd10783ff;         (* arm_SUB SP SP (rvalue (word 480)) *)
  w 0xa91953f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&400))) *)
  w 0xa91a5bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&416))) *)
  w 0xa91b63f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&432))) *)
  w 0xa91c6bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d73fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&464))) *)
  w 0xaa0003fb;         (* arm_MOV X27 X0 *)
  w 0xaa0103fc;         (* arm_MOV X28 X1 *)
  w 0xa9461383;         (* arm_LDP X3 X4 X28 (Immediate_Offset (iword (&96))) *)
  w 0x6f00e5e0;         (* arm_MOVI Q0 (word 4294967295) *)
  w 0xa9471b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&112))) *)
  w 0xa9482387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&128))) *)
  w 0xeb060069;         (* arm_SUBS X9 X3 X6 *)
  w 0x3dc01b81;         (* arm_LDR Q1 X28 (Immediate_Offset (word 96)) *)
  w 0xfa07008a;         (* arm_SBCS X10 X4 X7 *)
  w 0xfa0800ab;         (* arm_SBCS X11 X5 X8 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0xca0c0129;         (* arm_EOR X9 X9 X12 *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xda0c016b;         (* arm_SBC X11 X11 X12 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x9b047c6c;         (* arm_MUL X12 X3 X4 *)
  w 0x9bc47c6d;         (* arm_UMULH X13 X3 X4 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x9bc57c63;         (* arm_UMULH X3 X3 X5 *)
  w 0x9b057c8f;         (* arm_MUL X15 X4 X5 *)
  w 0x9bc57c84;         (* arm_UMULH X4 X4 X5 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0xab0e01a5;         (* arm_ADDS X5 X13 X14 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0500a5;         (* arm_ADCS X5 X5 X5 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c2e;         (* arm_UMOV X14 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c4f;         (* arm_UMOV X15 Q2 0 8 *)
  w 0x4e183c30;         (* arm_UMOV X16 Q1 1 8 *)
  w 0x4e183c51;         (* arm_UMOV X17 Q2 1 8 *)
  w 0x3dc01f81;         (* arm_LDR Q1 X28 (Immediate_Offset (word 112)) *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c33;         (* arm_UMOV X19 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c54;         (* arm_UMOV X20 Q2 0 8 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0x3dc02383;         (* arm_LDR Q3 X28 (Immediate_Offset (word 128)) *)
  w 0xba1000a1;         (* arm_ADCS X1 X5 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x6e034064;         (* arm_EXT Q4 Q3 Q3 64 *)
  w 0x9a1401a5;         (* arm_ADC X5 X13 X20 *)
  w 0xab0301cd;         (* arm_ADDS X13 X14 X3 *)
  w 0xba04018f;         (* arm_ADCS X15 X12 X4 *)
  w 0x0f208465;         (* arm_SHRN Q5 Q3 32 32 *)
  w 0xba050030;         (* arm_ADCS X16 X1 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x0e843863;         (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0x9b077cd3;         (* arm_MUL X19 X6 X7 *)
  w 0x2ea5c0a4;         (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0x2ea3c0a5;         (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  w 0x9b087cf6;         (* arm_MUL X22 X7 X8 *)
  w 0x9bc87ce7;         (* arm_UMULH X7 X7 X8 *)
  w 0xab150288;         (* arm_ADDS X8 X20 X21 *)
  w 0x2ea3c063;         (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  w 0xba1600c6;         (* arm_ADCS X6 X6 X22 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0x4ea51ca6;         (* arm_MOV_VEC Q6 Q5 128 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0xba0600c6;         (* arm_ADCS X6 X6 X6 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0x6f601466;         (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x4e183c35;         (* arm_UMOV X21 Q1 1 8 *)
  w 0x4e183c56;         (* arm_UMOV X22 Q2 1 8 *)
  w 0x4e201cc0;         (* arm_AND_VEC Q0 Q6 Q0 128 *)
  w 0x4ee58400;         (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  w 0x6f601404;         (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  w 0x6f605403;         (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  w 0x4e083c77;         (* arm_UMOV X23 Q3 0 8 *)
  w 0x6f6014c4;         (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  w 0x4e083c98;         (* arm_UMOV X24 Q4 0 8 *)
  w 0x4e183c79;         (* arm_UMOV X25 Q3 1 8 *)
  w 0x4e183c9a;         (* arm_UMOV X26 Q4 1 8 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0xba1800c6;         (* arm_ADCS X6 X6 X24 *)
  w 0xba1900e7;         (* arm_ADCS X7 X7 X25 *)
  w 0x9a1a0294;         (* arm_ADC X20 X20 X26 *)
  w 0xab1500d6;         (* arm_ADDS X22 X6 X21 *)
  w 0xba1300f7;         (* arm_ADCS X23 X7 X19 *)
  w 0xba080298;         (* arm_ADCS X24 X20 X8 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a1f0294;         (* arm_ADC X20 X20 XZR *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0xba0703e7;         (* arm_ADCS X7 XZR X7 *)
  w 0x9a1403f0;         (* arm_ADC X16 XZR X20 *)
  w 0x9b0a7d31;         (* arm_MUL X17 X9 X10 *)
  w 0x9bca7d33;         (* arm_UMULH X19 X9 X10 *)
  w 0x9b0b7d34;         (* arm_MUL X20 X9 X11 *)
  w 0x9bcb7d35;         (* arm_UMULH X21 X9 X11 *)
  w 0x9b0b7d56;         (* arm_MUL X22 X10 X11 *)
  w 0x9bcb7d57;         (* arm_UMULH X23 X10 X11 *)
  w 0xab140273;         (* arm_ADDS X19 X19 X20 *)
  w 0xba1602b4;         (* arm_ADCS X20 X21 X22 *)
  w 0x9a1f02f5;         (* arm_ADC X21 X23 XZR *)
  w 0xab110231;         (* arm_ADDS X17 X17 X17 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b097d37;         (* arm_MUL X23 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0x9b0a7d58;         (* arm_MUL X24 X10 X10 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x9b0b7d79;         (* arm_MUL X25 X11 X11 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab090229;         (* arm_ADDS X9 X17 X9 *)
  w 0xba180271;         (* arm_ADCS X17 X19 X24 *)
  w 0xba0a028a;         (* arm_ADCS X10 X20 X10 *)
  w 0xba1902b3;         (* arm_ADCS X19 X21 X25 *)
  w 0x9a0b02cb;         (* arm_ADC X11 X22 X11 *)
  w 0xeb1701ad;         (* arm_SUBS X13 X13 X23 *)
  w 0xfa0901e9;         (* arm_SBCS X9 X15 X9 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa0b00a5;         (* arm_SBCS X5 X5 X11 *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020a;         (* arm_SBC X10 X16 XZR *)
  w 0xd3607c6b;         (* arm_LSL X11 X3 32 *)
  w 0xd360fc6f;         (* arm_LSR X15 X3 32 *)
  w 0xaa0481ef;         (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc90;         (* arm_LSR X16 X4 32 *)
  w 0xaa058210;         (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb1;         (* arm_LSR X17 X5 32 *)
  w 0xaa068231;         (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  w 0xd360fcd3;         (* arm_LSR X19 X6 32 *)
  w 0xaa078273;         (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  w 0xd360fcf4;         (* arm_LSR X20 X7 32 *)
  w 0xaa0a8294;         (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  w 0xd360fd55;         (* arm_LSR X21 X10 32 *)
  w 0xab0301ce;         (* arm_ADDS X14 X14 X3 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0xba070129;         (* arm_ADCS X9 X9 X7 *)
  w 0xba0a0108;         (* arm_ADCS X8 X8 X10 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0301e3;         (* arm_ADDS X3 X15 X3 *)
  w 0xba040204;         (* arm_ADCS X4 X16 X4 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0xba070287;         (* arm_ADCS X7 X20 X7 *)
  w 0xba0a02aa;         (* arm_ADCS X10 X21 X10 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab0b018c;         (* arm_ADDS X12 X12 X11 *)
  w 0xba030021;         (* arm_ADCS X1 X1 X3 *)
  w 0xba0401a3;         (* arm_ADCS X3 X13 X4 *)
  w 0xba050124;         (* arm_ADCS X4 X9 X5 *)
  w 0xba060105;         (* arm_ADCS X5 X8 X6 *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0xba1f0147;         (* arm_ADCS X7 X10 XZR *)
  w 0x9a1f02e8;         (* arm_ADC X8 X23 XZR *)
  w 0xeb0b01c9;         (* arm_SUBS X9 X14 X11 *)
  w 0xfa0f018a;         (* arm_SBCS X10 X12 X15 *)
  w 0xfa100021;         (* arm_SBCS X1 X1 X16 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa1400a5;         (* arm_SBCS X5 X5 X20 *)
  w 0xfa1500c6;         (* arm_SBCS X6 X6 X21 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607ccb;         (* arm_LSL X11 X6 32 *)
  w 0xd360fccc;         (* arm_LSR X12 X6 32 *)
  w 0xaa07818c;         (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  w 0xd360fced;         (* arm_LSR X13 X7 32 *)
  w 0xaa0881ad;         (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  w 0xab0b00ee;         (* arm_ADDS X14 X7 X11 *)
  w 0xba0c00cf;         (* arm_ADCS X15 X6 X12 *)
  w 0xba0d00e7;         (* arm_ADCS X7 X7 X13 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0xcb0801a8;         (* arm_SUB X8 X13 X8 *)
  w 0xeb0b00c6;         (* arm_SUBS X6 X6 X11 *)
  w 0xfa0c01cb;         (* arm_SBCS X11 X14 X12 *)
  w 0xfa0801e8;         (* arm_SBCS X8 X15 X8 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020c;         (* arm_SBC X12 X16 XZR *)
  w 0xb2407fed;         (* arm_MOV X13 (rvalue (word 4294967295)) *)
  w 0xd280002e;         (* arm_MOV X14 (rvalue (word 1)) *)
  w 0xeb0d00cf;         (* arm_SUBS X15 X6 X13 *)
  w 0xba0d016d;         (* arm_ADCS X13 X11 X13 *)
  w 0xba0e010e;         (* arm_ADCS X14 X8 X14 *)
  w 0xba1f00f0;         (* arm_ADCS X16 X7 XZR *)
  w 0x9a1f0191;         (* arm_ADC X17 X12 XZR *)
  w 0xab060126;         (* arm_ADDS X6 X9 X6 *)
  w 0xba0b014b;         (* arm_ADCS X11 X10 X11 *)
  w 0xba080028;         (* arm_ADCS X8 X1 X8 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba0c008c;         (* arm_ADCS X12 X4 X12 *)
  w 0x9a1f00b3;         (* arm_ADC X19 X5 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba0e0021;         (* arm_ADCS X1 X1 X14 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a862126;         (* arm_CSEL X6 X9 X6 Condition_CS *)
  w 0x9a8b2149;         (* arm_CSEL X9 X10 X11 Condition_CS *)
  w 0x9a882021;         (* arm_CSEL X1 X1 X8 Condition_CS *)
  w 0x9a872063;         (* arm_CSEL X3 X3 X7 Condition_CS *)
  w 0x9a8c2084;         (* arm_CSEL X4 X4 X12 Condition_CS *)
  w 0x9a9320a5;         (* arm_CSEL X5 X5 X19 Condition_CS *)
  w 0xa90427e6;         (* arm_STP X6 X9 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9050fe1;         (* arm_STP X1 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xa90617e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9431383;         (* arm_LDP X3 X4 X28 (Immediate_Offset (iword (&48))) *)
  w 0x6f00e5e0;         (* arm_MOVI Q0 (word 4294967295) *)
  w 0xa9441b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&64))) *)
  w 0xa9452387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&80))) *)
  w 0xeb060069;         (* arm_SUBS X9 X3 X6 *)
  w 0x3dc00f81;         (* arm_LDR Q1 X28 (Immediate_Offset (word 48)) *)
  w 0xfa07008a;         (* arm_SBCS X10 X4 X7 *)
  w 0xfa0800ab;         (* arm_SBCS X11 X5 X8 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0xca0c0129;         (* arm_EOR X9 X9 X12 *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xda0c016b;         (* arm_SBC X11 X11 X12 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x9b047c6c;         (* arm_MUL X12 X3 X4 *)
  w 0x9bc47c6d;         (* arm_UMULH X13 X3 X4 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x9bc57c63;         (* arm_UMULH X3 X3 X5 *)
  w 0x9b057c8f;         (* arm_MUL X15 X4 X5 *)
  w 0x9bc57c84;         (* arm_UMULH X4 X4 X5 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0xab0e01a5;         (* arm_ADDS X5 X13 X14 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0500a5;         (* arm_ADCS X5 X5 X5 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c2e;         (* arm_UMOV X14 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c4f;         (* arm_UMOV X15 Q2 0 8 *)
  w 0x4e183c30;         (* arm_UMOV X16 Q1 1 8 *)
  w 0x4e183c51;         (* arm_UMOV X17 Q2 1 8 *)
  w 0x3dc01381;         (* arm_LDR Q1 X28 (Immediate_Offset (word 64)) *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c33;         (* arm_UMOV X19 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c54;         (* arm_UMOV X20 Q2 0 8 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0x3dc01783;         (* arm_LDR Q3 X28 (Immediate_Offset (word 80)) *)
  w 0xba1000a1;         (* arm_ADCS X1 X5 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x6e034064;         (* arm_EXT Q4 Q3 Q3 64 *)
  w 0x9a1401a5;         (* arm_ADC X5 X13 X20 *)
  w 0xab0301cd;         (* arm_ADDS X13 X14 X3 *)
  w 0xba04018f;         (* arm_ADCS X15 X12 X4 *)
  w 0x0f208465;         (* arm_SHRN Q5 Q3 32 32 *)
  w 0xba050030;         (* arm_ADCS X16 X1 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x0e843863;         (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0x9b077cd3;         (* arm_MUL X19 X6 X7 *)
  w 0x2ea5c0a4;         (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0x2ea3c0a5;         (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  w 0x9b087cf6;         (* arm_MUL X22 X7 X8 *)
  w 0x9bc87ce7;         (* arm_UMULH X7 X7 X8 *)
  w 0xab150288;         (* arm_ADDS X8 X20 X21 *)
  w 0x2ea3c063;         (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  w 0xba1600c6;         (* arm_ADCS X6 X6 X22 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0x4ea51ca6;         (* arm_MOV_VEC Q6 Q5 128 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0xba0600c6;         (* arm_ADCS X6 X6 X6 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0x6f601466;         (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x4e183c35;         (* arm_UMOV X21 Q1 1 8 *)
  w 0x4e183c56;         (* arm_UMOV X22 Q2 1 8 *)
  w 0x4e201cc0;         (* arm_AND_VEC Q0 Q6 Q0 128 *)
  w 0x4ee58400;         (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  w 0x6f601404;         (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  w 0x6f605403;         (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  w 0x4e083c77;         (* arm_UMOV X23 Q3 0 8 *)
  w 0x6f6014c4;         (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  w 0x4e083c98;         (* arm_UMOV X24 Q4 0 8 *)
  w 0x4e183c79;         (* arm_UMOV X25 Q3 1 8 *)
  w 0x4e183c9a;         (* arm_UMOV X26 Q4 1 8 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0xba1800c6;         (* arm_ADCS X6 X6 X24 *)
  w 0xba1900e7;         (* arm_ADCS X7 X7 X25 *)
  w 0x9a1a0294;         (* arm_ADC X20 X20 X26 *)
  w 0xab1500d6;         (* arm_ADDS X22 X6 X21 *)
  w 0xba1300f7;         (* arm_ADCS X23 X7 X19 *)
  w 0xba080298;         (* arm_ADCS X24 X20 X8 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a1f0294;         (* arm_ADC X20 X20 XZR *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0xba0703e7;         (* arm_ADCS X7 XZR X7 *)
  w 0x9a1403f0;         (* arm_ADC X16 XZR X20 *)
  w 0x9b0a7d31;         (* arm_MUL X17 X9 X10 *)
  w 0x9bca7d33;         (* arm_UMULH X19 X9 X10 *)
  w 0x9b0b7d34;         (* arm_MUL X20 X9 X11 *)
  w 0x9bcb7d35;         (* arm_UMULH X21 X9 X11 *)
  w 0x9b0b7d56;         (* arm_MUL X22 X10 X11 *)
  w 0x9bcb7d57;         (* arm_UMULH X23 X10 X11 *)
  w 0xab140273;         (* arm_ADDS X19 X19 X20 *)
  w 0xba1602b4;         (* arm_ADCS X20 X21 X22 *)
  w 0x9a1f02f5;         (* arm_ADC X21 X23 XZR *)
  w 0xab110231;         (* arm_ADDS X17 X17 X17 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b097d37;         (* arm_MUL X23 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0x9b0a7d58;         (* arm_MUL X24 X10 X10 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x9b0b7d79;         (* arm_MUL X25 X11 X11 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab090229;         (* arm_ADDS X9 X17 X9 *)
  w 0xba180271;         (* arm_ADCS X17 X19 X24 *)
  w 0xba0a028a;         (* arm_ADCS X10 X20 X10 *)
  w 0xba1902b3;         (* arm_ADCS X19 X21 X25 *)
  w 0x9a0b02cb;         (* arm_ADC X11 X22 X11 *)
  w 0xeb1701ad;         (* arm_SUBS X13 X13 X23 *)
  w 0xfa0901e9;         (* arm_SBCS X9 X15 X9 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa0b00a5;         (* arm_SBCS X5 X5 X11 *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020a;         (* arm_SBC X10 X16 XZR *)
  w 0xd3607c6b;         (* arm_LSL X11 X3 32 *)
  w 0xd360fc6f;         (* arm_LSR X15 X3 32 *)
  w 0xaa0481ef;         (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc90;         (* arm_LSR X16 X4 32 *)
  w 0xaa058210;         (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb1;         (* arm_LSR X17 X5 32 *)
  w 0xaa068231;         (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  w 0xd360fcd3;         (* arm_LSR X19 X6 32 *)
  w 0xaa078273;         (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  w 0xd360fcf4;         (* arm_LSR X20 X7 32 *)
  w 0xaa0a8294;         (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  w 0xd360fd55;         (* arm_LSR X21 X10 32 *)
  w 0xab0301ce;         (* arm_ADDS X14 X14 X3 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0xba070129;         (* arm_ADCS X9 X9 X7 *)
  w 0xba0a0108;         (* arm_ADCS X8 X8 X10 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0301e3;         (* arm_ADDS X3 X15 X3 *)
  w 0xba040204;         (* arm_ADCS X4 X16 X4 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0xba070287;         (* arm_ADCS X7 X20 X7 *)
  w 0xba0a02aa;         (* arm_ADCS X10 X21 X10 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab0b018c;         (* arm_ADDS X12 X12 X11 *)
  w 0xba030021;         (* arm_ADCS X1 X1 X3 *)
  w 0xba0401a3;         (* arm_ADCS X3 X13 X4 *)
  w 0xba050124;         (* arm_ADCS X4 X9 X5 *)
  w 0xba060105;         (* arm_ADCS X5 X8 X6 *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0xba1f0147;         (* arm_ADCS X7 X10 XZR *)
  w 0x9a1f02e8;         (* arm_ADC X8 X23 XZR *)
  w 0xeb0b01c9;         (* arm_SUBS X9 X14 X11 *)
  w 0xfa0f018a;         (* arm_SBCS X10 X12 X15 *)
  w 0xfa100021;         (* arm_SBCS X1 X1 X16 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa1400a5;         (* arm_SBCS X5 X5 X20 *)
  w 0xfa1500c6;         (* arm_SBCS X6 X6 X21 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607ccb;         (* arm_LSL X11 X6 32 *)
  w 0xd360fccc;         (* arm_LSR X12 X6 32 *)
  w 0xaa07818c;         (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  w 0xd360fced;         (* arm_LSR X13 X7 32 *)
  w 0xaa0881ad;         (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  w 0xab0b00ee;         (* arm_ADDS X14 X7 X11 *)
  w 0xba0c00cf;         (* arm_ADCS X15 X6 X12 *)
  w 0xba0d00e7;         (* arm_ADCS X7 X7 X13 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0xcb0801a8;         (* arm_SUB X8 X13 X8 *)
  w 0xeb0b00c6;         (* arm_SUBS X6 X6 X11 *)
  w 0xfa0c01cb;         (* arm_SBCS X11 X14 X12 *)
  w 0xfa0801e8;         (* arm_SBCS X8 X15 X8 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020c;         (* arm_SBC X12 X16 XZR *)
  w 0xb2407fed;         (* arm_MOV X13 (rvalue (word 4294967295)) *)
  w 0xd280002e;         (* arm_MOV X14 (rvalue (word 1)) *)
  w 0xeb0d00cf;         (* arm_SUBS X15 X6 X13 *)
  w 0xba0d016d;         (* arm_ADCS X13 X11 X13 *)
  w 0xba0e010e;         (* arm_ADCS X14 X8 X14 *)
  w 0xba1f00f0;         (* arm_ADCS X16 X7 XZR *)
  w 0x9a1f0191;         (* arm_ADC X17 X12 XZR *)
  w 0xab060126;         (* arm_ADDS X6 X9 X6 *)
  w 0xba0b014b;         (* arm_ADCS X11 X10 X11 *)
  w 0xba080028;         (* arm_ADCS X8 X1 X8 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba0c008c;         (* arm_ADCS X12 X4 X12 *)
  w 0x9a1f00b3;         (* arm_ADC X19 X5 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba0e0021;         (* arm_ADCS X1 X1 X14 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a862126;         (* arm_CSEL X6 X9 X6 Condition_CS *)
  w 0x9a8b2149;         (* arm_CSEL X9 X10 X11 Condition_CS *)
  w 0x9a882021;         (* arm_CSEL X1 X1 X8 Condition_CS *)
  w 0x9a872063;         (* arm_CSEL X3 X3 X7 Condition_CS *)
  w 0x9a8c2084;         (* arm_CSEL X4 X4 X12 Condition_CS *)
  w 0x9a9320a5;         (* arm_CSEL X5 X5 X19 Condition_CS *)
  w 0xa90727e6;         (* arm_STP X6 X9 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9080fe1;         (* arm_STP X1 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90917e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9401b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9412387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa9422b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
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
  w 0xa9131be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa91423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9152be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9401b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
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
  w 0xa9101be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9122be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  w 0xa95313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9541be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9502be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95133eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9523bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&288))) *)
  w 0xeb0300c3;         (* arm_SUBS X3 X6 X3 *)
  w 0xfa0400e4;         (* arm_SBCS X4 X7 X4 *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xeb060063;         (* arm_SUBS X3 X3 X6 *)
  w 0xfa060084;         (* arm_SBCS X4 X4 X6 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0xeb0c0127;         (* arm_SUBS X7 X9 X12 *)
  w 0xfa0d0148;         (* arm_SBCS X8 X10 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0xca0a0129;         (* arm_EOR X9 X9 X10 *)
  w 0xeb0a00e7;         (* arm_SUBS X7 X7 X10 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda0a0129;         (* arm_SBC X9 X9 X10 *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0x9b077c6a;         (* arm_MUL X10 X3 X7 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x9b097cac;         (* arm_MUL X12 X5 X9 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc04fe0;         (* arm_LDR Q0 SP (Immediate_Offset (word 304)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc043e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 256)) *)
  w 0x9bc97caf;         (* arm_UMULH X15 X5 X9 *)
  w 0x4e805822;         (* arm_UZP2 Q2 Q1 Q0 32 *)
  w 0xab0b01ab;         (* arm_ADDS X11 X13 X11 *)
  w 0x0ea12803;         (* arm_XTN Q3 Q0 32 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0x9a1f01ed;         (* arm_ADC X13 X15 XZR *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0xab0a016e;         (* arm_ADDS X14 X11 X10 *)
  w 0x2ea4c065;         (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  w 0xba0b018f;         (* arm_ADCS X15 X12 X11 *)
  w 0x2ea2c066;         (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  w 0xba0c01b0;         (* arm_ADCS X16 X13 X12 *)
  w 0x4e805807;         (* arm_UZP2 Q7 Q0 Q0 32 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0x4ea09c20;         (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xba0b020b;         (* arm_ADCS X11 X16 X11 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0xba0c022c;         (* arm_ADCS X12 X17 X12 *)
  w 0x2ea2c0e2;         (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6ea02800;         (* arm_UADDLP Q0 Q0 32 *)
  w 0xeb040070;         (* arm_SUBS X16 X3 X4 *)
  w 0x4e211cc1;         (* arm_AND_VEC Q1 Q6 Q1 128 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2ea480e1;         (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x4f605400;         (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  w 0xeb070113;         (* arm_SUBS X19 X8 X7 *)
  w 0x6f6014c2;         (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x2ea48060;         (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x6f601422;         (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0x3dc053e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 320)) *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0x3dc047e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 272)) *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0x4e815864;         (* arm_UZP2 Q4 Q3 Q1 32 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0x0ea12825;         (* arm_XTN Q5 Q1 32 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x0ea12866;         (* arm_XTN Q6 Q3 32 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x2ea6c0a7;         (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x2ea4c0b0;         (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x4e815831;         (* arm_UZP2 Q17 Q1 Q1 32 *)
  w 0x9a1101ad;         (* arm_ADC X13 X13 X17 *)
  w 0x4ea19c61;         (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  w 0xeb050063;         (* arm_SUBS X3 X3 X5 *)
  w 0x6f00e5e3;         (* arm_MOVI Q3 (word 4294967295) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0x2ea4c224;         (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0x6ea02821;         (* arm_UADDLP Q1 Q1 32 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0x4e231e03;         (* arm_AND_VEC Q3 Q16 Q3 128 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x2ea68223;         (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4f605421;         (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  w 0xda902207;         (* arm_CINV X7 X16 Condition_CC *)
  w 0x6f601604;         (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  w 0xca070063;         (* arm_EOR X3 X3 X7 *)
  w 0x2ea680a1;         (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  w 0xca070230;         (* arm_EOR X16 X17 X7 *)
  w 0x6f601464;         (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x3dc057e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 336)) *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x3dc04be5;         (* arm_LDR Q5 SP (Immediate_Offset (word 288)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x4e8358a6;         (* arm_UZP2 Q6 Q5 Q3 32 *)
  w 0xba07018b;         (* arm_ADCS X11 X12 X7 *)
  w 0x0ea12867;         (* arm_XTN Q7 Q3 32 *)
  w 0x9a0701a7;         (* arm_ADC X7 X13 X7 *)
  w 0x0ea128b0;         (* arm_XTN Q16 Q5 32 *)
  w 0xeb050084;         (* arm_SUBS X4 X4 X5 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0x2eb0c0f1;         (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0x2ea6c0f2;         (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  w 0xeb080128;         (* arm_SUBS X8 X9 X8 *)
  w 0x4e835873;         (* arm_UZP2 Q19 Q3 Q3 32 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0x4ea39ca3;         (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x6f00e5e5;         (* arm_MOVI Q5 (word 4294967295) *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xda8520a5;         (* arm_CINV X5 X5 Condition_CC *)
  w 0x2ea6c266;         (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ea02863;         (* arm_UADDLP Q3 Q3 32 *)
  w 0xca050128;         (* arm_EOR X8 X9 X5 *)
  w 0x4e251e45;         (* arm_AND_VEC Q5 Q18 Q5 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x2eb08265;         (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x4f605463;         (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x6f601646;         (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  w 0x9a0500e5;         (* arm_ADC X5 X7 X5 *)
  w 0x2eb080e3;         (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0x4e083c48;         (* arm_UMOV X8 Q2 0 8 *)
  w 0x4e183c09;         (* arm_UMOV X9 Q0 1 8 *)
  w 0x4e183c4b;         (* arm_UMOV X11 Q2 1 8 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0x4e083c8d;         (* arm_UMOV X13 Q4 0 8 *)
  w 0xab090108;         (* arm_ADDS X8 X8 X9 *)
  w 0xba0c0169;         (* arm_ADCS X9 X11 X12 *)
  w 0x9a1f01ab;         (* arm_ADC X11 X13 XZR *)
  w 0xab07010c;         (* arm_ADDS X12 X8 X7 *)
  w 0xba08012d;         (* arm_ADCS X13 X9 X8 *)
  w 0xba090170;         (* arm_ADCS X16 X11 X9 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba090229;         (* arm_ADCS X9 X17 X9 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xa95347f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&304))) *)
  w 0xa95053f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&256))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba13018c;         (* arm_ADCS X12 X12 X19 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xf9409bf0;         (* arm_LDR X16 SP (Immediate_Offset (word 304)) *)
  w 0xf940a3f1;         (* arm_LDR X17 SP (Immediate_Offset (word 320)) *)
  w 0xf94083f3;         (* arm_LDR X19 SP (Immediate_Offset (word 256)) *)
  w 0xf9408bf4;         (* arm_LDR X20 SP (Immediate_Offset (word 272)) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa953c7f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&312))) *)
  w 0xa950d3f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&264))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba130108;         (* arm_ADCS X8 X8 X19 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa90233e7;         (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bed;         (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba09018c;         (* arm_ADCS X12 X12 X9 *)
  w 0xba0b01ad;         (* arm_ADCS X13 X13 X11 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xca06014a;         (* arm_EOR X10 X10 X6 *)
  w 0xca0601ce;         (* arm_EOR X14 X14 X6 *)
  w 0xca0601ef;         (* arm_EOR X15 X15 X6 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0xba0e018a;         (* arm_ADCS X10 X12 X14 *)
  w 0xba0f01ac;         (* arm_ADCS X12 X13 X15 *)
  w 0xba030103;         (* arm_ADCS X3 X8 X3 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba050165;         (* arm_ADCS X5 X11 X5 *)
  w 0xba060208;         (* arm_ADCS X8 X16 X6 *)
  w 0x9a0603e6;         (* arm_ADC X6 XZR X6 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0x4e183c8b;         (* arm_UMOV X11 Q4 1 8 *)
  w 0x4e083c6d;         (* arm_UMOV X13 Q3 0 8 *)
  w 0x4e083cce;         (* arm_UMOV X14 Q6 0 8 *)
  w 0x4e183c6f;         (* arm_UMOV X15 Q3 1 8 *)
  w 0x4e183cd0;         (* arm_UMOV X16 Q6 1 8 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba0f01cd;         (* arm_ADCS X13 X14 X15 *)
  w 0x9a1f020e;         (* arm_ADC X14 X16 XZR *)
  w 0xab09016f;         (* arm_ADDS X15 X11 X9 *)
  w 0xba0b01b0;         (* arm_ADCS X16 X13 X11 *)
  w 0xba0d01d1;         (* arm_ADCS X17 X14 X13 *)
  w 0x9a1f01d3;         (* arm_ADC X19 X14 XZR *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0xba0b022b;         (* arm_ADCS X11 X17 X11 *)
  w 0xba0d026d;         (* arm_ADCS X13 X19 X13 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xa954cff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&328))) *)
  w 0xa951d7f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&280))) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba13016b;         (* arm_ADCS X11 X11 X19 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xf940a7f1;         (* arm_LDR X17 SP (Immediate_Offset (word 328)) *)
  w 0xf940aff3;         (* arm_LDR X19 SP (Immediate_Offset (word 344)) *)
  w 0xf9408ff4;         (* arm_LDR X20 SP (Immediate_Offset (word 280)) *)
  w 0xf94097f5;         (* arm_LDR X21 SP (Immediate_Offset (word 296)) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xa95547e1;         (* arm_LDP X1 X17 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9524fe2;         (* arm_LDP X2 X19 SP (Immediate_Offset (iword (&288))) *)
  w 0xeb110021;         (* arm_SUBS X1 X1 X17 *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb020262;         (* arm_SUBS X2 X19 X2 *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0x9b027c33;         (* arm_MUL X19 X1 X2 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xda912222;         (* arm_CINV X2 X17 Condition_CC *)
  w 0xca020021;         (* arm_EOR X1 X1 X2 *)
  w 0xca020271;         (* arm_EOR X17 X19 X2 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba0101a1;         (* arm_ADCS X1 X13 X1 *)
  w 0x9a0201c2;         (* arm_ADC X2 X14 X2 *)
  w 0xab09016d;         (* arm_ADDS X13 X11 X9 *)
  w 0xba0f002e;         (* arm_ADCS X14 X1 X15 *)
  w 0xba100051;         (* arm_ADCS X17 X2 X16 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0xba0f0149;         (* arm_ADCS X9 X10 X15 *)
  w 0xba10018a;         (* arm_ADCS X10 X12 X16 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xba0100c1;         (* arm_ADCS X1 X6 X1 *)
  w 0x9a0200c2;         (* arm_ADC X2 X6 X2 *)
  w 0xa9422fe6;         (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9401bec;         (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  w 0xd3607c6d;         (* arm_LSL X13 X3 32 *)
  w 0xd360fc6e;         (* arm_LSR X14 X3 32 *)
  w 0xaa0481ce;         (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc8f;         (* arm_LSR X15 X4 32 *)
  w 0xaa0581ef;         (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0xaa088210;         (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xaa018231;         (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  w 0xd360fc33;         (* arm_LSR X19 X1 32 *)
  w 0xaa028273;         (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc54;         (* arm_LSR X20 X2 32 *)
  w 0xab0300c6;         (* arm_ADDS X6 X6 X3 *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0xba05018c;         (* arm_ADCS X12 X12 X5 *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xab0301c3;         (* arm_ADDS X3 X14 X3 *)
  w 0xba0401e4;         (* arm_ADCS X4 X15 X4 *)
  w 0xba050205;         (* arm_ADCS X5 X16 X5 *)
  w 0xba080228;         (* arm_ADCS X8 X17 X8 *)
  w 0xba010261;         (* arm_ADCS X1 X19 X1 *)
  w 0xba020282;         (* arm_ADCS X2 X20 X2 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba030183;         (* arm_ADCS X3 X12 X3 *)
  w 0xba0400e4;         (* arm_ADCS X4 X7 X4 *)
  w 0xba050125;         (* arm_ADCS X5 X9 X5 *)
  w 0xba080147;         (* arm_ADCS X7 X10 X8 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f02c8;         (* arm_ADC X8 X22 XZR *)
  w 0xeb0d00c6;         (* arm_SUBS X6 X6 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xfa0f0063;         (* arm_SBCS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xfa1100a5;         (* arm_SBCS X5 X5 X17 *)
  w 0xfa1300e7;         (* arm_SBCS X7 X7 X19 *)
  w 0xfa140021;         (* arm_SBCS X1 X1 X20 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607c2a;         (* arm_LSL X10 X1 32 *)
  w 0xd360fc2b;         (* arm_LSR X11 X1 32 *)
  w 0xaa02816b;         (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc4c;         (* arm_LSR X12 X2 32 *)
  w 0xaa08818c;         (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  w 0xab0a004d;         (* arm_ADDS X13 X2 X10 *)
  w 0xba0b002e;         (* arm_ADCS X14 X1 X11 *)
  w 0xba0c0042;         (* arm_ADCS X2 X2 X12 *)
  w 0x9a1f010f;         (* arm_ADC X15 X8 XZR *)
  w 0xcb080188;         (* arm_SUB X8 X12 X8 *)
  w 0xeb0a0021;         (* arm_SUBS X1 X1 X10 *)
  w 0xfa0b01aa;         (* arm_SBCS X10 X13 X11 *)
  w 0xfa0801c8;         (* arm_SBCS X8 X14 X8 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f01eb;         (* arm_SBC X11 X15 XZR *)
  w 0xb2407fec;         (* arm_MOV X12 (rvalue (word 4294967295)) *)
  w 0xd280002d;         (* arm_MOV X13 (rvalue (word 1)) *)
  w 0xeb0c002e;         (* arm_SUBS X14 X1 X12 *)
  w 0xba0c014c;         (* arm_ADCS X12 X10 X12 *)
  w 0xba0d010d;         (* arm_ADCS X13 X8 X13 *)
  w 0xba1f004f;         (* arm_ADCS X15 X2 XZR *)
  w 0x9a1f0170;         (* arm_ADC X16 X11 XZR *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0xba0a012a;         (* arm_ADCS X10 X9 X10 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0b00ab;         (* arm_ADCS X11 X5 X11 *)
  w 0x9a1f00f1;         (* arm_ADC X17 X7 XZR *)
  w 0xab0e00c6;         (* arm_ADDS X6 X6 X14 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0xba1000a5;         (* arm_ADCS X5 X5 X16 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a8120c1;         (* arm_CSEL X1 X6 X1 Condition_CS *)
  w 0x9a8a2126;         (* arm_CSEL X6 X9 X10 Condition_CS *)
  w 0x9a882063;         (* arm_CSEL X3 X3 X8 Condition_CS *)
  w 0x9a822082;         (* arm_CSEL X2 X4 X2 Condition_CS *)
  w 0x9a8b20a4;         (* arm_CSEL X4 X5 X11 Condition_CS *)
  w 0x9a9120e5;         (* arm_CSEL X5 X7 X17 Condition_CS *)
  w 0xa90a1be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b0be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&176))) *)
  w 0xa90c17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9431b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa9460f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&96))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9442387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&64))) *)
  w 0xa9470f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&112))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa9452b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&80))) *)
  w 0xa9480f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&128))) *)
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
  w 0xa9131be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa91423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9152be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0x6f00e5e0;         (* arm_MOVI Q0 (word 4294967295) *)
  w 0xa94b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb060069;         (* arm_SUBS X9 X3 X6 *)
  w 0x3dc02be1;         (* arm_LDR Q1 SP (Immediate_Offset (word 160)) *)
  w 0xfa07008a;         (* arm_SBCS X10 X4 X7 *)
  w 0xfa0800ab;         (* arm_SBCS X11 X5 X8 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0xca0c0129;         (* arm_EOR X9 X9 X12 *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xda0c016b;         (* arm_SBC X11 X11 X12 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x9b047c6c;         (* arm_MUL X12 X3 X4 *)
  w 0x9bc47c6d;         (* arm_UMULH X13 X3 X4 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x9bc57c63;         (* arm_UMULH X3 X3 X5 *)
  w 0x9b057c8f;         (* arm_MUL X15 X4 X5 *)
  w 0x9bc57c84;         (* arm_UMULH X4 X4 X5 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0xab0e01a5;         (* arm_ADDS X5 X13 X14 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0500a5;         (* arm_ADCS X5 X5 X5 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c2e;         (* arm_UMOV X14 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c4f;         (* arm_UMOV X15 Q2 0 8 *)
  w 0x4e183c30;         (* arm_UMOV X16 Q1 1 8 *)
  w 0x4e183c51;         (* arm_UMOV X17 Q2 1 8 *)
  w 0x3dc02fe1;         (* arm_LDR Q1 SP (Immediate_Offset (word 176)) *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c33;         (* arm_UMOV X19 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c54;         (* arm_UMOV X20 Q2 0 8 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0x3dc033e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 192)) *)
  w 0xba1000a1;         (* arm_ADCS X1 X5 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x6e034064;         (* arm_EXT Q4 Q3 Q3 64 *)
  w 0x9a1401a5;         (* arm_ADC X5 X13 X20 *)
  w 0xab0301cd;         (* arm_ADDS X13 X14 X3 *)
  w 0xba04018f;         (* arm_ADCS X15 X12 X4 *)
  w 0x0f208465;         (* arm_SHRN Q5 Q3 32 32 *)
  w 0xba050030;         (* arm_ADCS X16 X1 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x0e843863;         (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0x9b077cd3;         (* arm_MUL X19 X6 X7 *)
  w 0x2ea5c0a4;         (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0x2ea3c0a5;         (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  w 0x9b087cf6;         (* arm_MUL X22 X7 X8 *)
  w 0x9bc87ce7;         (* arm_UMULH X7 X7 X8 *)
  w 0xab150288;         (* arm_ADDS X8 X20 X21 *)
  w 0x2ea3c063;         (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  w 0xba1600c6;         (* arm_ADCS X6 X6 X22 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0x4ea51ca6;         (* arm_MOV_VEC Q6 Q5 128 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0xba0600c6;         (* arm_ADCS X6 X6 X6 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0x6f601466;         (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x4e183c35;         (* arm_UMOV X21 Q1 1 8 *)
  w 0x4e183c56;         (* arm_UMOV X22 Q2 1 8 *)
  w 0x4e201cc0;         (* arm_AND_VEC Q0 Q6 Q0 128 *)
  w 0x4ee58400;         (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  w 0x6f601404;         (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  w 0x6f605403;         (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  w 0x4e083c77;         (* arm_UMOV X23 Q3 0 8 *)
  w 0x6f6014c4;         (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  w 0x4e083c98;         (* arm_UMOV X24 Q4 0 8 *)
  w 0x4e183c79;         (* arm_UMOV X25 Q3 1 8 *)
  w 0x4e183c9a;         (* arm_UMOV X26 Q4 1 8 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0xba1800c6;         (* arm_ADCS X6 X6 X24 *)
  w 0xba1900e7;         (* arm_ADCS X7 X7 X25 *)
  w 0x9a1a0294;         (* arm_ADC X20 X20 X26 *)
  w 0xab1500d6;         (* arm_ADDS X22 X6 X21 *)
  w 0xba1300f7;         (* arm_ADCS X23 X7 X19 *)
  w 0xba080298;         (* arm_ADCS X24 X20 X8 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a1f0294;         (* arm_ADC X20 X20 XZR *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0xba0703e7;         (* arm_ADCS X7 XZR X7 *)
  w 0x9a1403f0;         (* arm_ADC X16 XZR X20 *)
  w 0x9b0a7d31;         (* arm_MUL X17 X9 X10 *)
  w 0x9bca7d33;         (* arm_UMULH X19 X9 X10 *)
  w 0x9b0b7d34;         (* arm_MUL X20 X9 X11 *)
  w 0x9bcb7d35;         (* arm_UMULH X21 X9 X11 *)
  w 0x9b0b7d56;         (* arm_MUL X22 X10 X11 *)
  w 0x9bcb7d57;         (* arm_UMULH X23 X10 X11 *)
  w 0xab140273;         (* arm_ADDS X19 X19 X20 *)
  w 0xba1602b4;         (* arm_ADCS X20 X21 X22 *)
  w 0x9a1f02f5;         (* arm_ADC X21 X23 XZR *)
  w 0xab110231;         (* arm_ADDS X17 X17 X17 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b097d37;         (* arm_MUL X23 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0x9b0a7d58;         (* arm_MUL X24 X10 X10 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x9b0b7d79;         (* arm_MUL X25 X11 X11 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab090229;         (* arm_ADDS X9 X17 X9 *)
  w 0xba180271;         (* arm_ADCS X17 X19 X24 *)
  w 0xba0a028a;         (* arm_ADCS X10 X20 X10 *)
  w 0xba1902b3;         (* arm_ADCS X19 X21 X25 *)
  w 0x9a0b02cb;         (* arm_ADC X11 X22 X11 *)
  w 0xeb1701ad;         (* arm_SUBS X13 X13 X23 *)
  w 0xfa0901e9;         (* arm_SBCS X9 X15 X9 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa0b00a5;         (* arm_SBCS X5 X5 X11 *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020a;         (* arm_SBC X10 X16 XZR *)
  w 0xd3607c6b;         (* arm_LSL X11 X3 32 *)
  w 0xd360fc6f;         (* arm_LSR X15 X3 32 *)
  w 0xaa0481ef;         (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc90;         (* arm_LSR X16 X4 32 *)
  w 0xaa058210;         (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb1;         (* arm_LSR X17 X5 32 *)
  w 0xaa068231;         (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  w 0xd360fcd3;         (* arm_LSR X19 X6 32 *)
  w 0xaa078273;         (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  w 0xd360fcf4;         (* arm_LSR X20 X7 32 *)
  w 0xaa0a8294;         (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  w 0xd360fd55;         (* arm_LSR X21 X10 32 *)
  w 0xab0301ce;         (* arm_ADDS X14 X14 X3 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0xba070129;         (* arm_ADCS X9 X9 X7 *)
  w 0xba0a0108;         (* arm_ADCS X8 X8 X10 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0301e3;         (* arm_ADDS X3 X15 X3 *)
  w 0xba040204;         (* arm_ADCS X4 X16 X4 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0xba070287;         (* arm_ADCS X7 X20 X7 *)
  w 0xba0a02aa;         (* arm_ADCS X10 X21 X10 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab0b018c;         (* arm_ADDS X12 X12 X11 *)
  w 0xba030021;         (* arm_ADCS X1 X1 X3 *)
  w 0xba0401a3;         (* arm_ADCS X3 X13 X4 *)
  w 0xba050124;         (* arm_ADCS X4 X9 X5 *)
  w 0xba060105;         (* arm_ADCS X5 X8 X6 *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0xba1f0147;         (* arm_ADCS X7 X10 XZR *)
  w 0x9a1f02e8;         (* arm_ADC X8 X23 XZR *)
  w 0xeb0b01c9;         (* arm_SUBS X9 X14 X11 *)
  w 0xfa0f018a;         (* arm_SBCS X10 X12 X15 *)
  w 0xfa100021;         (* arm_SBCS X1 X1 X16 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa1400a5;         (* arm_SBCS X5 X5 X20 *)
  w 0xfa1500c6;         (* arm_SBCS X6 X6 X21 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607ccb;         (* arm_LSL X11 X6 32 *)
  w 0xd360fccc;         (* arm_LSR X12 X6 32 *)
  w 0xaa07818c;         (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  w 0xd360fced;         (* arm_LSR X13 X7 32 *)
  w 0xaa0881ad;         (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  w 0xab0b00ee;         (* arm_ADDS X14 X7 X11 *)
  w 0xba0c00cf;         (* arm_ADCS X15 X6 X12 *)
  w 0xba0d00e7;         (* arm_ADCS X7 X7 X13 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0xcb0801a8;         (* arm_SUB X8 X13 X8 *)
  w 0xeb0b00c6;         (* arm_SUBS X6 X6 X11 *)
  w 0xfa0c01cb;         (* arm_SBCS X11 X14 X12 *)
  w 0xfa0801e8;         (* arm_SBCS X8 X15 X8 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020c;         (* arm_SBC X12 X16 XZR *)
  w 0xb2407fed;         (* arm_MOV X13 (rvalue (word 4294967295)) *)
  w 0xd280002e;         (* arm_MOV X14 (rvalue (word 1)) *)
  w 0xeb0d00cf;         (* arm_SUBS X15 X6 X13 *)
  w 0xba0d016d;         (* arm_ADCS X13 X11 X13 *)
  w 0xba0e010e;         (* arm_ADCS X14 X8 X14 *)
  w 0xba1f00f0;         (* arm_ADCS X16 X7 XZR *)
  w 0x9a1f0191;         (* arm_ADC X17 X12 XZR *)
  w 0xab060126;         (* arm_ADDS X6 X9 X6 *)
  w 0xba0b014b;         (* arm_ADCS X11 X10 X11 *)
  w 0xba080028;         (* arm_ADCS X8 X1 X8 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba0c008c;         (* arm_ADCS X12 X4 X12 *)
  w 0x9a1f00b3;         (* arm_ADC X19 X5 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba0e0021;         (* arm_ADCS X1 X1 X14 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a862126;         (* arm_CSEL X6 X9 X6 Condition_CS *)
  w 0x9a8b2149;         (* arm_CSEL X9 X10 X11 Condition_CS *)
  w 0x9a882021;         (* arm_CSEL X1 X1 X8 Condition_CS *)
  w 0x9a872063;         (* arm_CSEL X3 X3 X7 Condition_CS *)
  w 0x9a8c2084;         (* arm_CSEL X4 X4 X12 Condition_CS *)
  w 0x9a9320a5;         (* arm_CSEL X5 X5 X19 Condition_CS *)
  w 0xa91627e6;         (* arm_STP X6 X9 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9170fe1;         (* arm_STP X1 X3 SP (Immediate_Offset (iword (&368))) *)
  w 0xa91817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9401383;         (* arm_LDP X3 X4 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9411b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9422387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9472be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94833eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9493bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&144))) *)
  w 0xeb0300c3;         (* arm_SUBS X3 X6 X3 *)
  w 0xfa0400e4;         (* arm_SBCS X4 X7 X4 *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xeb060063;         (* arm_SUBS X3 X3 X6 *)
  w 0xfa060084;         (* arm_SBCS X4 X4 X6 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0xeb0c0127;         (* arm_SUBS X7 X9 X12 *)
  w 0xfa0d0148;         (* arm_SBCS X8 X10 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0xca0a0129;         (* arm_EOR X9 X9 X10 *)
  w 0xeb0a00e7;         (* arm_SUBS X7 X7 X10 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda0a0129;         (* arm_SBC X9 X9 X10 *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0x9b077c6a;         (* arm_MUL X10 X3 X7 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x9b097cac;         (* arm_MUL X12 X5 X9 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc00380;         (* arm_LDR Q0 X28 (Immediate_Offset (word 0)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc01fe1;         (* arm_LDR Q1 SP (Immediate_Offset (word 112)) *)
  w 0x9bc97caf;         (* arm_UMULH X15 X5 X9 *)
  w 0x4e805822;         (* arm_UZP2 Q2 Q1 Q0 32 *)
  w 0xab0b01ab;         (* arm_ADDS X11 X13 X11 *)
  w 0x0ea12803;         (* arm_XTN Q3 Q0 32 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0x9a1f01ed;         (* arm_ADC X13 X15 XZR *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0xab0a016e;         (* arm_ADDS X14 X11 X10 *)
  w 0x2ea4c065;         (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  w 0xba0b018f;         (* arm_ADCS X15 X12 X11 *)
  w 0x2ea2c066;         (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  w 0xba0c01b0;         (* arm_ADCS X16 X13 X12 *)
  w 0x4e805807;         (* arm_UZP2 Q7 Q0 Q0 32 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0x4ea09c20;         (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xba0b020b;         (* arm_ADCS X11 X16 X11 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0xba0c022c;         (* arm_ADCS X12 X17 X12 *)
  w 0x2ea2c0e2;         (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6ea02800;         (* arm_UADDLP Q0 Q0 32 *)
  w 0xeb040070;         (* arm_SUBS X16 X3 X4 *)
  w 0x4e211cc1;         (* arm_AND_VEC Q1 Q6 Q1 128 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2ea480e1;         (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x4f605400;         (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  w 0xeb070113;         (* arm_SUBS X19 X8 X7 *)
  w 0x6f6014c2;         (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x2ea48060;         (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x6f601422;         (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0x3dc00781;         (* arm_LDR Q1 X28 (Immediate_Offset (word 16)) *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0x3dc023e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 128)) *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0x4e815864;         (* arm_UZP2 Q4 Q3 Q1 32 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0x0ea12825;         (* arm_XTN Q5 Q1 32 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x0ea12866;         (* arm_XTN Q6 Q3 32 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x2ea6c0a7;         (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x2ea4c0b0;         (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x4e815831;         (* arm_UZP2 Q17 Q1 Q1 32 *)
  w 0x9a1101ad;         (* arm_ADC X13 X13 X17 *)
  w 0x4ea19c61;         (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  w 0xeb050063;         (* arm_SUBS X3 X3 X5 *)
  w 0x6f00e5e3;         (* arm_MOVI Q3 (word 4294967295) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0x2ea4c224;         (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0x6ea02821;         (* arm_UADDLP Q1 Q1 32 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0x4e231e03;         (* arm_AND_VEC Q3 Q16 Q3 128 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x2ea68223;         (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4f605421;         (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  w 0xda902207;         (* arm_CINV X7 X16 Condition_CC *)
  w 0x6f601604;         (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  w 0xca070063;         (* arm_EOR X3 X3 X7 *)
  w 0x2ea680a1;         (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  w 0xca070230;         (* arm_EOR X16 X17 X7 *)
  w 0x6f601464;         (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x3dc00b83;         (* arm_LDR Q3 X28 (Immediate_Offset (word 32)) *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x3dc027e5;         (* arm_LDR Q5 SP (Immediate_Offset (word 144)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x4e8358a6;         (* arm_UZP2 Q6 Q5 Q3 32 *)
  w 0xba07018b;         (* arm_ADCS X11 X12 X7 *)
  w 0x0ea12867;         (* arm_XTN Q7 Q3 32 *)
  w 0x9a0701a7;         (* arm_ADC X7 X13 X7 *)
  w 0x0ea128b0;         (* arm_XTN Q16 Q5 32 *)
  w 0xeb050084;         (* arm_SUBS X4 X4 X5 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0x2eb0c0f1;         (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0x2ea6c0f2;         (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  w 0xeb080128;         (* arm_SUBS X8 X9 X8 *)
  w 0x4e835873;         (* arm_UZP2 Q19 Q3 Q3 32 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0x4ea39ca3;         (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x6f00e5e5;         (* arm_MOVI Q5 (word 4294967295) *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xda8520a5;         (* arm_CINV X5 X5 Condition_CC *)
  w 0x2ea6c266;         (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ea02863;         (* arm_UADDLP Q3 Q3 32 *)
  w 0xca050128;         (* arm_EOR X8 X9 X5 *)
  w 0x4e251e45;         (* arm_AND_VEC Q5 Q18 Q5 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x2eb08265;         (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x4f605463;         (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x6f601646;         (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  w 0x9a0500e5;         (* arm_ADC X5 X7 X5 *)
  w 0x2eb080e3;         (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0x4e083c48;         (* arm_UMOV X8 Q2 0 8 *)
  w 0x4e183c09;         (* arm_UMOV X9 Q0 1 8 *)
  w 0x4e183c4b;         (* arm_UMOV X11 Q2 1 8 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0x4e083c8d;         (* arm_UMOV X13 Q4 0 8 *)
  w 0xab090108;         (* arm_ADDS X8 X8 X9 *)
  w 0xba0c0169;         (* arm_ADCS X9 X11 X12 *)
  w 0x9a1f01ab;         (* arm_ADC X11 X13 XZR *)
  w 0xab07010c;         (* arm_ADDS X12 X8 X7 *)
  w 0xba08012d;         (* arm_ADCS X13 X9 X8 *)
  w 0xba090170;         (* arm_ADCS X16 X11 X9 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba090229;         (* arm_ADCS X9 X17 X9 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xa9404790;         (* arm_LDP X16 X17 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa94753f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&112))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba13018c;         (* arm_ADCS X12 X12 X19 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xf9400390;         (* arm_LDR X16 X28 (Immediate_Offset (word 0)) *)
  w 0xf9400b91;         (* arm_LDR X17 X28 (Immediate_Offset (word 16)) *)
  w 0xf9403bf3;         (* arm_LDR X19 SP (Immediate_Offset (word 112)) *)
  w 0xf94043f4;         (* arm_LDR X20 SP (Immediate_Offset (word 128)) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa940c790;         (* arm_LDP X16 X17 X28 (Immediate_Offset (iword (&8))) *)
  w 0xa947d3f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&120))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba130108;         (* arm_ADCS X8 X8 X19 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa90233e7;         (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bed;         (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba09018c;         (* arm_ADCS X12 X12 X9 *)
  w 0xba0b01ad;         (* arm_ADCS X13 X13 X11 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xca06014a;         (* arm_EOR X10 X10 X6 *)
  w 0xca0601ce;         (* arm_EOR X14 X14 X6 *)
  w 0xca0601ef;         (* arm_EOR X15 X15 X6 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0xba0e018a;         (* arm_ADCS X10 X12 X14 *)
  w 0xba0f01ac;         (* arm_ADCS X12 X13 X15 *)
  w 0xba030103;         (* arm_ADCS X3 X8 X3 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba050165;         (* arm_ADCS X5 X11 X5 *)
  w 0xba060208;         (* arm_ADCS X8 X16 X6 *)
  w 0x9a0603e6;         (* arm_ADC X6 XZR X6 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0x4e183c8b;         (* arm_UMOV X11 Q4 1 8 *)
  w 0x4e083c6d;         (* arm_UMOV X13 Q3 0 8 *)
  w 0x4e083cce;         (* arm_UMOV X14 Q6 0 8 *)
  w 0x4e183c6f;         (* arm_UMOV X15 Q3 1 8 *)
  w 0x4e183cd0;         (* arm_UMOV X16 Q6 1 8 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba0f01cd;         (* arm_ADCS X13 X14 X15 *)
  w 0x9a1f020e;         (* arm_ADC X14 X16 XZR *)
  w 0xab09016f;         (* arm_ADDS X15 X11 X9 *)
  w 0xba0b01b0;         (* arm_ADCS X16 X13 X11 *)
  w 0xba0d01d1;         (* arm_ADCS X17 X14 X13 *)
  w 0x9a1f01d3;         (* arm_ADC X19 X14 XZR *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0xba0b022b;         (* arm_ADCS X11 X17 X11 *)
  w 0xba0d026d;         (* arm_ADCS X13 X19 X13 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xa941cf91;         (* arm_LDP X17 X19 X28 (Immediate_Offset (iword (&24))) *)
  w 0xa948d7f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&136))) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba13016b;         (* arm_ADCS X11 X11 X19 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xf9400f91;         (* arm_LDR X17 X28 (Immediate_Offset (word 24)) *)
  w 0xf9401793;         (* arm_LDR X19 X28 (Immediate_Offset (word 40)) *)
  w 0xf94047f4;         (* arm_LDR X20 SP (Immediate_Offset (word 136)) *)
  w 0xf9404ff5;         (* arm_LDR X21 SP (Immediate_Offset (word 152)) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xa9424781;         (* arm_LDP X1 X17 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9494fe2;         (* arm_LDP X2 X19 SP (Immediate_Offset (iword (&144))) *)
  w 0xeb110021;         (* arm_SUBS X1 X1 X17 *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb020262;         (* arm_SUBS X2 X19 X2 *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0x9b027c33;         (* arm_MUL X19 X1 X2 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xda912222;         (* arm_CINV X2 X17 Condition_CC *)
  w 0xca020021;         (* arm_EOR X1 X1 X2 *)
  w 0xca020271;         (* arm_EOR X17 X19 X2 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba0101a1;         (* arm_ADCS X1 X13 X1 *)
  w 0x9a0201c2;         (* arm_ADC X2 X14 X2 *)
  w 0xab09016d;         (* arm_ADDS X13 X11 X9 *)
  w 0xba0f002e;         (* arm_ADCS X14 X1 X15 *)
  w 0xba100051;         (* arm_ADCS X17 X2 X16 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0xba0f0149;         (* arm_ADCS X9 X10 X15 *)
  w 0xba10018a;         (* arm_ADCS X10 X12 X16 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xba0100c1;         (* arm_ADCS X1 X6 X1 *)
  w 0x9a0200c2;         (* arm_ADC X2 X6 X2 *)
  w 0xa9422fe6;         (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9401bec;         (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  w 0xd3607c6d;         (* arm_LSL X13 X3 32 *)
  w 0xd360fc6e;         (* arm_LSR X14 X3 32 *)
  w 0xaa0481ce;         (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc8f;         (* arm_LSR X15 X4 32 *)
  w 0xaa0581ef;         (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0xaa088210;         (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xaa018231;         (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  w 0xd360fc33;         (* arm_LSR X19 X1 32 *)
  w 0xaa028273;         (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc54;         (* arm_LSR X20 X2 32 *)
  w 0xab0300c6;         (* arm_ADDS X6 X6 X3 *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0xba05018c;         (* arm_ADCS X12 X12 X5 *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xab0301c3;         (* arm_ADDS X3 X14 X3 *)
  w 0xba0401e4;         (* arm_ADCS X4 X15 X4 *)
  w 0xba050205;         (* arm_ADCS X5 X16 X5 *)
  w 0xba080228;         (* arm_ADCS X8 X17 X8 *)
  w 0xba010261;         (* arm_ADCS X1 X19 X1 *)
  w 0xba020282;         (* arm_ADCS X2 X20 X2 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba030183;         (* arm_ADCS X3 X12 X3 *)
  w 0xba0400e4;         (* arm_ADCS X4 X7 X4 *)
  w 0xba050125;         (* arm_ADCS X5 X9 X5 *)
  w 0xba080147;         (* arm_ADCS X7 X10 X8 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f02c8;         (* arm_ADC X8 X22 XZR *)
  w 0xeb0d00c6;         (* arm_SUBS X6 X6 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xfa0f0063;         (* arm_SBCS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xfa1100a5;         (* arm_SBCS X5 X5 X17 *)
  w 0xfa1300e7;         (* arm_SBCS X7 X7 X19 *)
  w 0xfa140021;         (* arm_SBCS X1 X1 X20 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607c2a;         (* arm_LSL X10 X1 32 *)
  w 0xd360fc2b;         (* arm_LSR X11 X1 32 *)
  w 0xaa02816b;         (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc4c;         (* arm_LSR X12 X2 32 *)
  w 0xaa08818c;         (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  w 0xab0a004d;         (* arm_ADDS X13 X2 X10 *)
  w 0xba0b002e;         (* arm_ADCS X14 X1 X11 *)
  w 0xba0c0042;         (* arm_ADCS X2 X2 X12 *)
  w 0x9a1f010f;         (* arm_ADC X15 X8 XZR *)
  w 0xcb080188;         (* arm_SUB X8 X12 X8 *)
  w 0xeb0a0021;         (* arm_SUBS X1 X1 X10 *)
  w 0xfa0b01aa;         (* arm_SBCS X10 X13 X11 *)
  w 0xfa0801c8;         (* arm_SBCS X8 X14 X8 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f01eb;         (* arm_SBC X11 X15 XZR *)
  w 0xb2407fec;         (* arm_MOV X12 (rvalue (word 4294967295)) *)
  w 0xd280002d;         (* arm_MOV X13 (rvalue (word 1)) *)
  w 0xeb0c002e;         (* arm_SUBS X14 X1 X12 *)
  w 0xba0c014c;         (* arm_ADCS X12 X10 X12 *)
  w 0xba0d010d;         (* arm_ADCS X13 X8 X13 *)
  w 0xba1f004f;         (* arm_ADCS X15 X2 XZR *)
  w 0x9a1f0170;         (* arm_ADC X16 X11 XZR *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0xba0a012a;         (* arm_ADCS X10 X9 X10 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0b00ab;         (* arm_ADCS X11 X5 X11 *)
  w 0x9a1f00f1;         (* arm_ADC X17 X7 XZR *)
  w 0xab0e00c6;         (* arm_ADDS X6 X6 X14 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0xba1000a5;         (* arm_ADCS X5 X5 X16 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a8120c1;         (* arm_CSEL X1 X6 X1 Condition_CS *)
  w 0x9a8a2126;         (* arm_CSEL X6 X9 X10 Condition_CS *)
  w 0x9a882063;         (* arm_CSEL X3 X3 X8 Condition_CS *)
  w 0x9a822082;         (* arm_CSEL X2 X4 X2 Condition_CS *)
  w 0x9a8b20a4;         (* arm_CSEL X4 X5 X11 Condition_CS *)
  w 0x9a9120e5;         (* arm_CSEL X5 X7 X17 Condition_CS *)
  w 0xa90d1be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e0be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xa95313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&304))) *)
  w 0x6f00e5e0;         (* arm_MOVI Q0 (word 4294967295) *)
  w 0xa9541be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xeb060069;         (* arm_SUBS X9 X3 X6 *)
  w 0x3dc04fe1;         (* arm_LDR Q1 SP (Immediate_Offset (word 304)) *)
  w 0xfa07008a;         (* arm_SBCS X10 X4 X7 *)
  w 0xfa0800ab;         (* arm_SBCS X11 X5 X8 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0xca0c0129;         (* arm_EOR X9 X9 X12 *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xda0c016b;         (* arm_SBC X11 X11 X12 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x9b047c6c;         (* arm_MUL X12 X3 X4 *)
  w 0x9bc47c6d;         (* arm_UMULH X13 X3 X4 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x9bc57c63;         (* arm_UMULH X3 X3 X5 *)
  w 0x9b057c8f;         (* arm_MUL X15 X4 X5 *)
  w 0x9bc57c84;         (* arm_UMULH X4 X4 X5 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0xab0e01a5;         (* arm_ADDS X5 X13 X14 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0500a5;         (* arm_ADCS X5 X5 X5 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c2e;         (* arm_UMOV X14 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c4f;         (* arm_UMOV X15 Q2 0 8 *)
  w 0x4e183c30;         (* arm_UMOV X16 Q1 1 8 *)
  w 0x4e183c51;         (* arm_UMOV X17 Q2 1 8 *)
  w 0x3dc053e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 320)) *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c33;         (* arm_UMOV X19 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c54;         (* arm_UMOV X20 Q2 0 8 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0x3dc057e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 336)) *)
  w 0xba1000a1;         (* arm_ADCS X1 X5 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x6e034064;         (* arm_EXT Q4 Q3 Q3 64 *)
  w 0x9a1401a5;         (* arm_ADC X5 X13 X20 *)
  w 0xab0301cd;         (* arm_ADDS X13 X14 X3 *)
  w 0xba04018f;         (* arm_ADCS X15 X12 X4 *)
  w 0x0f208465;         (* arm_SHRN Q5 Q3 32 32 *)
  w 0xba050030;         (* arm_ADCS X16 X1 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x0e843863;         (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0x9b077cd3;         (* arm_MUL X19 X6 X7 *)
  w 0x2ea5c0a4;         (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0x2ea3c0a5;         (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  w 0x9b087cf6;         (* arm_MUL X22 X7 X8 *)
  w 0x9bc87ce7;         (* arm_UMULH X7 X7 X8 *)
  w 0xab150288;         (* arm_ADDS X8 X20 X21 *)
  w 0x2ea3c063;         (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  w 0xba1600c6;         (* arm_ADCS X6 X6 X22 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0x4ea51ca6;         (* arm_MOV_VEC Q6 Q5 128 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0xba0600c6;         (* arm_ADCS X6 X6 X6 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0x6f601466;         (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x4e183c35;         (* arm_UMOV X21 Q1 1 8 *)
  w 0x4e183c56;         (* arm_UMOV X22 Q2 1 8 *)
  w 0x4e201cc0;         (* arm_AND_VEC Q0 Q6 Q0 128 *)
  w 0x4ee58400;         (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  w 0x6f601404;         (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  w 0x6f605403;         (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  w 0x4e083c77;         (* arm_UMOV X23 Q3 0 8 *)
  w 0x6f6014c4;         (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  w 0x4e083c98;         (* arm_UMOV X24 Q4 0 8 *)
  w 0x4e183c79;         (* arm_UMOV X25 Q3 1 8 *)
  w 0x4e183c9a;         (* arm_UMOV X26 Q4 1 8 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0xba1800c6;         (* arm_ADCS X6 X6 X24 *)
  w 0xba1900e7;         (* arm_ADCS X7 X7 X25 *)
  w 0x9a1a0294;         (* arm_ADC X20 X20 X26 *)
  w 0xab1500d6;         (* arm_ADDS X22 X6 X21 *)
  w 0xba1300f7;         (* arm_ADCS X23 X7 X19 *)
  w 0xba080298;         (* arm_ADCS X24 X20 X8 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a1f0294;         (* arm_ADC X20 X20 XZR *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0xba0703e7;         (* arm_ADCS X7 XZR X7 *)
  w 0x9a1403f0;         (* arm_ADC X16 XZR X20 *)
  w 0x9b0a7d31;         (* arm_MUL X17 X9 X10 *)
  w 0x9bca7d33;         (* arm_UMULH X19 X9 X10 *)
  w 0x9b0b7d34;         (* arm_MUL X20 X9 X11 *)
  w 0x9bcb7d35;         (* arm_UMULH X21 X9 X11 *)
  w 0x9b0b7d56;         (* arm_MUL X22 X10 X11 *)
  w 0x9bcb7d57;         (* arm_UMULH X23 X10 X11 *)
  w 0xab140273;         (* arm_ADDS X19 X19 X20 *)
  w 0xba1602b4;         (* arm_ADCS X20 X21 X22 *)
  w 0x9a1f02f5;         (* arm_ADC X21 X23 XZR *)
  w 0xab110231;         (* arm_ADDS X17 X17 X17 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b097d37;         (* arm_MUL X23 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0x9b0a7d58;         (* arm_MUL X24 X10 X10 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x9b0b7d79;         (* arm_MUL X25 X11 X11 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab090229;         (* arm_ADDS X9 X17 X9 *)
  w 0xba180271;         (* arm_ADCS X17 X19 X24 *)
  w 0xba0a028a;         (* arm_ADCS X10 X20 X10 *)
  w 0xba1902b3;         (* arm_ADCS X19 X21 X25 *)
  w 0x9a0b02cb;         (* arm_ADC X11 X22 X11 *)
  w 0xeb1701ad;         (* arm_SUBS X13 X13 X23 *)
  w 0xfa0901e9;         (* arm_SBCS X9 X15 X9 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa0b00a5;         (* arm_SBCS X5 X5 X11 *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020a;         (* arm_SBC X10 X16 XZR *)
  w 0xd3607c6b;         (* arm_LSL X11 X3 32 *)
  w 0xd360fc6f;         (* arm_LSR X15 X3 32 *)
  w 0xaa0481ef;         (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc90;         (* arm_LSR X16 X4 32 *)
  w 0xaa058210;         (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb1;         (* arm_LSR X17 X5 32 *)
  w 0xaa068231;         (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  w 0xd360fcd3;         (* arm_LSR X19 X6 32 *)
  w 0xaa078273;         (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  w 0xd360fcf4;         (* arm_LSR X20 X7 32 *)
  w 0xaa0a8294;         (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  w 0xd360fd55;         (* arm_LSR X21 X10 32 *)
  w 0xab0301ce;         (* arm_ADDS X14 X14 X3 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0xba070129;         (* arm_ADCS X9 X9 X7 *)
  w 0xba0a0108;         (* arm_ADCS X8 X8 X10 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0301e3;         (* arm_ADDS X3 X15 X3 *)
  w 0xba040204;         (* arm_ADCS X4 X16 X4 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0xba070287;         (* arm_ADCS X7 X20 X7 *)
  w 0xba0a02aa;         (* arm_ADCS X10 X21 X10 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab0b018c;         (* arm_ADDS X12 X12 X11 *)
  w 0xba030021;         (* arm_ADCS X1 X1 X3 *)
  w 0xba0401a3;         (* arm_ADCS X3 X13 X4 *)
  w 0xba050124;         (* arm_ADCS X4 X9 X5 *)
  w 0xba060105;         (* arm_ADCS X5 X8 X6 *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0xba1f0147;         (* arm_ADCS X7 X10 XZR *)
  w 0x9a1f02e8;         (* arm_ADC X8 X23 XZR *)
  w 0xeb0b01c9;         (* arm_SUBS X9 X14 X11 *)
  w 0xfa0f018a;         (* arm_SBCS X10 X12 X15 *)
  w 0xfa100021;         (* arm_SBCS X1 X1 X16 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa1400a5;         (* arm_SBCS X5 X5 X20 *)
  w 0xfa1500c6;         (* arm_SBCS X6 X6 X21 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607ccb;         (* arm_LSL X11 X6 32 *)
  w 0xd360fccc;         (* arm_LSR X12 X6 32 *)
  w 0xaa07818c;         (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  w 0xd360fced;         (* arm_LSR X13 X7 32 *)
  w 0xaa0881ad;         (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  w 0xab0b00ee;         (* arm_ADDS X14 X7 X11 *)
  w 0xba0c00cf;         (* arm_ADCS X15 X6 X12 *)
  w 0xba0d00e7;         (* arm_ADCS X7 X7 X13 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0xcb0801a8;         (* arm_SUB X8 X13 X8 *)
  w 0xeb0b00c6;         (* arm_SUBS X6 X6 X11 *)
  w 0xfa0c01cb;         (* arm_SBCS X11 X14 X12 *)
  w 0xfa0801e8;         (* arm_SBCS X8 X15 X8 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020c;         (* arm_SBC X12 X16 XZR *)
  w 0xb2407fed;         (* arm_MOV X13 (rvalue (word 4294967295)) *)
  w 0xd280002e;         (* arm_MOV X14 (rvalue (word 1)) *)
  w 0xeb0d00cf;         (* arm_SUBS X15 X6 X13 *)
  w 0xba0d016d;         (* arm_ADCS X13 X11 X13 *)
  w 0xba0e010e;         (* arm_ADCS X14 X8 X14 *)
  w 0xba1f00f0;         (* arm_ADCS X16 X7 XZR *)
  w 0x9a1f0191;         (* arm_ADC X17 X12 XZR *)
  w 0xab060126;         (* arm_ADDS X6 X9 X6 *)
  w 0xba0b014b;         (* arm_ADCS X11 X10 X11 *)
  w 0xba080028;         (* arm_ADCS X8 X1 X8 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba0c008c;         (* arm_ADCS X12 X4 X12 *)
  w 0x9a1f00b3;         (* arm_ADC X19 X5 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba0e0021;         (* arm_ADCS X1 X1 X14 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a862126;         (* arm_CSEL X6 X9 X6 Condition_CS *)
  w 0x9a8b2149;         (* arm_CSEL X9 X10 X11 Condition_CS *)
  w 0x9a882021;         (* arm_CSEL X1 X1 X8 Condition_CS *)
  w 0x9a872063;         (* arm_CSEL X3 X3 X7 Condition_CS *)
  w 0x9a8c2084;         (* arm_CSEL X4 X4 X12 Condition_CS *)
  w 0x9a9320a5;         (* arm_CSEL X5 X5 X19 Condition_CS *)
  w 0xa91027e6;         (* arm_STP X6 X9 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9110fe1;         (* arm_STP X1 X3 SP (Immediate_Offset (iword (&272))) *)
  w 0xa91217e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&288))) *)
  w 0xa95607e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&352))) *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0xeb0000c6;         (* arm_SUBS X6 X6 X0 *)
  w 0xb2607fe7;         (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  w 0xfa0100e7;         (* arm_SBCS X7 X7 X1 *)
  w 0xa95707e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&368))) *)
  w 0x92800028;         (* arm_MOVN X8 (word 1) 0 *)
  w 0xfa000108;         (* arm_SBCS X8 X8 X0 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0101a9;         (* arm_SBCS X9 X13 X1 *)
  w 0xa95807e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&384))) *)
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
  w 0xa94d27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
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
  w 0xa91607e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9170fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&368))) *)
  w 0xa91817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9522be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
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
  w 0xa9131be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa91423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9152be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0xa94713e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&112))) *)
  w 0x6f00e5e0;         (* arm_MOVI Q0 (word 4294967295) *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0xeb060069;         (* arm_SUBS X9 X3 X6 *)
  w 0x3dc01fe1;         (* arm_LDR Q1 SP (Immediate_Offset (word 112)) *)
  w 0xfa07008a;         (* arm_SBCS X10 X4 X7 *)
  w 0xfa0800ab;         (* arm_SBCS X11 X5 X8 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0xca0c0129;         (* arm_EOR X9 X9 X12 *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xda0c016b;         (* arm_SBC X11 X11 X12 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x9b047c6c;         (* arm_MUL X12 X3 X4 *)
  w 0x9bc47c6d;         (* arm_UMULH X13 X3 X4 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x9bc57c63;         (* arm_UMULH X3 X3 X5 *)
  w 0x9b057c8f;         (* arm_MUL X15 X4 X5 *)
  w 0x9bc57c84;         (* arm_UMULH X4 X4 X5 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0xab0e01a5;         (* arm_ADDS X5 X13 X14 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0500a5;         (* arm_ADCS X5 X5 X5 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c2e;         (* arm_UMOV X14 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c4f;         (* arm_UMOV X15 Q2 0 8 *)
  w 0x4e183c30;         (* arm_UMOV X16 Q1 1 8 *)
  w 0x4e183c51;         (* arm_UMOV X17 Q2 1 8 *)
  w 0x3dc023e1;         (* arm_LDR Q1 SP (Immediate_Offset (word 128)) *)
  w 0x6e014022;         (* arm_EXT Q2 Q1 Q1 64 *)
  w 0x0f208423;         (* arm_SHRN Q3 Q1 32 32 *)
  w 0x0e823821;         (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  w 0x2ea3c062;         (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  w 0x2ea1c063;         (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  w 0x2ea1c021;         (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  w 0x4ea31c64;         (* arm_MOV_VEC Q4 Q3 128 *)
  w 0x6f601424;         (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  w 0x4e201c85;         (* arm_AND_VEC Q5 Q4 Q0 128 *)
  w 0x4ee384a3;         (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  w 0x6f601462;         (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  w 0x6f605461;         (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  w 0x4e083c33;         (* arm_UMOV X19 Q1 0 8 *)
  w 0x6f601482;         (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  w 0x4e083c54;         (* arm_UMOV X20 Q2 0 8 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0x3dc027e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 144)) *)
  w 0xba1000a1;         (* arm_ADCS X1 X5 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x6e034064;         (* arm_EXT Q4 Q3 Q3 64 *)
  w 0x9a1401a5;         (* arm_ADC X5 X13 X20 *)
  w 0xab0301cd;         (* arm_ADDS X13 X14 X3 *)
  w 0xba04018f;         (* arm_ADCS X15 X12 X4 *)
  w 0x0f208465;         (* arm_SHRN Q5 Q3 32 32 *)
  w 0xba050030;         (* arm_ADCS X16 X1 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x0e843863;         (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0x9b077cd3;         (* arm_MUL X19 X6 X7 *)
  w 0x2ea5c0a4;         (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0x2ea3c0a5;         (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  w 0x9b087cf6;         (* arm_MUL X22 X7 X8 *)
  w 0x9bc87ce7;         (* arm_UMULH X7 X7 X8 *)
  w 0xab150288;         (* arm_ADDS X8 X20 X21 *)
  w 0x2ea3c063;         (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  w 0xba1600c6;         (* arm_ADCS X6 X6 X22 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0x4ea51ca6;         (* arm_MOV_VEC Q6 Q5 128 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0xba0600c6;         (* arm_ADCS X6 X6 X6 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0x6f601466;         (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x4e183c35;         (* arm_UMOV X21 Q1 1 8 *)
  w 0x4e183c56;         (* arm_UMOV X22 Q2 1 8 *)
  w 0x4e201cc0;         (* arm_AND_VEC Q0 Q6 Q0 128 *)
  w 0x4ee58400;         (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  w 0x6f601404;         (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  w 0x6f605403;         (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  w 0x4e083c77;         (* arm_UMOV X23 Q3 0 8 *)
  w 0x6f6014c4;         (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  w 0x4e083c98;         (* arm_UMOV X24 Q4 0 8 *)
  w 0x4e183c79;         (* arm_UMOV X25 Q3 1 8 *)
  w 0x4e183c9a;         (* arm_UMOV X26 Q4 1 8 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0xba1800c6;         (* arm_ADCS X6 X6 X24 *)
  w 0xba1900e7;         (* arm_ADCS X7 X7 X25 *)
  w 0x9a1a0294;         (* arm_ADC X20 X20 X26 *)
  w 0xab1500d6;         (* arm_ADDS X22 X6 X21 *)
  w 0xba1300f7;         (* arm_ADCS X23 X7 X19 *)
  w 0xba080298;         (* arm_ADCS X24 X20 X8 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a1f0294;         (* arm_ADC X20 X20 XZR *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0xba0703e7;         (* arm_ADCS X7 XZR X7 *)
  w 0x9a1403f0;         (* arm_ADC X16 XZR X20 *)
  w 0x9b0a7d31;         (* arm_MUL X17 X9 X10 *)
  w 0x9bca7d33;         (* arm_UMULH X19 X9 X10 *)
  w 0x9b0b7d34;         (* arm_MUL X20 X9 X11 *)
  w 0x9bcb7d35;         (* arm_UMULH X21 X9 X11 *)
  w 0x9b0b7d56;         (* arm_MUL X22 X10 X11 *)
  w 0x9bcb7d57;         (* arm_UMULH X23 X10 X11 *)
  w 0xab140273;         (* arm_ADDS X19 X19 X20 *)
  w 0xba1602b4;         (* arm_ADCS X20 X21 X22 *)
  w 0x9a1f02f5;         (* arm_ADC X21 X23 XZR *)
  w 0xab110231;         (* arm_ADDS X17 X17 X17 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b097d37;         (* arm_MUL X23 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0x9b0a7d58;         (* arm_MUL X24 X10 X10 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x9b0b7d79;         (* arm_MUL X25 X11 X11 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab090229;         (* arm_ADDS X9 X17 X9 *)
  w 0xba180271;         (* arm_ADCS X17 X19 X24 *)
  w 0xba0a028a;         (* arm_ADCS X10 X20 X10 *)
  w 0xba1902b3;         (* arm_ADCS X19 X21 X25 *)
  w 0x9a0b02cb;         (* arm_ADC X11 X22 X11 *)
  w 0xeb1701ad;         (* arm_SUBS X13 X13 X23 *)
  w 0xfa0901e9;         (* arm_SBCS X9 X15 X9 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa0b00a5;         (* arm_SBCS X5 X5 X11 *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020a;         (* arm_SBC X10 X16 XZR *)
  w 0xd3607c6b;         (* arm_LSL X11 X3 32 *)
  w 0xd360fc6f;         (* arm_LSR X15 X3 32 *)
  w 0xaa0481ef;         (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc90;         (* arm_LSR X16 X4 32 *)
  w 0xaa058210;         (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb1;         (* arm_LSR X17 X5 32 *)
  w 0xaa068231;         (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  w 0xd360fcd3;         (* arm_LSR X19 X6 32 *)
  w 0xaa078273;         (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  w 0xd360fcf4;         (* arm_LSR X20 X7 32 *)
  w 0xaa0a8294;         (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  w 0xd360fd55;         (* arm_LSR X21 X10 32 *)
  w 0xab0301ce;         (* arm_ADDS X14 X14 X3 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0xba070129;         (* arm_ADCS X9 X9 X7 *)
  w 0xba0a0108;         (* arm_ADCS X8 X8 X10 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0301e3;         (* arm_ADDS X3 X15 X3 *)
  w 0xba040204;         (* arm_ADCS X4 X16 X4 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0xba070287;         (* arm_ADCS X7 X20 X7 *)
  w 0xba0a02aa;         (* arm_ADCS X10 X21 X10 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab0b018c;         (* arm_ADDS X12 X12 X11 *)
  w 0xba030021;         (* arm_ADCS X1 X1 X3 *)
  w 0xba0401a3;         (* arm_ADCS X3 X13 X4 *)
  w 0xba050124;         (* arm_ADCS X4 X9 X5 *)
  w 0xba060105;         (* arm_ADCS X5 X8 X6 *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0xba1f0147;         (* arm_ADCS X7 X10 XZR *)
  w 0x9a1f02e8;         (* arm_ADC X8 X23 XZR *)
  w 0xeb0b01c9;         (* arm_SUBS X9 X14 X11 *)
  w 0xfa0f018a;         (* arm_SBCS X10 X12 X15 *)
  w 0xfa100021;         (* arm_SBCS X1 X1 X16 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa130084;         (* arm_SBCS X4 X4 X19 *)
  w 0xfa1400a5;         (* arm_SBCS X5 X5 X20 *)
  w 0xfa1500c6;         (* arm_SBCS X6 X6 X21 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607ccb;         (* arm_LSL X11 X6 32 *)
  w 0xd360fccc;         (* arm_LSR X12 X6 32 *)
  w 0xaa07818c;         (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  w 0xd360fced;         (* arm_LSR X13 X7 32 *)
  w 0xaa0881ad;         (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  w 0xab0b00ee;         (* arm_ADDS X14 X7 X11 *)
  w 0xba0c00cf;         (* arm_ADCS X15 X6 X12 *)
  w 0xba0d00e7;         (* arm_ADCS X7 X7 X13 *)
  w 0x9a1f0110;         (* arm_ADC X16 X8 XZR *)
  w 0xcb0801a8;         (* arm_SUB X8 X13 X8 *)
  w 0xeb0b00c6;         (* arm_SUBS X6 X6 X11 *)
  w 0xfa0c01cb;         (* arm_SBCS X11 X14 X12 *)
  w 0xfa0801e8;         (* arm_SBCS X8 X15 X8 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f020c;         (* arm_SBC X12 X16 XZR *)
  w 0xb2407fed;         (* arm_MOV X13 (rvalue (word 4294967295)) *)
  w 0xd280002e;         (* arm_MOV X14 (rvalue (word 1)) *)
  w 0xeb0d00cf;         (* arm_SUBS X15 X6 X13 *)
  w 0xba0d016d;         (* arm_ADCS X13 X11 X13 *)
  w 0xba0e010e;         (* arm_ADCS X14 X8 X14 *)
  w 0xba1f00f0;         (* arm_ADCS X16 X7 XZR *)
  w 0x9a1f0191;         (* arm_ADC X17 X12 XZR *)
  w 0xab060126;         (* arm_ADDS X6 X9 X6 *)
  w 0xba0b014b;         (* arm_ADCS X11 X10 X11 *)
  w 0xba080028;         (* arm_ADCS X8 X1 X8 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba0c008c;         (* arm_ADCS X12 X4 X12 *)
  w 0x9a1f00b3;         (* arm_ADC X19 X5 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba0e0021;         (* arm_ADCS X1 X1 X14 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a862126;         (* arm_CSEL X6 X9 X6 Condition_CS *)
  w 0x9a8b2149;         (* arm_CSEL X9 X10 X11 Condition_CS *)
  w 0x9a882021;         (* arm_CSEL X1 X1 X8 Condition_CS *)
  w 0x9a872063;         (* arm_CSEL X3 X3 X7 Condition_CS *)
  w 0x9a8c2084;         (* arm_CSEL X4 X4 X12 Condition_CS *)
  w 0x9a9320a5;         (* arm_CSEL X5 X5 X19 Condition_CS *)
  w 0xa91027e6;         (* arm_STP X6 X9 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9110fe1;         (* arm_STP X1 X3 SP (Immediate_Offset (iword (&272))) *)
  w 0xa91217e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9531be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9552be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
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
  w 0xa9061b65;         (* arm_STP X5 X6 X27 (Immediate_Offset (iword (&96))) *)
  w 0xa9072367;         (* arm_STP X7 X8 X27 (Immediate_Offset (iword (&112))) *)
  w 0xa9082b69;         (* arm_STP X9 X10 X27 (Immediate_Offset (iword (&128))) *)
  w 0xa95613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9571be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&384))) *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0300c3;         (* arm_SUBS X3 X6 X3 *)
  w 0xfa0400e4;         (* arm_SBCS X4 X7 X4 *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xeb060063;         (* arm_SUBS X3 X3 X6 *)
  w 0xfa060084;         (* arm_SBCS X4 X4 X6 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0xeb0c0127;         (* arm_SUBS X7 X9 X12 *)
  w 0xfa0d0148;         (* arm_SBCS X8 X10 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0xca0a0129;         (* arm_EOR X9 X9 X10 *)
  w 0xeb0a00e7;         (* arm_SUBS X7 X7 X10 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda0a0129;         (* arm_SBC X9 X9 X10 *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0x9b077c6a;         (* arm_MUL X10 X3 X7 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x9b097cac;         (* arm_MUL X12 X5 X9 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc05be0;         (* arm_LDR Q0 SP (Immediate_Offset (word 352)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc02be1;         (* arm_LDR Q1 SP (Immediate_Offset (word 160)) *)
  w 0x9bc97caf;         (* arm_UMULH X15 X5 X9 *)
  w 0x4e805822;         (* arm_UZP2 Q2 Q1 Q0 32 *)
  w 0xab0b01ab;         (* arm_ADDS X11 X13 X11 *)
  w 0x0ea12803;         (* arm_XTN Q3 Q0 32 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x0ea12824;         (* arm_XTN Q4 Q1 32 *)
  w 0x9a1f01ed;         (* arm_ADC X13 X15 XZR *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0xab0a016e;         (* arm_ADDS X14 X11 X10 *)
  w 0x2ea4c065;         (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  w 0xba0b018f;         (* arm_ADCS X15 X12 X11 *)
  w 0x2ea2c066;         (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  w 0xba0c01b0;         (* arm_ADCS X16 X13 X12 *)
  w 0x4e805807;         (* arm_UZP2 Q7 Q0 Q0 32 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0x4ea09c20;         (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0xba0b020b;         (* arm_ADCS X11 X16 X11 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0xba0c022c;         (* arm_ADCS X12 X17 X12 *)
  w 0x2ea2c0e2;         (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x6ea02800;         (* arm_UADDLP Q0 Q0 32 *)
  w 0xeb040070;         (* arm_SUBS X16 X3 X4 *)
  w 0x4e211cc1;         (* arm_AND_VEC Q1 Q6 Q1 128 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0x2ea480e1;         (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x4f605400;         (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  w 0xeb070113;         (* arm_SUBS X19 X8 X7 *)
  w 0x6f6014c2;         (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x2ea48060;         (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x6f601422;         (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0x3dc05fe1;         (* arm_LDR Q1 SP (Immediate_Offset (word 368)) *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0x3dc02fe3;         (* arm_LDR Q3 SP (Immediate_Offset (word 176)) *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0x4e815864;         (* arm_UZP2 Q4 Q3 Q1 32 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0x0ea12825;         (* arm_XTN Q5 Q1 32 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x0ea12866;         (* arm_XTN Q6 Q3 32 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x2ea6c0a7;         (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x2ea4c0b0;         (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x4e815831;         (* arm_UZP2 Q17 Q1 Q1 32 *)
  w 0x9a1101ad;         (* arm_ADC X13 X13 X17 *)
  w 0x4ea19c61;         (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  w 0xeb050063;         (* arm_SUBS X3 X3 X5 *)
  w 0x6f00e5e3;         (* arm_MOVI Q3 (word 4294967295) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0x2ea4c224;         (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0x6ea02821;         (* arm_UADDLP Q1 Q1 32 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0x4e231e03;         (* arm_AND_VEC Q3 Q16 Q3 128 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x2ea68223;         (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4f605421;         (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  w 0xda902207;         (* arm_CINV X7 X16 Condition_CC *)
  w 0x6f601604;         (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  w 0xca070063;         (* arm_EOR X3 X3 X7 *)
  w 0x2ea680a1;         (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  w 0xca070230;         (* arm_EOR X16 X17 X7 *)
  w 0x6f601464;         (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x3dc063e3;         (* arm_LDR Q3 SP (Immediate_Offset (word 384)) *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x3dc033e5;         (* arm_LDR Q5 SP (Immediate_Offset (word 192)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x4e8358a6;         (* arm_UZP2 Q6 Q5 Q3 32 *)
  w 0xba07018b;         (* arm_ADCS X11 X12 X7 *)
  w 0x0ea12867;         (* arm_XTN Q7 Q3 32 *)
  w 0x9a0701a7;         (* arm_ADC X7 X13 X7 *)
  w 0x0ea128b0;         (* arm_XTN Q16 Q5 32 *)
  w 0xeb050084;         (* arm_SUBS X4 X4 X5 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0x2eb0c0f1;         (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0x2ea6c0f2;         (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  w 0xeb080128;         (* arm_SUBS X8 X9 X8 *)
  w 0x4e835873;         (* arm_UZP2 Q19 Q3 Q3 32 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0x4ea39ca3;         (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x6f00e5e5;         (* arm_MOVI Q5 (word 4294967295) *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xda8520a5;         (* arm_CINV X5 X5 Condition_CC *)
  w 0x2ea6c266;         (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ea02863;         (* arm_UADDLP Q3 Q3 32 *)
  w 0xca050128;         (* arm_EOR X8 X9 X5 *)
  w 0x4e251e45;         (* arm_AND_VEC Q5 Q18 Q5 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x2eb08265;         (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0x4f605463;         (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x6f601646;         (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  w 0x9a0500e5;         (* arm_ADC X5 X7 X5 *)
  w 0x2eb080e3;         (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  w 0x4e083c07;         (* arm_UMOV X7 Q0 0 8 *)
  w 0x6f6014a6;         (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  w 0x4e083c48;         (* arm_UMOV X8 Q2 0 8 *)
  w 0x4e183c09;         (* arm_UMOV X9 Q0 1 8 *)
  w 0x4e183c4b;         (* arm_UMOV X11 Q2 1 8 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0x4e083c8d;         (* arm_UMOV X13 Q4 0 8 *)
  w 0xab090108;         (* arm_ADDS X8 X8 X9 *)
  w 0xba0c0169;         (* arm_ADCS X9 X11 X12 *)
  w 0x9a1f01ab;         (* arm_ADC X11 X13 XZR *)
  w 0xab07010c;         (* arm_ADDS X12 X8 X7 *)
  w 0xba08012d;         (* arm_ADCS X13 X9 X8 *)
  w 0xba090170;         (* arm_ADCS X16 X11 X9 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xba080208;         (* arm_ADCS X8 X16 X8 *)
  w 0xba090229;         (* arm_ADCS X9 X17 X9 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xa95647f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&352))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba13018c;         (* arm_ADCS X12 X12 X19 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xf940b3f0;         (* arm_LDR X16 SP (Immediate_Offset (word 352)) *)
  w 0xf940bbf1;         (* arm_LDR X17 SP (Immediate_Offset (word 368)) *)
  w 0xf94053f3;         (* arm_LDR X19 SP (Immediate_Offset (word 160)) *)
  w 0xf9405bf4;         (* arm_LDR X20 SP (Immediate_Offset (word 176)) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa956c7f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&360))) *)
  w 0xa94ad3f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&168))) *)
  w 0xeb110210;         (* arm_SUBS X16 X16 X17 *)
  w 0xda902610;         (* arm_CNEG X16 X16 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x9b137e14;         (* arm_MUL X20 X16 X19 *)
  w 0x9bd37e10;         (* arm_UMULH X16 X16 X19 *)
  w 0xda912231;         (* arm_CINV X17 X17 Condition_CC *)
  w 0xca110210;         (* arm_EOR X16 X16 X17 *)
  w 0xca110293;         (* arm_EOR X19 X20 X17 *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0xba130108;         (* arm_ADCS X8 X8 X19 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a11016b;         (* arm_ADC X11 X11 X17 *)
  w 0xa90233e7;         (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bed;         (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba09018c;         (* arm_ADCS X12 X12 X9 *)
  w 0xba0b01ad;         (* arm_ADCS X13 X13 X11 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xca06014a;         (* arm_EOR X10 X10 X6 *)
  w 0xca0601ce;         (* arm_EOR X14 X14 X6 *)
  w 0xca0601ef;         (* arm_EOR X15 X15 X6 *)
  w 0xca060063;         (* arm_EOR X3 X3 X6 *)
  w 0xca060084;         (* arm_EOR X4 X4 X6 *)
  w 0xca0600a5;         (* arm_EOR X5 X5 X6 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0xba0e018a;         (* arm_ADCS X10 X12 X14 *)
  w 0xba0f01ac;         (* arm_ADCS X12 X13 X15 *)
  w 0xba030103;         (* arm_ADCS X3 X8 X3 *)
  w 0xba040124;         (* arm_ADCS X4 X9 X4 *)
  w 0xba050165;         (* arm_ADCS X5 X11 X5 *)
  w 0xba060208;         (* arm_ADCS X8 X16 X6 *)
  w 0x9a0603e6;         (* arm_ADC X6 XZR X6 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0x4e183c8b;         (* arm_UMOV X11 Q4 1 8 *)
  w 0x4e083c6d;         (* arm_UMOV X13 Q3 0 8 *)
  w 0x4e083cce;         (* arm_UMOV X14 Q6 0 8 *)
  w 0x4e183c6f;         (* arm_UMOV X15 Q3 1 8 *)
  w 0x4e183cd0;         (* arm_UMOV X16 Q6 1 8 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba0f01cd;         (* arm_ADCS X13 X14 X15 *)
  w 0x9a1f020e;         (* arm_ADC X14 X16 XZR *)
  w 0xab09016f;         (* arm_ADDS X15 X11 X9 *)
  w 0xba0b01b0;         (* arm_ADCS X16 X13 X11 *)
  w 0xba0d01d1;         (* arm_ADCS X17 X14 X13 *)
  w 0x9a1f01d3;         (* arm_ADC X19 X14 XZR *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0xba0b022b;         (* arm_ADCS X11 X17 X11 *)
  w 0xba0d026d;         (* arm_ADCS X13 X19 X13 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xa957cff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&376))) *)
  w 0xa94bd7f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&184))) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba13016b;         (* arm_ADCS X11 X11 X19 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xf940bff1;         (* arm_LDR X17 SP (Immediate_Offset (word 376)) *)
  w 0xf940c7f3;         (* arm_LDR X19 SP (Immediate_Offset (word 392)) *)
  w 0xf9405ff4;         (* arm_LDR X20 SP (Immediate_Offset (word 184)) *)
  w 0xf94067f5;         (* arm_LDR X21 SP (Immediate_Offset (word 200)) *)
  w 0xeb130231;         (* arm_SUBS X17 X17 X19 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb1402b4;         (* arm_SUBS X20 X21 X20 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147e35;         (* arm_MUL X21 X17 X20 *)
  w 0x9bd47e31;         (* arm_UMULH X17 X17 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xca130231;         (* arm_EOR X17 X17 X19 *)
  w 0xca1302b4;         (* arm_EOR X20 X21 X19 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0x9a1301ce;         (* arm_ADC X14 X14 X19 *)
  w 0xa95847e1;         (* arm_LDP X1 X17 SP (Immediate_Offset (iword (&384))) *)
  w 0xa94c4fe2;         (* arm_LDP X2 X19 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb110021;         (* arm_SUBS X1 X1 X17 *)
  w 0xda812421;         (* arm_CNEG X1 X1 Condition_CC *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xeb020262;         (* arm_SUBS X2 X19 X2 *)
  w 0xda822442;         (* arm_CNEG X2 X2 Condition_CC *)
  w 0x9b027c33;         (* arm_MUL X19 X1 X2 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xda912222;         (* arm_CINV X2 X17 Condition_CC *)
  w 0xca020021;         (* arm_EOR X1 X1 X2 *)
  w 0xca020271;         (* arm_EOR X17 X19 X2 *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba0101a1;         (* arm_ADCS X1 X13 X1 *)
  w 0x9a0201c2;         (* arm_ADC X2 X14 X2 *)
  w 0xab09016d;         (* arm_ADDS X13 X11 X9 *)
  w 0xba0f002e;         (* arm_ADCS X14 X1 X15 *)
  w 0xba100051;         (* arm_ADCS X17 X2 X16 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0xba0f0149;         (* arm_ADCS X9 X10 X15 *)
  w 0xba10018a;         (* arm_ADCS X10 X12 X16 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xba0100c1;         (* arm_ADCS X1 X6 X1 *)
  w 0x9a0200c2;         (* arm_ADC X2 X6 X2 *)
  w 0xa9422fe6;         (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9401bec;         (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  w 0xd3607c6d;         (* arm_LSL X13 X3 32 *)
  w 0xd360fc6e;         (* arm_LSR X14 X3 32 *)
  w 0xaa0481ce;         (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  w 0xd360fc8f;         (* arm_LSR X15 X4 32 *)
  w 0xaa0581ef;         (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0xaa088210;         (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xaa018231;         (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  w 0xd360fc33;         (* arm_LSR X19 X1 32 *)
  w 0xaa028273;         (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc54;         (* arm_LSR X20 X2 32 *)
  w 0xab0300c6;         (* arm_ADDS X6 X6 X3 *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0xba05018c;         (* arm_ADCS X12 X12 X5 *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xab0301c3;         (* arm_ADDS X3 X14 X3 *)
  w 0xba0401e4;         (* arm_ADCS X4 X15 X4 *)
  w 0xba050205;         (* arm_ADCS X5 X16 X5 *)
  w 0xba080228;         (* arm_ADCS X8 X17 X8 *)
  w 0xba010261;         (* arm_ADCS X1 X19 X1 *)
  w 0xba020282;         (* arm_ADCS X2 X20 X2 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0xba030183;         (* arm_ADCS X3 X12 X3 *)
  w 0xba0400e4;         (* arm_ADCS X4 X7 X4 *)
  w 0xba050125;         (* arm_ADCS X5 X9 X5 *)
  w 0xba080147;         (* arm_ADCS X7 X10 X8 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f02c8;         (* arm_ADC X8 X22 XZR *)
  w 0xeb0d00c6;         (* arm_SUBS X6 X6 X13 *)
  w 0xfa0e0169;         (* arm_SBCS X9 X11 X14 *)
  w 0xfa0f0063;         (* arm_SBCS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xfa1100a5;         (* arm_SBCS X5 X5 X17 *)
  w 0xfa1300e7;         (* arm_SBCS X7 X7 X19 *)
  w 0xfa140021;         (* arm_SBCS X1 X1 X20 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607c2a;         (* arm_LSL X10 X1 32 *)
  w 0xd360fc2b;         (* arm_LSR X11 X1 32 *)
  w 0xaa02816b;         (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  w 0xd360fc4c;         (* arm_LSR X12 X2 32 *)
  w 0xaa08818c;         (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  w 0xab0a004d;         (* arm_ADDS X13 X2 X10 *)
  w 0xba0b002e;         (* arm_ADCS X14 X1 X11 *)
  w 0xba0c0042;         (* arm_ADCS X2 X2 X12 *)
  w 0x9a1f010f;         (* arm_ADC X15 X8 XZR *)
  w 0xcb080188;         (* arm_SUB X8 X12 X8 *)
  w 0xeb0a0021;         (* arm_SUBS X1 X1 X10 *)
  w 0xfa0b01aa;         (* arm_SBCS X10 X13 X11 *)
  w 0xfa0801c8;         (* arm_SBCS X8 X14 X8 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f01eb;         (* arm_SBC X11 X15 XZR *)
  w 0xb2407fec;         (* arm_MOV X12 (rvalue (word 4294967295)) *)
  w 0xd280002d;         (* arm_MOV X13 (rvalue (word 1)) *)
  w 0xeb0c002e;         (* arm_SUBS X14 X1 X12 *)
  w 0xba0c014c;         (* arm_ADCS X12 X10 X12 *)
  w 0xba0d010d;         (* arm_ADCS X13 X8 X13 *)
  w 0xba1f004f;         (* arm_ADCS X15 X2 XZR *)
  w 0x9a1f0170;         (* arm_ADC X16 X11 XZR *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0xba0a012a;         (* arm_ADCS X10 X9 X10 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0b00ab;         (* arm_ADCS X11 X5 X11 *)
  w 0x9a1f00f1;         (* arm_ADC X17 X7 XZR *)
  w 0xab0e00c6;         (* arm_ADDS X6 X6 X14 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0xba1000a5;         (* arm_ADCS X5 X5 X16 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a8120c1;         (* arm_CSEL X1 X6 X1 Condition_CS *)
  w 0x9a8a2126;         (* arm_CSEL X6 X9 X10 Condition_CS *)
  w 0x9a882063;         (* arm_CSEL X3 X3 X8 Condition_CS *)
  w 0x9a822082;         (* arm_CSEL X2 X4 X2 Condition_CS *)
  w 0x9a8b20a4;         (* arm_CSEL X4 X5 X11 Condition_CS *)
  w 0x9a9120e5;         (* arm_CSEL X5 X7 X17 Condition_CS *)
  w 0xa9131be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9140be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91517e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&336))) *)
  w 0xa94d0be1;         (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xd37ef420;         (* arm_LSL X0 X1 2 *)
  w 0xa95623e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&352))) *)
  w 0xeb070000;         (* arm_SUBS X0 X0 X7 *)
  w 0x93c1f841;         (* arm_EXTR X1 X2 X1 62 *)
  w 0xfa080021;         (* arm_SBCS X1 X1 X8 *)
  w 0xa95723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0x93c2f862;         (* arm_EXTR X2 X3 X2 62 *)
  w 0xfa070042;         (* arm_SBCS X2 X2 X7 *)
  w 0x93c3f883;         (* arm_EXTR X3 X4 X3 62 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x93c4f8a4;         (* arm_EXTR X4 X5 X4 62 *)
  w 0xa95823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&384))) *)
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
  w 0xa9000760;         (* arm_STP X0 X1 X27 (Immediate_Offset (iword (&0))) *)
  w 0xa9010f62;         (* arm_STP X2 X3 X27 (Immediate_Offset (iword (&16))) *)
  w 0xa9021764;         (* arm_STP X4 X5 X27 (Immediate_Offset (iword (&32))) *)
  w 0xa95007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&256))) *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0xeb0000c6;         (* arm_SUBS X6 X6 X0 *)
  w 0xb2607fe7;         (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  w 0xfa0100e7;         (* arm_SBCS X7 X7 X1 *)
  w 0xa95107e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&272))) *)
  w 0x92800028;         (* arm_MOVN X8 (word 1) 0 *)
  w 0xfa000108;         (* arm_SBCS X8 X8 X0 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0101a9;         (* arm_SBCS X9 X13 X1 *)
  w 0xa95207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&288))) *)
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
  w 0xa95327e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9542fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95537ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&336))) *)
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
  w 0xa9030760;         (* arm_STP X0 X1 X27 (Immediate_Offset (iword (&48))) *)
  w 0xa9040f62;         (* arm_STP X2 X3 X27 (Immediate_Offset (iword (&64))) *)
  w 0xa9051764;         (* arm_STP X4 X5 X27 (Immediate_Offset (iword (&80))) *)
  w 0xa95953f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b63f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95c6bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&448))) *)
  w 0xa95d73fb;         (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&464))) *)
  w 0x910783ff;         (* arm_ADD SP SP (rvalue (word 480)) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let p384_jscalarmulbase_table_data =
  last p384_jscalarmulbase_const_data_list;;

let P384_JSCALARMULBASE_EXEC =
  ARM_MK_EXEC_RULE p384_jscalarmulbase_mc;;

(* ------------------------------------------------------------------------- *)
(* The mixed addition with the base-point table scan interleaved:            *)
(* Lp384_jscalarmulbase_p384_jmixadd_scan in arm/p384/p384_jscalarmulbase.S  *)
(* (offset 0xfb4, 0x5180 bytes).                                             *)
(*                                                                           *)
(* The routine is p384_jmixadd, all 4328 of its instructions in order        *)
(* (register saves and restores included), with the 888 NEON instructions    *)
(* of the constant-time selection of entry bf - 1 of the 64-entry row at     *)
(* x29 into v20-v25 interleaved with them: six direct loads of entry 0,      *)
(* then for each entry 1..63 the mask (cmhi) and the counter increment       *)
(* (add), and for each of its six chunks an ldr q into v26 or v27            *)
(* (alternately) and a bit. The field operations of p384_jmixadd use v0-v7   *)
(* and v16-v19 and the scan only v20-v31, so the scan instructions are       *)
(* those mentioning Q20-Q31.                                                 *)
(*                                                                           *)
(* Theorems, the subroutine forms named ..._LEMMA rather than                *)
(* ..._SUBROUTINE_CORRECT / ..._SUBROUTINE_SAFE so that                      *)
(* tools/collect-specs.sh does not take them for function specifications:    *)
(*   P384_JSCALARMULBASE_MIXADD_SCAN_CORRECT (body)                          *)
(*   P384_JSCALARMULBASE_MIXADD_SCAN_SUBROUTINE_LEMMA (subroutine)           *)
(*   P384_JSCALARMULBASE_MIXADD_SCAN_SAFE (body)                             *)
(*   P384_JSCALARMULBASE_MIXADD_SCAN_SAFE_SUBROUTINE_LEMMA (subroutine)      *)
(*                                                                           *)
(* Proof: that of P384_JMIXADD_CORRECT, with each field operation instance   *)
(* (ARM_MACRO_SIM_ABBREV_TAC) extended by the scan state at its ends, and    *)
(* the core tactics (copies of those of bignum_sqr_p384, bignum_mul_p384     *)
(* and the sub instances) stepping the scan instructions on the way          *)
(* (BMSCAN_STEPS_TAC, BMSCAN_ACCSTEPS_TAC,                                   *)
(* BMSCAN_REWRITE_ASSUM_AND_XACCSTEPS_TAC2). The scan state at each point is *)
(* computed from the code by abstract interpretation of its scan             *)
(* instructions (bmscan_analyse).                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The code: Lp384_jscalarmulbase_p384_jmixadd_scan, the 5216                *)
(* instructions (20864 bytes) at .text offset 0xfb4 of                       *)
(* arm/p384/p384_jscalarmulbase.o, as a literal. It has no relocations.      *)
(* Its 4328 non-scan instructions are exactly those of p384_jmixadd.o.       *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmulbase_mixadd_scan_mc =
  let ops = [
  0xd106c3ff; 0xa91653f3; 0xa9175bf5; 0xa91863f7; 0xa9196bf9; 0xa91a73fb; 0xaa0103fb; 0xaa0203fc;
  0x3dc003b4; 0xa9461363; 0x6f00e5e0; 0xa9471b65; 0xa9482367; 0xeb060069; 0x3dc01b61; 0xfa07008a;
  0xfa0800ab; 0xda9f23ec; 0x6e014022; 0xca0c0129; 0xca0c014a; 0xca0c016b; 0x0f208423; 0xeb0c0129;
  0xfa0c014a; 0xda0c016b; 0x0e823821; 0x9b047c6c; 0x9bc47c6d; 0x9b057c6e; 0x2ea3c062; 0x9bc57c63;
  0x9b057c8f; 0x9bc57c84; 0x2ea1c063; 0xab0e01a5; 0xba0f0063; 0x9a1f0084; 0x2ea1c021; 0xab0c018c;
  0xba0500a5; 0xba030063; 0x4ea31c64; 0xba040084; 0x9a1f03ed; 0x6f601424; 0x4e201c85; 0x4ee384a3;
  0x6f601462; 0x6f605461; 0x4e083c2e; 0x6f601482; 0x4e083c4f; 0x4e183c30; 0x4e183c51; 0x3dc01f61;
  0x6e014022; 0x0f208423; 0x0e823821; 0x2ea3c062; 0x2ea1c063; 0x2ea1c021; 0x4ea31c64; 0x6f601424;
  0x4e201c85; 0x4ee384a3; 0x6f601462; 0x6f605461; 0x4e083c33; 0x6f601482; 0x4e083c54; 0xab0f018c;
  0x3dc02363; 0xba1000a1; 0xba110063; 0xba130084; 0x6e034064; 0x9a1401a5; 0xab0301cd; 0xba04018f;
  0x0f208465; 0xba050030; 0xba1f0063; 0xba1f0084; 0x0e843863; 0xba1f00a5; 0x9a1f03f1; 0x9b077cd3;
  0x2ea5c0a4; 0x9bc77cd4; 0x9b087cd5; 0x9bc87cc6; 0x2ea3c0a5; 0x9b087cf6; 0x9bc87ce7; 0xab150288;
  0x2ea3c063; 0xba1600c6; 0x9a1f00e7; 0xab130273; 0x4ea51ca6; 0xba080108; 0xba0600c6; 0xba0700e7;
  0x6f601466; 0x9a1f03f4; 0x4e183c35; 0x4e183c56; 0x4e201cc0; 0x4ee58400; 0x6f601404; 0x6f605403;
  0x4e083c77; 0x6f6014c4; 0x4e083c98; 0x4e183c79; 0x4e183c9a; 0x3dc007b5; 0xab160273; 0xba170108;
  0xba1800c6; 0x3dc00bb6; 0xba1900e7; 0x9a1a0294; 0x3dc00fb7; 0xab1500d6; 0xba1300f7; 0xba080298;
  0x3dc013b8; 0xba1f00c6; 0xba1f00e7; 0x3dc017b9; 0x9a1f0294; 0xab1501ad; 0xba1301ef; 0x6efd37dc;
  0xba080208; 0xba160063; 0x4eff87bd; 0xba170084; 0xba1800a5; 0xba060226; 0x3dc01bba; 0xba0703e7;
  0x9a1403f0; 0x6ebc1f54; 0x9b0a7d31; 0x9bca7d33; 0x9b0b7d34; 0x3dc01fbb; 0x9bcb7d35; 0x9b0b7d56;
  0x6ebc1f75; 0x9bcb7d57; 0xab140273; 0xba1602b4; 0x3dc023ba; 0x9a1f02f5; 0xab110231; 0xba130273;
  0x6ebc1f56; 0xba140294; 0xba1502b5; 0x3dc027bb; 0x9a1f03f6; 0x9b097d37; 0x9bc97d29; 0x6ebc1f77;
  0x9b0a7d58; 0x9bca7d4a; 0x3dc02bba; 0x9b0b7d79; 0x9bcb7d6b; 0xab090229; 0x6ebc1f58; 0xba180271;
  0xba0a028a; 0x3dc02fbb; 0xba1902b3; 0x9a0b02cb; 0xeb1701ad; 0x6ebc1f79; 0xfa0901e9; 0xfa110108;
  0x6efd37dc; 0xfa0a0063; 0xfa130084; 0xfa0b00a5; 0x4eff87bd; 0xfa1f00c6; 0xfa1f00e7; 0x3dc033ba;
  0xda1f020a; 0xd3607c6b; 0xd360fc6f; 0x6ebc1f54; 0xaa0481ef; 0xd360fc90; 0xaa058210; 0x3dc037bb;
  0xd360fcb1; 0xaa068231; 0x6ebc1f75; 0xd360fcd3; 0xaa078273; 0xd360fcf4; 0x3dc03bba; 0xaa0a8294;
  0xd360fd55; 0x6ebc1f56; 0xab0301ce; 0xba04018c; 0xba050021; 0x3dc03fbb; 0xba0601ad; 0xba070129;
  0x6ebc1f77; 0xba0a0108; 0x9a1f03f6; 0xab0301e3; 0x3dc043ba; 0xba040204; 0xba050225; 0x6ebc1f58;
  0xba060266; 0xba070287; 0xba0a02aa; 0x3dc047bb; 0x9a1f03f7; 0xab0b018c; 0x6ebc1f79; 0xba030021;
  0xba0401a3; 0xba050124; 0x6efd37dc; 0xba060105; 0xba0702c6; 0xba1f0147; 0x4eff87bd; 0x9a1f02e8;
  0xeb0b01c9; 0x3dc04bba; 0xfa0f018a; 0xfa100021; 0xfa110063; 0x6ebc1f54; 0xfa130084; 0xfa1400a5;
  0x3dc04fbb; 0xfa1500c6; 0xfa1f00e7; 0xda1f0108; 0x6ebc1f75; 0xd3607ccb; 0xd360fccc; 0x3dc053ba;
  0xaa07818c; 0xd360fced; 0xaa0881ad; 0x6ebc1f56; 0xab0b00ee; 0xba0c00cf; 0x3dc057bb; 0xba0d00e7;
  0x9a1f0110; 0xcb0801a8; 0x6ebc1f77; 0xeb0b00c6; 0xfa0c01cb; 0x3dc05bba; 0xfa0801e8; 0xfa1f00e7;
  0xda1f020c; 0x6ebc1f58; 0xb2407fed; 0xd280002e; 0xeb0d00cf; 0x3dc05fbb; 0xba0d016d; 0xba0e010e;
  0x6ebc1f79; 0xba1f00f0; 0x9a1f0191; 0xab060126; 0x6efd37dc; 0xba0b014b; 0xba080028; 0x4eff87bd;
  0xba070067; 0xba0c008c; 0x9a1f00b3; 0x3dc063ba; 0xab0f0129; 0xba0d014a; 0x6ebc1f54; 0xba0e0021;
  0xba100063; 0xba110084; 0x3dc067bb; 0xba1f00a5; 0x9a862126; 0x6ebc1f75; 0x9a8b2149; 0x9a882021;
  0x9a872063; 0x3dc06bba; 0x9a8c2084; 0x9a9320a5; 0x6ebc1f56; 0xa90427e6; 0xa9050fe1; 0xa90617e4;
  0x3dc06fbb; 0xa9461363; 0xa9471b65; 0xa9482367; 0x6ebc1f77; 0xa9432b89; 0xa944338b; 0x3dc073ba;
  0xa9453b8d; 0xeb0300c3; 0xfa0400e4; 0x6ebc1f58; 0xfa050105; 0xda9f23e6; 0x3dc077bb; 0xca060063;
  0xca060084; 0xca0600a5; 0x6ebc1f79; 0xeb060063; 0xfa060084; 0x6efd37dc; 0xda0600a5; 0xeb0c0127;
  0xfa0d0148; 0x4eff87bd; 0xfa0e0169; 0xda9f23ea; 0x3dc07bba; 0xca0a00e7; 0xca0a0108; 0xca0a0129;
  0x6ebc1f54; 0xeb0a00e7; 0xfa0a0108; 0x3dc07fbb; 0xda0a0129; 0xca0a00c6; 0x9b077c6a; 0x6ebc1f75;
  0x9b087c8b; 0x9b097cac; 0x3dc083ba; 0x9bc77c6d; 0x3dc01b60; 0x9bc87c8e; 0x3dc00f81; 0x9bc97caf;
  0x4e805822; 0xab0b01ab; 0x0ea12803; 0xba0c01cc; 0x0ea12824; 0x9a1f01ed; 0x4ea00821; 0xab0a016e;
  0x2ea4c065; 0xba0b018f; 0x2ea2c066; 0xba0c01b0; 0x4e805807; 0x9a1f01b1; 0x4ea09c20; 0xab0a01ef;
  0x6f00e5e1; 0xba0b020b; 0x6f6014a6; 0xba0c022c; 0x2ea2c0e2; 0x9a1f01ad; 0x6ea02800; 0xeb040070;
  0x4e211cc1; 0xda902610; 0x2ea480e1; 0xda9f23f1; 0x4f605400; 0xeb070113; 0x6f6014c2; 0xda932673;
  0x2ea48060; 0x9b137e14; 0x6f601422; 0x9bd37e10; 0x3dc01f61; 0xda912231; 0x3dc01383; 0xca110210;
  0x4e815864; 0xca110293; 0x0ea12825; 0xb100063f; 0x0ea12866; 0xba1301ce; 0x4ea00863; 0xba1001ef;
  0x2ea6c0a7; 0xba11016b; 0x2ea4c0b0; 0xba11018c; 0x4e815831; 0x9a1101ad; 0x4ea19c61; 0xeb050063;
  0x6f00e5e3; 0xda832463; 0x6f6014f0; 0xda9f23f0; 0x2ea4c224; 0xeb070127; 0x6ea02821; 0xda8724e7;
  0x4e231e03; 0x9b077c71; 0x2ea68223; 0x9bc77c63; 0x4f605421; 0xda902207; 0x6f601604; 0xca070063;
  0x2ea680a1; 0xca070230; 0x6f601464; 0xb10004ff; 0x3dc02363; 0xba1001ef; 0x3dc01785; 0xba030163;
  0x4e8358a6; 0xba07018b; 0x0ea12867; 0x9a0701a7; 0x0ea128b0; 0xeb050084; 0x4ea008a5; 0xda842484;
  0x2eb0c0f1; 0xda9f23e5; 0x2ea6c0f2; 0xeb080128; 0x4e835873; 0xda882508; 0x4ea39ca3; 0x9b087c89;
  0x6f00e5e5; 0x9bc87c84; 0x6f601632; 0xda8520a5; 0x2ea6c266; 0xca050084; 0x6ea02863; 0xca050128;
  0x4e251e45; 0xb10004bf; 0x2eb08265; 0xba080063; 0x4f605463; 0xba040164; 0x6f601646; 0x9a0500e5;
  0x2eb080e3; 0x4e083c07; 0x6f6014a6; 0x4e083c48; 0x4e183c09; 0x4e183c4b; 0x4e083c2c; 0x4e083c8d;
  0xab090108; 0xba0c0169; 0x9a1f01ab; 0xab07010c; 0xba08012d; 0xba090170; 0x9a1f0171; 0xab0701ad;
  0xba080208; 0xba090229; 0x9a1f016b; 0xa9464770; 0xa9435393; 0xeb110210; 0xda902610; 0xda9f23f1;
  0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210; 0xca110293; 0xb100063f;
  0xba13018c; 0xba1001ad; 0xba110108; 0xba110129; 0x9a11016b; 0xf9403370; 0xf9403b71; 0xf9401b93;
  0xf9402394; 0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10;
  0xda912231; 0xca110210; 0xca110293; 0xb100063f; 0xba1301ad; 0xba100108; 0xba110129; 0x9a11016b;
  0xa946c770; 0xa943d393; 0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14;
  0x9bd37e10; 0xda912231; 0xca110210; 0xca110293; 0xb100063f; 0xba130108; 0xba100129; 0x9a11016b;
  0xa90233e7; 0xf9001bed; 0xab0800e7; 0xba09018c; 0xba0b01ad; 0xba1f0108; 0xba1f0129; 0xba1f016b;
  0x9a1f03f0; 0xb10004df; 0xca06014a; 0xca0601ce; 0xca0601ef; 0xca060063; 0xca060084; 0xca0600a5;
  0xba0a00e7; 0xba0e018a; 0xba0f01ac; 0xba030103; 0xba040124; 0xba050165; 0xba060208; 0x9a0603e6;
  0x4e183c29; 0x4e183c8b; 0x4e083c6d; 0x4e083cce; 0x4e183c6f; 0x4e183cd0; 0xab0d016b; 0x6ebc1f56;
  0xba0f01cd; 0x9a1f020e; 0xab09016f; 0x3dc087bb; 0xba0b01b0; 0xba0d01d1; 0x6ebc1f77; 0x9a1f01d3;
  0xab090210; 0xba0b022b; 0x3dc08bba; 0xba0d026d; 0x9a1f01ce; 0x6ebc1f58; 0xa947cf71; 0xa944d794;
  0xeb130231; 0x3dc08fbb; 0xda912631; 0xda9f23f3; 0x6ebc1f79; 0xeb1402b4; 0xda942694; 0x9b147e35;
  0x6efd37dc; 0x9bd47e31; 0xda932273; 0x4eff87bd; 0xca130231; 0xca1302b4; 0xb100067f; 0x3dc093ba;
  0xba1401ef; 0xba110210; 0x6ebc1f54; 0xba13016b; 0xba1301ad; 0x9a1301ce; 0x3dc097bb; 0xf9403f71;
  0xf9404773; 0xf9402794; 0x6ebc1f75; 0xf9402f95; 0xeb130231; 0x3dc09bba; 0xda912631; 0xda9f23f3;
  0xeb1402b4; 0x6ebc1f56; 0xda942694; 0x9b147e35; 0x3dc09fbb; 0x9bd47e31; 0xda932273; 0xca130231;
  0x6ebc1f77; 0xca1302b4; 0xb100067f; 0x3dc0a3ba; 0xba140210; 0xba11016b; 0xba1301ad; 0x6ebc1f58;
  0x9a1301ce; 0xa9484761; 0x3dc0a7bb; 0xa9454f82; 0xeb110021; 0xda812421; 0x6ebc1f79; 0xda9f23f1;
  0xeb020262; 0x6efd37dc; 0xda822442; 0x9b027c33; 0x9bc27c21; 0x4eff87bd; 0xda912222; 0xca020021;
  0xca020271; 0x3dc0abba; 0xb100045f; 0xba11016b; 0x6ebc1f54; 0xba0101a1; 0x9a0201c2; 0xab09016d;
  0x3dc0afbb; 0xba0f002e; 0xba100051; 0x6ebc1f75; 0xba1f016b; 0xba1f0021; 0x9a1f0042; 0x3dc0b3ba;
  0xab0900e7; 0xba0f0149; 0x6ebc1f56; 0xba10018a; 0xba0d0063; 0xba0e0084; 0x3dc0b7bb; 0xba1100a5;
  0xba0b0108; 0x6ebc1f77; 0xba0100c1; 0x9a0200c2; 0xa9422fe6; 0x3dc0bbba; 0xf9401bec; 0xd3607c6d;
  0x6ebc1f58; 0xd360fc6e; 0xaa0481ce; 0xd360fc8f; 0x3dc0bfbb; 0xaa0581ef; 0xd360fcb0; 0xaa088210;
  0x6ebc1f79; 0xd360fd11; 0xaa018231; 0x6efd37dc; 0xd360fc33; 0xaa028273; 0xd360fc54; 0x4eff87bd;
  0xab0300c6; 0xba04016b; 0x3dc0c3ba; 0xba05018c; 0xba0800e7; 0xba010129; 0x6ebc1f54; 0xba02014a;
  0x9a1f03f5; 0x3dc0c7bb; 0xab0301c3; 0xba0401e4; 0xba050205; 0x6ebc1f75; 0xba080228; 0xba010261;
  0x3dc0cbba; 0xba020282; 0x9a1f03f6; 0xab0d016b; 0x6ebc1f56; 0xba030183; 0xba0400e4; 0x3dc0cfbb;
  0xba050125; 0xba080147; 0xba0102a1; 0x6ebc1f77; 0xba1f0042; 0x9a1f02c8; 0xeb0d00c6; 0x3dc0d3ba;
  0xfa0e0169; 0xfa0f0063; 0x6ebc1f58; 0xfa100084; 0xfa1100a5; 0xfa1300e7; 0x3dc0d7bb; 0xfa140021;
  0xfa1f0042; 0x6ebc1f79; 0xda1f0108; 0xd3607c2a; 0xd360fc2b; 0x6efd37dc; 0xaa02816b; 0xd360fc4c;
  0x4eff87bd; 0xaa08818c; 0xab0a004d; 0xba0b002e; 0x3dc0dbba; 0xba0c0042; 0x9a1f010f; 0x6ebc1f54;
  0xcb080188; 0xeb0a0021; 0xfa0b01aa; 0x3dc0dfbb; 0xfa0801c8; 0xfa1f0042; 0x6ebc1f75; 0xda1f01eb;
  0xb2407fec; 0xd280002d; 0x3dc0e3ba; 0xeb0c002e; 0xba0c014c; 0x6ebc1f56; 0xba0d010d; 0xba1f004f;
  0x9a1f0170; 0x3dc0e7bb; 0xab0100c1; 0xba0a012a; 0xba080068; 0x6ebc1f77; 0xba020082; 0xba0b00ab;
  0x3dc0ebba; 0x9a1f00f1; 0xab0e00c6; 0xba0c0129; 0x6ebc1f58; 0xba0d0063; 0xba0f0084; 0x3dc0efbb;
  0xba1000a5; 0xba1f00e7; 0x9a8120c1; 0x6ebc1f79; 0x9a8a2126; 0x9a882063; 0x6efd37dc; 0x9a822082;
  0x9a8b20a4; 0x9a9120e5; 0x4eff87bd; 0xa9071be1; 0xa9080be3; 0x3dc0f3ba; 0xa90917e4; 0xa94413e3;
  0xa9451be5; 0x6ebc1f54; 0xa94623e7; 0xa9402b89; 0x3dc0f7bb; 0xa941338b; 0xa9423b8d; 0xeb0300c3;
  0x6ebc1f75; 0xfa0400e4; 0xfa050105; 0xda9f23e6; 0x3dc0fbba; 0xca060063; 0xca060084; 0x6ebc1f56;
  0xca0600a5; 0xeb060063; 0xfa060084; 0x3dc0ffbb; 0xda0600a5; 0xeb0c0127; 0x6ebc1f77; 0xfa0d0148;
  0xfa0e0169; 0xda9f23ea; 0x3dc103ba; 0xca0a00e7; 0xca0a0108; 0x6ebc1f58; 0xca0a0129; 0xeb0a00e7;
  0xfa0a0108; 0x3dc107bb; 0xda0a0129; 0xca0a00c6; 0x6ebc1f79; 0x9b077c6a; 0x9b087c8b; 0x9b097cac;
  0x6efd37dc; 0x9bc77c6d; 0x3dc013e0; 0x9bc87c8e; 0x3dc00381; 0x9bc97caf; 0x4e805822; 0xab0b01ab;
  0x0ea12803; 0xba0c01cc; 0x0ea12824; 0x9a1f01ed; 0x4ea00821; 0xab0a016e; 0x2ea4c065; 0xba0b018f;
  0x2ea2c066; 0xba0c01b0; 0x4e805807; 0x9a1f01b1; 0x4ea09c20; 0xab0a01ef; 0x6f00e5e1; 0xba0b020b;
  0x6f6014a6; 0xba0c022c; 0x2ea2c0e2; 0x9a1f01ad; 0x6ea02800; 0xeb040070; 0x4e211cc1; 0xda902610;
  0x2ea480e1; 0xda9f23f1; 0x4f605400; 0xeb070113; 0x6f6014c2; 0xda932673; 0x2ea48060; 0x9b137e14;
  0x6f601422; 0x9bd37e10; 0x3dc017e1; 0xda912231; 0x3dc00783; 0xca110210; 0x4e815864; 0xca110293;
  0x0ea12825; 0xb100063f; 0x0ea12866; 0xba1301ce; 0x4ea00863; 0xba1001ef; 0x2ea6c0a7; 0xba11016b;
  0x2ea4c0b0; 0xba11018c; 0x4e815831; 0x9a1101ad; 0x4ea19c61; 0xeb050063; 0x6f00e5e3; 0xda832463;
  0x6f6014f0; 0xda9f23f0; 0x2ea4c224; 0xeb070127; 0x6ea02821; 0xda8724e7; 0x4e231e03; 0x9b077c71;
  0x2ea68223; 0x9bc77c63; 0x4f605421; 0xda902207; 0x6f601604; 0xca070063; 0x2ea680a1; 0xca070230;
  0x6f601464; 0xb10004ff; 0x3dc01be3; 0xba1001ef; 0x3dc00b85; 0xba030163; 0x4e8358a6; 0xba07018b;
  0x0ea12867; 0x9a0701a7; 0x0ea128b0; 0xeb050084; 0x4ea008a5; 0xda842484; 0x2eb0c0f1; 0xda9f23e5;
  0x2ea6c0f2; 0xeb080128; 0x4e835873; 0xda882508; 0x4ea39ca3; 0x9b087c89; 0x6f00e5e5; 0x9bc87c84;
  0x6f601632; 0xda8520a5; 0x2ea6c266; 0xca050084; 0x6ea02863; 0xca050128; 0x4e251e45; 0xb10004bf;
  0x2eb08265; 0xba080063; 0x4f605463; 0xba040164; 0x6f601646; 0x9a0500e5; 0x2eb080e3; 0x4e083c07;
  0x6f6014a6; 0x4e083c48; 0x4e183c09; 0x4e183c4b; 0x4e083c2c; 0x4e083c8d; 0xab090108; 0xba0c0169;
  0x9a1f01ab; 0xab07010c; 0xba08012d; 0xba090170; 0x9a1f0171; 0xab0701ad; 0xba080208; 0xba090229;
  0x9a1f016b; 0xa94447f0; 0xa9405393; 0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673;
  0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210; 0xca110293; 0xb100063f; 0xba13018c; 0xba1001ad;
  0xba110108; 0xba110129; 0x9a11016b; 0xf94023f0; 0xf9402bf1; 0xf9400393; 0xf9400b94; 0xeb110210;
  0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210;
  0xca110293; 0xb100063f; 0xba1301ad; 0xba100108; 0xba110129; 0x9a11016b; 0xa944c7f0; 0xa940d393;
  0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231;
  0xca110210; 0xca110293; 0xb100063f; 0xba130108; 0xba100129; 0x9a11016b; 0xa90233e7; 0xf9001bed;
  0xab0800e7; 0xba09018c; 0xba0b01ad; 0xba1f0108; 0xba1f0129; 0xba1f016b; 0x9a1f03f0; 0xb10004df;
  0xca06014a; 0xca0601ce; 0xca0601ef; 0xca060063; 0xca060084; 0xca0600a5; 0xba0a00e7; 0xba0e018a;
  0xba0f01ac; 0xba030103; 0xba040124; 0xba050165; 0xba060208; 0x9a0603e6; 0x4e183c29; 0x4e183c8b;
  0x4e083c6d; 0x4e083cce; 0x4e183c6f; 0x4e183cd0; 0x4eff87bd; 0xab0d016b; 0xba0f01cd; 0x9a1f020e;
  0x3dc10bba; 0xab09016f; 0xba0b01b0; 0xba0d01d1; 0x6ebc1f54; 0x9a1f01d3; 0xab090210; 0x3dc10fbb;
  0xba0b022b; 0xba0d026d; 0x9a1f01ce; 0x6ebc1f75; 0xa945cff1; 0xa941d794; 0x3dc113ba; 0xeb130231;
  0xda912631; 0xda9f23f3; 0x6ebc1f56; 0xeb1402b4; 0xda942694; 0x3dc117bb; 0x9b147e35; 0x9bd47e31;
  0xda932273; 0x6ebc1f77; 0xca130231; 0xca1302b4; 0x3dc11bba; 0xb100067f; 0xba1401ef; 0xba110210;
  0x6ebc1f58; 0xba13016b; 0xba1301ad; 0x3dc11fbb; 0x9a1301ce; 0xf9402ff1; 0xf94037f3; 0x6ebc1f79;
  0xf9400f94; 0xf9401795; 0xeb130231; 0x6efd37dc; 0xda912631; 0xda9f23f3; 0x4eff87bd; 0xeb1402b4;
  0xda942694; 0x9b147e35; 0x3dc123ba; 0x9bd47e31; 0xda932273; 0x6ebc1f54; 0xca130231; 0xca1302b4;
  0xb100067f; 0x3dc127bb; 0xba140210; 0xba11016b; 0x6ebc1f75; 0xba1301ad; 0x9a1301ce; 0xa94647e1;
  0x3dc12bba; 0xa9424f82; 0xeb110021; 0x6ebc1f56; 0xda812421; 0xda9f23f1; 0xeb020262; 0x3dc12fbb;
  0xda822442; 0x9b027c33; 0x6ebc1f77; 0x9bc27c21; 0xda912222; 0xca020021; 0x3dc133ba; 0xca020271;
  0xb100045f; 0xba11016b; 0x6ebc1f58; 0xba0101a1; 0x9a0201c2; 0x3dc137bb; 0xab09016d; 0xba0f002e;
  0xba100051; 0x6ebc1f79; 0xba1f016b; 0xba1f0021; 0x6efd37dc; 0x9a1f0042; 0xab0900e7; 0xba0f0149;
  0x4eff87bd; 0xba10018a; 0xba0d0063; 0x3dc13bba; 0xba0e0084; 0xba1100a5; 0xba0b0108; 0x6ebc1f54;
  0xba0100c1; 0x9a0200c2; 0x3dc13fbb; 0xa9422fe6; 0xf9401bec; 0xd3607c6d; 0x6ebc1f75; 0xd360fc6e;
  0xaa0481ce; 0x3dc143ba; 0xd360fc8f; 0xaa0581ef; 0xd360fcb0; 0x6ebc1f56; 0xaa088210; 0xd360fd11;
  0x3dc147bb; 0xaa018231; 0xd360fc33; 0xaa028273; 0x6ebc1f77; 0xd360fc54; 0xab0300c6; 0xba04016b;
  0x3dc14bba; 0xba05018c; 0xba0800e7; 0x6ebc1f58; 0xba010129; 0xba02014a; 0x9a1f03f5; 0x3dc14fbb;
  0xab0301c3; 0xba0401e4; 0x6ebc1f79; 0xba050205; 0xba080228; 0xba010261; 0x6efd37dc; 0xba020282;
  0x9a1f03f6; 0x4eff87bd; 0xab0d016b; 0xba030183; 0xba0400e4; 0x3dc153ba; 0xba050125; 0xba080147;
  0x6ebc1f54; 0xba0102a1; 0xba1f0042; 0x9a1f02c8; 0x3dc157bb; 0xeb0d00c6; 0xfa0e0169; 0x6ebc1f75;
  0xfa0f0063; 0xfa100084; 0xfa1100a5; 0x3dc15bba; 0xfa1300e7; 0xfa140021; 0xfa1f0042; 0x6ebc1f56;
  0xda1f0108; 0xd3607c2a; 0x3dc15fbb; 0xd360fc2b; 0xaa02816b; 0xd360fc4c; 0x6ebc1f77; 0xaa08818c;
  0xab0a004d; 0x3dc163ba; 0xba0b002e; 0xba0c0042; 0x9a1f010f; 0x6ebc1f58; 0xcb080188; 0xeb0a0021;
  0x3dc167bb; 0xfa0b01aa; 0xfa0801c8; 0xfa1f0042; 0x6ebc1f79; 0xda1f01eb; 0xb2407fec; 0x6efd37dc;
  0xd280002d; 0xeb0c002e; 0xba0c014c; 0x4eff87bd; 0xba0d010d; 0xba1f004f; 0x3dc16bba; 0x9a1f0170;
  0xab0100c1; 0xba0a012a; 0x6ebc1f54; 0xba080068; 0xba020082; 0xba0b00ab; 0x3dc16fbb; 0x9a1f00f1;
  0xab0e00c6; 0x6ebc1f75; 0xba0c0129; 0xba0d0063; 0xba0f0084; 0x3dc173ba; 0xba1000a5; 0xba1f00e7;
  0x6ebc1f56; 0x9a8120c1; 0x9a8a2126; 0x9a882063; 0x3dc177bb; 0x9a822082; 0x9a8b20a4; 0x6ebc1f77;
  0x9a9120e5; 0xa90a1be1; 0xa90b0be3; 0x3dc17bba; 0xa90c17e4; 0xa94413e3; 0x6ebc1f58; 0xa9451be5;
  0xa94623e7; 0xa9472be9; 0x3dc17fbb; 0xa94833eb; 0xa9493bed; 0x6ebc1f79; 0xeb0300c3; 0xfa0400e4;
  0xfa050105; 0x6efd37dc; 0xda9f23e6; 0xca060063; 0xca060084; 0x4eff87bd; 0xca0600a5; 0xeb060063;
  0x3dc183ba; 0xfa060084; 0xda0600a5; 0xeb0c0127; 0x6ebc1f54; 0xfa0d0148; 0xfa0e0169; 0x3dc187bb;
  0xda9f23ea; 0xca0a00e7; 0xca0a0108; 0x6ebc1f75; 0xca0a0129; 0xeb0a00e7; 0x3dc18bba; 0xfa0a0108;
  0xda0a0129; 0xca0a00c6; 0x6ebc1f56; 0x9b077c6a; 0x9b087c8b; 0x3dc18fbb; 0x9b097cac; 0x9bc77c6d;
  0x3dc013e0; 0x9bc87c8e; 0x3dc01fe1; 0x9bc97caf; 0x4e805822; 0xab0b01ab; 0x0ea12803; 0xba0c01cc;
  0x0ea12824; 0x9a1f01ed; 0x4ea00821; 0xab0a016e; 0x2ea4c065; 0xba0b018f; 0x2ea2c066; 0xba0c01b0;
  0x4e805807; 0x9a1f01b1; 0x4ea09c20; 0xab0a01ef; 0x6f00e5e1; 0xba0b020b; 0x6f6014a6; 0xba0c022c;
  0x2ea2c0e2; 0x9a1f01ad; 0x6ea02800; 0xeb040070; 0x4e211cc1; 0xda902610; 0x2ea480e1; 0xda9f23f1;
  0x4f605400; 0xeb070113; 0x6f6014c2; 0xda932673; 0x2ea48060; 0x9b137e14; 0x6f601422; 0x9bd37e10;
  0x3dc017e1; 0xda912231; 0x3dc023e3; 0xca110210; 0x4e815864; 0xca110293; 0x0ea12825; 0xb100063f;
  0x0ea12866; 0xba1301ce; 0x4ea00863; 0xba1001ef; 0x2ea6c0a7; 0xba11016b; 0x2ea4c0b0; 0xba11018c;
  0x4e815831; 0x9a1101ad; 0x4ea19c61; 0xeb050063; 0x6f00e5e3; 0xda832463; 0x6f6014f0; 0xda9f23f0;
  0x2ea4c224; 0xeb070127; 0x6ea02821; 0xda8724e7; 0x4e231e03; 0x9b077c71; 0x2ea68223; 0x9bc77c63;
  0x4f605421; 0xda902207; 0x6f601604; 0xca070063; 0x2ea680a1; 0xca070230; 0x6f601464; 0xb10004ff;
  0x3dc01be3; 0xba1001ef; 0x3dc027e5; 0xba030163; 0x4e8358a6; 0xba07018b; 0x0ea12867; 0x9a0701a7;
  0x0ea128b0; 0xeb050084; 0x4ea008a5; 0xda842484; 0x2eb0c0f1; 0xda9f23e5; 0x2ea6c0f2; 0xeb080128;
  0x4e835873; 0xda882508; 0x4ea39ca3; 0x9b087c89; 0x6f00e5e5; 0x9bc87c84; 0x6f601632; 0xda8520a5;
  0x2ea6c266; 0xca050084; 0x6ea02863; 0xca050128; 0x4e251e45; 0xb10004bf; 0x2eb08265; 0xba080063;
  0x4f605463; 0xba040164; 0x6f601646; 0x9a0500e5; 0x2eb080e3; 0x4e083c07; 0x6f6014a6; 0x4e083c48;
  0x4e183c09; 0x4e183c4b; 0x4e083c2c; 0x4e083c8d; 0xab090108; 0xba0c0169; 0x9a1f01ab; 0xab07010c;
  0xba08012d; 0xba090170; 0x9a1f0171; 0xab0701ad; 0xba080208; 0xba090229; 0x9a1f016b; 0xa94447f0;
  0xa94753f3; 0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10;
  0xda912231; 0xca110210; 0xca110293; 0xb100063f; 0xba13018c; 0xba1001ad; 0xba110108; 0xba110129;
  0x9a11016b; 0xf94023f0; 0xf9402bf1; 0xf9403bf3; 0xf94043f4; 0xeb110210; 0xda902610; 0xda9f23f1;
  0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210; 0xca110293; 0xb100063f;
  0xba1301ad; 0xba100108; 0xba110129; 0x9a11016b; 0xa944c7f0; 0xa947d3f3; 0xeb110210; 0xda902610;
  0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210; 0xca110293;
  0xb100063f; 0xba130108; 0xba100129; 0x9a11016b; 0xa90233e7; 0xf9001bed; 0xab0800e7; 0xba09018c;
  0xba0b01ad; 0xba1f0108; 0xba1f0129; 0xba1f016b; 0x9a1f03f0; 0xb10004df; 0xca06014a; 0xca0601ce;
  0xca0601ef; 0xca060063; 0xca060084; 0xca0600a5; 0xba0a00e7; 0xba0e018a; 0xba0f01ac; 0xba030103;
  0xba040124; 0xba050165; 0xba060208; 0x9a0603e6; 0x4e183c29; 0x4e183c8b; 0x4e083c6d; 0x4e083cce;
  0x4e183c6f; 0x4e183cd0; 0x6ebc1f77; 0xab0d016b; 0xba0f01cd; 0x3dc193ba; 0x9a1f020e; 0xab09016f;
  0xba0b01b0; 0x6ebc1f58; 0xba0d01d1; 0x9a1f01d3; 0xab090210; 0x3dc197bb; 0xba0b022b; 0xba0d026d;
  0x6ebc1f79; 0x9a1f01ce; 0xa945cff1; 0xa948d7f4; 0x6efd37dc; 0xeb130231; 0xda912631; 0x4eff87bd;
  0xda9f23f3; 0xeb1402b4; 0xda942694; 0x3dc19bba; 0x9b147e35; 0x9bd47e31; 0x6ebc1f54; 0xda932273;
  0xca130231; 0xca1302b4; 0x3dc19fbb; 0xb100067f; 0xba1401ef; 0x6ebc1f75; 0xba110210; 0xba13016b;
  0xba1301ad; 0x3dc1a3ba; 0x9a1301ce; 0xf9402ff1; 0x6ebc1f56; 0xf94037f3; 0xf94047f4; 0xf9404ff5;
  0x3dc1a7bb; 0xeb130231; 0xda912631; 0x6ebc1f77; 0xda9f23f3; 0xeb1402b4; 0xda942694; 0x3dc1abba;
  0x9b147e35; 0x9bd47e31; 0xda932273; 0x6ebc1f58; 0xca130231; 0xca1302b4; 0x3dc1afbb; 0xb100067f;
  0xba140210; 0xba11016b; 0x6ebc1f79; 0xba1301ad; 0x9a1301ce; 0x6efd37dc; 0xa94647e1; 0xa9494fe2;
  0xeb110021; 0x4eff87bd; 0xda812421; 0xda9f23f1; 0x3dc1b3ba; 0xeb020262; 0xda822442; 0x9b027c33;
  0x6ebc1f54; 0x9bc27c21; 0xda912222; 0x3dc1b7bb; 0xca020021; 0xca020271; 0xb100045f; 0x6ebc1f75;
  0xba11016b; 0xba0101a1; 0x3dc1bbba; 0x9a0201c2; 0xab09016d; 0xba0f002e; 0x6ebc1f56; 0xba100051;
  0xba1f016b; 0xba1f0021; 0x3dc1bfbb; 0x9a1f0042; 0xab0900e7; 0x6ebc1f77; 0xba0f0149; 0xba10018a;
  0xba0d0063; 0x3dc1c3ba; 0xba0e0084; 0xba1100a5; 0x6ebc1f58; 0xba0b0108; 0xba0100c1; 0x9a0200c2;
  0x3dc1c7bb; 0xa9422fe6; 0xf9401bec; 0x6ebc1f79; 0xd3607c6d; 0xd360fc6e; 0xaa0481ce; 0x6efd37dc;
  0xd360fc8f; 0xaa0581ef; 0x4eff87bd; 0xd360fcb0; 0xaa088210; 0xd360fd11; 0x3dc1cbba; 0xaa018231;
  0xd360fc33; 0x6ebc1f54; 0xaa028273; 0xd360fc54; 0xab0300c6; 0x3dc1cfbb; 0xba04016b; 0xba05018c;
  0xba0800e7; 0x6ebc1f75; 0xba010129; 0xba02014a; 0x3dc1d3ba; 0x9a1f03f5; 0xab0301c3; 0xba0401e4;
  0x6ebc1f56; 0xba050205; 0xba080228; 0x3dc1d7bb; 0xba010261; 0xba020282; 0x9a1f03f6; 0x6ebc1f77;
  0xab0d016b; 0xba030183; 0x3dc1dbba; 0xba0400e4; 0xba050125; 0xba080147; 0x6ebc1f58; 0xba0102a1;
  0xba1f0042; 0x3dc1dfbb; 0x9a1f02c8; 0xeb0d00c6; 0xfa0e0169; 0x6ebc1f79; 0xfa0f0063; 0xfa100084;
  0x6efd37dc; 0xfa1100a5; 0xfa1300e7; 0xfa140021; 0x4eff87bd; 0xfa1f0042; 0xda1f0108; 0xd3607c2a;
  0x3dc1e3ba; 0xd360fc2b; 0xaa02816b; 0x6ebc1f54; 0xd360fc4c; 0xaa08818c; 0xab0a004d; 0x3dc1e7bb;
  0xba0b002e; 0xba0c0042; 0x6ebc1f75; 0x9a1f010f; 0xcb080188; 0xeb0a0021; 0x3dc1ebba; 0xfa0b01aa;
  0xfa0801c8; 0x6ebc1f56; 0xfa1f0042; 0xda1f01eb; 0xb2407fec; 0x3dc1efbb; 0xd280002d; 0xeb0c002e;
  0x6ebc1f77; 0xba0c014c; 0xba0d010d; 0xba1f004f; 0x3dc1f3ba; 0x9a1f0170; 0xab0100c1; 0x6ebc1f58;
  0xba0a012a; 0xba080068; 0xba020082; 0x3dc1f7bb; 0xba0b00ab; 0x9a1f00f1; 0xab0e00c6; 0x6ebc1f79;
  0xba0c0129; 0xba0d0063; 0x6efd37dc; 0xba0f0084; 0xba1000a5; 0xba1f00e7; 0x4eff87bd; 0x9a8120c1;
  0x9a8a2126; 0x3dc1fbba; 0x9a882063; 0x9a822082; 0x9a8b20a4; 0x6ebc1f54; 0x9a9120e5; 0xa9071be1;
  0x3dc1ffbb; 0xa9080be3; 0xa90917e4; 0xa94a1be5; 0x6ebc1f75; 0xa9400f64; 0xeb0400a5; 0x3dc203ba;
  0xfa0300c6; 0xa94b23e7; 0xa9410f64; 0x6ebc1f56; 0xfa0400e7; 0xfa030108; 0x3dc207bb; 0xa94c2be9;
  0xa9420f64; 0xfa040129; 0x6ebc1f77; 0xfa03014a; 0xda9f23e3; 0xb2407fe4; 0x3dc20bba; 0x8a030084;
  0xab0400a5; 0x6ebc1f58; 0xca030084; 0xba0400c6; 0x92800024; 0x3dc20fbb; 0x8a030084; 0xba0400e7;
  0x6ebc1f79; 0xba030108; 0xba030129; 0x9a03014a; 0x6efd37dc; 0xa9131be5; 0xa91423e7; 0x4eff87bd;
  0xa9152be9; 0xa9471be5; 0xa9430f64; 0x3dc213ba; 0xeb0400a5; 0xfa0300c6; 0x6ebc1f54; 0xa94823e7;
  0xa9440f64; 0xfa0400e7; 0x3dc217bb; 0xfa030108; 0xa9492be9; 0x6ebc1f75; 0xa9450f64; 0xfa040129;
  0xfa03014a; 0x3dc21bba; 0xda9f23e3; 0xb2407fe4; 0x6ebc1f56; 0x8a030084; 0xab0400a5; 0xca030084;
  0x3dc21fbb; 0xba0400c6; 0x92800024; 0x8a030084; 0x6ebc1f77; 0xba0400e7; 0xba030108; 0x3dc223ba;
  0xba030129; 0x9a03014a; 0xa9071be5; 0x6ebc1f58; 0xa90823e7; 0xa9092be9; 0x3dc227bb; 0xa95313e3;
  0x6f00e5e0; 0xa9541be5; 0xa95523e7; 0xeb060069; 0x3dc04fe1; 0xfa07008a; 0xfa0800ab; 0xda9f23ec;
  0x6e014022; 0xca0c0129; 0xca0c014a; 0xca0c016b; 0x0f208423; 0xeb0c0129; 0xfa0c014a; 0xda0c016b;
  0x0e823821; 0x9b047c6c; 0x9bc47c6d; 0x9b057c6e; 0x2ea3c062; 0x9bc57c63; 0x9b057c8f; 0x9bc57c84;
  0x2ea1c063; 0xab0e01a5; 0xba0f0063; 0x9a1f0084; 0x2ea1c021; 0xab0c018c; 0xba0500a5; 0xba030063;
  0x4ea31c64; 0xba040084; 0x9a1f03ed; 0x6f601424; 0x4e201c85; 0x4ee384a3; 0x6f601462; 0x6f605461;
  0x4e083c2e; 0x6f601482; 0x4e083c4f; 0x4e183c30; 0x4e183c51; 0x3dc053e1; 0x6e014022; 0x0f208423;
  0x0e823821; 0x2ea3c062; 0x2ea1c063; 0x2ea1c021; 0x4ea31c64; 0x6f601424; 0x4e201c85; 0x4ee384a3;
  0x6f601462; 0x6f605461; 0x4e083c33; 0x6f601482; 0x4e083c54; 0xab0f018c; 0x3dc057e3; 0xba1000a1;
  0xba110063; 0xba130084; 0x6e034064; 0x9a1401a5; 0xab0301cd; 0xba04018f; 0x0f208465; 0xba050030;
  0xba1f0063; 0xba1f0084; 0x0e843863; 0xba1f00a5; 0x9a1f03f1; 0x9b077cd3; 0x2ea5c0a4; 0x9bc77cd4;
  0x9b087cd5; 0x9bc87cc6; 0x2ea3c0a5; 0x9b087cf6; 0x9bc87ce7; 0xab150288; 0x2ea3c063; 0xba1600c6;
  0x9a1f00e7; 0xab130273; 0x4ea51ca6; 0xba080108; 0xba0600c6; 0xba0700e7; 0x6f601466; 0x9a1f03f4;
  0x4e183c35; 0x4e183c56; 0x4e201cc0; 0x4ee58400; 0x6f601404; 0x6f605403; 0x4e083c77; 0x6f6014c4;
  0x4e083c98; 0x4e183c79; 0x4e183c9a; 0xab160273; 0x6ebc1f79; 0xba170108; 0xba1800c6; 0x6efd37dc;
  0xba1900e7; 0x9a1a0294; 0xab1500d6; 0x4eff87bd; 0xba1300f7; 0xba080298; 0x3dc22bba; 0xba1f00c6;
  0xba1f00e7; 0x9a1f0294; 0x6ebc1f54; 0xab1501ad; 0xba1301ef; 0x3dc22fbb; 0xba080208; 0xba160063;
  0xba170084; 0x6ebc1f75; 0xba1800a5; 0xba060226; 0xba0703e7; 0x3dc233ba; 0x9a1403f0; 0x9b0a7d31;
  0x6ebc1f56; 0x9bca7d33; 0x9b0b7d34; 0x9bcb7d35; 0x3dc237bb; 0x9b0b7d56; 0x9bcb7d57; 0x6ebc1f77;
  0xab140273; 0xba1602b4; 0x9a1f02f5; 0x3dc23bba; 0xab110231; 0xba130273; 0x6ebc1f58; 0xba140294;
  0xba1502b5; 0x9a1f03f6; 0x3dc23fbb; 0x9b097d37; 0x9bc97d29; 0x6ebc1f79; 0x9b0a7d58; 0x9bca7d4a;
  0x9b0b7d79; 0x6efd37dc; 0x9bcb7d6b; 0xab090229; 0x4eff87bd; 0xba180271; 0xba0a028a; 0xba1902b3;
  0x3dc243ba; 0x9a0b02cb; 0xeb1701ad; 0xfa0901e9; 0x6ebc1f54; 0xfa110108; 0xfa0a0063; 0x3dc247bb;
  0xfa130084; 0xfa0b00a5; 0xfa1f00c6; 0x6ebc1f75; 0xfa1f00e7; 0xda1f020a; 0x3dc24bba; 0xd3607c6b;
  0xd360fc6f; 0xaa0481ef; 0x6ebc1f56; 0xd360fc90; 0xaa058210; 0x3dc24fbb; 0xd360fcb1; 0xaa068231;
  0xd360fcd3; 0x6ebc1f77; 0xaa078273; 0xd360fcf4; 0x3dc253ba; 0xaa0a8294; 0xd360fd55; 0xab0301ce;
  0x6ebc1f58; 0xba04018c; 0xba050021; 0x3dc257bb; 0xba0601ad; 0xba070129; 0xba0a0108; 0x6ebc1f79;
  0x9a1f03f6; 0xab0301e3; 0xba040204; 0x6efd37dc; 0xba050225; 0xba060266; 0x4eff87bd; 0xba070287;
  0xba0a02aa; 0x9a1f03f7; 0x3dc25bba; 0xab0b018c; 0xba030021; 0x6ebc1f54; 0xba0401a3; 0xba050124;
  0xba060105; 0x3dc25fbb; 0xba0702c6; 0xba1f0147; 0x6ebc1f75; 0x9a1f02e8; 0xeb0b01c9; 0xfa0f018a;
  0x3dc263ba; 0xfa100021; 0xfa110063; 0x6ebc1f56; 0xfa130084; 0xfa1400a5; 0xfa1500c6; 0x3dc267bb;
  0xfa1f00e7; 0xda1f0108; 0x6ebc1f77; 0xd3607ccb; 0xd360fccc; 0xaa07818c; 0x3dc26bba; 0xd360fced;
  0xaa0881ad; 0xab0b00ee; 0x6ebc1f58; 0xba0c00cf; 0xba0d00e7; 0x3dc26fbb; 0x9a1f0110; 0xcb0801a8;
  0xeb0b00c6; 0x6ebc1f79; 0xfa0c01cb; 0xfa0801e8; 0x6efd37dc; 0xfa1f00e7; 0xda1f020c; 0xb2407fed;
  0x4eff87bd; 0xd280002e; 0xeb0d00cf; 0x3dc273ba; 0xba0d016d; 0xba0e010e; 0xba1f00f0; 0x6ebc1f54;
  0x9a1f0191; 0xab060126; 0x3dc277bb; 0xba0b014b; 0xba080028; 0xba070067; 0x6ebc1f75; 0xba0c008c;
  0x9a1f00b3; 0x3dc27bba; 0xab0f0129; 0xba0d014a; 0xba0e0021; 0x6ebc1f56; 0xba100063; 0xba110084;
  0x3dc27fbb; 0xba1f00a5; 0x9a862126; 0x9a8b2149; 0x6ebc1f77; 0x9a882021; 0x9a872063; 0x9a8c2084;
  0x3dc283ba; 0x9a9320a5; 0xa90d27e6; 0x6ebc1f58; 0xa90e0fe1; 0xa90f17e4; 0xa94713e3; 0x3dc287bb;
  0x6f00e5e0; 0xa9481be5; 0xa94923e7; 0xeb060069; 0x3dc01fe1; 0xfa07008a; 0xfa0800ab; 0xda9f23ec;
  0x6e014022; 0xca0c0129; 0xca0c014a; 0xca0c016b; 0x0f208423; 0xeb0c0129; 0xfa0c014a; 0xda0c016b;
  0x0e823821; 0x9b047c6c; 0x9bc47c6d; 0x9b057c6e; 0x2ea3c062; 0x9bc57c63; 0x9b057c8f; 0x9bc57c84;
  0x2ea1c063; 0xab0e01a5; 0xba0f0063; 0x9a1f0084; 0x2ea1c021; 0xab0c018c; 0xba0500a5; 0xba030063;
  0x4ea31c64; 0xba040084; 0x9a1f03ed; 0x6f601424; 0x4e201c85; 0x4ee384a3; 0x6f601462; 0x6f605461;
  0x4e083c2e; 0x6f601482; 0x4e083c4f; 0x4e183c30; 0x4e183c51; 0x3dc023e1; 0x6e014022; 0x0f208423;
  0x0e823821; 0x2ea3c062; 0x2ea1c063; 0x2ea1c021; 0x4ea31c64; 0x6f601424; 0x4e201c85; 0x4ee384a3;
  0x6f601462; 0x6f605461; 0x4e083c33; 0x6f601482; 0x4e083c54; 0xab0f018c; 0x3dc027e3; 0xba1000a1;
  0xba110063; 0xba130084; 0x6e034064; 0x9a1401a5; 0xab0301cd; 0xba04018f; 0x0f208465; 0xba050030;
  0xba1f0063; 0xba1f0084; 0x0e843863; 0xba1f00a5; 0x9a1f03f1; 0x9b077cd3; 0x2ea5c0a4; 0x9bc77cd4;
  0x9b087cd5; 0x9bc87cc6; 0x2ea3c0a5; 0x9b087cf6; 0x9bc87ce7; 0xab150288; 0x2ea3c063; 0xba1600c6;
  0x9a1f00e7; 0xab130273; 0x4ea51ca6; 0xba080108; 0xba0600c6; 0xba0700e7; 0x6f601466; 0x9a1f03f4;
  0x4e183c35; 0x4e183c56; 0x4e201cc0; 0x4ee58400; 0x6f601404; 0x6f605403; 0x4e083c77; 0x6f6014c4;
  0x4e083c98; 0x4e183c79; 0x4e183c9a; 0xab160273; 0x6ebc1f79; 0xba170108; 0xba1800c6; 0xba1900e7;
  0x6efd37dc; 0x9a1a0294; 0xab1500d6; 0x4eff87bd; 0xba1300f7; 0xba080298; 0xba1f00c6; 0x3dc28bba;
  0xba1f00e7; 0x9a1f0294; 0x6ebc1f54; 0xab1501ad; 0xba1301ef; 0xba080208; 0x3dc28fbb; 0xba160063;
  0xba170084; 0x6ebc1f75; 0xba1800a5; 0xba060226; 0xba0703e7; 0x3dc293ba; 0x9a1403f0; 0x9b0a7d31;
  0x9bca7d33; 0x6ebc1f56; 0x9b0b7d34; 0x9bcb7d35; 0x3dc297bb; 0x9b0b7d56; 0x9bcb7d57; 0xab140273;
  0x6ebc1f77; 0xba1602b4; 0x9a1f02f5; 0x3dc29bba; 0xab110231; 0xba130273; 0xba140294; 0x6ebc1f58;
  0xba1502b5; 0x9a1f03f6; 0x3dc29fbb; 0x9b097d37; 0x9bc97d29; 0x9b0a7d58; 0x6ebc1f79; 0x9bca7d4a;
  0x9b0b7d79; 0x6efd37dc; 0x9bcb7d6b; 0xab090229; 0xba180271; 0x4eff87bd; 0xba0a028a; 0xba1902b3;
  0x3dc2a3ba; 0x9a0b02cb; 0xeb1701ad; 0xfa0901e9; 0x6ebc1f54; 0xfa110108; 0xfa0a0063; 0xfa130084;
  0x3dc2a7bb; 0xfa0b00a5; 0xfa1f00c6; 0x6ebc1f75; 0xfa1f00e7; 0xda1f020a; 0xd3607c6b; 0x3dc2abba;
  0xd360fc6f; 0xaa0481ef; 0x6ebc1f56; 0xd360fc90; 0xaa058210; 0xd360fcb1; 0x3dc2afbb; 0xaa068231;
  0xd360fcd3; 0x6ebc1f77; 0xaa078273; 0xd360fcf4; 0xaa0a8294; 0x3dc2b3ba; 0xd360fd55; 0xab0301ce;
  0x6ebc1f58; 0xba04018c; 0xba050021; 0xba0601ad; 0x3dc2b7bb; 0xba070129; 0xba0a0108; 0x6ebc1f79;
  0x9a1f03f6; 0xab0301e3; 0xba040204; 0x6efd37dc; 0xba050225; 0xba060266; 0xba070287; 0x4eff87bd;
  0xba0a02aa; 0x9a1f03f7; 0x3dc2bbba; 0xab0b018c; 0xba030021; 0xba0401a3; 0x6ebc1f54; 0xba050124;
  0xba060105; 0x3dc2bfbb; 0xba0702c6; 0xba1f0147; 0x9a1f02e8; 0x6ebc1f75; 0xeb0b01c9; 0xfa0f018a;
  0x3dc2c3ba; 0xfa100021; 0xfa110063; 0xfa130084; 0x6ebc1f56; 0xfa1400a5; 0xfa1500c6; 0x3dc2c7bb;
  0xfa1f00e7; 0xda1f0108; 0xd3607ccb; 0x6ebc1f77; 0xd360fccc; 0xaa07818c; 0x3dc2cbba; 0xd360fced;
  0xaa0881ad; 0xab0b00ee; 0x6ebc1f58; 0xba0c00cf; 0xba0d00e7; 0x9a1f0110; 0x3dc2cfbb; 0xcb0801a8;
  0xeb0b00c6; 0x6ebc1f79; 0xfa0c01cb; 0xfa0801e8; 0xfa1f00e7; 0x6efd37dc; 0xda1f020c; 0xb2407fed;
  0x4eff87bd; 0xd280002e; 0xeb0d00cf; 0xba0d016d; 0x3dc2d3ba; 0xba0e010e; 0xba1f00f0; 0x6ebc1f54;
  0x9a1f0191; 0xab060126; 0xba0b014b; 0x3dc2d7bb; 0xba080028; 0xba070067; 0x6ebc1f75; 0xba0c008c;
  0x9a1f00b3; 0xab0f0129; 0x3dc2dbba; 0xba0d014a; 0xba0e0021; 0x6ebc1f56; 0xba100063; 0xba110084;
  0xba1f00a5; 0x3dc2dfbb; 0x9a862126; 0x9a8b2149; 0x6ebc1f77; 0x9a882021; 0x9a872063; 0x9a8c2084;
  0x3dc2e3ba; 0x9a9320a5; 0xa90427e6; 0xa9050fe1; 0x6ebc1f58; 0xa90617e4; 0xa94d13e3; 0x3dc2e7bb;
  0xa94e1be5; 0xa94f23e7; 0xa9402b69; 0x6ebc1f79; 0xa941336b; 0xa9423b6d; 0x6efd37dc; 0xeb0300c3;
  0xfa0400e4; 0xfa050105; 0x4eff87bd; 0xda9f23e6; 0xca060063; 0x3dc2ebba; 0xca060084; 0xca0600a5;
  0xeb060063; 0x6ebc1f54; 0xfa060084; 0xda0600a5; 0x3dc2efbb; 0xeb0c0127; 0xfa0d0148; 0xfa0e0169;
  0x6ebc1f75; 0xda9f23ea; 0xca0a00e7; 0x3dc2f3ba; 0xca0a0108; 0xca0a0129; 0xeb0a00e7; 0x6ebc1f56;
  0xfa0a0108; 0xda0a0129; 0xca0a00c6; 0x3dc2f7bb; 0x9b077c6a; 0x9b087c8b; 0x6ebc1f77; 0x9b097cac;
  0x9bc77c6d; 0x3dc037e0; 0x9bc87c8e; 0x3dc00361; 0x9bc97caf; 0x4e805822; 0xab0b01ab; 0x0ea12803;
  0xba0c01cc; 0x0ea12824; 0x9a1f01ed; 0x4ea00821; 0xab0a016e; 0x2ea4c065; 0xba0b018f; 0x2ea2c066;
  0xba0c01b0; 0x4e805807; 0x9a1f01b1; 0x4ea09c20; 0xab0a01ef; 0x6f00e5e1; 0xba0b020b; 0x6f6014a6;
  0xba0c022c; 0x2ea2c0e2; 0x9a1f01ad; 0x6ea02800; 0xeb040070; 0x4e211cc1; 0xda902610; 0x2ea480e1;
  0xda9f23f1; 0x4f605400; 0xeb070113; 0x6f6014c2; 0xda932673; 0x2ea48060; 0x9b137e14; 0x6f601422;
  0x9bd37e10; 0x3dc03be1; 0xda912231; 0x3dc00763; 0xca110210; 0x4e815864; 0xca110293; 0x0ea12825;
  0xb100063f; 0x0ea12866; 0xba1301ce; 0x4ea00863; 0xba1001ef; 0x2ea6c0a7; 0xba11016b; 0x2ea4c0b0;
  0xba11018c; 0x4e815831; 0x9a1101ad; 0x4ea19c61; 0xeb050063; 0x6f00e5e3; 0xda832463; 0x6f6014f0;
  0xda9f23f0; 0x2ea4c224; 0xeb070127; 0x6ea02821; 0xda8724e7; 0x4e231e03; 0x9b077c71; 0x2ea68223;
  0x9bc77c63; 0x4f605421; 0xda902207; 0x6f601604; 0xca070063; 0x2ea680a1; 0xca070230; 0x6f601464;
  0xb10004ff; 0x3dc03fe3; 0xba1001ef; 0x3dc00b65; 0xba030163; 0x4e8358a6; 0xba07018b; 0x0ea12867;
  0x9a0701a7; 0x0ea128b0; 0xeb050084; 0x4ea008a5; 0xda842484; 0x2eb0c0f1; 0xda9f23e5; 0x2ea6c0f2;
  0xeb080128; 0x4e835873; 0xda882508; 0x4ea39ca3; 0x9b087c89; 0x6f00e5e5; 0x9bc87c84; 0x6f601632;
  0xda8520a5; 0x2ea6c266; 0xca050084; 0x6ea02863; 0xca050128; 0x4e251e45; 0xb10004bf; 0x2eb08265;
  0xba080063; 0x4f605463; 0xba040164; 0x6f601646; 0x9a0500e5; 0x2eb080e3; 0x4e083c07; 0x6f6014a6;
  0x4e083c48; 0x4e183c09; 0x4e183c4b; 0x4e083c2c; 0x4e083c8d; 0xab090108; 0xba0c0169; 0x9a1f01ab;
  0xab07010c; 0xba08012d; 0xba090170; 0x9a1f0171; 0xab0701ad; 0xba080208; 0xba090229; 0x9a1f016b;
  0xa94d47f0; 0xa9405373; 0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14;
  0x9bd37e10; 0xda912231; 0xca110210; 0xca110293; 0xb100063f; 0xba13018c; 0xba1001ad; 0xba110108;
  0xba110129; 0x9a11016b; 0xf9406bf0; 0xf94073f1; 0xf9400373; 0xf9400b74; 0xeb110210; 0xda902610;
  0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210; 0xca110293;
  0xb100063f; 0xba1301ad; 0xba100108; 0xba110129; 0x9a11016b; 0xa94dc7f0; 0xa940d373; 0xeb110210;
  0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210;
  0xca110293; 0xb100063f; 0xba130108; 0xba100129; 0x9a11016b; 0xa90233e7; 0xf9001bed; 0xab0800e7;
  0xba09018c; 0xba0b01ad; 0xba1f0108; 0xba1f0129; 0xba1f016b; 0x9a1f03f0; 0xb10004df; 0xca06014a;
  0xca0601ce; 0xca0601ef; 0xca060063; 0xca060084; 0xca0600a5; 0xba0a00e7; 0xba0e018a; 0xba0f01ac;
  0xba030103; 0xba040124; 0xba050165; 0xba060208; 0x9a0603e6; 0x4e183c29; 0x4e183c8b; 0x4e083c6d;
  0x4e083cce; 0x4e183c6f; 0x4e183cd0; 0x3dc2fbba; 0xab0d016b; 0xba0f01cd; 0x6ebc1f58; 0x9a1f020e;
  0xab09016f; 0xba0b01b0; 0x3dc2ffbb; 0xba0d01d1; 0x9a1f01d3; 0x6ebc1f79; 0xab090210; 0xba0b022b;
  0xba0d026d; 0x6efd37dc; 0x9a1f01ce; 0xa94ecff1; 0x4eff87bd; 0xa941d774; 0xeb130231; 0xda912631;
  0x3dc303ba; 0xda9f23f3; 0xeb1402b4; 0x6ebc1f54; 0xda942694; 0x9b147e35; 0x9bd47e31; 0x3dc307bb;
  0xda932273; 0xca130231; 0xca1302b4; 0x6ebc1f75; 0xb100067f; 0xba1401ef; 0x3dc30bba; 0xba110210;
  0xba13016b; 0xba1301ad; 0x6ebc1f56; 0x9a1301ce; 0xf94077f1; 0x3dc30fbb; 0xf9407ff3; 0xf9400f74;
  0xf9401775; 0x6ebc1f77; 0xeb130231; 0xda912631; 0x3dc313ba; 0xda9f23f3; 0xeb1402b4; 0xda942694;
  0x6ebc1f58; 0x9b147e35; 0x9bd47e31; 0x3dc317bb; 0xda932273; 0xca130231; 0xca1302b4; 0x6ebc1f79;
  0xb100067f; 0xba140210; 0x6efd37dc; 0xba11016b; 0xba1301ad; 0x9a1301ce; 0x4eff87bd; 0xa94f47e1;
  0xa9424f62; 0xeb110021; 0x3dc31bba; 0xda812421; 0xda9f23f1; 0x6ebc1f54; 0xeb020262; 0xda822442;
  0x9b027c33; 0x3dc31fbb; 0x9bc27c21; 0xda912222; 0x6ebc1f75; 0xca020021; 0xca020271; 0xb100045f;
  0x3dc323ba; 0xba11016b; 0xba0101a1; 0x6ebc1f56; 0x9a0201c2; 0xab09016d; 0xba0f002e; 0x3dc327bb;
  0xba100051; 0xba1f016b; 0x6ebc1f77; 0xba1f0021; 0x9a1f0042; 0xab0900e7; 0x3dc32bba; 0xba0f0149;
  0xba10018a; 0x6ebc1f58; 0xba0d0063; 0xba0e0084; 0xba1100a5; 0x3dc32fbb; 0xba0b0108; 0xba0100c1;
  0x9a0200c2; 0x6ebc1f79; 0xa9422fe6; 0xf9401bec; 0x6efd37dc; 0xd3607c6d; 0xd360fc6e; 0xaa0481ce;
  0x4eff87bd; 0xd360fc8f; 0xaa0581ef; 0x3dc333ba; 0xd360fcb0; 0xaa088210; 0xd360fd11; 0x6ebc1f54;
  0xaa018231; 0xd360fc33; 0x3dc337bb; 0xaa028273; 0xd360fc54; 0xab0300c6; 0x6ebc1f75; 0xba04016b;
  0xba05018c; 0x3dc33bba; 0xba0800e7; 0xba010129; 0xba02014a; 0x6ebc1f56; 0x9a1f03f5; 0xab0301c3;
  0x3dc33fbb; 0xba0401e4; 0xba050205; 0xba080228; 0x6ebc1f77; 0xba010261; 0xba020282; 0x3dc343ba;
  0x9a1f03f6; 0xab0d016b; 0xba030183; 0x6ebc1f58; 0xba0400e4; 0xba050125; 0xba080147; 0x3dc347bb;
  0xba0102a1; 0xba1f0042; 0x6ebc1f79; 0x9a1f02c8; 0xeb0d00c6; 0xfa0e0169; 0x6efd37dc; 0xfa0f0063;
  0xfa100084; 0x4eff87bd; 0xfa1100a5; 0xfa1300e7; 0xfa140021; 0x3dc34bba; 0xfa1f0042; 0xda1f0108;
  0x6ebc1f54; 0xd3607c2a; 0xd360fc2b; 0xaa02816b; 0x3dc34fbb; 0xd360fc4c; 0xaa08818c; 0x6ebc1f75;
  0xab0a004d; 0xba0b002e; 0xba0c0042; 0x3dc353ba; 0x9a1f010f; 0xcb080188; 0x6ebc1f56; 0xeb0a0021;
  0xfa0b01aa; 0xfa0801c8; 0x3dc357bb; 0xfa1f0042; 0xda1f01eb; 0xb2407fec; 0x6ebc1f77; 0xd280002d;
  0xeb0c002e; 0x3dc35bba; 0xba0c014c; 0xba0d010d; 0xba1f004f; 0x6ebc1f58; 0x9a1f0170; 0xab0100c1;
  0x3dc35fbb; 0xba0a012a; 0xba080068; 0xba020082; 0x6ebc1f79; 0xba0b00ab; 0x9a1f00f1; 0x6efd37dc;
  0xab0e00c6; 0xba0c0129; 0xba0d0063; 0x4eff87bd; 0xba0f0084; 0xba1000a5; 0x3dc363ba; 0xba1f00e7;
  0x9a8120c1; 0x9a8a2126; 0x6ebc1f54; 0x9a882063; 0x9a822082; 0x3dc367bb; 0x9a8b20a4; 0x9a9120e5;
  0xa9101be1; 0x6ebc1f75; 0xa9110be3; 0xa91217e4; 0xa94d13e3; 0x3dc36bba; 0xa94e1be5; 0xa94f23e7;
  0x6ebc1f56; 0xa94a2be9; 0xa94b33eb; 0xa94c3bed; 0x3dc36fbb; 0xeb0300c3; 0xfa0400e4; 0x6ebc1f77;
  0xfa050105; 0xda9f23e6; 0xca060063; 0x3dc373ba; 0xca060084; 0xca0600a5; 0x6ebc1f58; 0xeb060063;
  0xfa060084; 0xda0600a5; 0x3dc377bb; 0xeb0c0127; 0xfa0d0148; 0x6ebc1f79; 0xfa0e0169; 0xda9f23ea;
  0xca0a00e7; 0x6efd37dc; 0xca0a0108; 0xca0a0129; 0x4eff87bd; 0xeb0a00e7; 0xfa0a0108; 0xda0a0129;
  0x3dc37bba; 0xca0a00c6; 0x9b077c6a; 0x9b087c8b; 0x6ebc1f54; 0x9b097cac; 0x9bc77c6d; 0x3dc37fbb;
  0x3dc037e0; 0x9bc87c8e; 0x3dc02be1; 0x9bc97caf; 0x4e805822; 0xab0b01ab; 0x0ea12803; 0xba0c01cc;
  0x0ea12824; 0x9a1f01ed; 0x4ea00821; 0xab0a016e; 0x2ea4c065; 0xba0b018f; 0x2ea2c066; 0xba0c01b0;
  0x4e805807; 0x9a1f01b1; 0x4ea09c20; 0xab0a01ef; 0x6f00e5e1; 0xba0b020b; 0x6f6014a6; 0xba0c022c;
  0x2ea2c0e2; 0x9a1f01ad; 0x6ea02800; 0xeb040070; 0x4e211cc1; 0xda902610; 0x2ea480e1; 0xda9f23f1;
  0x4f605400; 0xeb070113; 0x6f6014c2; 0xda932673; 0x2ea48060; 0x9b137e14; 0x6f601422; 0x9bd37e10;
  0x3dc03be1; 0xda912231; 0x3dc02fe3; 0xca110210; 0x4e815864; 0xca110293; 0x0ea12825; 0xb100063f;
  0x0ea12866; 0xba1301ce; 0x4ea00863; 0xba1001ef; 0x2ea6c0a7; 0xba11016b; 0x2ea4c0b0; 0xba11018c;
  0x4e815831; 0x9a1101ad; 0x4ea19c61; 0xeb050063; 0x6f00e5e3; 0xda832463; 0x6f6014f0; 0xda9f23f0;
  0x2ea4c224; 0xeb070127; 0x6ea02821; 0xda8724e7; 0x4e231e03; 0x9b077c71; 0x2ea68223; 0x9bc77c63;
  0x4f605421; 0xda902207; 0x6f601604; 0xca070063; 0x2ea680a1; 0xca070230; 0x6f601464; 0xb10004ff;
  0x3dc03fe3; 0xba1001ef; 0x3dc033e5; 0xba030163; 0x4e8358a6; 0xba07018b; 0x0ea12867; 0x9a0701a7;
  0x0ea128b0; 0xeb050084; 0x4ea008a5; 0xda842484; 0x2eb0c0f1; 0xda9f23e5; 0x2ea6c0f2; 0xeb080128;
  0x4e835873; 0xda882508; 0x4ea39ca3; 0x9b087c89; 0x6f00e5e5; 0x9bc87c84; 0x6f601632; 0xda8520a5;
  0x2ea6c266; 0xca050084; 0x6ea02863; 0xca050128; 0x4e251e45; 0xb10004bf; 0x2eb08265; 0xba080063;
  0x4f605463; 0xba040164; 0x6f601646; 0x9a0500e5; 0x2eb080e3; 0x4e083c07; 0x6f6014a6; 0x4e083c48;
  0x4e183c09; 0x4e183c4b; 0x4e083c2c; 0x4e083c8d; 0xab090108; 0xba0c0169; 0x9a1f01ab; 0xab07010c;
  0xba08012d; 0xba090170; 0x9a1f0171; 0xab0701ad; 0xba080208; 0xba090229; 0x9a1f016b; 0xa94d47f0;
  0xa94a53f3; 0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10;
  0xda912231; 0xca110210; 0xca110293; 0xb100063f; 0xba13018c; 0xba1001ad; 0xba110108; 0xba110129;
  0x9a11016b; 0xf9406bf0; 0xf94073f1; 0xf94053f3; 0xf9405bf4; 0xeb110210; 0xda902610; 0xda9f23f1;
  0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210; 0xca110293; 0xb100063f;
  0xba1301ad; 0xba100108; 0xba110129; 0x9a11016b; 0xa94dc7f0; 0xa94ad3f3; 0xeb110210; 0xda902610;
  0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210; 0xca110293;
  0xb100063f; 0xba130108; 0xba100129; 0x9a11016b; 0xa90233e7; 0xf9001bed; 0xab0800e7; 0xba09018c;
  0xba0b01ad; 0xba1f0108; 0xba1f0129; 0xba1f016b; 0x9a1f03f0; 0xb10004df; 0xca06014a; 0xca0601ce;
  0xca0601ef; 0xca060063; 0xca060084; 0xca0600a5; 0xba0a00e7; 0xba0e018a; 0xba0f01ac; 0xba030103;
  0xba040124; 0xba050165; 0xba060208; 0x9a0603e6; 0x4e183c29; 0x4e183c8b; 0x4e083c6d; 0x4e083cce;
  0x4e183c6f; 0x4e183cd0; 0xab0d016b; 0xba0f01cd; 0x6ebc1f75; 0x9a1f020e; 0xab09016f; 0x3dc383ba;
  0xba0b01b0; 0xba0d01d1; 0x9a1f01d3; 0x6ebc1f56; 0xab090210; 0xba0b022b; 0x3dc387bb; 0xba0d026d;
  0x9a1f01ce; 0xa94ecff1; 0x6ebc1f77; 0xa94bd7f4; 0xeb130231; 0x3dc38bba; 0xda912631; 0xda9f23f3;
  0xeb1402b4; 0x6ebc1f58; 0xda942694; 0x9b147e35; 0x3dc38fbb; 0x9bd47e31; 0xda932273; 0xca130231;
  0x6ebc1f79; 0xca1302b4; 0xb100067f; 0xba1401ef; 0x6efd37dc; 0xba110210; 0xba13016b; 0x4eff87bd;
  0xba1301ad; 0x9a1301ce; 0xf94077f1; 0x3dc393ba; 0xf9407ff3; 0xf9405ff4; 0x6ebc1f54; 0xf94067f5;
  0xeb130231; 0xda912631; 0x3dc397bb; 0xda9f23f3; 0xeb1402b4; 0x6ebc1f75; 0xda942694; 0x9b147e35;
  0x9bd47e31; 0x3dc39bba; 0xda932273; 0xca130231; 0x6ebc1f56; 0xca1302b4; 0xb100067f; 0xba140210;
  0x3dc39fbb; 0xba11016b; 0xba1301ad; 0x6ebc1f77; 0x9a1301ce; 0xa94f47e1; 0xa94c4fe2; 0x3dc3a3ba;
  0xeb110021; 0xda812421; 0x6ebc1f58; 0xda9f23f1; 0xeb020262; 0xda822442; 0x3dc3a7bb; 0x9b027c33;
  0x9bc27c21; 0xda912222; 0x6ebc1f79; 0xca020021; 0xca020271; 0x6efd37dc; 0xb100045f; 0xba11016b;
  0xba0101a1; 0x4eff87bd; 0x9a0201c2; 0xab09016d; 0x3dc3abba; 0xba0f002e; 0xba100051; 0xba1f016b;
  0x6ebc1f54; 0xba1f0021; 0x9a1f0042; 0x3dc3afbb; 0xab0900e7; 0xba0f0149; 0xba10018a; 0x6ebc1f75;
  0xba0d0063; 0xba0e0084; 0x3dc3b3ba; 0xba1100a5; 0xba0b0108; 0xba0100c1; 0x6ebc1f56; 0x9a0200c2;
  0xa9422fe6; 0x3dc3b7bb; 0xf9401bec; 0xd3607c6d; 0xd360fc6e; 0x6ebc1f77; 0xaa0481ce; 0xd360fc8f;
  0xaa0581ef; 0x3dc3bbba; 0xd360fcb0; 0xaa088210; 0x6ebc1f58; 0xd360fd11; 0xaa018231; 0xd360fc33;
  0x3dc3bfbb; 0xaa028273; 0xd360fc54; 0x6ebc1f79; 0xab0300c6; 0xba04016b; 0xba05018c; 0x6efd37dc;
  0xba0800e7; 0xba010129; 0x4eff87bd; 0xba02014a; 0x9a1f03f5; 0xab0301c3; 0x3dc3c3ba; 0xba0401e4;
  0xba050205; 0x6ebc1f54; 0xba080228; 0xba010261; 0xba020282; 0x3dc3c7bb; 0x9a1f03f6; 0xab0d016b;
  0x6ebc1f75; 0xba030183; 0xba0400e4; 0xba050125; 0x3dc3cbba; 0xba080147; 0xba0102a1; 0xba1f0042;
  0x6ebc1f56; 0x9a1f02c8; 0xeb0d00c6; 0x3dc3cfbb; 0xfa0e0169; 0xfa0f0063; 0xfa100084; 0x6ebc1f77;
  0xfa1100a5; 0xfa1300e7; 0x3dc3d3ba; 0xfa140021; 0xfa1f0042; 0xda1f0108; 0x6ebc1f58; 0xd3607c2a;
  0xd360fc2b; 0x3dc3d7bb; 0xaa02816b; 0xd360fc4c; 0xaa08818c; 0x6ebc1f79; 0xab0a004d; 0xba0b002e;
  0x6efd37dc; 0xba0c0042; 0x9a1f010f; 0xcb080188; 0x4eff87bd; 0xeb0a0021; 0xfa0b01aa; 0x3dc3dbba;
  0xfa0801c8; 0xfa1f0042; 0xda1f01eb; 0x6ebc1f54; 0xb2407fec; 0xd280002d; 0xeb0c002e; 0x3dc3dfbb;
  0xba0c014c; 0xba0d010d; 0x6ebc1f75; 0xba1f004f; 0x9a1f0170; 0xab0100c1; 0x3dc3e3ba; 0xba0a012a;
  0xba080068; 0x6ebc1f56; 0xba020082; 0xba0b00ab; 0x9a1f00f1; 0x3dc3e7bb; 0xab0e00c6; 0xba0c0129;
  0x6ebc1f77; 0xba0d0063; 0xba0f0084; 0xba1000a5; 0x3dc3ebba; 0xba1f00e7; 0x9a8120c1; 0x6ebc1f58;
  0x9a8a2126; 0x9a882063; 0x9a822082; 0x3dc3efbb; 0x9a8b20a4; 0x9a9120e5; 0x6ebc1f79; 0xa90a1be1;
  0xa90b0be3; 0xa90c17e4; 0x6efd37dc; 0xa9441be5; 0xa9500fe4; 0xeb0400a5; 0x4eff87bd; 0xfa0300c6;
  0xa94523e7; 0x3dc3f3ba; 0xa9510fe4; 0xfa0400e7; 0xfa030108; 0x6ebc1f54; 0xa9462be9; 0xa9520fe4;
  0x3dc3f7bb; 0xfa040129; 0xfa03014a; 0xda9f23e3; 0x6ebc1f75; 0xb2407fe4; 0x8a030084; 0x3dc3fbba;
  0xab0400a5; 0xca030084; 0xba0400c6; 0x6ebc1f56; 0x92800024; 0x8a030084; 0x3dc3ffbb; 0xba0400e7;
  0xba030108; 0xba030129; 0x6ebc1f77; 0x9a03014a; 0xa9041be5; 0x3dc403ba; 0xa90523e7; 0xa9062be9;
  0xa94a1be5; 0x6ebc1f58; 0xa9500fe4; 0xeb0400a5; 0xfa0300c6; 0x3dc407bb; 0xa94b23e7; 0xa9510fe4;
  0x6ebc1f79; 0xfa0400e7; 0xfa030108; 0xa94c2be9; 0x6efd37dc; 0xa9520fe4; 0xfa040129; 0x4eff87bd;
  0xfa03014a; 0xda9f23e3; 0xb2407fe4; 0x3dc40bba; 0x8a030084; 0xab0400a5; 0x6ebc1f54; 0xca030084;
  0xba0400c6; 0x92800024; 0x3dc40fbb; 0x8a030084; 0xba0400e7; 0x6ebc1f75; 0xba030108; 0xba030129;
  0x9a03014a; 0x3dc413ba; 0xa90d1be5; 0xa90e23e7; 0x6ebc1f56; 0xa90f2be9; 0xa95313e3; 0xa9541be5;
  0x3dc417bb; 0xa95523e7; 0xa9462b69; 0x6ebc1f77; 0xa947336b; 0xa9483b6d; 0xeb0300c3; 0x3dc41bba;
  0xfa0400e4; 0xfa050105; 0xda9f23e6; 0x6ebc1f58; 0xca060063; 0xca060084; 0x3dc41fbb; 0xca0600a5;
  0xeb060063; 0xfa060084; 0x6ebc1f79; 0xda0600a5; 0xeb0c0127; 0x6efd37dc; 0xfa0d0148; 0xfa0e0169;
  0xda9f23ea; 0x4eff87bd; 0xca0a00e7; 0xca0a0108; 0x3dc423ba; 0xca0a0129; 0xeb0a00e7; 0xfa0a0108;
  0x6ebc1f54; 0xda0a0129; 0xca0a00c6; 0x3dc427bb; 0x9b077c6a; 0x9b087c8b; 0x9b097cac; 0x6ebc1f75;
  0x9bc77c6d; 0x3dc04fe0; 0x9bc87c8e; 0x3dc01b61; 0x9bc97caf; 0x4e805822; 0xab0b01ab; 0x0ea12803;
  0xba0c01cc; 0x0ea12824; 0x9a1f01ed; 0x4ea00821; 0xab0a016e; 0x2ea4c065; 0xba0b018f; 0x2ea2c066;
  0xba0c01b0; 0x4e805807; 0x9a1f01b1; 0x4ea09c20; 0xab0a01ef; 0x6f00e5e1; 0xba0b020b; 0x6f6014a6;
  0xba0c022c; 0x2ea2c0e2; 0x9a1f01ad; 0x6ea02800; 0xeb040070; 0x4e211cc1; 0xda902610; 0x2ea480e1;
  0xda9f23f1; 0x4f605400; 0xeb070113; 0x6f6014c2; 0xda932673; 0x2ea48060; 0x9b137e14; 0x6f601422;
  0x9bd37e10; 0x3dc053e1; 0xda912231; 0x3dc01f63; 0xca110210; 0x4e815864; 0xca110293; 0x0ea12825;
  0xb100063f; 0x0ea12866; 0xba1301ce; 0x4ea00863; 0xba1001ef; 0x2ea6c0a7; 0xba11016b; 0x2ea4c0b0;
  0xba11018c; 0x4e815831; 0x9a1101ad; 0x4ea19c61; 0xeb050063; 0x6f00e5e3; 0xda832463; 0x6f6014f0;
  0xda9f23f0; 0x2ea4c224; 0xeb070127; 0x6ea02821; 0xda8724e7; 0x4e231e03; 0x9b077c71; 0x2ea68223;
  0x9bc77c63; 0x4f605421; 0xda902207; 0x6f601604; 0xca070063; 0x2ea680a1; 0xca070230; 0x6f601464;
  0xb10004ff; 0x3dc057e3; 0xba1001ef; 0x3dc02365; 0xba030163; 0x4e8358a6; 0xba07018b; 0x0ea12867;
  0x9a0701a7; 0x0ea128b0; 0xeb050084; 0x4ea008a5; 0xda842484; 0x2eb0c0f1; 0xda9f23e5; 0x2ea6c0f2;
  0xeb080128; 0x4e835873; 0xda882508; 0x4ea39ca3; 0x9b087c89; 0x6f00e5e5; 0x9bc87c84; 0x6f601632;
  0xda8520a5; 0x2ea6c266; 0xca050084; 0x6ea02863; 0xca050128; 0x4e251e45; 0xb10004bf; 0x2eb08265;
  0xba080063; 0x4f605463; 0xba040164; 0x6f601646; 0x9a0500e5; 0x2eb080e3; 0x4e083c07; 0x6f6014a6;
  0x4e083c48; 0x4e183c09; 0x4e183c4b; 0x4e083c2c; 0x4e083c8d; 0xab090108; 0xba0c0169; 0x9a1f01ab;
  0xab07010c; 0xba08012d; 0xba090170; 0x9a1f0171; 0xab0701ad; 0xba080208; 0xba090229; 0x9a1f016b;
  0xa95347f0; 0xa9465373; 0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14;
  0x9bd37e10; 0xda912231; 0xca110210; 0xca110293; 0xb100063f; 0xba13018c; 0xba1001ad; 0xba110108;
  0xba110129; 0x9a11016b; 0xf9409bf0; 0xf940a3f1; 0xf9403373; 0xf9403b74; 0xeb110210; 0xda902610;
  0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210; 0xca110293;
  0xb100063f; 0xba1301ad; 0xba100108; 0xba110129; 0x9a11016b; 0xa953c7f0; 0xa946d373; 0xeb110210;
  0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210;
  0xca110293; 0xb100063f; 0xba130108; 0xba100129; 0x9a11016b; 0xa90233e7; 0xf9001bed; 0xab0800e7;
  0xba09018c; 0xba0b01ad; 0xba1f0108; 0xba1f0129; 0xba1f016b; 0x9a1f03f0; 0xb10004df; 0xca06014a;
  0xca0601ce; 0xca0601ef; 0xca060063; 0xca060084; 0xca0600a5; 0xba0a00e7; 0xba0e018a; 0xba0f01ac;
  0xba030103; 0xba040124; 0xba050165; 0xba060208; 0x9a0603e6; 0x4e183c29; 0x4e183c8b; 0x4e083c6d;
  0x4e083cce; 0x4e183c6f; 0x4e183cd0; 0x3dc42bba; 0xab0d016b; 0xba0f01cd; 0x9a1f020e; 0x6ebc1f56;
  0xab09016f; 0xba0b01b0; 0xba0d01d1; 0x3dc42fbb; 0x9a1f01d3; 0xab090210; 0x6ebc1f77; 0xba0b022b;
  0xba0d026d; 0x9a1f01ce; 0x3dc433ba; 0xa954cff1; 0xa947d774; 0x6ebc1f58; 0xeb130231; 0xda912631;
  0xda9f23f3; 0x3dc437bb; 0xeb1402b4; 0xda942694; 0x6ebc1f79; 0x9b147e35; 0x9bd47e31; 0xda932273;
  0x6efd37dc; 0xca130231; 0xca1302b4; 0x4eff87bd; 0xb100067f; 0xba1401ef; 0xba110210; 0x3dc43bba;
  0xba13016b; 0xba1301ad; 0x6ebc1f54; 0x9a1301ce; 0xf940a7f1; 0xf940aff3; 0x3dc43fbb; 0xf9403f74;
  0xf9404775; 0xeb130231; 0x6ebc1f75; 0xda912631; 0xda9f23f3; 0x3dc443ba; 0xeb1402b4; 0xda942694;
  0x9b147e35; 0x6ebc1f56; 0x9bd47e31; 0xda932273; 0x3dc447bb; 0xca130231; 0xca1302b4; 0xb100067f;
  0x6ebc1f77; 0xba140210; 0xba11016b; 0x3dc44bba; 0xba1301ad; 0x9a1301ce; 0xa95547e1; 0x6ebc1f58;
  0xa9484f62; 0xeb110021; 0x3dc44fbb; 0xda812421; 0xda9f23f1; 0xeb020262; 0x6ebc1f79; 0xda822442;
  0x9b027c33; 0x6efd37dc; 0x9bc27c21; 0xda912222; 0xca020021; 0x4eff87bd; 0xca020271; 0xb100045f;
  0xba11016b; 0x3dc453ba; 0xba0101a1; 0x9a0201c2; 0x6ebc1f54; 0xab09016d; 0xba0f002e; 0xba100051;
  0x3dc457bb; 0xba1f016b; 0xba1f0021; 0x6ebc1f75; 0x9a1f0042; 0xab0900e7; 0xba0f0149; 0x3dc45bba;
  0xba10018a; 0xba0d0063; 0x6ebc1f56; 0xba0e0084; 0xba1100a5; 0xba0b0108; 0x3dc45fbb; 0xba0100c1;
  0x9a0200c2; 0x6ebc1f77; 0xa9422fe6; 0xf9401bec; 0xd3607c6d; 0x3dc463ba; 0xd360fc6e; 0xaa0481ce;
  0x6ebc1f58; 0xd360fc8f; 0xaa0581ef; 0xd360fcb0; 0x3dc467bb; 0xaa088210; 0xd360fd11; 0xaa018231;
  0x6ebc1f79; 0xd360fc33; 0xaa028273; 0x6efd37dc; 0xd360fc54; 0xab0300c6; 0xba04016b; 0x4eff87bd;
  0xba05018c; 0xba0800e7; 0x3dc46bba; 0xba010129; 0xba02014a; 0x9a1f03f5; 0x6ebc1f54; 0xab0301c3;
  0xba0401e4; 0x3dc46fbb; 0xba050205; 0xba080228; 0xba010261; 0x6ebc1f75; 0xba020282; 0x9a1f03f6;
  0x3dc473ba; 0xab0d016b; 0xba030183; 0xba0400e4; 0x6ebc1f56; 0xba050125; 0xba080147; 0x3dc477bb;
  0xba0102a1; 0xba1f0042; 0x9a1f02c8; 0x6ebc1f77; 0xeb0d00c6; 0xfa0e0169; 0x3dc47bba; 0xfa0f0063;
  0xfa100084; 0xfa1100a5; 0x6ebc1f58; 0xfa1300e7; 0xfa140021; 0xfa1f0042; 0x3dc47fbb; 0xda1f0108;
  0xd3607c2a; 0x6ebc1f79; 0xd360fc2b; 0xaa02816b; 0xd360fc4c; 0x6efd37dc; 0xaa08818c; 0xab0a004d;
  0x4eff87bd; 0xba0b002e; 0xba0c0042; 0x9a1f010f; 0x3dc483ba; 0xcb080188; 0xeb0a0021; 0x6ebc1f54;
  0xfa0b01aa; 0xfa0801c8; 0xfa1f0042; 0x3dc487bb; 0xda1f01eb; 0xb2407fec; 0x6ebc1f75; 0xd280002d;
  0xeb0c002e; 0xba0c014c; 0x3dc48bba; 0xba0d010d; 0xba1f004f; 0x6ebc1f56; 0x9a1f0170; 0xab0100c1;
  0xba0a012a; 0x3dc48fbb; 0xba080068; 0xba020082; 0xba0b00ab; 0x6ebc1f77; 0x9a1f00f1; 0xab0e00c6;
  0x3dc493ba; 0xba0c0129; 0xba0d0063; 0xba0f0084; 0x6ebc1f58; 0xba1000a5; 0xba1f00e7; 0x3dc497bb;
  0x9a8120c1; 0x9a8a2126; 0x9a882063; 0x6ebc1f79; 0x9a822082; 0x9a8b20a4; 0x6efd37dc; 0x9a9120e5;
  0xa9131be1; 0xa9140be3; 0x4eff87bd; 0xa91517e4; 0xa9441be5; 0x3dc49bba; 0xa94a0fe4; 0xeb0400a5;
  0xfa0300c6; 0x6ebc1f54; 0xa94523e7; 0xa94b0fe4; 0x3dc49fbb; 0xfa0400e7; 0xfa030108; 0xa9462be9;
  0x6ebc1f75; 0xa94c0fe4; 0xfa040129; 0xfa03014a; 0x3dc4a3ba; 0xda9f23e3; 0xb2407fe4; 0x6ebc1f56;
  0x8a030084; 0xab0400a5; 0xca030084; 0x3dc4a7bb; 0xba0400c6; 0x92800024; 0x6ebc1f77; 0x8a030084;
  0xba0400e7; 0xba030108; 0x3dc4abba; 0xba030129; 0x9a03014a; 0x6ebc1f58; 0xa9041be5; 0xa90523e7;
  0xa9062be9; 0x3dc4afbb; 0xa9501be5; 0xa9440fe4; 0x6ebc1f79; 0xeb0400a5; 0xfa0300c6; 0xa95123e7;
  0x6efd37dc; 0xa9450fe4; 0xfa0400e7; 0x4eff87bd; 0xfa030108; 0xa9522be9; 0xa9460fe4; 0x3dc4b3ba;
  0xfa040129; 0xfa03014a; 0xda9f23e3; 0x6ebc1f54; 0xb2407fe4; 0x8a030084; 0x3dc4b7bb; 0xab0400a5;
  0xca030084; 0xba0400c6; 0x6ebc1f75; 0x92800024; 0x8a030084; 0x3dc4bbba; 0xba0400e7; 0xba030108;
  0xba030129; 0x6ebc1f56; 0x9a03014a; 0xa9101be5; 0x3dc4bfbb; 0xa91123e7; 0xa9122be9; 0xa94d13e3;
  0x6ebc1f77; 0xa94e1be5; 0xa94f23e7; 0x3dc4c3ba; 0xa9432b69; 0xa944336b; 0xa9453b6d; 0x6ebc1f58;
  0xeb0300c3; 0xfa0400e4; 0x3dc4c7bb; 0xfa050105; 0xda9f23e6; 0xca060063; 0x6ebc1f79; 0xca060084;
  0xca0600a5; 0xeb060063; 0x6efd37dc; 0xfa060084; 0xda0600a5; 0x4eff87bd; 0xeb0c0127; 0xfa0d0148;
  0xfa0e0169; 0x3dc4cbba; 0xda9f23ea; 0xca0a00e7; 0x6ebc1f54; 0xca0a0108; 0xca0a0129; 0xeb0a00e7;
  0x3dc4cfbb; 0xfa0a0108; 0xda0a0129; 0x6ebc1f75; 0xca0a00c6; 0x9b077c6a; 0x9b087c8b; 0x3dc4d3ba;
  0x9b097cac; 0x9bc77c6d; 0x6ebc1f56; 0x3dc037e0; 0x9bc87c8e; 0x3dc00f61; 0x9bc97caf; 0x4e805822;
  0xab0b01ab; 0x0ea12803; 0xba0c01cc; 0x0ea12824; 0x9a1f01ed; 0x4ea00821; 0xab0a016e; 0x2ea4c065;
  0xba0b018f; 0x2ea2c066; 0xba0c01b0; 0x4e805807; 0x9a1f01b1; 0x4ea09c20; 0xab0a01ef; 0x6f00e5e1;
  0xba0b020b; 0x6f6014a6; 0xba0c022c; 0x2ea2c0e2; 0x9a1f01ad; 0x6ea02800; 0xeb040070; 0x4e211cc1;
  0xda902610; 0x2ea480e1; 0xda9f23f1; 0x4f605400; 0xeb070113; 0x6f6014c2; 0xda932673; 0x2ea48060;
  0x9b137e14; 0x6f601422; 0x9bd37e10; 0x3dc03be1; 0xda912231; 0x3dc01363; 0xca110210; 0x4e815864;
  0xca110293; 0x0ea12825; 0xb100063f; 0x0ea12866; 0xba1301ce; 0x4ea00863; 0xba1001ef; 0x2ea6c0a7;
  0xba11016b; 0x2ea4c0b0; 0xba11018c; 0x4e815831; 0x9a1101ad; 0x4ea19c61; 0xeb050063; 0x6f00e5e3;
  0xda832463; 0x6f6014f0; 0xda9f23f0; 0x2ea4c224; 0xeb070127; 0x6ea02821; 0xda8724e7; 0x4e231e03;
  0x9b077c71; 0x2ea68223; 0x9bc77c63; 0x4f605421; 0xda902207; 0x6f601604; 0xca070063; 0x2ea680a1;
  0xca070230; 0x6f601464; 0xb10004ff; 0x3dc03fe3; 0xba1001ef; 0x3dc01765; 0xba030163; 0x4e8358a6;
  0xba07018b; 0x0ea12867; 0x9a0701a7; 0x0ea128b0; 0xeb050084; 0x4ea008a5; 0xda842484; 0x2eb0c0f1;
  0xda9f23e5; 0x2ea6c0f2; 0xeb080128; 0x4e835873; 0xda882508; 0x4ea39ca3; 0x9b087c89; 0x6f00e5e5;
  0x9bc87c84; 0x6f601632; 0xda8520a5; 0x2ea6c266; 0xca050084; 0x6ea02863; 0xca050128; 0x4e251e45;
  0xb10004bf; 0x2eb08265; 0xba080063; 0x4f605463; 0xba040164; 0x6f601646; 0x9a0500e5; 0x2eb080e3;
  0x4e083c07; 0x6f6014a6; 0x4e083c48; 0x4e183c09; 0x4e183c4b; 0x4e083c2c; 0x4e083c8d; 0xab090108;
  0xba0c0169; 0x9a1f01ab; 0xab07010c; 0xba08012d; 0xba090170; 0x9a1f0171; 0xab0701ad; 0xba080208;
  0xba090229; 0x9a1f016b; 0xa94d47f0; 0xa9435373; 0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293;
  0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210; 0xca110293; 0xb100063f; 0xba13018c;
  0xba1001ad; 0xba110108; 0xba110129; 0x9a11016b; 0xf9406bf0; 0xf94073f1; 0xf9401b73; 0xf9402374;
  0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231;
  0xca110210; 0xca110293; 0xb100063f; 0xba1301ad; 0xba100108; 0xba110129; 0x9a11016b; 0xa94dc7f0;
  0xa943d373; 0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10;
  0xda912231; 0xca110210; 0xca110293; 0xb100063f; 0xba130108; 0xba100129; 0x9a11016b; 0xa90233e7;
  0xf9001bed; 0xab0800e7; 0xba09018c; 0xba0b01ad; 0xba1f0108; 0xba1f0129; 0xba1f016b; 0x9a1f03f0;
  0xb10004df; 0xca06014a; 0xca0601ce; 0xca0601ef; 0xca060063; 0xca060084; 0xca0600a5; 0xba0a00e7;
  0xba0e018a; 0xba0f01ac; 0xba030103; 0xba040124; 0xba050165; 0xba060208; 0x9a0603e6; 0x4e183c29;
  0x4e183c8b; 0x4e083c6d; 0x4e083cce; 0x4e183c6f; 0x4e183cd0; 0xab0d016b; 0xba0f01cd; 0x3dc4d7bb;
  0x9a1f020e; 0xab09016f; 0x6ebc1f77; 0xba0b01b0; 0xba0d01d1; 0x9a1f01d3; 0x3dc4dbba; 0xab090210;
  0xba0b022b; 0x6ebc1f58; 0xba0d026d; 0x9a1f01ce; 0xa94ecff1; 0x3dc4dfbb; 0xa944d774; 0xeb130231;
  0xda912631; 0x6ebc1f79; 0xda9f23f3; 0xeb1402b4; 0x6efd37dc; 0xda942694; 0x9b147e35; 0x9bd47e31;
  0x4eff87bd; 0xda932273; 0xca130231; 0x3dc4e3ba; 0xca1302b4; 0xb100067f; 0xba1401ef; 0x6ebc1f54;
  0xba110210; 0xba13016b; 0x3dc4e7bb; 0xba1301ad; 0x9a1301ce; 0xf94077f1; 0x6ebc1f75; 0xf9407ff3;
  0xf9402774; 0x3dc4ebba; 0xf9402f75; 0xeb130231; 0xda912631; 0x6ebc1f56; 0xda9f23f3; 0xeb1402b4;
  0x3dc4efbb; 0xda942694; 0x9b147e35; 0x9bd47e31; 0x6ebc1f77; 0xda932273; 0xca130231; 0xca1302b4;
  0x3dc4f3ba; 0xb100067f; 0xba140210; 0x6ebc1f58; 0xba11016b; 0xba1301ad; 0x9a1301ce; 0x3dc4f7bb;
  0xa94f47e1; 0xa9454f62; 0x6ebc1f79; 0xeb110021; 0xda812421; 0xda9f23f1; 0x6efd37dc; 0xeb020262;
  0xda822442; 0x4eff87bd; 0x9b027c33; 0x9bc27c21; 0xda912222; 0x3dc4fbba; 0xca020021; 0xca020271;
  0x6ebc1f54; 0xb100045f; 0xba11016b; 0xba0101a1; 0x3dc4ffbb; 0x9a0201c2; 0xab09016d; 0x6ebc1f75;
  0xba0f002e; 0xba100051; 0xba1f016b; 0x3dc503ba; 0xba1f0021; 0x9a1f0042; 0xab0900e7; 0x6ebc1f56;
  0xba0f0149; 0xba10018a; 0x3dc507bb; 0xba0d0063; 0xba0e0084; 0xba1100a5; 0x6ebc1f77; 0xba0b0108;
  0xba0100c1; 0x3dc50bba; 0x9a0200c2; 0xa9422fe6; 0xf9401bec; 0x6ebc1f58; 0xd3607c6d; 0xd360fc6e;
  0x3dc50fbb; 0xaa0481ce; 0xd360fc8f; 0xaa0581ef; 0x6ebc1f79; 0xd360fcb0; 0xaa088210; 0x6efd37dc;
  0xd360fd11; 0xaa018231; 0xd360fc33; 0x4eff87bd; 0xaa028273; 0xd360fc54; 0x3dc513ba; 0xab0300c6;
  0xba04016b; 0xba05018c; 0x6ebc1f54; 0xba0800e7; 0xba010129; 0xba02014a; 0x3dc517bb; 0x9a1f03f5;
  0xab0301c3; 0x6ebc1f75; 0xba0401e4; 0xba050205; 0xba080228; 0x3dc51bba; 0xba010261; 0xba020282;
  0x6ebc1f56; 0x9a1f03f6; 0xab0d016b; 0xba030183; 0x3dc51fbb; 0xba0400e4; 0xba050125; 0x6ebc1f77;
  0xba080147; 0xba0102a1; 0xba1f0042; 0x3dc523ba; 0x9a1f02c8; 0xeb0d00c6; 0x6ebc1f58; 0xfa0e0169;
  0xfa0f0063; 0xfa100084; 0x3dc527bb; 0xfa1100a5; 0xfa1300e7; 0x6ebc1f79; 0xfa140021; 0xfa1f0042;
  0xda1f0108; 0x6efd37dc; 0xd3607c2a; 0xd360fc2b; 0xaa02816b; 0x4eff87bd; 0xd360fc4c; 0xaa08818c;
  0x3dc52bba; 0xab0a004d; 0xba0b002e; 0xba0c0042; 0x6ebc1f54; 0x9a1f010f; 0xcb080188; 0x3dc52fbb;
  0xeb0a0021; 0xfa0b01aa; 0xfa0801c8; 0x6ebc1f75; 0xfa1f0042; 0xda1f01eb; 0x3dc533ba; 0xb2407fec;
  0xd280002d; 0xeb0c002e; 0x6ebc1f56; 0xba0c014c; 0xba0d010d; 0x3dc537bb; 0xba1f004f; 0x9a1f0170;
  0xab0100c1; 0x6ebc1f77; 0xba0a012a; 0xba080068; 0x3dc53bba; 0xba020082; 0xba0b00ab; 0x9a1f00f1;
  0x6ebc1f58; 0xab0e00c6; 0xba0c0129; 0x3dc53fbb; 0xba0d0063; 0xba0f0084; 0xba1000a5; 0x6ebc1f79;
  0xba1f00e7; 0x9a8120c1; 0x9a8a2126; 0x6efd37dc; 0x9a882063; 0x9a822082; 0x4eff87bd; 0x9a8b20a4;
  0x9a9120e5; 0xa90d1be1; 0x3dc543ba; 0xa90e0be3; 0xa90f17e4; 0x6ebc1f54; 0xa94713e3; 0xa9481be5;
  0xa94923e7; 0x3dc547bb; 0xa9502be9; 0xa95133eb; 0x6ebc1f75; 0xa9523bed; 0xeb0300c3; 0xfa0400e4;
  0x3dc54bba; 0xfa050105; 0xda9f23e6; 0x6ebc1f56; 0xca060063; 0xca060084; 0xca0600a5; 0x3dc54fbb;
  0xeb060063; 0xfa060084; 0x6ebc1f77; 0xda0600a5; 0xeb0c0127; 0xfa0d0148; 0x3dc553ba; 0xfa0e0169;
  0xda9f23ea; 0xca0a00e7; 0x6ebc1f58; 0xca0a0108; 0xca0a0129; 0x3dc557bb; 0xeb0a00e7; 0xfa0a0108;
  0xda0a0129; 0x6ebc1f79; 0xca0a00c6; 0x9b077c6a; 0x6efd37dc; 0x9b087c8b; 0x9b097cac; 0x9bc77c6d;
  0x4eff87bd; 0x3dc01fe0; 0x9bc87c8e; 0x3dc043e1; 0x9bc97caf; 0x4e805822; 0xab0b01ab; 0x0ea12803;
  0xba0c01cc; 0x0ea12824; 0x9a1f01ed; 0x4ea00821; 0xab0a016e; 0x2ea4c065; 0xba0b018f; 0x2ea2c066;
  0xba0c01b0; 0x4e805807; 0x9a1f01b1; 0x4ea09c20; 0xab0a01ef; 0x6f00e5e1; 0xba0b020b; 0x6f6014a6;
  0xba0c022c; 0x2ea2c0e2; 0x9a1f01ad; 0x6ea02800; 0xeb040070; 0x4e211cc1; 0xda902610; 0x2ea480e1;
  0xda9f23f1; 0x4f605400; 0xeb070113; 0x6f6014c2; 0xda932673; 0x2ea48060; 0x9b137e14; 0x6f601422;
  0x9bd37e10; 0x3dc023e1; 0xda912231; 0x3dc047e3; 0xca110210; 0x4e815864; 0xca110293; 0x0ea12825;
  0xb100063f; 0x0ea12866; 0xba1301ce; 0x4ea00863; 0xba1001ef; 0x2ea6c0a7; 0xba11016b; 0x2ea4c0b0;
  0xba11018c; 0x4e815831; 0x9a1101ad; 0x4ea19c61; 0xeb050063; 0x6f00e5e3; 0xda832463; 0x6f6014f0;
  0xda9f23f0; 0x2ea4c224; 0xeb070127; 0x6ea02821; 0xda8724e7; 0x4e231e03; 0x9b077c71; 0x2ea68223;
  0x9bc77c63; 0x4f605421; 0xda902207; 0x6f601604; 0xca070063; 0x2ea680a1; 0xca070230; 0x6f601464;
  0xb10004ff; 0x3dc027e3; 0xba1001ef; 0x3dc04be5; 0xba030163; 0x4e8358a6; 0xba07018b; 0x0ea12867;
  0x9a0701a7; 0x0ea128b0; 0xeb050084; 0x4ea008a5; 0xda842484; 0x2eb0c0f1; 0xda9f23e5; 0x2ea6c0f2;
  0xeb080128; 0x4e835873; 0xda882508; 0x4ea39ca3; 0x9b087c89; 0x6f00e5e5; 0x9bc87c84; 0x6f601632;
  0xda8520a5; 0x2ea6c266; 0xca050084; 0x6ea02863; 0xca050128; 0x4e251e45; 0xb10004bf; 0x2eb08265;
  0xba080063; 0x4f605463; 0xba040164; 0x6f601646; 0x9a0500e5; 0x2eb080e3; 0x4e083c07; 0x6f6014a6;
  0x4e083c48; 0x4e183c09; 0x4e183c4b; 0x4e083c2c; 0x4e083c8d; 0xab090108; 0xba0c0169; 0x9a1f01ab;
  0xab07010c; 0xba08012d; 0xba090170; 0x9a1f0171; 0xab0701ad; 0xba080208; 0xba090229; 0x9a1f016b;
  0xa94747f0; 0xa95053f3; 0xeb110210; 0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14;
  0x9bd37e10; 0xda912231; 0xca110210; 0xca110293; 0xb100063f; 0xba13018c; 0xba1001ad; 0xba110108;
  0xba110129; 0x9a11016b; 0xf9403bf0; 0xf94043f1; 0xf94083f3; 0xf9408bf4; 0xeb110210; 0xda902610;
  0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210; 0xca110293;
  0xb100063f; 0xba1301ad; 0xba100108; 0xba110129; 0x9a11016b; 0xa947c7f0; 0xa950d3f3; 0xeb110210;
  0xda902610; 0xda9f23f1; 0xeb130293; 0xda932673; 0x9b137e14; 0x9bd37e10; 0xda912231; 0xca110210;
  0xca110293; 0xb100063f; 0xba130108; 0xba100129; 0x9a11016b; 0xa90233e7; 0xf9001bed; 0xab0800e7;
  0xba09018c; 0xba0b01ad; 0xba1f0108; 0xba1f0129; 0xba1f016b; 0x9a1f03f0; 0xb10004df; 0xca06014a;
  0xca0601ce; 0xca0601ef; 0xca060063; 0xca060084; 0xca0600a5; 0xba0a00e7; 0xba0e018a; 0xba0f01ac;
  0xba030103; 0xba040124; 0xba050165; 0xba060208; 0x9a0603e6; 0x4e183c29; 0x4e183c8b; 0x4e083c6d;
  0x4e083cce; 0x4e183c6f; 0x4e183cd0; 0xab0d016b; 0x3dc55bba; 0xba0f01cd; 0x9a1f020e; 0xab09016f;
  0x6ebc1f54; 0xba0b01b0; 0xba0d01d1; 0x3dc55fbb; 0x9a1f01d3; 0xab090210; 0xba0b022b; 0x6ebc1f75;
  0xba0d026d; 0x9a1f01ce; 0x3dc563ba; 0xa948cff1; 0xa951d7f4; 0xeb130231; 0x6ebc1f56; 0xda912631;
  0xda9f23f3; 0xeb1402b4; 0x3dc567bb; 0xda942694; 0x9b147e35; 0x6ebc1f77; 0x9bd47e31; 0xda932273;
  0xca130231; 0x3dc56bba; 0xca1302b4; 0xb100067f; 0x6ebc1f58; 0xba1401ef; 0xba110210; 0xba13016b;
  0x3dc56fbb; 0xba1301ad; 0x9a1301ce; 0x6ebc1f79; 0xf94047f1; 0xf9404ff3; 0xf9408ff4; 0x6efd37dc;
  0xf94097f5; 0xeb130231; 0x4eff87bd; 0xda912631; 0xda9f23f3; 0xeb1402b4; 0x3dc573ba; 0xda942694;
  0x9b147e35; 0x6ebc1f54; 0x9bd47e31; 0xda932273; 0xca130231; 0x3dc577bb; 0xca1302b4; 0xb100067f;
  0xba140210; 0x6ebc1f75; 0xba11016b; 0xba1301ad; 0x3dc57bba; 0x9a1301ce; 0xa94947e1; 0xa9524fe2;
  0x6ebc1f56; 0xeb110021; 0xda812421; 0x3dc57fbb; 0xda9f23f1; 0xeb020262; 0xda822442; 0x6ebc1f77;
  0x9b027c33; 0x9bc27c21; 0x3dc583ba; 0xda912222; 0xca020021; 0xca020271; 0x6ebc1f58; 0xb100045f;
  0xba11016b; 0x3dc587bb; 0xba0101a1; 0x9a0201c2; 0xab09016d; 0x6ebc1f79; 0xba0f002e; 0xba100051;
  0x6efd37dc; 0xba1f016b; 0xba1f0021; 0x9a1f0042; 0x4eff87bd; 0xab0900e7; 0xba0f0149; 0xba10018a;
  0x3dc58bba; 0xba0d0063; 0xba0e0084; 0x6ebc1f54; 0xba1100a5; 0xba0b0108; 0xba0100c1; 0x3dc58fbb;
  0x9a0200c2; 0xa9422fe6; 0x6ebc1f75; 0xf9401bec; 0xd3607c6d; 0xd360fc6e; 0x3dc593ba; 0xaa0481ce;
  0xd360fc8f; 0x6ebc1f56; 0xaa0581ef; 0xd360fcb0; 0xaa088210; 0x3dc597bb; 0xd360fd11; 0xaa018231;
  0x6ebc1f77; 0xd360fc33; 0xaa028273; 0xd360fc54; 0x3dc59bba; 0xab0300c6; 0xba04016b; 0x6ebc1f58;
  0xba05018c; 0xba0800e7; 0xba010129; 0x3dc59fbb; 0xba02014a; 0x9a1f03f5; 0x6ebc1f79; 0xab0301c3;
  0xba0401e4; 0xba050205; 0x6efd37dc; 0xba080228; 0xba010261; 0xba020282; 0x4eff87bd; 0x9a1f03f6;
  0xab0d016b; 0x3dc5a3ba; 0xba030183; 0xba0400e4; 0xba050125; 0x6ebc1f54; 0xba080147; 0xba0102a1;
  0x3dc5a7bb; 0xba1f0042; 0x9a1f02c8; 0xeb0d00c6; 0x6ebc1f75; 0xfa0e0169; 0xfa0f0063; 0x3dc5abba;
  0xfa100084; 0xfa1100a5; 0xfa1300e7; 0x6ebc1f56; 0xfa140021; 0xfa1f0042; 0x3dc5afbb; 0xda1f0108;
  0xd3607c2a; 0xd360fc2b; 0x6ebc1f77; 0xaa02816b; 0xd360fc4c; 0x3dc5b3ba; 0xaa08818c; 0xab0a004d;
  0xba0b002e; 0x6ebc1f58; 0xba0c0042; 0x9a1f010f; 0xcb080188; 0x3dc5b7bb; 0xeb0a0021; 0xfa0b01aa;
  0x6ebc1f79; 0xfa0801c8; 0xfa1f0042; 0xda1f01eb; 0x6efd37dc; 0xb2407fec; 0xd280002d; 0x4eff87bd;
  0xeb0c002e; 0xba0c014c; 0xba0d010d; 0x3dc5bbba; 0xba1f004f; 0x9a1f0170; 0x6ebc1f54; 0xab0100c1;
  0xba0a012a; 0xba080068; 0x3dc5bfbb; 0xba020082; 0xba0b00ab; 0x6ebc1f75; 0x9a1f00f1; 0xab0e00c6;
  0xba0c0129; 0x3dc5c3ba; 0xba0d0063; 0xba0f0084; 0x6ebc1f56; 0xba1000a5; 0xba1f00e7; 0x9a8120c1;
  0x3dc5c7bb; 0x9a8a2126; 0x9a882063; 0x9a822082; 0x6ebc1f77; 0x9a8b20a4; 0x9a9120e5; 0x3dc5cbba;
  0xa9101be1; 0xa9110be3; 0xa91217e4; 0x6ebc1f58; 0xa9501be5; 0xa94d0fe4; 0x3dc5cfbb; 0xeb0400a5;
  0xfa0300c6; 0xa95123e7; 0x6ebc1f79; 0xa94e0fe4; 0xfa0400e7; 0x6efd37dc; 0xfa030108; 0xa9522be9;
  0xa94f0fe4; 0x4eff87bd; 0xfa040129; 0xfa03014a; 0x3dc5d3ba; 0xda9f23e3; 0xb2407fe4; 0x8a030084;
  0x6ebc1f54; 0xab0400a5; 0xca030084; 0x3dc5d7bb; 0xba0400c6; 0x92800024; 0x8a030084; 0x6ebc1f75;
  0xba0400e7; 0xba030108; 0xba030129; 0x3dc5dbba; 0x9a03014a; 0xa9101be5; 0x6ebc1f56; 0xa91123e7;
  0xa9122be9; 0xa9460778; 0x3dc5dfbb; 0xa9470f62; 0xa9481764; 0x6ebc1f77; 0xaa010306; 0xaa030047;
  0xaa050088; 0x3dc5e3ba; 0xaa0700c6; 0xaa0800c6; 0x6ebc1f58; 0xeb1f00df; 0xa94407f8; 0xa9405393;
  0x3dc5e7bb; 0x9a931318; 0x9a941021; 0x6ebc1f79; 0xa9450fe2; 0xa9415393; 0x9a931042; 0x6efd37dc;
  0x9a941063; 0xa94617e4; 0x4eff87bd; 0xa9425393; 0x9a931084; 0x9a9410a5; 0x3dc5ebba; 0xa9501fe6;
  0xa9435393; 0x9a9310c6; 0x6ebc1f54; 0x9a9410e7; 0xa95127e8; 0x3dc5efbb; 0xa9445393; 0x9a931108;
  0x9a941129; 0x6ebc1f75; 0xa9522fea; 0xa9455393; 0x3dc5f3ba; 0x9a93114a; 0x9a94116b; 0xa95337ec;
  0x6ebc1f56; 0xd2800033; 0x9a93118c; 0x3dc5f7bb; 0x9a9f11ad; 0xa9543fee; 0x9a9f11ce; 0x6ebc1f77;
  0x9a9f11ef; 0xa95547f0; 0x3dc5fbba; 0x9a9f1210; 0x9a9f1231; 0xa9000418; 0x6ebc1f58; 0xa9010c02;
  0xa9021404; 0x3dc5ffbb; 0xa9031c06; 0xa9042408; 0xa9052c0a; 0x6ebc1f79; 0xa906340c; 0xa9073c0e;
  0xa9084410; 0xa95653f3; 0xa9575bf5; 0xa95863f7; 0xa9596bf9; 0xa95a73fb; 0x9106c3ff; 0xd65f03c0
  ] in
  let bs = Bytes.create (4 * List.length ops) in
  List.iteri (fun i w ->
    Bytes.set bs (4 * i) (Char.chr (w land 255));
    Bytes.set bs (4 * i + 1) (Char.chr ((w lsr 8) land 255));
    Bytes.set bs (4 * i + 2) (Char.chr ((w lsr 16) land 255));
    Bytes.set bs (4 * i + 3) (Char.chr ((w lsr 24) land 255))) ops;
  define_word_list "p384_jscalarmulbase_mixadd_scan_mc"
    (term_of_bytes bs);;

let P384_JSCALARMULBASE_MIXADD_SCAN_EXEC =
  ARM_MK_EXEC_RULE p384_jscalarmulbase_mixadd_scan_mc;;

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

(* Chunk k of the entry held in v_(20+k) once entries 0 .. e-1 have been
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

(* Normalizing the cmhi mask: v30 is word_duplicate bf, v29 a numeral or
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

(* One bit v_(20+k), v26 or v27, v28 with the mask for counter e *)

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
   read and in the form bm_sel_entry used by the main proof *)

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
(* The scan state at each point of the code, by abstract interpretation of   *)
(* the scan instructions in code order. The scan uses only the registers     *)
(* v20-v31 (the field operations use v0-v7 and v16-v19), so a scan           *)
(* instruction is one mentioning Q20-Q31. It is one of                       *)
(*   ldr q_d, [x_row, #96e+16k]   q_d := chunk k of entry e                  *)
(*                                (20 <= d < 26: only entry 0, k = d - 20,   *)
(*                                the direct load, giving                    *)
(*                                bmscan_sel tt bf 1 k)                      *)
(*   cmhi v_d, v30, v29           v_d := mask "bf > counter"                 *)
(*   add v29, v29, v31            counter := counter + 1                     *)
(*   bit v_d, v_j, v_m            v_d := bmscan_sel tt bf (e+1) k for        *)
(*                                k = d - 20, needing                        *)
(*                                v_d = bmscan_sel tt bf e k, v_j = chunk k  *)
(*                                of entry e and v_m the mask for e          *)
(* with v30 = word_duplicate bf and v31 = word_duplicate (word 1) fixed.     *)
(* The generated conjuncts mention the variables row (the row pointer, in    *)
(* x_row), tt (the row's 6144 bytes) and bf, which must be the names used    *)
(* in the goal.                                                              *)
(* ------------------------------------------------------------------------- *)

type bmscan_val =
    Bmscan_sel of int         (* v_(20+k) = bmscan_sel tt bf e k *)
  | Bmscan_ent of int * int   (* bmscan_ent tt e k *)
  | Bmscan_mask of int        (* the mask for counter e *)
  | Bmscan_cnt0               (* counter 1 as word_duplicate (word 1) *)
  | Bmscan_cnt of int         (* counter c as the numeral c * (2^64 + 1) *)
  | Bmscan_bf                 (* word_duplicate bf *)
  | Bmscan_one;;              (* word_duplicate (word 1) *)

(* The state at the entry of the mixed addition: counter 1 (entry 0 is
   loaded directly) *)

let bmscan_init_state =
  [29,Bmscan_cnt0; 30,Bmscan_bf; 31,Bmscan_one];;

(* The registers of the selected entry: chunk k in Q(20 + k) *)

let bmscan_accbase = 20;;

let bmscan_is_acc r = bmscan_accbase <= r && r < bmscan_accbase + 6;;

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

let bmscan_is_scan_inst inst =
  can (find_term (fun t -> bmscan_is_qreg t && bmscan_qnum t >= 20)) inst;;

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
    else if bmscan_is_acc d then
      if e = 0 && k = d - bmscan_accbase then bmscan_update st d (Bmscan_sel 1)
      else failwith "bmscan_absstep: ldr into v20-v25"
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
         when e' = e && e'' = e && k = d - bmscan_accbase ->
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
   v20-v25, v30 and v31 are always given; the temporaries, the mask and the
   counter only while some later scan instruction reads them. *)

let bmscan_conjs rowreg (insts,sts) p sv =
  let st = sts.(p) in
  let one r =
    match bmscan_get st r with
      Bmscan_sel e ->
        Some(sprintf "read Q%d %s = bmscan_sel tt bf %d %d" r sv e
                     (r - bmscan_accbase))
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
(* Scan-aware stepping. BMSCAN_SCAN_PENDING_TAC steps every scan             *)
(* instruction at the current PC, keeping v20-v25 in the closed form and     *)
(* the other scan registers canonical; BMSCAN_ACCSTEPS_TAC and               *)
(* BMSCAN_STEPS_TAC replace ARM_ACCSTEPS_TAC and ARM_STEPS_TAC, calling it   *)
(* before each step, so a core tactic written with them works unchanged on   *)
(* code with scan instructions interleaved. Scan steps name their states     *)
(* v<n>, n the instruction index.                                            *)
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

(* After bit v_(20+k): fold it into the closed form for one more entry *)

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

(* After ldr q_d,[x_row,#16k], d = 20 + k: entry 0 loaded directly is the
   closed form bmscan_sel tt bf 1 k; bf is read off v30 *)

let bmscan_find_bf (asl:(string*thm) list) s =
  let c = concl (snd (find (fun (_,th) ->
            bmscan_is_read_of ["Q30"] (concl th) && rand(lhs(concl th)) = s)
            asl)) in
  match rhs c with
    Comb(Const("word_duplicate",_),a) -> a
  | Comb(Comb(Const("word_join",_),a),_) -> a
  | _ -> failwith "bmscan_find_bf";;

let BMSCAN_DIRECT_TAC d : tactic =
  fun (asl,w) ->
    let s = rand w in
    let bf = bmscan_find_bf asl s in
    let qk = "Q" ^ string_of_int d in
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
         (if bmscan_is_acc d then BMSCAN_DIRECT_TAC d else ALL_TAC))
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
(* The core tactics of bignum_sqr_p384.ml and bignum_mul_p384.ml             *)
(* (BIGNUM_SQR_P384_TAC, BIGNUM_MUL_P384_TAC), copied unchanged except for   *)
(* the names, ARM_ACCSTEPS_TAC and ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2      *)
(* replaced by the scan-aware BMSCAN_ACCSTEPS_TAC and                        *)
(* BMSCAN_REWRITE_ASSUM_AND_XACCSTEPS_TAC2, and DISCARD_MATCHING_ASSUMPTIONS *)
(* by BMSCAN_DISCARD_MATCHING_ASSUMPTIONS, which keeps the read of the       *)
(* table row (the original pattern `a = n:num` would discard it). The        *)
(* lemmas they use (p384_wrap_lemma etc.) are the ones loaded with those     *)
(* files.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 of neon_helper.ml, stepping any
   pending scan instructions before each step *)

let BMSCAN_REWRITE_ASSUM_AND_XACCSTEPS_TAC2
    execth
    simp_states_list (simp_rewrite_rules: thm list)
    acc_states_list states_list
    exclude_regs =
  let acc_preproc:tactic = RULE_ASSUM_TAC
      (REWRITE_RULE [WORD_BITMANIP_SIMP_LEMMAS]) in
  MAP_EVERY
    (fun n ->
      BMSCAN_SCAN_PENDING_TAC execth THEN
      (if List.mem n simp_states_list then
        RULE_ASSUM_TAC
         (REWRITE_RULE (WORD_BITMANIP_SIMP_LEMMAS::simp_rewrite_rules))
      else ALL_TAC) THEN
      let state_name = "s"^string_of_int n in
      ARM_SINGLE_STEP_TAC execth state_name THEN
      if mem n acc_states_list then
        acc_preproc THEN TRY(
          ACCUMULATEX_ARITH_TAC ([`SP`] @ exclude_regs) state_name THEN
          CLARIFY_TAC)
      else ALL_TAC)
    states_list;;

(* DISCARD_MATCHING_ASSUMPTIONS, but never discarding the table row read *)

let bmscan_is_rowmem =
  can (term_match [] `read (memory :> bytes(p:int64,6144)) s = t:num`);;

let BMSCAN_DISCARD_MATCHING_ASSUMPTIONS pats =
  DISCARD_ASSUMPTIONS_TAC
   (fun th ->
      let c = concl th in
      not (bmscan_is_rowmem c) &&
      exists (fun ptm -> can (term_match [] ptm) c) pats);;

let BMSCAN_SQR_P384_TAC execth =
  REWRITE_TAC[MODIFIABLE_SIMD_REGS] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN
  P384_JOIN128_TAC `x_0:int64` `x_1:int64` THEN
  P384_JOIN128_TAC `x_2:int64` `x_3:int64` THEN
  P384_JOIN128_TAC `x_4:int64` `x_5:int64` THEN

  (*** The sign-magnitude difference |xl - xh| for D = (xl - xh)^2 ***)

  BMSCAN_ACCSTEPS_TAC execth [5;7;8;15;16;17] (1--17) THEN
  SUBGOAL_THEN
   `carry_s8 <=>
    bignum_of_wordlist [x_0;x_1;x_2] < bignum_of_wordlist [x_3;x_4;x_5]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `192` THEN
    SUBGOAL_THEN
     `&2 pow 192 * &(bitval carry_s8) +
      &(bignum_of_wordlist [x_0;x_1;x_2]) -
      &(bignum_of_wordlist [x_3;x_4;x_5]):real =
      &(bignum_of_wordlist[sum_s5;sum_s7;sum_s8])`
    SUBST1_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REAL_ARITH_TAC;
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist [sum_s15; sum_s16; sum_s17]):real =
    abs(&(bignum_of_wordlist [x_0;x_1;x_2]) -
        &(bignum_of_wordlist [x_3;x_4;x_5]))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`192`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= x /\ x < e /\ &0 <= y /\ y < e ==> abs(x - y) < e`) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REPEAT CONJ_TAC THEN BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    REWRITE_TAC[real_abs; REAL_SUB_LE; REAL_OF_NUM_LE; GSYM NOT_LT] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    BOOL_CASES_TAC `carry_s8:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES; p384_xor_ones_lemma; WORD_XOR_0] THEN
    CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** L = xl^2, with the diagonal squares x_0^2 and x_1^2 done by NEON ***)

  BMSCAN_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 execth
   [42;44;45;46;60;62] [WORD_SQR64_LO; WORD_SQR64_HI]
   [19;21;24;27;28;29;31;32;33;35;44;46;62;63;65;66;67;69]
   (18--69) [] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s44; sum_s63; sum_s65; sum_s66; sum_s67; sum_s69] =
    bignum_of_wordlist [x_0;x_1;x_2] EXP 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_PRODUCT_TAC 384;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    BMSCAN_DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The sum L + 2^192 * L_hi, stashed for later ***)

  BMSCAN_ACCSTEPS_TAC execth [70;71;73;74;75;77] (70--78) THEN
  P384_STASH_TAC THEN

  (*** H = xh^2, with the diagonal squares x_3^2 and x_4^2 done by NEON ***)

  BMSCAN_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 execth
   [98;99;104;106;107;108] [WORD_SQR64_LO; WORD_SQR64_HI]
   [79;82;85;87;89;90;91;93;94;95;99;106;108;109;110;111;112;113]
   (79--113) [] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s99; sum_s109; sum_s110; sum_s111; sum_s112; sum_s113] =
    bignum_of_wordlist [x_3;x_4;x_5] EXP 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_PRODUCT_TAC 384;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    BMSCAN_DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The addition of H * (1 + 2^192), stashed for later ***)

  BMSCAN_ACCSTEPS_TAC execth (114--128) (114--128) THEN
  P384_STASH_TAC THEN

  (*** D = |xl - xh|^2, all scalar ***)

  BMSCAN_ACCSTEPS_TAC execth
   [129;131;133;135;136;137;138;139;140;141;143;145;147;149;150;151;152;153]
   (129--153) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s143; sum_s149; sum_s150; sum_s151; sum_s152; sum_s153] =
    bignum_of_wordlist [sum_s15; sum_s16; sum_s17] EXP 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_PRODUCT_TAC 384;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    BMSCAN_DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The subtraction of 2^192 * D, and the full 12-word square ***)

  BMSCAN_ACCSTEPS_TAC execth (154--162) (154--162) THEN
  P384_UNSTASH_TAC THEN
  SUBGOAL_THEN
   `(&n:real) pow 2 =
    &(bignum_of_wordlist
       [mullo_s44; sum_s63; sum_s65; sum_s66; sum_s67; sum_s69]) +
    &2 pow 192 *
    (&(bignum_of_wordlist
        [mullo_s44; sum_s63; sum_s65; sum_s66; sum_s67; sum_s69]) +
     &(bignum_of_wordlist
        [mullo_s99; sum_s109; sum_s110; sum_s111; sum_s112; sum_s113]) -
     &(bignum_of_wordlist
        [mullo_s143; sum_s149; sum_s150; sum_s151; sum_s152; sum_s153])) +
    &2 pow 384 *
    &(bignum_of_wordlist
       [mullo_s99; sum_s109; sum_s110; sum_s111; sum_s112; sum_s113])`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_POW; REAL_POW2_ABS] THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `n EXP 2 =
    bignum_of_wordlist
     [mullo_s44; sum_s63; sum_s65; sum_s154; sum_s155; sum_s156;
      sum_s157; sum_s158; sum_s159; sum_s160; sum_s161; sum_s162]`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`768`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2];
      EXPAND_TAC "n" THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check
     (can (term_match [] `(&n:real) pow 2 = x`) o concl)) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;
    BMSCAN_DISCARD_MATCHING_ASSUMPTIONS
     [`bignum_of_wordlist a = b`; `&(bignum_of_wordlist a):real = b`;
      `(&n:real) pow 2 = x`; `(c:bool) <=> (x:num) < y`; `a = n:num`]] THEN

  (*** The first fold r1 = l + c * h, with s = 2^32 * h in the shifts. ***)
  (*** The top carries are in effect discarded, which is justified by  ***)
  (*** both sides being < 2^576.                                       ***)

  BMSCAN_ACCSTEPS_TAC execth
   ((175--180) @ (182--187) @ (189--205)) (163--205) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; p384_orr_lemma]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s197; sum_s198; sum_s199; sum_s200; sum_s201; sum_s202;
        sum_s203; sum_s204; sum_s205]):real =
    &(bignum_of_wordlist
       [mullo_s44; sum_s63; sum_s65; sum_s154; sum_s155; sum_s156]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist
       [sum_s157; sum_s158; sum_s159; sum_s160; sum_s161; sum_s162])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`576`; `carry_s205:bool`; `carry_s196:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL [`sum_s157:int64`; `sum_s158:int64`; `sum_s159:int64`;
                    `sum_s160:int64`; `sum_s161:int64`; `sum_s162:int64`]
             p384_shift6_lemma) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The part g = r1 DIV 2^384 has a top word g2 <= 1 ***)

  SUBGOAL_THEN `val(sum_s205:int64) <= 1` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; GSYM REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c`) o
      concl)) THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`mullo_s44:int64`; `sum_s63:int64`; `sum_s65:int64`; `sum_s154:int64`;
      `sum_s155:int64`; `sum_s156:int64`; `sum_s157:int64`; `sum_s158:int64`;
      `sum_s159:int64`; `sum_s160:int64`; `sum_s161:int64`;
      `sum_s162:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The product c * g, again ignoring the top carries ***)

  BMSCAN_ACCSTEPS_TAC execth
   [211;212;213;214;216;217;218;219;220] (206--220) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; p384_orr_lemma]) THEN
  FIRST_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_sub_lemma th])) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s216; sum_s217; sum_s218; sum_s219; sum_s220]):real =
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist [sum_s203; sum_s204; sum_s205])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`320`; `carry_s220:bool`; `carry_s214:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      UNDISCH_TAC `val(sum_s205:int64) <= 1` THEN
      MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
       [`sum_s203:int64`; `sum_s204:int64`] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC;
      MP_TAC(SPECL [`sum_s203:int64`; `sum_s204:int64`; `sum_s205:int64`]
             p384_shift3_lemma) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `val(sum_s205:int64) <= 1` THEN ARITH_TAC; ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Hence t = r + c * g == n^2 (mod p_384) and t < 2 * p_384 ***)

  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s197; sum_s198; sum_s199; sum_s200; sum_s201; sum_s202] +
        bignum_of_wordlist
         [sum_s216; sum_s217; sum_s218; sum_s219; sum_s220]` THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s44; sum_s63; sum_s65; sum_s154; sum_s155; sum_s156;
      sum_s157; sum_s158; sum_s159; sum_s160; sum_s161; sum_s162] =
    (bignum_of_wordlist
      [sum_s157; sum_s158; sum_s159; sum_s160; sum_s161; sum_s162] +
     bignum_of_wordlist [sum_s203; sum_s204; sum_s205]) * p_384 + t /\
    t < 2 * p_384`
  (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    ASSUM_LIST(fun ths -> MAP_EVERY MP_TAC (filter (can
     (term_match [] `&(bignum_of_wordlist l):real = a`) o concl) ths)) THEN
    UNDISCH_TAC `val(sum_s205:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`sum_s197:int64`; `sum_s198:int64`; `sum_s199:int64`; `sum_s200:int64`;
      `sum_s201:int64`; `sum_s202:int64`; `sum_s203:int64`;
      `sum_s204:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD]] THEN

  (*** The final correction: t and u = t + c = t - p_384 + 2^384 are  ***)
  (*** both formed, the latter via c * g + c (with no carry out), and ***)
  (*** the carry out of u, i.e. t >= p_384, selects the result.       ***)

  BMSCAN_ACCSTEPS_TAC execth (223--239) (221--248) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; REAL_BITVAL_NOT]) THEN
  SUBGOAL_THEN `~carry_s227` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a * b`) o concl)) THEN
    UNDISCH_TAC `val(sum_s205:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`sum_s203:int64`; `sum_s204:int64`] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOOL_CASES_TAC `carry_s227:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `carry_s239 <=> ~(t < p_384)` SUBST_ALL_TAC THENL
   [REWRITE_TAC[NOT_LT] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    SUBGOAL_THEN
     `&2 pow 384 * (&1 - &(bitval carry_s239)) + &t - &p_384:real =
      &(bignum_of_wordlist
         [sum_s234; sum_s235; sum_s236; sum_s237; sum_s238; sum_s239])`
    SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[ASSUME `~carry_s227`; BITVAL_CLAUSES] THEN REAL_ARITH_TAC;
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      CONJ_TAC THEN BOUNDER_TAC[]];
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
  REWRITE_TAC[COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let BMSCAN_MUL_P384_TAC execth =
  REWRITE_TAC[MODIFIABLE_SIMD_REGS] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN
  P384_JOIN128_TAC `x_0:int64` `x_1:int64` THEN
  P384_JOIN128_TAC `x_2:int64` `x_3:int64` THEN
  P384_JOIN128_TAC `x_4:int64` `x_5:int64` THEN
  P384_JOIN128_TAC `y_0:int64` `y_1:int64` THEN
  P384_JOIN128_TAC `y_2:int64` `y_3:int64` THEN
  P384_JOIN128_TAC `y_4:int64` `y_5:int64` THEN

  (*** The sign-magnitude differences xh - xl and yl - yh ***)

  BMSCAN_ACCSTEPS_TAC execth
   [7;8;9;14;15;16;17;18;19;24;25;26] (1--27) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
  MAP_EVERY ABBREV_TAC
  [`sgn <=> ~(carry_s9 <=> carry_s19)`;
   `xd = bignum_of_wordlist[sum_s14;sum_s15;sum_s16]`;
   `yd = bignum_of_wordlist[sum_s24;sum_s25;sum_s26]`] THEN
  SUBGOAL_THEN
   `(&(bignum_of_wordlist[x_3;x_4;x_5]) -
     &(bignum_of_wordlist[x_0;x_1;x_2])) *
    (&(bignum_of_wordlist[y_0;y_1;y_2]) -
     &(bignum_of_wordlist[y_3;y_4;y_5])):real =
    --(&1) pow bitval sgn * &xd * &yd`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(--(&1) pow bitval carry_s9 * &xd) *
      (--(&1) pow bitval carry_s19 * &yd):real` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "sgn" THEN REWRITE_TAC[BITVAL_NOT; BITVAL_IFF] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[bitval] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `(carry_s9 <=>
       bignum_of_wordlist[x_3;x_4;x_5] < bignum_of_wordlist[x_0;x_1;x_2]) /\
      (carry_s19 <=>
       bignum_of_wordlist[y_0;y_1;y_2] < bignum_of_wordlist[y_3;y_4;y_5])`
     (CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL
     [CONJ_TAC THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `192` THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      REWRITE_TAC[REAL_BITVAL_NOT; REAL_VAL_WORD_MASK; DIMINDEX_64] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    BINOP_TAC THEN REWRITE_TAC[bitval] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    REWRITE_TAC[REAL_ARITH `x - y:real = --(&1) pow 1 * z <=> y - x = z`] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`192`; `&0:real`] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC(REAL_ARITH
        `y:real <= x /\ (&0 <= x /\ x < e) /\ (&0 <= y /\ y < e)
         ==> &0 <= x - y /\ x - y < e`) THEN
       ASM_SIMP_TAC[REAL_OF_NUM_CLAUSES; LT_IMP_LE;
                    ARITH_RULE `~(a:num < b) ==> b <= a`] THEN
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       CONJ_TAC THEN BOUNDER_TAC[];
       ALL_TAC] THEN
     MAP_EVERY EXPAND_TAC ["xd"; "yd"] THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]]) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    ASM_REWRITE_TAC[WORD_XOR_MASK] THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; BITVAL_CLAUSES; DIMINDEX_64] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The ADK block M = xd * yd, all scalar, with the NEON instructions  ***)
  (*** for the diagonal products x_i * y_i interleaved but not analyzed. ***)

  BMSCAN_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 execth [] []
   [28;29;30;37;39;41;43;45;47;49;51;53;55;57;69;81;83;85;87;89;
    101;113;115;117;119;131;143;145;147]
   (28--148) [] THEN
  SUBGOAL_THEN
   `&xd * &yd:real =
    &(bignum_of_wordlist[mullo_s28; sum_s81; sum_s113;
                         sum_s143; sum_s145; sum_s147])`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xd"; "yd"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_ADK_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    BMSCAN_DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The ADK block L = xl * yl, with x_0 * y_0, x_1 * y_1 and x_2 * y_2 ***)
  (*** from NEON, simplified when they are moved to scalar registers.     ***)

  BMSCAN_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 execth
   [149;151;152;153;154;155] [WORD_MUL64_LO; WORD_MUL64_HI]
   [151;153;155;156;157;158;159;160;161;162;163;164;165;166;
    174;180;181;182;183;184;194;200;201;202;203;211;217;218;219]
   (149--219) [] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s151; sum_s180; sum_s200; sum_s217; sum_s218; sum_s219] =
    bignum_of_wordlist [x_0;x_1;x_2] * bignum_of_wordlist [y_0;y_1;y_2]`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_ADK_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    BMSCAN_DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The spill of the low half of L, then T = L + L_hi and the signed ***)
  (*** sum U = T + (-1)^sgn * M as 8 words. The carry out of the top     ***)
  (*** word of U is the same as the carry into it, in either sign case.  ***)

  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [WORD_XOR_MASKS]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  BMSCAN_ACCSTEPS_TAC execth
   [222;223;224;225;226;227;236;237;238;239;240;241;242;243] (220--243) THEN
  SUBGOAL_THEN `carry_s243 <=> carry_s242` SUBST_ALL_TAC THENL
   [ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o filter (fun th ->
      let c = concl th in
      can (find_term ((=) `sum_s242:int64`)) c ||
      can (find_term ((=) `sum_s243:int64`)) c)) THEN
    MP_TAC(SPEC `sum_s242:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `sum_s243:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `carry_s227:bool` BITVAL_BOUND) THEN
    MP_TAC(SPEC `carry_s241:bool` BITVAL_BOUND) THEN
    REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL; REAL_VAL_WORD_MASK;
                DIMINDEX_64; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOOL_CASES_TAC `sgn:bool` THEN BOOL_CASES_TAC `carry_s242:bool` THEN
    BOOL_CASES_TAC `carry_s243:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC;
    P384_STASH_TAC] THEN

  (*** The ADK block H = xh * yh, with x_3 * y_3, x_4 * y_4 and x_5 * y_5 ***)
  (*** again from NEON.                                                  ***)

  BMSCAN_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 execth
   [244;245;246;247;248;249] [WORD_MUL64_LO; WORD_MUL64_HI]
   [245;247;249;250;251;252;253;254;255;256;257;258;259;260;
    268;274;275;276;277;278;288;294;295;296;297;305;311;312;313]
   (244--313) [] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s245; sum_s274; sum_s294; sum_s311; sum_s312; sum_s313] =
    bignum_of_wordlist [x_3;x_4;x_5] * bignum_of_wordlist [y_3;y_4;y_5]`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_ADK_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    BMSCAN_DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The addition of H * (1 + 2^192) to give the top 9 words, the      ***)
  (*** reload of the low ones, and the 12-word product.                  ***)

  BMSCAN_ACCSTEPS_TAC execth (314--328) (314--330) THEN
  P384_UNSTASH_TAC THEN
  SUBGOAL_THEN
   `&m * &n:real =
    &(bignum_of_wordlist
       [mullo_s151; sum_s180; sum_s200; sum_s217; sum_s218; sum_s219]) +
    &2 pow 192 *
    (&(bignum_of_wordlist
        [mullo_s151; sum_s180; sum_s200; sum_s217; sum_s218; sum_s219]) +
     &(bignum_of_wordlist
        [mullo_s245; sum_s274; sum_s294; sum_s311; sum_s312; sum_s313]) +
     --(&1) pow bitval sgn *
     &(bignum_of_wordlist
        [mullo_s28; sum_s81; sum_s113; sum_s143; sum_s145; sum_s147])) +
    &2 pow 384 *
    &(bignum_of_wordlist
       [mullo_s245; sum_s274; sum_s294; sum_s311; sum_s312; sum_s313])`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (can (term_match [`xd:num`; `yd:num`] `&xd * &yd:real = x`) o concl)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (can (term_match [] `(&a - &b) * (&c - &d):real = x`) o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `m * n =
    bignum_of_wordlist
     [mullo_s151; sum_s180; sum_s200; sum_s320; sum_s321; sum_s322;
      sum_s323; sum_s324; sum_s325; sum_s326; sum_s327; sum_s328]`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`768`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS];
      MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check
     (can (term_match [`m:num`; `n:num`] `&m * &n:real = x`) o concl)) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL; WORD_XOR_MASK] THEN
    BOOL_CASES_TAC `sgn:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;
    BMSCAN_DISCARD_MATCHING_ASSUMPTIONS
     [`bignum_of_wordlist a = b`; `&(bignum_of_wordlist a):real = b`;
      `&a * &b:real = x`; `(&a - &b) * (&c - &d):real = x`;
      `a = n:num`]] THEN

  (*** The first fold r1 = l + c * h, with s = 2^32 * h in the shifts. ***)
  (*** The top carries are in effect discarded, which is justified by  ***)
  (*** both sides being < 2^576.                                       ***)

  BMSCAN_ACCSTEPS_TAC execth
   ((343--348) @ (350--355) @ (357--373)) (331--373) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; p384_orr_lemma]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s365; sum_s366; sum_s367; sum_s368; sum_s369; sum_s370;
        sum_s371; sum_s372; sum_s373]):real =
    &(bignum_of_wordlist
       [mullo_s151; sum_s180; sum_s200; sum_s320; sum_s321; sum_s322]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist
       [sum_s323; sum_s324; sum_s325; sum_s326; sum_s327; sum_s328])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`576`; `carry_s373:bool`; `carry_s364:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL [`sum_s323:int64`; `sum_s324:int64`; `sum_s325:int64`;
                    `sum_s326:int64`; `sum_s327:int64`; `sum_s328:int64`]
             p384_shift6_lemma) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The part g = r1 DIV 2^384 has a top word g2 <= 1 ***)

  SUBGOAL_THEN `val(sum_s373:int64) <= 1` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; GSYM REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c`) o
      concl)) THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`mullo_s151:int64`; `sum_s180:int64`; `sum_s200:int64`;
      `sum_s320:int64`; `sum_s321:int64`; `sum_s322:int64`;
      `sum_s323:int64`; `sum_s324:int64`; `sum_s325:int64`;
      `sum_s326:int64`; `sum_s327:int64`; `sum_s328:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The product c * g, again ignoring the top carries ***)

  BMSCAN_ACCSTEPS_TAC execth
   [379;380;381;382;384;385;386;387;388] (374--388) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; p384_orr_lemma]) THEN
  FIRST_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_sub_lemma th])) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s384; sum_s385; sum_s386; sum_s387; sum_s388]):real =
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist [sum_s371; sum_s372; sum_s373])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`320`; `carry_s388:bool`; `carry_s382:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      UNDISCH_TAC `val(sum_s373:int64) <= 1` THEN
      MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
       [`sum_s371:int64`; `sum_s372:int64`] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC;
      MP_TAC(SPECL [`sum_s371:int64`; `sum_s372:int64`; `sum_s373:int64`]
             p384_shift3_lemma) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `val(sum_s373:int64) <= 1` THEN ARITH_TAC; ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Hence t = r + c * g == n^2 (mod p_384) and t < 2 * p_384 ***)

  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s365; sum_s366; sum_s367; sum_s368; sum_s369; sum_s370] +
        bignum_of_wordlist
         [sum_s384; sum_s385; sum_s386; sum_s387; sum_s388]` THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s151; sum_s180; sum_s200; sum_s320; sum_s321; sum_s322;
      sum_s323; sum_s324; sum_s325; sum_s326; sum_s327; sum_s328] =
    (bignum_of_wordlist
      [sum_s323; sum_s324; sum_s325; sum_s326; sum_s327; sum_s328] +
     bignum_of_wordlist [sum_s371; sum_s372; sum_s373]) * p_384 + t /\
    t < 2 * p_384`
  (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    ASSUM_LIST(fun ths -> MAP_EVERY MP_TAC (filter (can
     (term_match [] `&(bignum_of_wordlist l):real = a`) o concl) ths)) THEN
    UNDISCH_TAC `val(sum_s373:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`sum_s365:int64`; `sum_s366:int64`; `sum_s367:int64`; `sum_s368:int64`;
      `sum_s369:int64`; `sum_s370:int64`; `sum_s371:int64`;
      `sum_s372:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD]] THEN

  (*** The final correction: t and u = t + c = t - p_384 + 2^384 are  ***)
  (*** both formed, the latter via c * g + c (with no carry out), and ***)
  (*** the carry out of u, i.e. t >= p_384, selects the result.       ***)

  BMSCAN_ACCSTEPS_TAC execth (391--407) (389--416) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; REAL_BITVAL_NOT]) THEN
  SUBGOAL_THEN `~carry_s395` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a * b`) o concl)) THEN
    UNDISCH_TAC `val(sum_s373:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`sum_s371:int64`; `sum_s372:int64`] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOOL_CASES_TAC `carry_s395:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `carry_s407 <=> ~(t < p_384)` SUBST_ALL_TAC THENL
   [REWRITE_TAC[NOT_LT] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    SUBGOAL_THEN
     `&2 pow 384 * (&1 - &(bitval carry_s407)) + &t - &p_384:real =
      &(bignum_of_wordlist
         [sum_s402; sum_s403; sum_s404; sum_s405; sum_s406; sum_s407])`
    SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[ASSUME `~carry_s395`; BITVAL_CLAUSES] THEN REAL_ARITH_TAC;
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      CONJ_TAC THEN BOUNDER_TAC[]];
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
  REWRITE_TAC[COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

(* ------------------------------------------------------------------------- *)
(* The scan state of this code: 888 scan instructions, row pointer in x29.   *)
(* ------------------------------------------------------------------------- *)

let bmscan_mixadd_scan =
  bmscan_analyse "X29" bmscan_init_state P384_JSCALARMULBASE_MIXADD_SCAN_EXEC;;

let () =
  let insts,sts = bmscan_mixadd_scan in
  let n = Array.length insts in
  if n <> 888 ||
     map (fun k -> assoc k sts.(n)) (20--25) <> replicate (Bmscan_sel 64) 6
  then failwith "bmscan_mixadd_scan: not the expected scan" else ();;

let bmscan_mixadd_state p sv = bmscan_string "X29" bmscan_mixadd_scan p sv;;

(* ------------------------------------------------------------------------- *)
(* Local variables and field operation instances, as in p384_jmixadd.ml      *)
(* with the scan state at the ends of each instance. The frames use          *)
(* MODIFIABLE_SIMD_REGS (Q0-Q7, Q16-Q31), which includes the scan            *)
(* registers, and so the sub instances have it too.                          *)
(* ------------------------------------------------------------------------- *)

let bmscan_lvs =
 ["x_1",[`X27`;`0`];
  "y_1",[`X27`;`48`];
  "z_1",[`X27`;`96`];
  "x_2",[`X28`;`0`];
  "y_2",[`X28`;`48`];
  "x_3",[`X0`;`0`];
  "y_3",[`X0`;`48`];
  "z_3",[`X0`;`96`];
  "zp2",[`SP`;`64`];
  "ww",[`SP`;`64`];
  "resx",[`SP`;`64`];
  "yd",[`SP`;`112`];
  "y2a",[`SP`;`112`];
  "x2a",[`SP`;`160`];
  "zzx2",[`SP`;`160`];
  "zz",[`SP`;`208`];
  "t1",[`SP`;`208`];
  "t2",[`SP`;`256`];
  "zzx1",[`SP`;`256`];
  "resy",[`SP`;`256`];
  "xd",[`SP`;`304`];
  "resz",[`SP`;`304`]];;

let BMSCAN_DESUM_RULE = cache DESUM_RULE
and BMSCAN_DECARRY_RULE = cache DECARRY_RULE;;

let bmscan_sqr_template p0 p1 = parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1.
    !n. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,0x5180) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_jscalarmulbase_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X0 s = read X0 t /\\
              read X27 s = read X27 t /\\
              read X28 s = read X28 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              n)
         (\\s. read PC s = pcout /\\
              read(memory :> bytes(word_add (read p3 t) (word n3),
                   8 * 6)) s = (n EXP 2) MOD p_384 /\\
              %s)
         (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10;
                     X11; X12; X13; X14; X15; X16; X17; X19; X20;
                     X21; X22; X23; X24; X25; X26] ,,
          MAYCHANGE MODIFIABLE_SIMD_REGS ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  (bmscan_mixadd_state p0 "s") (bmscan_mixadd_state p1 "s"));;

let bmscan_mul_template p0 p1 = parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,0x5180) (word_add (read SP t) (word 32),24) /\\
    nonoverlapping (word pc,0x5180) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (word_add (read SP t) (word 32),24)
                   (word_add (read p1 t) (word n1),48) /\\
    nonoverlapping (word_add (read SP t) (word 32),24)
                   (word_add (read p2 t) (word n2),48) /\\
    nonoverlapping (word_add (read SP t) (word 32),24)
                   (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read SP t) (word 32),24) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_jscalarmulbase_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X0 s = read X0 t /\\
              read X27 s = read X27 t /\\
              read X28 s = read X28 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
         (\\s. read PC s = pcout /\\
              read(memory :> bytes(word_add (read p3 t) (word n3),
                   8 * 6)) s = (m * n) MOD p_384 /\\
              %s)
         (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                     X10; X11; X12; X13; X14; X15; X16; X17; X19;
                     X20; X21; X22] ,,
          MAYCHANGE MODIFIABLE_SIMD_REGS ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
          MAYCHANGE [memory :> bytes(word_add (read SP t) (word 32),24)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  (bmscan_mixadd_state p0 "s") (bmscan_mixadd_state p1 "s"));;

let bmscan_sub_template p0 p1 = parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,0x5180) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_jscalarmulbase_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X0 s = read X0 t /\\
              read X27 s = read X27 t /\\
              read X28 s = read X28 t /\\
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
         (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10] ,,
          MAYCHANGE MODIFIABLE_SIMD_REGS ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  (bmscan_mixadd_state p0 "s") (bmscan_mixadd_state p1 "s"));;

(* The core of LOCAL_SUB_P384_TAC in p384_jmixadd.ml, with the
   scan-aware stepping *)

let BMSCAN_SUB_P384_TAC execth =
  REWRITE_TAC[MODIFIABLE_SIMD_REGS] THEN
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

let BMSCAN_CORE_PREP_TAC =
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);;

let LOCAL_SQR_SCAN_TAC =
  BMSCAN_MACRO_SIM_ABBREV_TAC P384_JSCALARMULBASE_MIXADD_SCAN_EXEC
    p384_jscalarmulbase_mixadd_scan_mc bmscan_lvs 248 bmscan_sqr_template
    (BMSCAN_CORE_PREP_TAC THEN
     BMSCAN_SQR_P384_TAC P384_JSCALARMULBASE_MIXADD_SCAN_EXEC);;

let LOCAL_MUL_SCAN_TAC =
  BMSCAN_MACRO_SIM_ABBREV_TAC P384_JSCALARMULBASE_MIXADD_SCAN_EXEC
    p384_jscalarmulbase_mixadd_scan_mc bmscan_lvs 416 bmscan_mul_template
    (BMSCAN_CORE_PREP_TAC THEN
     BMSCAN_MUL_P384_TAC P384_JSCALARMULBASE_MIXADD_SCAN_EXEC);;

let LOCAL_SUB_SCAN_TAC =
  BMSCAN_MACRO_SIM_ABBREV_TAC P384_JSCALARMULBASE_MIXADD_SCAN_EXEC
    p384_jscalarmulbase_mixadd_scan_mc bmscan_lvs 27 bmscan_sub_template
    (BMSCAN_CORE_PREP_TAC THEN
     BMSCAN_SUB_P384_TAC P384_JSCALARMULBASE_MIXADD_SCAN_EXEC);;

(* At the end: v20-v25 = bmscan_sel tt bf 64 k becomes
   bm_sel_entry row (val bf) k in the current state, the form used by
   the main proof *)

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
(* The mixed addition with the scan, the body (after the register saves).    *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_MIXADD_SCAN_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,352))
            [(word pc,0x5180); (p1,144); (p2,96); (p3,144); (row,6144)] /\
        nonoverlapping (p3,144) (word pc,0x5180) /\
        nonoverlapping (p3,144) (row,6144) /\
        1 <= val bf /\ val bf <= 64
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    p384_jscalarmulbase_mixadd_scan_mc /\
                  read PC s = word(pc + 0x18) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  read X29 s = row /\
                  read Q30 s = word_duplicate (bf:int64) /\
                  read Q29 s = word_duplicate (word 1:int64) /\
                  read Q31 s = word_duplicate (word 1:int64) /\
                  bignum_triple_from_memory (p1,6) s = t1 /\
                  bignum_pair_from_memory (p2,6) s = t2)
             (\s. read PC s = word (pc + 0x5164) /\
                  (!P1 P2. represents_plain_p384 P1 t1 /\
                           represents2_plain_p384 P2 t2 /\
                           ~(P1 = P2)
                           ==> represents_plain_p384
                                (group_mul p384_group P1 P2)
                                (bignum_triple_from_memory(p3,6) s)) /\
                  read Q20 s = bm_sel_entry row (val bf) 0 s /\
                  read Q21 s = bm_sel_entry row (val bf) 1 s /\
                  read Q22 s = bm_sel_entry row (val bf) 2 s /\
                  read Q23 s = bm_sel_entry row (val bf) 3 s /\
                  read Q24 s = bm_sel_entry row (val bf) 4 s /\
                  read Q25 s = bm_sel_entry row (val bf) 5 s /\
                  read Q30 s = word_duplicate bf /\
                  read Q31 s = word_duplicate (word 1:int64))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20;
                      X21; X22; X23; X24; X25; X26; X27; X28] ,,
           MAYCHANGE MODIFIABLE_SIMD_REGS ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(stackpointer,352)])`,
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

  LOCAL_SQR_SCAN_TAC 2 ["zp2";"z_1"] THEN
  LOCAL_MUL_SCAN_TAC 0 ["y2a";"z_1";"y_2"] THEN
  LOCAL_MUL_SCAN_TAC 0 ["x2a";"zp2";"x_2"] THEN
  LOCAL_MUL_SCAN_TAC 0 ["y2a";"zp2";"y2a"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["xd";"x2a";"x_1"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["yd";"y2a";"y_1"] THEN
  LOCAL_SQR_SCAN_TAC 0 ["zz";"xd"] THEN
  LOCAL_SQR_SCAN_TAC 0 ["ww";"yd"] THEN
  LOCAL_MUL_SCAN_TAC 0 ["zzx1";"zz";"x_1"] THEN
  LOCAL_MUL_SCAN_TAC 0 ["zzx2";"zz";"x2a"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["resx";"ww";"zzx1"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["t1";"zzx2";"zzx1"] THEN
  LOCAL_MUL_SCAN_TAC 0 ["resz";"xd";"z_1"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["resx";"resx";"zzx2"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["t2";"zzx1";"resx"] THEN
  LOCAL_MUL_SCAN_TAC 0 ["t1";"t1";"y_1"] THEN
  LOCAL_MUL_SCAN_TAC 0 ["t2";"yd";"t2"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["resy";"t2";"t1"] THEN

  BIGNUM_LDIGITIZE_TAC "z1_"
   `read (memory :> bytes (word_add p1 (word 96),8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "x2_"
   `read (memory :> bytes (p2,8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "y2_"
   `read (memory :> bytes (word_add p2 (word 48),8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "resx_"
   `read (memory :> bytes (word_add stackpointer (word 64),8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "resy_"
   `read (memory :> bytes (word_add stackpointer (word 256),8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "resz_"
   `read (memory :> bytes (word_add stackpointer (word 304),8 * 6)) s20` THEN
  BMSCAN_STEPS_TAC P384_JSCALARMULBASE_MIXADD_SCAN_EXEC (21--72) THEN
  BMSCAN_SCAN_PENDING_TAC P384_JSCALARMULBASE_MIXADD_SCAN_EXEC THEN
  BMSCAN_SEL_TO_BM_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s72" THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`1 <= val(b:int64)`; `val(b:int64) <= 64`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[represents_plain_p384; represents2_plain_p384;
              tripled; paired] THEN
  REWRITE_TAC[modular_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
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
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[weierstrass_of_affine_p384] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "P1" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P384_GROUP; weierstrass_add];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&z1 rem &p_384 = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GSYM
    weierstrass_of_affine_p384]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_add THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; nistp384;
                  INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM p_384] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The subroutine form, with the register saves and restores. (Named         *)
(* ..._SUBROUTINE_LEMMA, not ..._SUBROUTINE_CORRECT, so that it is not       *)
(* taken by tools/collect-specs.sh for the specification of a function.)     *)
(* bm_sel_entry is expanded in both the goal and the body theorem first, so  *)
(* that the epilogue steps carry the memory reads to the final state.        *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_MIXADD_SCAN_SUBROUTINE_LEMMA = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word 432),432))
          [(word pc,0x5180); (p1,144); (p2,96); (p3,144); (row,6144)] /\
      nonoverlapping (p3,144) (word pc,0x5180) /\
      nonoverlapping (p3,144) (row,6144) /\
      1 <= val bf /\ val bf <= 64
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc)
                  p384_jscalarmulbase_mixadd_scan_mc /\
                read PC s = word pc /\ read SP s = stackpointer /\
                read X30 s = returnaddress /\ C_ARGUMENTS [p3; p1; p2] s /\
                read X29 s = row /\ read Q30 s = word_duplicate (bf:int64) /\
                read Q29 s = word_duplicate (word 1:int64) /\
                read Q31 s = word_duplicate (word 1:int64) /\
                bignum_triple_from_memory (p1,6) s = t1 /\
                bignum_pair_from_memory (p2,6) s = t2)
           (\s. read PC s = returnaddress /\
                (!P1 P2. represents_plain_p384 P1 t1 /\
                         represents2_plain_p384 P2 t2 /\ ~(P1 = P2)
                         ==> represents_plain_p384 (group_mul p384_group P1 P2)
                               (bignum_triple_from_memory(p3,6) s)) /\
                read Q20 s = bm_sel_entry row (val bf) 0 s /\
                read Q21 s = bm_sel_entry row (val bf) 1 s /\
                read Q22 s = bm_sel_entry row (val bf) 2 s /\
                read Q23 s = bm_sel_entry row (val bf) 3 s /\
                read Q24 s = bm_sel_entry row (val bf) 4 s /\
                read Q25 s = bm_sel_entry row (val bf) 5 s /\
                read Q30 s = word_duplicate bf /\
                read Q31 s = word_duplicate (word 1:int64))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(p3,144);
                       memory :> bytes(word_sub stackpointer (word 432),432)])`,
  REWRITE_TAC[bm_sel_entry] THEN
  ARM_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_MIXADD_SCAN_EXEC
   (REWRITE_RULE[bm_sel_entry] P384_JSCALARMULBASE_MIXADD_SCAN_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28]` 432);;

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
    nonoverlapping (word pc,0x8dc8) (word_add stackpointer (word 384),912)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc)
            (p384_jscalarmulbase_mc pc tables) /\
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
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--623) THEN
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
             (p384_jscalarmulbase_mc pc tables) /\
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
  ARM_ACCSTEPS_TAC P384_JSCALARMULBASE_EXEC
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
             (p384_jscalarmulbase_mc pc tables) /\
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
  ARM_ACCSTEPS_TAC P384_JSCALARMULBASE_EXEC (17--22) (1--28) THEN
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
   read Q29 s = word_duplicate (word i:int64) /\
   read Q30 s = word_duplicate (bf:int64) /\
   read Q31 s = word_duplicate (word 1:int64) /\
   read Q20 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 0 s) /\
   read Q21 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 1 s) /\
   read Q22 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 2 s) /\
   read Q23 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 3 s) /\
   read Q24 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 4 s) /\
   read Q25 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 5 s) /\
   (0 < i ==> (read ZF s <=> i = k))`;;

let hmb_sel_goal off k =
  subst [mk_small_numeral off,`off:num`; mk_small_numeral (off + 0x38),`fin:num`;
         mk_small_numeral k,`k:num`]
  `!pc tables tab bf.
     val bf <= k
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_jscalarmulbase_mc pc tables) /\
               read PC s = word(pc + off) /\
               read X0 s = tab /\ read X3 s = word k /\
               read Q29 s = word 0 /\
               read Q30 s = word_duplicate (bf:int64) /\
               read Q31 s = word_duplicate (word 1:int64) /\
               read Q20 s = word 0 /\ read Q21 s = word 0 /\
               read Q22 s = word 0 /\ read Q23 s = word 0 /\
               read Q24 s = word 0 /\ read Q25 s = word 0)
          (\s. read PC s = word(pc + fin) /\
               read Q20 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 0 s) /\
               read Q21 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 1 s) /\
               read Q22 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 2 s) /\
               read Q23 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 3 s) /\
               read Q24 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 4 s) /\
               read Q25 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 5 s))
          (MAYCHANGE [PC; X0; X3] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q20; Q21; Q22; Q23; Q24; Q25;
                      Q28; Q29] ,,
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
     ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--13) THEN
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
     ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--1) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

     REWRITE_TAC[bm_sel_entry] THEN
     SUBGOAL_THEN (subst [kt,`k:num`] `MIN (val(bf:int64)) k = val bf`)
      SUBST1_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
     CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
     ENSURES_INIT_TAC "s0" THEN
     BM_SEL_OLD_ABBREV_TAC "m" `96 * (val(bf:int64) - 1)` THEN
     ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--1) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let HMB_SEL_TOP = time (HMB_SEL_PROVE 0xb30) 32;;
let HMB_SEL_ROW6 = time (HMB_SEL_PROVE 0xc0c) 64;;

(* ------------------------------------------------------------------------- *)
(* The storeentry blocks: store the selected entry in v20-v25 to the stack,  *)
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
   nonoverlapping (word pc,0x8dc8) (pt:int64,96) /\ y < p_384
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_jscalarmulbase_mc pc tables) /\
               read PC s = word(pc + off) /\ read SP s = stackpointer /\
               read Q20 s = bm_sel_entry row (idx + 1) 0 s /\
               read Q21 s = bm_sel_entry row (idx + 1) 1 s /\
               read Q22 s = bm_sel_entry row (idx + 1) 2 s /\
               read Q23 s = bm_sel_entry row (idx + 1) 3 s /\
               read Q24 s = bm_sel_entry row (idx + 1) 4 s /\
               read Q25 s = bm_sel_entry row (idx + 1) 5 s /\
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
    ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--3) THEN
    MEMORY_SPLIT_TAC 1 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[BM_SUBWORD_JOIN_LO; BM_SUBWORD_JOIN_HI]) THEN
    ARM_ACCSTEPS_TAC P384_JSCALARMULBASE_EXEC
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
let HMB_STOREENTRY_C44 = time (HMB_STOREENTRY_PROVE 0xc44 144) `X2`;;
let HMB_STOREENTRY_CB8 = time (HMB_STOREENTRY_PROVE 0xcb8 144) `X28`;;
let HMB_STOREENTRY_D54 = time (HMB_STOREENTRY_PROVE 0xd54 144) `X28`;;
let HMB_STOREENTRY_DE4 = time (HMB_STOREENTRY_PROVE 0xde4 144) `X28`;;

(* ------------------------------------------------------------------------- *)
(* The precomputed table: the top row (block 7, 32 entries), rows for the    *)
(* blocks 6, 5, ..., 0 (64 entries each) and -G.                             *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p384_jscalarmulbase_table_data <=>
   read (memory :> bytes(tab,46176)) s =
   num_of_bytelist p384_jscalarmulbase_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` p384_jscalarmulbase_table_data)]);;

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

let P384_JSCALARMULBASE_TABLE_LEMMA = time prove
 (`read (memory :> bytes(wpc,46176)) s =
   num_of_bytelist p384_jscalarmulbase_table_data
   ==> (!idx. idx < 32
              ==> represents2_plain_p384
                   (group_zpow p384_group G_384 (hmb_entry 7 idx))
                   (bignum_from_memory (word_add wpc (word(96 * idx)),6) s,
                    bignum_from_memory
                     (word_add wpc (word(96 * idx + 48)),6) s)) /\
       (!r. r < 7
            ==> !idx. idx < 64
                      ==> represents2_plain_p384
                           (group_zpow p384_group G_384 (hmb_entry (6 - r) idx))
                           (bignum_from_memory
                             (word_add (word_add wpc (word(3072 + 6144 * r)))
                                       (word(96 * idx)),6) s,
                            bignum_from_memory
                             (word_add (word_add wpc (word(3072 + 6144 * r)))
                                       (word(96 * idx + 48)),6) s)) /\
       represents2_plain_p384 (group_zpow p384_group G_384 (-- &1))
        (bignum_from_memory (word_add wpc (word 46080),6) s,
         bignum_from_memory (word_add wpc (word 46128),6) s)`,
  REWRITE_TAC[GSYM P384_JSCALARMULBASE_BYTES_LOADED_DATA;
              p384_jscalarmulbase_table_data] THEN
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
(* The two local subroutines: the copy of p384_jdouble and the mixed         *)
(* addition with the interleaved table scan.                                 *)
(* ------------------------------------------------------------------------- *)

let hmb_jdouble_offset = 0x6134 and hmb_mixadd_scan_offset = 0xfb4;;

let hmb_mc = SPECL [`pc:num`; `tables:num`] p384_jscalarmulbase_mc;;

let LOCAL_JDOUBLE_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory]
        P384_JDOUBLE_SUBROUTINE_CORRECT) in
  ARM_SUBROUTINE_SIM_TAC
   (hmb_mc,P384_JSCALARMULBASE_EXEC,hmb_jdouble_offset,
    p384_jdouble_mc,th)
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
       P384_JSCALARMULBASE_MIXADD_SCAN_SUBROUTINE_LEMMA) in
  fun bf ->
    ARM_SUBROUTINE_SIM_TAC
     (hmb_mc,P384_JSCALARMULBASE_EXEC,hmb_mixadd_scan_offset,
      p384_jscalarmulbase_mixadd_scan_mc,th)
    [`read X0 s`; `read X1 s`;
     `read(memory :> bytes(read X1 s,8 * 6)) s,
      read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
      read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
     `read X2 s`;
     `read(memory :> bytes(read X2 s,8 * 6)) s,
      read(memory :> bytes(word_add (read X2 s) (word 48),8 * 6)) s`;
     `read X29 s`; bf;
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
   word_add sp (word(864 + 16 * j)). *)

let HMB_DIGITS_READ_SP = prove
 (`!sp u s j.
      read (memory :> bytes(word_add sp (word 864),912)) s = hmb_digits u /\
      j < 57
      ==> read (memory :> bytes64 (word_add sp (word(864 + 16 * j)))) s =
          hmb_pbf u j /\
          read (memory :> bytes64 (word_add sp (word((864 + 16 * j) + 8)))) s =
          hmb_pmask u j`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HMB_DIGITS_READ) THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add sp (word 864)) (word(16 * j)):int64 =
    word_add sp (word(864 + 16 * j))`;
   WORD_RULE
   `word_add (word_add sp (word 864)) (word(16 * j + 8)):int64 =
    word_add sp (word((864 + 16 * j) + 8))`]);;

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
   [("XA",`read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s0`);
    ("YA",`read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s0`);
    ("ZA",`read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s0`);
    ("XT",`read (memory :> bytes(word_add stackpointer (word 624),8 * 6)) s0`);
    ("YT",`read (memory :> bytes(word_add stackpointer (word 672),8 * 6)) s0`)];;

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
(* d(6,i), ..., d(1,i) with the scans for d(5,i), ..., d(0,i), then the      *)
(* addition of d(0,i) with the scan of the top row for the next position.    *)
(* ------------------------------------------------------------------------- *)

let HMB_INNER = prove
 (`!pc tables stackpointer u i.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (stackpointer,1776))
         [(word pc,0x8dc8); (word tables,46176)] /\
     2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 7
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_jscalarmulbase_mc pc tables) /\
               read PC s = word(pc + 0xdbc) /\
               read SP s = word_add stackpointer (word 480) /\
               read X19 s = word tables /\
               read X29 s = word_add (word tables) (word 3072) /\
               read X22 s =
               word_add stackpointer (word(864 + 16 * (8 * (6 - i) + 2))) /\
               read Q31 s = word_duplicate (word 1:int64) /\
               read (memory :> bytes(word_add stackpointer (word 864),912)) s =
               hmb_digits u /\
               read (memory :> bytes(word tables,46176)) s =
               num_of_bytelist p384_jscalarmulbase_table_data /\
               represents_plain_p384
                (group_zpow p384_group G_384 (hmb_acc u i 7))
                (read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s) /\
               represents2_plain_p384
                (group_zpow p384_group G_384 (hmb_comb u 6 i))
                (read (memory :> bytes(word_add stackpointer (word 624),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 672),8 * 6)) s))
          (\s. read PC s = word(pc + 0xe74) /\
               read X29 s = word tables /\
               read X22 s =
               word_add stackpointer (word(864 + 16 * (8 * (7 - i) + 1))) /\
               read X28 s = hmb_pmask u (8 * (7 - i)) /\
               read Q20 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 0 s /\
               read Q21 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 1 s /\
               read Q22 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 2 s /\
               read Q23 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 3 s /\
               read Q24 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 4 s /\
               read Q25 s = bm_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 5 s /\
               read Q31 s = word_duplicate (word 1:int64) /\
               represents_plain_p384
                (group_zpow p384_group G_384 (hmb_acc u i 0))
                (read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X22; X23; X28; X29; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,720)])`,
  MAP_EVERY X_GEN_TAC
   [`pc:num`; `tables:num`; `stackpointer:int64`; `u:num`; `i:num`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PUP_TAC `6` `pc + 0xdc0` `pc + 0xe50`
   `\t s. (read SP s = word_add stackpointer (word 480) /\
           read X19 s = word tables /\
           read X29 s = word_add (word tables) (word(3072 + 6144 * t)) /\
           read X22 s =
           word_add stackpointer (word(864 + 16 * (8 * (6 - i) + 2 + t))) /\
           read X23 s = word(6 - t) /\
           read Q31 s = word_duplicate (word 1:int64) /\
           read (memory :> bytes(word_add stackpointer (word 864),912)) s =
           hmb_digits u /\
           read (memory :> bytes(word tables,46176)) s =
           num_of_bytelist p384_jscalarmulbase_table_data /\
           represents_plain_p384
            (group_zpow p384_group G_384 (hmb_acc u i (7 - t)))
            (read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s) /\
           represents2_plain_p384
            (group_zpow p384_group G_384 (hmb_comb u (6 - t) i))
            (read (memory :> bytes(word_add stackpointer (word 624),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 672),8 * 6)) s)) /\
          (read ZF s <=> t = 6)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--1) THEN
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
    ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--9) THEN
    SUBGOAL_THEN
     `word_add (word_add (word tables) (word (3072 + 6144 * t)))
               (word 6144):int64 =
      word_add (word tables) (word(3072 + 6144 * (t + 1))) /\
      word_add (word_add stackpointer
                 (word (864 + 16 * (8 * (6 - i) + 2 + t))))
               (word 16):int64 =
      word_add stackpointer (word(864 + 16 * (8 * (6 - i) + 2 + (t + 1))))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONJ_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM BM_DUP_JOIN]) THEN
    MP_TAC(SPECL [`u:num`; `5 - t`; `i:num`] HMB_VAL_BF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    LOCAL_MIXADD_SCAN_TAC `bf:int64` 10 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP P384_JSCALARMULBASE_TABLE_LEMMA o
      check (fun th -> free_in `s10:armstate` (concl th) &&
                       free_in `p384_jscalarmulbase_table_data`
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
    MP_TAC(HMB_STOREENTRY_INST HMB_STOREENTRY_DE4
     [`pc:num`; `tables:num`; `word_add stackpointer (word 480):int64`;
      `word_add (word tables) (word(3072 + 6144 * (t + 1))):int64`;
      `hmb_idx u (5 - t) i`; `xe:num`; `ye:num`; `hmb_neg u (5 - t) i`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
        FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `hmb_entry` (concl th))) THEN
        SIMP_TAC[represents2_plain_p384]];
      ALL_TAC] THEN
    REWRITE_TAC[SOME_FLAGS] THEN
    ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s11" THEN
    ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (12--12) THEN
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
    ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--1) THEN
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
    ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--9) THEN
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
(* Representation lemmas: affine as Jacobian with z = 1, uniqueness, and the *)
(* negation p_384 - y of a point other than the identity.                    *)
(* ------------------------------------------------------------------------- *)

let HMB_REPRESENTS_PLAIN_P384_2 = prove
 (`!P x y. represents_plain_p384 P (x,y,1) <=>
           represents2_plain_p384 P (x,y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents2_plain_p384; represents_plain_p384] THEN
  REWRITE_TAC[paired; tripled; weierstrass_of_jacobian] THEN
  REWRITE_TAC[modular_decode; INTEGER_MOD_RING_CLAUSES; p_384] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[ring_div; RING_INV_INTEGER_MOD_RING;
              INTEGER_MOD_RING_CLAUSES; COPRIME_1] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
  REWRITE_TAC[INT_MUL_RID] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HMB_REPRESENTS_UNIQUE = prove
 (`!P Q t. represents_plain_p384 P t /\ represents_plain_p384 Q t ==> P = Q`,
  REWRITE_TAC[FORALL_PAIR_THM; represents_plain_p384] THEN MESON_TAC[]);;

let HMB_REPRESENTS_NEGATION = prove
 (`!P x y z.
        represents_plain_p384 P (x,y,z)
        ==> P IN group_carrier p384_group
            ==> represents_plain_p384 (group_inv p384_group P)
                   (x,(if y = 0 then 0 else p_384 - y),z)`,
  REWRITE_TAC[represents_plain_p384] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_384`; `ring_neg (integer_mod_ring p_384) (&3)`;
    `&b_384:int`;
    `tripled (modular_decode (384,p_384)) (x,y,z)`]
   WEIERSTRASS_OF_JACOBIAN_NEG) THEN
  ASM_REWRITE_TAC[jacobian_point; GSYM nistp384; P384_GROUP; tripled] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384] THEN
    REWRITE_TAC[b_384; IN_INTEGER_MOD_RING_CARRIER; p_384;
                INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[GSYM p_384] THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THEN
    MATCH_MP_TAC MODULAR_DECODE THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[jacobian_neg; INTEGER_MOD_RING_CLAUSES; nistp384] THEN
    REWRITE_TAC[PAIR_EQ] THEN REWRITE_TAC[modular_decode] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_LNEG] THEN
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM; MOD_LT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_ABS_NUM; MOD_0] THEN
    ASM_SIMP_TAC[INT_OF_NUM_SUB; LT_IMP_LE; INT_OF_NUM_EQ] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let HMB_REPRESENTS_NEG = prove
 (`!P x y z.
        represents_plain_p384 P (x,y,z) /\
        P IN group_carrier p384_group /\ ~(P = group_id p384_group)
        ==> represents_plain_p384 (group_inv p384_group P) (x,p_384 - y,z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HMB_REPRESENTS_NEGATION) THEN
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
(* The invariant of the outer loop over positions 5, ..., 0.                 *)
(* ------------------------------------------------------------------------- *)

let hmb_outer_inv =
 `\j s. (read SP s = word_add stackpointer (word 480) /\
         read X19 s = word tables /\
         read X20 s = word(6 - j) /\
         read X21 s = res /\
         read X22 s =
         word_add stackpointer (word(864 + 16 * (8 * (j + 1) + 1))) /\
         read X24 s = word(bitval(hmb_even n)) /\
         read X25 s = word(bitval(hmb_fold n)) /\
         read X29 s = word tables /\
         read X28 s = hmb_pmask (hmb_u n) (8 * (j + 1)) /\
         read Q20 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 0 s /\
         read Q21 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 1 s /\
         read Q22 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 2 s /\
         read Q23 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 3 s /\
         read Q24 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 4 s /\
         read Q25 s = bm_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 5 s /\
         read Q31 s = word_duplicate (word 1:int64) /\
         read (memory :> bytes(word_add stackpointer (word 864),912)) s =
         hmb_digits (hmb_u n) /\
         read (memory :> bytes(word tables,46176)) s =
         num_of_bytelist p384_jscalarmulbase_table_data /\
         represents_plain_p384
          (group_zpow p384_group G_384 (hmb_acc (hmb_u n) (6 - j) 0))
          (read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s,
           read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s,
           read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s)) /\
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
  free_in `p384_jscalarmulbase_table_data` (concl th);;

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
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s1" THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS]
    (SPECL [`res:int64`; `n:num`; `pc:num`; `tables:num`] HMB_PREP_B)) THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s2" THEN

  (*** The digit recoding ***)

  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),r)))
   [("h0",`read X3 s2`); ("h1",`read X4 s2`); ("h2",`read X5 s2`);
    ("h3",`read X6 s2`); ("h4",`read X7 s2`); ("h5",`read X8 s2`)] THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 480):int64`;
            `h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`; `h4:int64`;
            `h5:int64`; `word 1:int64`] HMB_DIGITS)) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s3" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HMB_BIGNUM_TOP1]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `bignum_of_wordlist [h0; h1; h2; h3; h4; h5] = hmb_kf n DIV 2`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM hmb_u]) THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (4--5) THEN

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
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (6--19) THEN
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
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s20" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_EQ_0; ARITH_EQ]) THEN
  HMB_STATE_ASM_REWRITE_TAC "s20"
   [ASSUME `val(bf0:int64) = hmb_idx (hmb_u n) 7 6 + 1`; ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(7,6) as the initial accumulator, with z = 1 ***)

  FIRST_ASSUM(MP_TAC o MATCH_MP P384_JSCALARMULBASE_TABLE_LEMMA o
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
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 480):int64`;
            `word tables:int64`; `hmb_idx (hmb_u n) 7 6`; `xe0:num`; `ye0:num`;
            `hmb_neg (hmb_u n) 7 6`] HMB_STOREENTRY_B68))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `hmb_entry` (concl th))) THEN
      SIMP_TAC[represents2_plain_p384]];
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s21" THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (22--25) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 576),8 * 6)) s25 = 1`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; VAL_WORD_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `represents_plain_p384
     (group_zpow p384_group G_384 (hmb_acc (hmb_u n) 6 7))
     (read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s25,
      read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s25,
      read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s25)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HMB_ACC_FIRST_GROUP; HMB_REPRESENTS_PLAIN_P384_2] THEN
    MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The scan of row 6 for d(6,6) ***)

  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (26--36) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM BM_DUP_JOIN]) THEN
  MP_TAC(REWRITE_RULE[BM_DUP1] (SPECL [`pc:num`; `tables:num`;
         `word_add (word tables) (word 3072):int64`; `bf1:int64`]
         HMB_SEL_ROW6)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s37" THEN
  HMB_STATE_ASM_REWRITE_TAC "s37"
   [ASSUME `val(bf1:int64) = hmb_idx (hmb_u n) 6 6 + 1`; ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(6,6) as the table entry ***)

  FIRST_ASSUM(MP_TAC o MATCH_MP P384_JSCALARMULBASE_TABLE_LEMMA o
              check (hmb_is_tabmem "s37")) THEN
  DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[ARITH_RULE `0 < 7 /\ 3072 + 6144 * 0 = 3072 /\ 6 - 0 = 6`] THEN
  DISCH_THEN(MP_TAC o SPEC `hmb_idx (hmb_u n) 6 6`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  DISCH_TAC THEN
  ABBREV_TAC `xe1 = read (memory :> bytes (word_add (word tables)
     (word (3072 + 96 * hmb_idx (hmb_u n) 6 6)),8 * 6)) s37` THEN
  ABBREV_TAC `ye1 = read (memory :> bytes (word_add (word tables)
     (word (3072 + 96 * hmb_idx (hmb_u n) 6 6 + 48)),8 * 6)) s37` THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
   (REWRITE_RULE[SOME_FLAGS]
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 480):int64`;
            `word_add (word tables) (word 3072):int64`;
            `hmb_idx (hmb_u n) 6 6`; `xe1:num`; `ye1:num`;
            `hmb_neg (hmb_u n) 6 6`] HMB_STOREENTRY_C44))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `hmb_entry 6` (concl th))) THEN
      SIMP_TAC[represents2_plain_p384]];
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s38" THEN
  SUBGOAL_THEN
   `represents2_plain_p384
     (group_zpow p384_group G_384 (hmb_comb (hmb_u n) 6 6))
     (read (memory :> bytes(word_add stackpointer (word 624),8 * 6)) s38,
      read (memory :> bytes(word_add stackpointer (word 672),8 * 6)) s38)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (39--41) THEN

  (*** The inner loop for position 6 ***)

  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; BM_DUP1;
   ARITH_RULE `6 - 6 = 0 /\ 7 - 6 = 1 /\ 8 * 0 + 2 = 2 /\ 8 * 1 = 8 /\
               8 + 1 = 9 /\ 16 * 2 = 32 /\ 16 * 9 = 144 /\ 864 + 32 = 896 /\
               864 + 144 = 1008`]
     (SPECL [`pc:num`; `tables:num`; `stackpointer:int64`; `hmb_u n`; `6`]
       HMB_INNER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s42" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[bm_sel_entry]) THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (43--44) THEN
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
   [("XA",480); ("YA",528); ("ZA",576)];;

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

  FIRST_ASSUM(MP_TAC o MATCH_MP P384_JSCALARMULBASE_TABLE_LEMMA o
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
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 480):int64`;
            `word tables:int64`; `hmb_idx (hmb_u n) 7 (5 - j)`;
            `xe:num`; `ye:num`; `hmb_neg (hmb_u n) 7 (5 - j)`]
           HMB_STOREENTRY_CB8))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `hmb_entry 7` (concl th))) THEN
      SIMP_TAC[represents2_plain_p384]];
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s1" THEN

  (*** The doubling ***)

  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (2--4) THEN
  LOCAL_JDOUBLE_TAC 5 THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `group_zpow p384_group G_384 (hmb_acc (hmb_u n) (6 - j) 0)` o
    check (fun th -> is_forall(concl th) &&
                     free_in `s5:armstate` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  HMB_ABBREV_ACC_TAC "s5" "D" THEN

  (*** The addition of d(7,5-j) with the scan of row 6 ***)

  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (6--15) THEN
  SUBGOAL_THEN
   `word_add (word_add stackpointer
               (word (864 + 16 * (8 * (j + 1) + 1))))
             (word 16):int64 =
    word_add stackpointer (word(864 + 16 * (8 * (j + 1) + 2)))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM BM_DUP_JOIN]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BM_DUP1]) THEN
  LOCAL_MIXADD_SCAN_TAC `bf:int64` 16 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
  SUBGOAL_THEN
   `represents_plain_p384
     (group_zpow p384_group G_384 (hmb_acc (hmb_u n) (5 - j) 7))
     (read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s16,
      read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s16,
      read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s16)`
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

  FIRST_ASSUM(MP_TAC o MATCH_MP P384_JSCALARMULBASE_TABLE_LEMMA o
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
  MP_TAC(HMB_STOREENTRY_INST HMB_STOREENTRY_D54
   [`pc:num`; `tables:num`; `word_add stackpointer (word 480):int64`;
    `word_add (word tables) (word 3072):int64`;
    `hmb_idx (hmb_u n) 6 (5 - j)`; `xf:num`; `yf:num`;
    `hmb_neg (hmb_u n) 6 (5 - j)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `hmb_entry 6` (concl th))) THEN
      SIMP_TAC[represents2_plain_p384]];
    ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s17" THEN
  SUBGOAL_THEN
   `represents2_plain_p384
     (group_zpow p384_group G_384 (hmb_comb (hmb_u n) 6 (5 - j)))
     (read (memory :> bytes(word_add stackpointer (word 624),8 * 6)) s17,
      read (memory :> bytes(word_add stackpointer (word 672),8 * 6)) s17)`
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
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_EXEC "s18" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[bm_sel_entry]) THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (19--19) THEN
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
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The postlude: the fixup addition of -G, which is used if the folded       *)
(* scalar is even, and the conditional negation if the scalar was folded.    *)
(* ------------------------------------------------------------------------- *)

(* The mixed addition and scan with the scan index fixed at 1. *)

let LOCAL_MIXADD_SCAN1_TAC =
  let th0 = P384_JSCALARMULBASE_MIXADD_SCAN_SUBROUTINE_LEMMA in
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
   (hmb_mc,P384_JSCALARMULBASE_EXEC,hmb_mixadd_scan_offset,
    p384_jscalarmulbase_mixadd_scan_mc,th)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
   `read X2 s`;
   `read(memory :> bytes(read X2 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X2 s) (word 48),8 * 6)) s`;
   `read X29 s`;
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
   [("XB",720); ("YB",768); ("ZB",816)];;

let HMB_POST_COMMON_TAC =
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BM_DUP1]) THEN
  HMB_ABBREV_ACC_TAC "s0" "" THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P384_JSCALARMULBASE_TABLE_LEMMA o
              check (hmb_is_tabmem "s0")) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  ABBREV_TAC `gx = read (memory :> bytes (word_add (word tables)
     (word 46080),8 * 6)) s0` THEN
  ABBREV_TAC `gy = read (memory :> bytes (word_add (word tables)
     (word 46128),8 * 6)) s0` THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--8) THEN
  LOCAL_MIXADD_SCAN1_TAC 9 THEN
  SUBGOAL_THEN
   `represents_plain_p384
     (group_mul p384_group
       (group_zpow p384_group G_384 (hmb_acc (hmb_u n) 0 0))
       (group_zpow p384_group G_384 (-- &1)))
     (read (memory :> bytes(word_add stackpointer (word 720),8 * 6)) s9,
      read (memory :> bytes(word_add stackpointer (word 768),8 * 6)) s9,
      read (memory :> bytes(word_add stackpointer (word 816),8 * 6)) s9)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HMB_NO_DOUBLING_FIXUP_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  HMB_ABBREV_ACCB_TAC "s9" THEN
  BIGNUM_LDIGITIZE_TAC "xa_"
   `read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "ya_"
   `read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "za_"
   `read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "xb_"
   `read (memory :> bytes(word_add stackpointer (word 720),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "yb_"
   `read (memory :> bytes(word_add stackpointer (word 768),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "zb_"
   `read (memory :> bytes(word_add stackpointer (word 816),8 * 6)) s9` THEN
  ARM_ACCSTEPS_TAC P384_JSCALARMULBASE_EXEC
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
      can (find_term (fun t -> try fst(dest_const t) = "represents_plain_p384"
                               with Failure _ -> false)) (concl th))) THEN
    REWRITE_TAC[represents_plain_p384] THEN SIMP_TAC[];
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
(* Correctness of the main body (from after the register pushes and stack    *)
(* allocation to just before the stack deallocation).                        *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
        ALL (nonoverlapping (stackpointer,1776))
            [(word pc,0x8dc8); (word tables,46176); (res,144); (scalar,48)] /\
        nonoverlapping (res,144) (word pc,0x8dc8)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_jscalarmulbase_mc pc tables) /\
                  read PC s = word(pc + 0x1c) /\
                  bytes_loaded s (word tables)
                    p384_jscalarmulbase_table_data /\
                  read SP s = word_add stackpointer (word 480) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read PC s = word (pc + 0xf94) /\
                  represents_plain_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,1776)])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              P384_JSCALARMULBASE_BYTES_LOADED_DATA] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MP_TAC(SPEC `n:num` HMB_U_BOUNDS) THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `6` `pc + 0xcb8` `pc + 0xe78` hmb_outer_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; HMB_MAIN_INIT_TAC; HMB_MAIN_BODY_TAC; HMB_MAIN_BACK_TAC;
    HMB_MAIN_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1872),1872))
            [(word pc,0x8dc8); (word tables,46176); (res,144); (scalar,48)] /\
        nonoverlapping (res,144) (word pc,0x8dc8)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_jscalarmulbase_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p384_jscalarmulbase_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read PC s = returnaddress /\
                  represents_plain_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(word_sub stackpointer (word 1872),1872)])`,
  REWRITE_TAC[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
              fst P384_JSCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_JSCALARMULBASE_EXEC]
      P384_JSCALARMULBASE_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1872);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* The mixed addition with the interleaved table scan. The addresses depend  *)
(* only on the pointers: the scan reads [x29, #96e+16k] for fixed e and k.   *)
(* (..._SAFE_SUBROUTINE_LEMMA, not ..._SUBROUTINE_SAFE, for the same reason  *)
(* as ..._SUBROUTINE_LEMMA above.)                                           *)

let P384_JSCALARMULBASE_MIXADD_SCAN_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,352))
               [(word pc,0x5180); (p1,144); (p2,96); (p3,144); (row,6144)] /\
           nonoverlapping (p3,144) (word pc,0x5180) /\
           nonoverlapping (p3,144) (row,6144)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p384_jscalarmulbase_mixadd_scan_mc /\
                    read PC s = word (pc + 0x18) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X29 s = row /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x5164) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 p3 row pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,144; p2,96; p3,144; row,6144; stackpointer,352]
                          [p3,144; stackpointer,352]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17; X19; X20;
                           X21; X22; X23; X24; X25; X26; X27; X28] ,,
                MAYCHANGE MODIFIABLE_SIMD_REGS ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(p3,144);
                           memory :> bytes(stackpointer,352)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     REWRITE_TAC[MODIFIABLE_SIMD_REGS; SOME_FLAGS] THEN
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P384_JSCALARMULBASE_MIXADD_SCAN_EXEC));;

let P384_JSCALARMULBASE_MIXADD_SCAN_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 432),432))
              [(word pc,0x5180); (p1,144); (p2,96); (p3,144); (row,6144)] /\
          nonoverlapping (p3,144) (word pc,0x5180) /\
          nonoverlapping (p3,144) (row,6144)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p384_jscalarmulbase_mixadd_scan_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X29 s = row /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 p3 row pc
                                (word_sub stackpointer (word 432))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,144; p2,96; p3,144; row,6144;
                           word_sub stackpointer (word 432),432]
                          [p3,144; word_sub stackpointer (word 432),432]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,144);
                  memory :> bytes(word_sub stackpointer (word 432),432)])`,
  ARM_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_MIXADD_SCAN_EXEC
   P384_JSCALARMULBASE_MIXADD_SCAN_SAFE
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28]` 432 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* ------------------------------------------------------------------------- *)
(* Safety of the main function. The event trace is split along the control   *)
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

(* The calls of the two local subroutines. The trace before a call may use   *)
(* the public arguments, the loop counters and the f_ev* functions.          *)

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
      (hmb_mc,P384_JSCALARMULBASE_EXEC,hmb_mixadd_scan_offset,
       p384_jscalarmulbase_mixadd_scan_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`; `read X2 s`;
       `read X29 s`;
       mk_binop `(+):num->num->num` `pc:num`
                (mk_small_numeral hmb_mixadd_scan_offset);
       `read SP s`; `read X30 s`] n THENL
     [HMB_EXISTS_E2_TAC; LABEL_TAC "H_MIXADD_SAFE" th]);;

let HMB_JDOUBLE_SAFE_TAC n =
  REMOVE_THEN "H_JDOUBLE_SAFE" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (hmb_mc,P384_JSCALARMULBASE_EXEC,hmb_jdouble_offset,
       p384_jdouble_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       mk_binop `(+):num->num->num` `pc:num`
                (mk_small_numeral hmb_jdouble_offset);
       `read SP s`; `read X30 s`] n THENL
     [HMB_EXISTS_E2_TAC; LABEL_TAC "H_JDOUBLE_SAFE" th]);;

(* The event trace: f_ev_i1 up to the first scan loop (the scalar            *)
(* preparation and the digit recoding), f_ev_i2 between the two scan         *)
(* loops, f_ev_i4 up to the inner loop for position 6 and f_ev_i5 after      *)
(* it. In an iteration i of the outer loop, f_ev_obpre1 is the code up to    *)
(* the doubling, f_ev_obpre2 the code up to the inner loop and               *)
(* f_ev_obpost the code after it; f_ev_post follows the outer loop.          *)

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

(* The invariants: the outer loop, the inner loop for position 6, the two    *)
(* scan loops, the inner loop of the outer loop and the point after the      *)
(* doubling in the outer loop.                                               *)

let hmb_safe_outer_inv =
 `\i s. read SP s = word_add stackpointer (word 480) /\
        read X19 s = word tables /\
        read X20 s = word(6 - i) /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(1008 + 128 * i)) /\
        read X29 s = word tables`;;

let hmb_safe_ib0_inv =
 `\j s. read SP s = word_add stackpointer (word 480) /\
        read X19 s = word tables /\
        read X20 s = word 7 /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(896 + 16 * j)) /\
        read X23 s = word(6 - j) /\
        read X29 s = word_add (word tables) (word(3072 + 6144 * j))`;;

let hmb_safe_s64_inv =
 `\j s. read SP s = word_add stackpointer (word 480) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 896) /\
        read X0 s = word_add (word tables) (word(3072 + 96 * j)) /\
        read X3 s = word(64 - j)`;;

let hmb_safe_s32_inv =
 `\j s. read SP s = word_add stackpointer (word 480) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 880) /\
        read X0 s = word_add (word tables) (word(96 * j)) /\
        read X3 s = word(32 - j)`;;

let hmb_safe_ib_inv =
  subst [`1024 + 128 * i`,`b:num`]
  `\j s. read SP s = word_add stackpointer (word 480) /\
         read X19 s = word tables /\
         read X20 s = word(6 - i) /\
         read X21 s = res /\
         read X22 s = word_add stackpointer (word(b + 16 * j)) /\
         read X23 s = word(6 - j) /\
         read X29 s = word_add (word tables) (word(3072 + 6144 * j))`;;

let hmb_safe_mid_inv =
 `\s. read SP s = word_add stackpointer (word 480) /\
      read X19 s = word tables /\
      read X20 s = word(6 - i) /\
      read X21 s = res /\
      read X22 s = word_add stackpointer (word(1008 + 128 * i))`;;

(* Normalize the X29 and X22 updates of an inner iteration, where the X22    *)
(* offset is base + 16 * j.                                                  *)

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

(* The scalar preparation, the digit recoding and the setup of the scan of   *)
(* the top row: 709 instructions without branches.                           *)

let HMB_SAFE_INIT_S32_TAC =
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--695) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (696--709) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* One step of a scan loop of k iterations: every entry is loaded. *)

let HMB_SAFE_SCAN_BODY_TAC k =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--14) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BM_LOOP_PC_TAC k `j:num`; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  CONJ_TAC THENL [BM_COUNTER_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* Straight-line code of n instructions without calls. *)

let HMB_SAFE_STRAIGHT_TAC n =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* One iteration of an inner loop: the mixed addition with the scan of the   *)
(* next row, and the store of the selected entry.                            *)

let HMB_SAFE_IB_BODY_TAC base =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--9) THEN
  HMB_SAFE_IB_NORM_TAC base THEN
  HMB_MIXADD_SAFE_TAC 10 THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (11--38) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BM_LOOP_PC_TAC `6` `j:num`; ALL_TAC] THEN
  CONJ_TAC THENL [BM_COUNTER_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* After the inner loop for position 6: the mixed addition with the scan     *)
(* of the top row, then the branch to the outer loop.                        *)

let HMB_SAFE_POST_IB0_TAC =
  CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--8) THEN
  HMB_MIXADD_SAFE_TAC 9 THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (10--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* The initialization, up to the outer loop. *)

let HMB_SAFE_INIT_TAC =
  REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xdc0` `pc + 0xe54`
    hmb_safe_ib0_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ENSURES_EVENTS_WHILE_UP2_TAC `64` `pc + 0xc0c` `pc + 0xc44`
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
        HMB_SAFE_STRAIGHT_TAC 41];
      HMB_SAFE_SCAN_BODY_TAC `64`;
      HMB_SAFE_STRAIGHT_TAC 30];
    HMB_SAFE_IB_BODY_TAC `896`;
    HMB_SAFE_POST_IB0_TAC];;

(* An iteration of the outer loop: the doubling, then the mixed addition     *)
(* with the scan of row 6, the inner loop, and the last mixed addition       *)
(* with the scan of the top row.                                             *)

let HMB_SAFE_OBPRE1_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--29) THEN
  HMB_JDOUBLE_SAFE_TAC 30 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let HMB_SAFE_OBPRE2_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--10) THEN
  HMB_MIXADD_SAFE_TAC 11 THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (12--38) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [HMB_PTR_EQ_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let HMB_SAFE_OBPOST_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--8) THEN
  HMB_MIXADD_SAFE_TAC 9 THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (10--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BM_LOOP_PC_TAC `6` `i:num`; ALL_TAC] THEN
  CONJ_TAC THENL [BM_COUNTER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [HMB_PTR_EQ_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let HMB_SAFE_OUTER_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[ENUMERATEL_ADD1] THEN
  HMB_POST_CONV_TAC(ONCE_REWRITE_CONV[BM_APPEND_REASSOC]) THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xdc0` `pc + 0xe54`
    hmb_safe_ib_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    HMB_POST_CONV_TAC(REWRITE_CONV[ENUMERATEL_APPEND_ZERO] THENC
                      ONCE_REWRITE_CONV[GSYM APPEND_ASSOC]) THEN
    ENSURES_EVENTS_SEQUENCE_TAC `pc + 0xd2c` hmb_safe_mid_inv THEN
    CONJ_TAC THENL [HMB_SAFE_OBPRE1_TAC; HMB_SAFE_OBPRE2_TAC];
    HMB_SAFE_IB_BODY_TAC `1024 + 128 * i`;
    HMB_SAFE_OBPOST_TAC];;

(* After the outer loop: the addition of -G for an even scalar, the          *)
(* negation for a folded scalar and the copy to the output.                  *)

let HMB_SAFE_POST_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (1--7) THEN
  HMB_MIXADD_SAFE_TAC 8 THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_EXEC (9--71) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let full_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`46176`]
    ~keep_maychanges:true
    (assoc "p384_jscalarmulbase" subroutine_signatures)
    P384_JSCALARMULBASE_CORRECT
    P384_JSCALARMULBASE_EXEC;;

let P384_JSCALARMULBASE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
           ALL (nonoverlapping (stackpointer,1776))
               [(word pc,0x8dc8); (word tables,46176); (res,144);
                (scalar,48)] /\
           nonoverlapping (res,144) (word pc,0x8dc8)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p384_jscalarmulbase_mc pc tables) /\
                    read PC s = word(pc + 0x1c) /\
                    bytes_loaded s (word tables)
                      p384_jscalarmulbase_table_data /\
                    read SP s = word_add stackpointer (word 480) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = word(pc + 0xf94) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                          [scalar,48; res,144; stackpointer,1776;
                           word tables,46176]
                          [res,144; stackpointer,1776]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                           X29; X30] ,,
                MAYCHANGE [memory :> bytes(res,144);
                           memory :> bytes(stackpointer,1776)])`,
  ASSERT_CONCL_TAC full_spec THEN

  (* The safety theorems of the two subroutines, assumed first to keep the
     introduction of metavariables in the right order. *)

  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JDOUBLE_SUBROUTINE_SAFE
    "H_JDOUBLE_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    P384_JSCALARMULBASE_MIXADD_SCAN_SAFE_SUBROUTINE_LEMMA
    "H_MIXADD_SAFE" THEN

  CONCRETIZE_F_EVENTS_TAC hmb_safe_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL;
              SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; P384_JSCALARMULBASE_BYTES_LOADED_DATA] THEN

  (*** The outer loop over the positions 5, ..., 0 ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xcb8` `pc + 0xe7c`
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
    (assoc "p384_jscalarmulbase" subroutine_signatures)
    P384_JSCALARMULBASE_SUBROUTINE_CORRECT
    P384_JSCALARMULBASE_EXEC;;

let P384_JSCALARMULBASE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
           ALL (nonoverlapping (word_sub stackpointer (word 1872),1872))
               [(word pc,0x8dc8); (word tables,46176); (res,144);
                (scalar,48)] /\
           nonoverlapping (res,144) (word pc,0x8dc8)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p384_jscalarmulbase_mc pc tables) /\
                    read PC s = word pc /\
                    bytes_loaded s (word tables)
                      p384_jscalarmulbase_table_data /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc
                                (word_sub stackpointer (word 1872))
                                returnaddress /\
                         memaccess_inbounds e2
                          [scalar,48; res,144;
                           word_sub stackpointer (word 1872),1872;
                           word tables,46176]
                          [res,144; word_sub stackpointer (word 1872),1872]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(res,144);
                  memory :> bytes(word_sub stackpointer (word 1872),1872)])`,
  ASSERT_CONCL_TAC full_subr_spec THEN
  REWRITE_TAC[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
              fst P384_JSCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_JSCALARMULBASE_EXEC]
    P384_JSCALARMULBASE_SAFE)
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1872 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
