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
(* (bf, mask) pairs (bf = index + 1) of the comb digits to the stack. Then   *)
(* for positions i = 6 downto 0 the accumulator is doubled (if i < 6) and    *)
(* the comb digits d(7,i), d(6,i), ..., d(0,i) are added by mixed additions. *)
(* Each table lookup is a constant-time scan of a whole table row: the first *)
(* two by separate loops, the others interleaved with the preceding mixed    *)
(* addition (the local subroutine p384_jmixadd_scan). The doubling is a      *)
(* local copy of p384_jdouble_alt. Finally -G is added, the sum being used   *)
(* if the folded scalar is even, and the result is negated if the scalar was *)
(* folded.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/p384_jdouble_alt.ml";;
needs "common/p384_signed_comb.ml";;
needs "arm/proofs/utils/p384_scalarmulbase_common.ml";;

(* ------------------------------------------------------------------------- *)
(* Definitions and lemmas of arm/proofs/p384_jmixadd_alt.ml used below,      *)
(* copied so as not to load that proof.                                      *)
(* ------------------------------------------------------------------------- *)

let unilemma1 = prove
 (`&x = a rem &p_384 ==> x < p_384 /\ &x = a rem &p_384`,
  SIMP_TAC[GSYM INT_OF_NUM_LT; INT_LT_REM_EQ; p_384] THEN INT_ARITH_TAC);;

let weierstrass_of_affine_p384 = prove
 (`weierstrass_of_jacobian (integer_mod_ring p_384)
                           (x rem &p_384,y rem &p_384,&1 rem &p_384) =
   SOME(x rem &p_384,y rem &p_384)`,
  MP_TAC(ISPEC `integer_mod_ring p_384` RING_INV_1) THEN
  REWRITE_TAC[weierstrass_of_jacobian; ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[GSYM p_384; option_INJ; PAIR_EQ; INT_MUL_RID; INT_REM_REM]);;

let weierstrass_of_jacobian_p384_add = prove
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

let represents2_plain_p384 = new_definition
 `represents2_plain_p384 P (x,y) <=>
        x < p_384 /\ y < p_384 /\
        SOME(paired (modular_decode (384,p_384)) (x,y)) = P`;;

(* ARM-side bridging, not part of the common file: the plain affine pair     *)
(* representation represents2_plain_p384 of arm/proofs/p384_jmixadd_alt.ml   *)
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

(* |- represents2_plain_p384 (group_zpow p384_group G_384 (hmb_entry m idx))*)
(*      (x,y) for the table entry, and the same for -G.                     *)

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

(**** print_literal_relocs_from_elf "arm/p384/p384_jscalarmulbase_alt.o";;
 ****)

let p384_jscalarmulbase_alt_mc,p384_jscalarmulbase_alt_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "p384_jscalarmulbase_alt_table"
      | "_p384_jscalarmulbase_alt_table"
        -> "p384_jscalarmulbase_alt_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "p384_jscalarmulbase_alt_mc"
    "arm/p384/p384_jscalarmulbase_alt.o"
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
  ADRP (mk_var("p384_jscalarmulbase_alt_table_data",`:num`),0,2800,19);
  ADD_rri64 (mk_var("p384_jscalarmulbase_alt_table_data",`:num`),0,19,19);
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
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0xa9067fe0;         (* arm_STP X0 XZR SP (Immediate_Offset (iword (&96))) *)
  w 0xa9077fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&112))) *)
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
  w 0x14000040;         (* arm_B (word 256) *)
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
  w 0x94000deb;         (* arm_BL (word 14252) *)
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
  w 0x54fff241;         (* arm_BNE (word 2096712) *)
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
  w 0xd105c3ff;         (* arm_SUB SP SP (rvalue (word 368)) *)
  w 0xa91253f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9135bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&304))) *)
  w 0xa91463f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9156bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9167ffb;         (* arm_STP X27 XZR SP (Immediate_Offset (iword (&352))) *)
  w 0xaa0103fa;         (* arm_MOV X26 X1 *)
  w 0xaa0203fb;         (* arm_MOV X27 X2 *)
  w 0x3dc00380;         (* arm_LDR Q0 X28 (Immediate_Offset (word 0)) *)
  w 0xa9461343;         (* arm_LDP X3 X4 X26 (Immediate_Offset (iword (&96))) *)
  w 0xa9471b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&112))) *)
  w 0x3dc00781;         (* arm_LDR Q1 X28 (Immediate_Offset (word 16)) *)
  w 0xa9481f41;         (* arm_LDP X1 X7 X26 (Immediate_Offset (iword (&128))) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b057c6a;         (* arm_MUL X10 X3 X5 *)
  w 0x3dc00b82;         (* arm_LDR Q2 X28 (Immediate_Offset (word 32)) *)
  w 0x9bc47c6b;         (* arm_UMULH X11 X3 X4 *)
  w 0x9b067c6c;         (* arm_MUL X12 X3 X6 *)
  w 0x9bc57c6d;         (* arm_UMULH X13 X3 X5 *)
  w 0x3dc00f83;         (* arm_LDR Q3 X28 (Immediate_Offset (word 48)) *)
  w 0x9b017c6e;         (* arm_MUL X14 X3 X1 *)
  w 0x9bc67c6f;         (* arm_UMULH X15 X3 X6 *)
  w 0x9bc17c70;         (* arm_UMULH X16 X3 X1 *)
  w 0x3dc01384;         (* arm_LDR Q4 X28 (Immediate_Offset (word 64)) *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0xab0b014a;         (* arm_ADDS X10 X10 X11 *)
  w 0xba0d018b;         (* arm_ADCS X11 X12 X13 *)
  w 0x3dc01785;         (* arm_LDR Q5 X28 (Immediate_Offset (word 80)) *)
  w 0xba0f01cc;         (* arm_ADCS X12 X14 X15 *)
  w 0x9b077c6d;         (* arm_MUL X13 X3 X7 *)
  w 0x3dc01b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 96)) *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9bc77c6e;         (* arm_UMULH X14 X3 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x3dc01f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 112)) *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc57c90;         (* arm_UMULH X16 X4 X5 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x3dc02392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 128)) *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x9b017c8f;         (* arm_MUL X15 X4 X1 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0x3dc02793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 144)) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0x3dc02b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 160)) *)
  w 0x9bc67c91;         (* arm_UMULH X17 X4 X6 *)
  w 0x9bc17c93;         (* arm_UMULH X19 X4 X1 *)
  w 0x3dc02f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 176)) *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9b067cb5;         (* arm_MUL X21 X5 X6 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x9a1401ef;         (* arm_ADC X15 X15 X20 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b017cb0;         (* arm_MUL X16 X5 X1 *)
  w 0x9bc67cb1;         (* arm_UMULH X17 X5 X6 *)
  w 0x9b047c73;         (* arm_MUL X19 X3 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0x9bc17cb4;         (* arm_UMULH X20 X5 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc37c75;         (* arm_UMULH X21 X3 X3 *)
  w 0x9bc77cb6;         (* arm_UMULH X22 X5 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b017cd7;         (* arm_MUL X23 X6 X1 *)
  w 0xab1101ce;         (* arm_ADDS X14 X14 X17 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a160210;         (* arm_ADC X16 X16 X22 *)
  w 0x9b047c91;         (* arm_MUL X17 X4 X4 *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab1701ef;         (* arm_ADDS X15 X15 X23 *)
  w 0x9b077cd4;         (* arm_MUL X20 X6 X7 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x3dc03390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 192)) *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160210;         (* arm_ADDS X16 X16 X22 *)
  w 0x3dc03791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 208)) *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a160294;         (* arm_ADC X20 X20 X22 *)
  w 0x3dc03b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 224)) *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x3dc03f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 240)) *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0x3dc04394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 256)) *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x3dc04795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 272)) *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x9b057cab;         (* arm_MUL X11 X5 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b018b;         (* arm_ADCS X11 X12 X11 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b067ccc;         (* arm_MUL X12 X6 X6 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0601e6;         (* arm_ADCS X6 X15 X6 *)
  w 0x9b017c2d;         (* arm_MUL X13 X1 X1 *)
  w 0xba0d020d;         (* arm_ADCS X13 X16 X13 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba010281;         (* arm_ADCS X1 X20 X1 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b077cee;         (* arm_MUL X14 X7 X7 *)
  w 0xba0e02ce;         (* arm_ADCS X14 X22 X14 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x3dc04b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 288)) *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0x9b037c63;         (* arm_MUL X3 X3 X3 *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0x3dc04f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 304)) *)
  w 0x93cc80d0;         (* arm_EXTR X16 X6 X12 32 *)
  w 0x93c681b1;         (* arm_EXTR X17 X13 X6 32 *)
  w 0xab0c0063;         (* arm_ADDS X3 X3 X12 *)
  w 0x3dc05392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 320)) *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba010084;         (* arm_ADCS X4 X4 X1 *)
  w 0x3dc05793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 336)) *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0x3dc05b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 352)) *)
  w 0x9a1f0134;         (* arm_ADC X20 X9 XZR *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100273;         (* arm_SBCS X19 X19 X16 *)
  w 0x3dc05f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 368)) *)
  w 0xfa11014a;         (* arm_SBCS X10 X10 X17 *)
  w 0x93cd8035;         (* arm_EXTR X21 X1 X13 32 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x93c181d6;         (* arm_EXTR X22 X14 X1 32 *)
  w 0xfa16016b;         (* arm_SBCS X11 X11 X22 *)
  w 0x93ce80f7;         (* arm_EXTR X23 X7 X14 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa1700a5;         (* arm_SBCS X5 X5 X23 *)
  w 0xd360fcf8;         (* arm_LSR X24 X7 32 *)
  w 0xfa180294;         (* arm_SBCS X20 X20 X24 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f03f9;         (* arm_NGC X25 XZR *)
  w 0xab0c020c;         (* arm_ADDS X12 X16 X12 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0d02ad;         (* arm_ADCS X13 X21 X13 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0e02ee;         (* arm_ADCS X14 X23 X14 *)
  w 0xba070307;         (* arm_ADCS X7 X24 X7 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0f026f;         (* arm_ADDS X15 X19 X15 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0xba060084;         (* arm_ADCS X4 X4 X6 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba0d0166;         (* arm_ADCS X6 X11 X13 *)
  w 0xba0100a1;         (* arm_ADCS X1 X5 X1 *)
  w 0xba0e0285;         (* arm_ADCS X5 X20 X14 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba070327;         (* arm_ADCS X7 X25 X7 *)
  w 0x9a10032b;         (* arm_ADC X11 X25 X16 *)
  w 0xd3607cac;         (* arm_LSL X12 X5 32 *)
  w 0x3dc06390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 384)) *)
  w 0x93c580ed;         (* arm_EXTR X13 X7 X5 32 *)
  w 0xab0c00ee;         (* arm_ADDS X14 X7 X12 *)
  w 0x3dc06791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 400)) *)
  w 0xba0d00b0;         (* arm_ADCS X16 X5 X13 *)
  w 0x93c78171;         (* arm_EXTR X17 X11 X7 32 *)
  w 0xba1100e7;         (* arm_ADCS X7 X7 X17 *)
  w 0x3dc06b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 416)) *)
  w 0x9a1f0173;         (* arm_ADC X19 X11 XZR *)
  w 0xeb0c00a5;         (* arm_SUBS X5 X5 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0x3dc06f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 432)) *)
  w 0xcb0b022b;         (* arm_SUB X11 X17 X11 *)
  w 0xfa0b020b;         (* arm_SBCS X11 X16 X11 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x3dc07394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 448)) *)
  w 0xda1f026d;         (* arm_SBC X13 X19 XZR *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0xba0c01e5;         (* arm_ADCS X5 X15 X12 *)
  w 0x3dc07795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 464)) *)
  w 0xba0b014a;         (* arm_ADCS X10 X10 X11 *)
  w 0xba070084;         (* arm_ADCS X4 X4 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0b;         (* arm_AND X11 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90c;         (* arm_AND X12 X8 (rvalue (word 18446744073709551614)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0xba0b00a5;         (* arm_ADCS X5 X5 X11 *)
  w 0xba0c0147;         (* arm_ADCS X7 X10 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0x9a080021;         (* arm_ADC X1 X1 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90017e3;         (* arm_STP X3 X5 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90113e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90207e6;         (* arm_STP X6 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9461343;         (* arm_LDP X3 X4 X26 (Immediate_Offset (iword (&96))) *)
  w 0xa9471b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&112))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa9432367;         (* arm_LDP X7 X8 X27 (Immediate_Offset (iword (&48))) *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0xa9482f41;         (* arm_LDP X1 X11 X26 (Immediate_Offset (iword (&128))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa944376c;         (* arm_LDP X12 X13 X27 (Immediate_Offset (iword (&64))) *)
  w 0xa9453b62;         (* arm_LDP X2 X14 X27 (Immediate_Offset (iword (&80))) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x3dc07b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 480)) *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x3dc07f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 496)) *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0x3dc08392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 512)) *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x3dc08793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 528)) *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x3dc08b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 544)) *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x3dc08f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 560)) *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x3dc09390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 576)) *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x3dc09791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 592)) *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x3dc09b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 608)) *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0x3dc09f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 624)) *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x3dc0a394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 640)) *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x3dc0a795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 656)) *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x3dc0ab90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 672)) *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x3dc0af91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 688)) *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc0b392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 704)) *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0x3dc0b793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 720)) *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x3dc0bb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 736)) *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0x3dc0bf95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 752)) *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x3dc0c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 768)) *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0x3dc0c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 784)) *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x3dc0cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 800)) *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0x3dc0cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 816)) *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0x3dc0d394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 832)) *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0x3dc0d795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 848)) *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x9a1f014f;         (* arm_ADC X15 X10 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x3dc0db90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 864)) *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0x3dc0df91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 880)) *)
  w 0xd360fc57;         (* arm_LSR X23 X2 32 *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x9a1f03f8;         (* arm_ADC X24 XZR XZR *)
  w 0x3dc0e392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 896)) *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0x3dc0e793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 912)) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0x3dc0eb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 928)) *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0x3dc0ef95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 944)) *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0x3dc0f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 960)) *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x3dc0f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 976)) *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0x3dc0fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 992)) *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0x3dc0ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1008)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x3dc10394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1024)) *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0xa9031be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9040be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc10795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1040)) *)
  w 0xa90517e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9402367;         (* arm_LDP X7 X8 X27 (Immediate_Offset (iword (&0))) *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0xa9422fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa941376c;         (* arm_LDP X12 X13 X27 (Immediate_Offset (iword (&16))) *)
  w 0xa9423b62;         (* arm_LDP X2 X14 X27 (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc10b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1056)) *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0x3dc10f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1072)) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x3dc11392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1088)) *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0x3dc11793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1104)) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x3dc11b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1120)) *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x3dc11f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1136)) *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x3dc12390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1152)) *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0x3dc12791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1168)) *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0x3dc12b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1184)) *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x3dc12f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1200)) *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x3dc13394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1216)) *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0x3dc13795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1232)) *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0x3dc13b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1248)) *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x3dc13f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1264)) *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0x3dc14392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1280)) *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x3dc14793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1296)) *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0x3dc14b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1312)) *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x3dc14f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1328)) *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0x3dc15390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1344)) *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0x3dc15791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1360)) *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x3dc15b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1376)) *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0x3dc15f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1392)) *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0x3dc16394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1408)) *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x9a1f014f;         (* arm_ADC X15 X10 XZR *)
  w 0x3dc16795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1424)) *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fc57;         (* arm_LSR X23 X2 32 *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x9a1f03f8;         (* arm_ADC X24 XZR XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0x3dc16b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1440)) *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0x3dc16f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1456)) *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0x3dc17392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1472)) *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0x3dc17793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1488)) *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0x3dc17b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1504)) *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0x3dc17f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1520)) *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0xa9061be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9070be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&112))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa90817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc18390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1536)) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0x3dc18791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1552)) *)
  w 0xa9422fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94437ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9453be2;         (* arm_LDP X2 X14 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc18b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1568)) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x3dc18f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1584)) *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x3dc19394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1600)) *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0x3dc19795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1616)) *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x3dc19b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1632)) *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0x3dc19f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1648)) *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0x3dc1a392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1664)) *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x3dc1a793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1680)) *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0x3dc1ab94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1696)) *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x3dc1af95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1712)) *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0x3dc1b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1728)) *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x3dc1b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1744)) *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0x3dc1bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1760)) *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0x3dc1bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1776)) *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0x3dc1c394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1792)) *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x3dc1c795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1808)) *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0x3dc1cb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1824)) *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0x3dc1cf91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1840)) *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x3dc1d392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1856)) *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x3dc1d793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1872)) *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0x3dc1db94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1888)) *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x3dc1df95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 1904)) *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f014f;         (* arm_ADC X15 X10 XZR *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0x3dc1e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1920)) *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x3dc1e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1936)) *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0x3dc1eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1952)) *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0x3dc1ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1968)) *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xd360fc57;         (* arm_LSR X23 X2 32 *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x3dc1f394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 1984)) *)
  w 0x9a1f03f8;         (* arm_ADC X24 XZR XZR *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x3dc1f795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2000)) *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0x3dc1fb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2016)) *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0x3dc1ff91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2032)) *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc20392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2048)) *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0x3dc20793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2064)) *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x3dc20b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2080)) *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0x3dc20f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2096)) *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0xa9031be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9040be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90517e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9400f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9410f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9420f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x3dc21390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2112)) *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0x3dc21791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2128)) *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x3dc21b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2144)) *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0x3dc21f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2160)) *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9431be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9430f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&48))) *)
  w 0x3dc22394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2176)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc22795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2192)) *)
  w 0xa9440f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&64))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9450f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&80))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9031be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa90423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9052be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9511fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&272))) *)
  w 0x3dc22b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2208)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b057c6a;         (* arm_MUL X10 X3 X5 *)
  w 0x9bc47c6b;         (* arm_UMULH X11 X3 X4 *)
  w 0x3dc22f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2224)) *)
  w 0x9b067c6c;         (* arm_MUL X12 X3 X6 *)
  w 0x9bc57c6d;         (* arm_UMULH X13 X3 X5 *)
  w 0x9b017c6e;         (* arm_MUL X14 X3 X1 *)
  w 0x3dc23392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2240)) *)
  w 0x9bc67c6f;         (* arm_UMULH X15 X3 X6 *)
  w 0x9bc17c70;         (* arm_UMULH X16 X3 X1 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x3dc23793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2256)) *)
  w 0xab0b014a;         (* arm_ADDS X10 X10 X11 *)
  w 0xba0d018b;         (* arm_ADCS X11 X12 X13 *)
  w 0x3dc23b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2272)) *)
  w 0xba0f01cc;         (* arm_ADCS X12 X14 X15 *)
  w 0x9b077c6d;         (* arm_MUL X13 X3 X7 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x3dc23f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2288)) *)
  w 0x9bc77c6e;         (* arm_UMULH X14 X3 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc57c90;         (* arm_UMULH X16 X4 X5 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b017c8f;         (* arm_MUL X15 X4 X1 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc67c91;         (* arm_UMULH X17 X4 X6 *)
  w 0x9bc17c93;         (* arm_UMULH X19 X4 X1 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b067cb5;         (* arm_MUL X21 X5 X6 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x9a1401ef;         (* arm_ADC X15 X15 X20 *)
  w 0x9b017cb0;         (* arm_MUL X16 X5 X1 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc67cb1;         (* arm_UMULH X17 X5 X6 *)
  w 0x9b047c73;         (* arm_MUL X19 X3 X4 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x3dc24390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2304)) *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0x9bc17cb4;         (* arm_UMULH X20 X5 X1 *)
  w 0x3dc24791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2320)) *)
  w 0x9bc37c75;         (* arm_UMULH X21 X3 X3 *)
  w 0x9bc77cb6;         (* arm_UMULH X22 X5 X7 *)
  w 0x9b017cd7;         (* arm_MUL X23 X6 X1 *)
  w 0x3dc24b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2336)) *)
  w 0xab1101ce;         (* arm_ADDS X14 X14 X17 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x9a160210;         (* arm_ADC X16 X16 X22 *)
  w 0x3dc24f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2352)) *)
  w 0x9b047c91;         (* arm_MUL X17 X4 X4 *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab1701ef;         (* arm_ADDS X15 X15 X23 *)
  w 0x3dc25394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2368)) *)
  w 0x9b077cd4;         (* arm_MUL X20 X6 X7 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x3dc25795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2384)) *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160210;         (* arm_ADDS X16 X16 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a160294;         (* arm_ADC X20 X20 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x9b057cab;         (* arm_MUL X11 X5 X5 *)
  w 0xba0b018b;         (* arm_ADCS X11 X12 X11 *)
  w 0x3dc25b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2400)) *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x9b067ccc;         (* arm_MUL X12 X6 X6 *)
  w 0x3dc25f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2416)) *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba0601e6;         (* arm_ADCS X6 X15 X6 *)
  w 0x3dc26392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2432)) *)
  w 0x9b017c2d;         (* arm_MUL X13 X1 X1 *)
  w 0xba0d020d;         (* arm_ADCS X13 X16 X13 *)
  w 0x3dc26793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2448)) *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba010281;         (* arm_ADCS X1 X20 X1 *)
  w 0x9b077cee;         (* arm_MUL X14 X7 X7 *)
  w 0x3dc26b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2464)) *)
  w 0xba0e02ce;         (* arm_ADCS X14 X22 X14 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0x3dc26f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2480)) *)
  w 0x9b037c63;         (* arm_MUL X3 X3 X3 *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0x93cc80d0;         (* arm_EXTR X16 X6 X12 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x93c681b1;         (* arm_EXTR X17 X13 X6 32 *)
  w 0xab0c0063;         (* arm_ADDS X3 X3 X12 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba010084;         (* arm_ADCS X4 X4 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0x9a1f0134;         (* arm_ADC X20 X9 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100273;         (* arm_SBCS X19 X19 X16 *)
  w 0xfa11014a;         (* arm_SBCS X10 X10 X17 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x93cd8035;         (* arm_EXTR X21 X1 X13 32 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x93c181d6;         (* arm_EXTR X22 X14 X1 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa16016b;         (* arm_SBCS X11 X11 X22 *)
  w 0x93ce80f7;         (* arm_EXTR X23 X7 X14 32 *)
  w 0xfa1700a5;         (* arm_SBCS X5 X5 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xd360fcf8;         (* arm_LSR X24 X7 32 *)
  w 0xfa180294;         (* arm_SBCS X20 X20 X24 *)
  w 0xda1f03f9;         (* arm_NGC X25 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab0c020c;         (* arm_ADDS X12 X16 X12 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0x3dc27390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2496)) *)
  w 0xba0d02ad;         (* arm_ADCS X13 X21 X13 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xba0e02ee;         (* arm_ADCS X14 X23 X14 *)
  w 0x3dc27791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2512)) *)
  w 0xba070307;         (* arm_ADCS X7 X24 X7 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xab0f026f;         (* arm_ADDS X15 X19 X15 *)
  w 0x3dc27b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2528)) *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0xba060084;         (* arm_ADCS X4 X4 X6 *)
  w 0xba0d0166;         (* arm_ADCS X6 X11 X13 *)
  w 0x3dc27f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2544)) *)
  w 0xba0100a1;         (* arm_ADCS X1 X5 X1 *)
  w 0xba0e0285;         (* arm_ADCS X5 X20 X14 *)
  w 0xba070327;         (* arm_ADCS X7 X25 X7 *)
  w 0x3dc28394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2560)) *)
  w 0x9a10032b;         (* arm_ADC X11 X25 X16 *)
  w 0xd3607cac;         (* arm_LSL X12 X5 32 *)
  w 0x3dc28795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2576)) *)
  w 0x93c580ed;         (* arm_EXTR X13 X7 X5 32 *)
  w 0xab0c00ee;         (* arm_ADDS X14 X7 X12 *)
  w 0xba0d00b0;         (* arm_ADCS X16 X5 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x93c78171;         (* arm_EXTR X17 X11 X7 32 *)
  w 0xba1100e7;         (* arm_ADCS X7 X7 X17 *)
  w 0x9a1f0173;         (* arm_ADC X19 X11 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0c00a5;         (* arm_SUBS X5 X5 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b022b;         (* arm_SUB X11 X17 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0b020b;         (* arm_SBCS X11 X16 X11 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f026d;         (* arm_SBC X13 X19 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0xba0c01e5;         (* arm_ADCS X5 X15 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b014a;         (* arm_ADCS X10 X10 X11 *)
  w 0xba070084;         (* arm_ADCS X4 X4 X7 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x92607d0b;         (* arm_AND X11 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90c;         (* arm_AND X12 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba0b00a5;         (* arm_ADCS X5 X5 X11 *)
  w 0xba0c0147;         (* arm_ADCS X7 X10 X12 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x3dc28b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2592)) *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0x9a080021;         (* arm_ADC X1 X1 X8 *)
  w 0xa90917e3;         (* arm_STP X3 X5 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc28f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2608)) *)
  w 0xa90a13e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b07e6;         (* arm_STP X6 X1 SP (Immediate_Offset (iword (&176))) *)
  w 0x3dc29392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2624)) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9451fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc29793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2640)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b057c6a;         (* arm_MUL X10 X3 X5 *)
  w 0x9bc47c6b;         (* arm_UMULH X11 X3 X4 *)
  w 0x3dc29b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2656)) *)
  w 0x9b067c6c;         (* arm_MUL X12 X3 X6 *)
  w 0x9bc57c6d;         (* arm_UMULH X13 X3 X5 *)
  w 0x9b017c6e;         (* arm_MUL X14 X3 X1 *)
  w 0x3dc29f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2672)) *)
  w 0x9bc67c6f;         (* arm_UMULH X15 X3 X6 *)
  w 0x9bc17c70;         (* arm_UMULH X16 X3 X1 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b014a;         (* arm_ADDS X10 X10 X11 *)
  w 0xba0d018b;         (* arm_ADCS X11 X12 X13 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0f01cc;         (* arm_ADCS X12 X14 X15 *)
  w 0x9b077c6d;         (* arm_MUL X13 X3 X7 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77c6e;         (* arm_UMULH X14 X3 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc57c90;         (* arm_UMULH X16 X4 X5 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b017c8f;         (* arm_MUL X15 X4 X1 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0x9bc67c91;         (* arm_UMULH X17 X4 X6 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc17c93;         (* arm_UMULH X19 X4 X1 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b067cb5;         (* arm_MUL X21 X5 X6 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0x3dc2a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2688)) *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x9a1401ef;         (* arm_ADC X15 X15 X20 *)
  w 0x9b017cb0;         (* arm_MUL X16 X5 X1 *)
  w 0x3dc2a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2704)) *)
  w 0x9bc67cb1;         (* arm_UMULH X17 X5 X6 *)
  w 0x9b047c73;         (* arm_MUL X19 X3 X4 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0x3dc2ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2720)) *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x3dc2af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2736)) *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0x9bc17cb4;         (* arm_UMULH X20 X5 X1 *)
  w 0x3dc2b394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2752)) *)
  w 0x9bc37c75;         (* arm_UMULH X21 X3 X3 *)
  w 0x9bc77cb6;         (* arm_UMULH X22 X5 X7 *)
  w 0x9b017cd7;         (* arm_MUL X23 X6 X1 *)
  w 0x3dc2b795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2768)) *)
  w 0xab1101ce;         (* arm_ADDS X14 X14 X17 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x9a160210;         (* arm_ADC X16 X16 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b047c91;         (* arm_MUL X17 X4 X4 *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab1701ef;         (* arm_ADDS X15 X15 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077cd4;         (* arm_MUL X20 X6 X7 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160210;         (* arm_ADDS X16 X16 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a160294;         (* arm_ADC X20 X20 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x3dc2bb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2784)) *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x3dc2bf91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2800)) *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0x3dc2c392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2816)) *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x9b057cab;         (* arm_MUL X11 X5 X5 *)
  w 0xba0b018b;         (* arm_ADCS X11 X12 X11 *)
  w 0x3dc2c793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2832)) *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x9b067ccc;         (* arm_MUL X12 X6 X6 *)
  w 0x3dc2cb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2848)) *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba0601e6;         (* arm_ADCS X6 X15 X6 *)
  w 0x3dc2cf95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2864)) *)
  w 0x9b017c2d;         (* arm_MUL X13 X1 X1 *)
  w 0xba0d020d;         (* arm_ADCS X13 X16 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba010281;         (* arm_ADCS X1 X20 X1 *)
  w 0x9b077cee;         (* arm_MUL X14 X7 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0e02ce;         (* arm_ADCS X14 X22 X14 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b037c63;         (* arm_MUL X3 X3 X3 *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0x93cc80d0;         (* arm_EXTR X16 X6 X12 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x93c681b1;         (* arm_EXTR X17 X13 X6 32 *)
  w 0xab0c0063;         (* arm_ADDS X3 X3 X12 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba010084;         (* arm_ADCS X4 X4 X1 *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0x9a1f0134;         (* arm_ADC X20 X9 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100273;         (* arm_SBCS X19 X19 X16 *)
  w 0xfa11014a;         (* arm_SBCS X10 X10 X17 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x93cd8035;         (* arm_EXTR X21 X1 X13 32 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x93c181d6;         (* arm_EXTR X22 X14 X1 32 *)
  w 0x3dc2d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2880)) *)
  w 0xfa16016b;         (* arm_SBCS X11 X11 X22 *)
  w 0x93ce80f7;         (* arm_EXTR X23 X7 X14 32 *)
  w 0xfa1700a5;         (* arm_SBCS X5 X5 X23 *)
  w 0x3dc2d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2896)) *)
  w 0xd360fcf8;         (* arm_LSR X24 X7 32 *)
  w 0xfa180294;         (* arm_SBCS X20 X20 X24 *)
  w 0xda1f03f9;         (* arm_NGC X25 XZR *)
  w 0x3dc2db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2912)) *)
  w 0xab0c020c;         (* arm_ADDS X12 X16 X12 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0x3dc2df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2928)) *)
  w 0xba0d02ad;         (* arm_ADCS X13 X21 X13 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xba0e02ee;         (* arm_ADCS X14 X23 X14 *)
  w 0x3dc2e394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 2944)) *)
  w 0xba070307;         (* arm_ADCS X7 X24 X7 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xab0f026f;         (* arm_ADDS X15 X19 X15 *)
  w 0x3dc2e795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 2960)) *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0xba060084;         (* arm_ADCS X4 X4 X6 *)
  w 0xba0d0166;         (* arm_ADCS X6 X11 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0100a1;         (* arm_ADCS X1 X5 X1 *)
  w 0xba0e0285;         (* arm_ADCS X5 X20 X14 *)
  w 0xba070327;         (* arm_ADCS X7 X25 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a10032b;         (* arm_ADC X11 X25 X16 *)
  w 0xd3607cac;         (* arm_LSL X12 X5 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x93c580ed;         (* arm_EXTR X13 X7 X5 32 *)
  w 0xab0c00ee;         (* arm_ADDS X14 X7 X12 *)
  w 0xba0d00b0;         (* arm_ADCS X16 X5 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x93c78171;         (* arm_EXTR X17 X11 X7 32 *)
  w 0xba1100e7;         (* arm_ADCS X7 X7 X17 *)
  w 0x9a1f0173;         (* arm_ADC X19 X11 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0c00a5;         (* arm_SUBS X5 X5 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b022b;         (* arm_SUB X11 X17 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0b020b;         (* arm_SBCS X11 X16 X11 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f026d;         (* arm_SBC X13 X19 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0xba0c01e5;         (* arm_ADCS X5 X15 X12 *)
  w 0xba0b014a;         (* arm_ADCS X10 X10 X11 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba070084;         (* arm_ADCS X4 X4 X7 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0x3dc2eb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2976)) *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x3dc2ef91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2992)) *)
  w 0x92607d0b;         (* arm_AND X11 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90c;         (* arm_AND X12 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0x3dc2f392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3008)) *)
  w 0xba0b00a5;         (* arm_ADCS X5 X5 X11 *)
  w 0xba0c0147;         (* arm_ADCS X7 X10 X12 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x3dc2f793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3024)) *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0x9a080021;         (* arm_ADC X1 X1 X8 *)
  w 0xa90017e3;         (* arm_STP X3 X5 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc2fb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3040)) *)
  w 0xa90113e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90207e6;         (* arm_STP X6 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc2ff95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3056)) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa9402347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&0))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa941374c;         (* arm_LDP X12 X13 X26 (Immediate_Offset (iword (&16))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9423b42;         (* arm_LDP X2 X14 X26 (Immediate_Offset (iword (&32))) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x3dc30390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3072)) *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0x3dc30791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3088)) *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0x3dc30b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3104)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x3dc30f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3120)) *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x3dc31394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3136)) *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0x3dc31795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3152)) *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0x3dc31b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3168)) *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x3dc31f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3184)) *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0x3dc32392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3200)) *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x3dc32793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3216)) *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0x3dc32b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3232)) *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x3dc32f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3248)) *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0x3dc33390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3264)) *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0x3dc33791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3280)) *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x3dc33b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3296)) *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x3dc33f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3312)) *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0x3dc34394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3328)) *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x3dc34795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3344)) *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x3dc34b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3360)) *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0x3dc34f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3376)) *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x3dc35392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3392)) *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0x3dc35793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3408)) *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0x3dc35b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3424)) *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x9a1f014f;         (* arm_ADC X15 X10 XZR *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x3dc35f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3440)) *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xd360fc57;         (* arm_LSR X23 X2 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x9a1f03f8;         (* arm_ADC X24 XZR XZR *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0x3dc36390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3456)) *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0x3dc36791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3472)) *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x3dc36b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3488)) *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x3dc36f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3504)) *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0x3dc37394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3520)) *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0x3dc37795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3536)) *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa90c1be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d0be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94623e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc37b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3552)) *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94737ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc37f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3568)) *)
  w 0xa9483be2;         (* arm_LDP X2 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x3dc38392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3584)) *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x3dc38793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3600)) *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0x3dc38b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3616)) *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0x3dc38f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3632)) *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0x3dc39390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3648)) *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x3dc39791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3664)) *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0x3dc39b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3680)) *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0x3dc39f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3696)) *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x3dc3a394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3712)) *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0x3dc3a795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3728)) *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0x3dc3ab90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3744)) *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0x3dc3af91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3760)) *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x3dc3b392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3776)) *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x3dc3b793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3792)) *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0x3dc3bb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3808)) *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x3dc3bf95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3824)) *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x3dc3c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3840)) *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x3dc3c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3856)) *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0x3dc3cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3872)) *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0x3dc3cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3888)) *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x3dc3d394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 3904)) *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0x3dc3d795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 3920)) *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x9a1f014f;         (* arm_ADC X15 X10 XZR *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x3dc3db90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3936)) *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0x3dc3df91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3952)) *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x3dc3e392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3968)) *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xd360fc57;         (* arm_LSR X23 X2 32 *)
  w 0x3dc3e793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3984)) *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x9a1f03f8;         (* arm_ADC X24 XZR XZR *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0x3dc3eb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4000)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0x3dc3ef95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4016)) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x3dc3f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4032)) *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0x3dc3f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4048)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0x3dc3fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4064)) *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x3dc3ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4080)) *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0x3dc40394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4096)) *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc40795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4112)) *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9061be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9070be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&112))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa90817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x3dc40b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4128)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x3dc40f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4144)) *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc41392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4160)) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc41793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4176)) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc41b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4192)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0x3dc41f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4208)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9091be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&160))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa90b2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa9462347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&96))) *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0xa9512fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0x3dc42390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4224)) *)
  w 0xa947374c;         (* arm_LDP X12 X13 X26 (Immediate_Offset (iword (&112))) *)
  w 0xa9483b42;         (* arm_LDP X2 X14 X26 (Immediate_Offset (iword (&128))) *)
  w 0x3dc42791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4240)) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x3dc42b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4256)) *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x3dc42f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4272)) *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x3dc43394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4288)) *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x3dc43795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4304)) *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0x3dc43b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4320)) *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x3dc43f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4336)) *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x3dc44392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4352)) *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0x3dc44793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4368)) *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x3dc44b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4384)) *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0x3dc44f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4400)) *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x3dc45390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4416)) *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0x3dc45791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4432)) *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0x3dc45b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4448)) *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc45f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4464)) *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0x3dc46394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4480)) *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0x3dc46795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4496)) *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x3dc46b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4512)) *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x3dc46f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4528)) *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x3dc47392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4544)) *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0x3dc47793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4560)) *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x3dc47b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4576)) *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0x3dc47f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4592)) *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a1f014f;         (* arm_ADC X15 X10 XZR *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x3dc48390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4608)) *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0x3dc48791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4624)) *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0x3dc48b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4640)) *)
  w 0xd360fc57;         (* arm_LSR X23 X2 32 *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x9a1f03f8;         (* arm_ADC X24 XZR XZR *)
  w 0x3dc48f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4656)) *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0x3dc49394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4672)) *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0x3dc49795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4688)) *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0x3dc49b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4704)) *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc49f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4720)) *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0x3dc4a392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4736)) *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x3dc4a793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4752)) *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0x3dc4ab94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4768)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x3dc4af95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4784)) *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0xa90f1be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9100be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91117e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0x3dc4b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4800)) *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0x3dc4b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4816)) *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc4bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4832)) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc4bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4848)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0x3dc4c394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4864)) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc4c795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4880)) *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa9432347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&48))) *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa944374c;         (* arm_LDP X12 X13 X26 (Immediate_Offset (iword (&64))) *)
  w 0x3dc4cb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4896)) *)
  w 0xa9453b42;         (* arm_LDP X2 X14 X26 (Immediate_Offset (iword (&80))) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x3dc4cf91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4912)) *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x3dc4d392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4928)) *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0x3dc4d793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4944)) *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x3dc4db94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 4960)) *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x3dc4df95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 4976)) *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0x3dc4e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4992)) *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x3dc4e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5008)) *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0x3dc4eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5024)) *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0x3dc4ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5040)) *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x3dc4f394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5056)) *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0x3dc4f795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5072)) *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x3dc4fb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5088)) *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x3dc4ff91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5104)) *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0x3dc50392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5120)) *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x3dc50793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5136)) *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x3dc50b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5152)) *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x3dc50f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5168)) *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x3dc51390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5184)) *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0x3dc51791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5200)) *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x3dc51b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5216)) *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0x3dc51f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5232)) *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x3dc52394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5248)) *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x3dc52795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5264)) *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x9a1f014f;         (* arm_ADC X15 X10 XZR *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x3dc52b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5280)) *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0x3dc52f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5296)) *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xd360fc57;         (* arm_LSR X23 X2 32 *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x3dc53392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5312)) *)
  w 0x9a1f03f8;         (* arm_ADC X24 XZR XZR *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0x3dc53793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5328)) *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x3dc53b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5344)) *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x3dc53f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5360)) *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0x3dc54390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5376)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0x3dc54791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5392)) *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x3dc54b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5408)) *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0x3dc54f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5424)) *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0x3dc55394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5440)) *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0x3dc55795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5456)) *)
  w 0xa9091be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a0be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&176))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0xa9452fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94d37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&208))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94e3be2;         (* arm_LDP X2 X14 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x3dc55b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5472)) *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x3dc55f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5488)) *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0x3dc56392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5504)) *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0x3dc56793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5520)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x3dc56b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5536)) *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x3dc56f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5552)) *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x3dc57390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5568)) *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0x3dc57791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5584)) *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x3dc57b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5600)) *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0x3dc57f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5616)) *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0x3dc58394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5632)) *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0x3dc58795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5648)) *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x3dc58b90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5664)) *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x3dc58f91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5680)) *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0x3dc59392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5696)) *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x3dc59793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5712)) *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x3dc59b94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5728)) *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0x3dc59f95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5744)) *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0x3dc5a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5760)) *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x3dc5a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5776)) *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0x3dc5ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5792)) *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x3dc5af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5808)) *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0x3dc5b394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5824)) *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0x3dc5b795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5840)) *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x9a1f014f;         (* arm_ADC X15 X10 XZR *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xd360fc57;         (* arm_LSR X23 X2 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x9a1f03f8;         (* arm_ADC X24 XZR XZR *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0x3dc5bb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5856)) *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0x3dc5bf91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5872)) *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0x3dc5c392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5888)) *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x3dc5c793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5904)) *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x3dc5cb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 5920)) *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x3dc5cf95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 5936)) *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa90c1be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d0be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0x3dc5d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5952)) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc5d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5968)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0x3dc5db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5984)) *)
  w 0xa94a0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc5df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6000)) *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94b0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0x3dc5e394;         (* arm_LDR Q20 X28 (Immediate_Offset (word 6016)) *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x3dc5e795;         (* arm_LDR Q21 X28 (Immediate_Offset (word 6032)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9460758;         (* arm_LDP X24 X1 X26 (Immediate_Offset (iword (&96))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9470f42;         (* arm_LDP X2 X3 X26 (Immediate_Offset (iword (&112))) *)
  w 0xa9481744;         (* arm_LDP X4 X5 X26 (Immediate_Offset (iword (&128))) *)
  w 0xaa010306;         (* arm_ORR X6 X24 X1 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xaa030047;         (* arm_ORR X7 X2 X3 *)
  w 0xaa050088;         (* arm_ORR X8 X4 X5 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xaa0700c6;         (* arm_ORR X6 X6 X7 *)
  w 0xaa0800c6;         (* arm_ORR X6 X6 X8 *)
  w 0xeb1f00df;         (* arm_CMP X6 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa94007f8;         (* arm_LDP X24 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9405373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&0))) *)
  w 0x9a931318;         (* arm_CSEL X24 X24 X19 Condition_NE *)
  w 0x3dc5eb90;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6048)) *)
  w 0x9a941021;         (* arm_CSEL X1 X1 X20 Condition_NE *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9415373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&16))) *)
  w 0x3dc5ef91;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6064)) *)
  w 0x9a931042;         (* arm_CSEL X2 X2 X19 Condition_NE *)
  w 0x9a941063;         (* arm_CSEL X3 X3 X20 Condition_NE *)
  w 0xa94217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc5f392;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6080)) *)
  w 0xa9425373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&32))) *)
  w 0x9a931084;         (* arm_CSEL X4 X4 X19 Condition_NE *)
  w 0x9a9410a5;         (* arm_CSEL X5 X5 X20 Condition_NE *)
  w 0x3dc5f793;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6096)) *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9435373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&48))) *)
  w 0x3dc5fb94;         (* arm_LDR Q20 X28 (Immediate_Offset (word 6112)) *)
  w 0x9a9310c6;         (* arm_CSEL X6 X6 X19 Condition_NE *)
  w 0x9a9410e7;         (* arm_CSEL X7 X7 X20 Condition_NE *)
  w 0xa94d27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0x3dc5ff95;         (* arm_LDR Q21 X28 (Immediate_Offset (word 6128)) *)
  w 0xa9445373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&64))) *)
  w 0x9a931108;         (* arm_CSEL X8 X8 X19 Condition_NE *)
  w 0x9a941129;         (* arm_CSEL X9 X9 X20 Condition_NE *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9455373;         (* arm_LDP X19 X20 X27 (Immediate_Offset (iword (&80))) *)
  w 0x9a93114a;         (* arm_CSEL X10 X10 X19 Condition_NE *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a94116b;         (* arm_CSEL X11 X11 X20 Condition_NE *)
  w 0xa94f37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
  w 0xd2800033;         (* arm_MOV X19 (rvalue (word 1)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a93118c;         (* arm_CSEL X12 X12 X19 Condition_NE *)
  w 0x9a9f11ad;         (* arm_CSEL X13 X13 XZR Condition_NE *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9503fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&256))) *)
  w 0x9a9f11ce;         (* arm_CSEL X14 X14 XZR Condition_NE *)
  w 0x9a9f11ef;         (* arm_CSEL X15 X15 XZR Condition_NE *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa95147f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&272))) *)
  w 0x9a9f1210;         (* arm_CSEL X16 X16 XZR Condition_NE *)
  w 0x9a9f1231;         (* arm_CSEL X17 X17 XZR Condition_NE *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9000418;         (* arm_STP X24 X1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9010c02;         (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9021404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa9031c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9042408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9052c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&80))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa906340c;         (* arm_STP X12 X13 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9073c0e;         (* arm_STP X14 X15 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9084410;         (* arm_STP X16 X17 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa95253f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9535bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&304))) *)
  w 0xa95463f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9556bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9567ffb;         (* arm_LDP X27 XZR SP (Immediate_Offset (iword (&352))) *)
  w 0x9105c3ff;         (* arm_ADD SP SP (rvalue (word 368)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd105c3ff;         (* arm_SUB SP SP (rvalue (word 368)) *)
  w 0xa91253f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9135bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&304))) *)
  w 0xa91463f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9156bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9167ffb;         (* arm_STP X27 XZR SP (Immediate_Offset (iword (&352))) *)
  w 0xaa0003fa;         (* arm_MOV X26 X0 *)
  w 0xaa0103fb;         (* arm_MOV X27 X1 *)
  w 0xa9461363;         (* arm_LDP X3 X4 X27 (Immediate_Offset (iword (&96))) *)
  w 0xa9471b65;         (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&112))) *)
  w 0xa9481f61;         (* arm_LDP X1 X7 X27 (Immediate_Offset (iword (&128))) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b057c6a;         (* arm_MUL X10 X3 X5 *)
  w 0x9bc47c6b;         (* arm_UMULH X11 X3 X4 *)
  w 0x9b067c6c;         (* arm_MUL X12 X3 X6 *)
  w 0x9bc57c6d;         (* arm_UMULH X13 X3 X5 *)
  w 0x9b017c6e;         (* arm_MUL X14 X3 X1 *)
  w 0x9bc67c6f;         (* arm_UMULH X15 X3 X6 *)
  w 0x9bc17c70;         (* arm_UMULH X16 X3 X1 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0xab0b014a;         (* arm_ADDS X10 X10 X11 *)
  w 0xba0d018b;         (* arm_ADCS X11 X12 X13 *)
  w 0xba0f01cc;         (* arm_ADCS X12 X14 X15 *)
  w 0x9b077c6d;         (* arm_MUL X13 X3 X7 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9bc77c6e;         (* arm_UMULH X14 X3 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc57c90;         (* arm_UMULH X16 X4 X5 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x9b017c8f;         (* arm_MUL X15 X4 X1 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0x9bc67c91;         (* arm_UMULH X17 X4 X6 *)
  w 0x9bc17c93;         (* arm_UMULH X19 X4 X1 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9b067cb5;         (* arm_MUL X21 X5 X6 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x9a1401ef;         (* arm_ADC X15 X15 X20 *)
  w 0x9b017cb0;         (* arm_MUL X16 X5 X1 *)
  w 0x9bc67cb1;         (* arm_UMULH X17 X5 X6 *)
  w 0x9b047c73;         (* arm_MUL X19 X3 X4 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0x9bc17cb4;         (* arm_UMULH X20 X5 X1 *)
  w 0x9bc37c75;         (* arm_UMULH X21 X3 X3 *)
  w 0x9bc77cb6;         (* arm_UMULH X22 X5 X7 *)
  w 0x9b017cd7;         (* arm_MUL X23 X6 X1 *)
  w 0xab1101ce;         (* arm_ADDS X14 X14 X17 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x9a160210;         (* arm_ADC X16 X16 X22 *)
  w 0x9b047c91;         (* arm_MUL X17 X4 X4 *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab1701ef;         (* arm_ADDS X15 X15 X23 *)
  w 0x9b077cd4;         (* arm_MUL X20 X6 X7 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160210;         (* arm_ADDS X16 X16 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a160294;         (* arm_ADC X20 X20 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x9b057cab;         (* arm_MUL X11 X5 X5 *)
  w 0xba0b018b;         (* arm_ADCS X11 X12 X11 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x9b067ccc;         (* arm_MUL X12 X6 X6 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba0601e6;         (* arm_ADCS X6 X15 X6 *)
  w 0x9b017c2d;         (* arm_MUL X13 X1 X1 *)
  w 0xba0d020d;         (* arm_ADCS X13 X16 X13 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba010281;         (* arm_ADCS X1 X20 X1 *)
  w 0x9b077cee;         (* arm_MUL X14 X7 X7 *)
  w 0xba0e02ce;         (* arm_ADCS X14 X22 X14 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0x9b037c63;         (* arm_MUL X3 X3 X3 *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0x93cc80d0;         (* arm_EXTR X16 X6 X12 32 *)
  w 0x93c681b1;         (* arm_EXTR X17 X13 X6 32 *)
  w 0xab0c0063;         (* arm_ADDS X3 X3 X12 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba010084;         (* arm_ADCS X4 X4 X1 *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0x9a1f0134;         (* arm_ADC X20 X9 XZR *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100273;         (* arm_SBCS X19 X19 X16 *)
  w 0xfa11014a;         (* arm_SBCS X10 X10 X17 *)
  w 0x93cd8035;         (* arm_EXTR X21 X1 X13 32 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x93c181d6;         (* arm_EXTR X22 X14 X1 32 *)
  w 0xfa16016b;         (* arm_SBCS X11 X11 X22 *)
  w 0x93ce80f7;         (* arm_EXTR X23 X7 X14 32 *)
  w 0xfa1700a5;         (* arm_SBCS X5 X5 X23 *)
  w 0xd360fcf8;         (* arm_LSR X24 X7 32 *)
  w 0xfa180294;         (* arm_SBCS X20 X20 X24 *)
  w 0xda1f03f9;         (* arm_NGC X25 XZR *)
  w 0xab0c020c;         (* arm_ADDS X12 X16 X12 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0xba0d02ad;         (* arm_ADCS X13 X21 X13 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xba0e02ee;         (* arm_ADCS X14 X23 X14 *)
  w 0xba070307;         (* arm_ADCS X7 X24 X7 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xab0f026f;         (* arm_ADDS X15 X19 X15 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0xba060084;         (* arm_ADCS X4 X4 X6 *)
  w 0xba0d0166;         (* arm_ADCS X6 X11 X13 *)
  w 0xba0100a1;         (* arm_ADCS X1 X5 X1 *)
  w 0xba0e0285;         (* arm_ADCS X5 X20 X14 *)
  w 0xba070327;         (* arm_ADCS X7 X25 X7 *)
  w 0x9a10032b;         (* arm_ADC X11 X25 X16 *)
  w 0xd3607cac;         (* arm_LSL X12 X5 32 *)
  w 0x93c580ed;         (* arm_EXTR X13 X7 X5 32 *)
  w 0xab0c00ee;         (* arm_ADDS X14 X7 X12 *)
  w 0xba0d00b0;         (* arm_ADCS X16 X5 X13 *)
  w 0x93c78171;         (* arm_EXTR X17 X11 X7 32 *)
  w 0xba1100e7;         (* arm_ADCS X7 X7 X17 *)
  w 0x9a1f0173;         (* arm_ADC X19 X11 XZR *)
  w 0xeb0c00a5;         (* arm_SUBS X5 X5 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b022b;         (* arm_SUB X11 X17 X11 *)
  w 0xfa0b020b;         (* arm_SBCS X11 X16 X11 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f026d;         (* arm_SBC X13 X19 XZR *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0xba0c01e5;         (* arm_ADCS X5 X15 X12 *)
  w 0xba0b014a;         (* arm_ADCS X10 X10 X11 *)
  w 0xba070084;         (* arm_ADCS X4 X4 X7 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0b;         (* arm_AND X11 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90c;         (* arm_AND X12 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0xba0b00a5;         (* arm_ADCS X5 X5 X11 *)
  w 0xba0c0147;         (* arm_ADCS X7 X10 X12 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0x9a080021;         (* arm_ADC X1 X1 X8 *)
  w 0xa90017e3;         (* arm_STP X3 X5 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90113e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90207e6;         (* arm_STP X6 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9460b61;         (* arm_LDP X1 X2 X27 (Immediate_Offset (iword (&96))) *)
  w 0xa9471363;         (* arm_LDP X3 X4 X27 (Immediate_Offset (iword (&112))) *)
  w 0xa9481b65;         (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&128))) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xb2607fe8;         (* arm_MOV X8 (rvalue (word 18446744069414584320)) *)
  w 0x92800029;         (* arm_MOVN X9 (word 1) 0 *)
  w 0x9280000a;         (* arm_MOVN X10 (word 0) 0 *)
  w 0xeb0100e1;         (* arm_SUBS X1 X7 X1 *)
  w 0xfa020102;         (* arm_SBCS X2 X8 X2 *)
  w 0xfa030123;         (* arm_SBCS X3 X9 X3 *)
  w 0xfa040144;         (* arm_SBCS X4 X10 X4 *)
  w 0xfa050145;         (* arm_SBCS X5 X10 X5 *)
  w 0xda060146;         (* arm_SBC X6 X10 X6 *)
  w 0xa9030be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90413e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9051be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9400b61;         (* arm_LDP X1 X2 X27 (Immediate_Offset (iword (&0))) *)
  w 0xa9411363;         (* arm_LDP X3 X4 X27 (Immediate_Offset (iword (&16))) *)
  w 0xa9421b65;         (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&32))) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xb2607fe8;         (* arm_MOV X8 (rvalue (word 18446744069414584320)) *)
  w 0x92800029;         (* arm_MOVN X9 (word 1) 0 *)
  w 0x9280000a;         (* arm_MOVN X10 (word 0) 0 *)
  w 0xeb0100e1;         (* arm_SUBS X1 X7 X1 *)
  w 0xfa020102;         (* arm_SBCS X2 X8 X2 *)
  w 0xfa030123;         (* arm_SBCS X3 X9 X3 *)
  w 0xfa040144;         (* arm_SBCS X4 X10 X4 *)
  w 0xfa050145;         (* arm_SBCS X5 X10 X5 *)
  w 0xda060146;         (* arm_SBC X6 X10 X6 *)
  w 0xa9060be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90713e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9081be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9401b65;         (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9412367;         (* arm_LDP X7 X8 X27 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa9422b69;         (* arm_LDP X9 X10 X27 (Immediate_Offset (iword (&32))) *)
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
  w 0xa9091be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9401b65;         (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412367;         (* arm_LDP X7 X8 X27 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422b69;         (* arm_LDP X9 X10 X27 (Immediate_Offset (iword (&32))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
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
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9431363;         (* arm_LDP X3 X4 X27 (Immediate_Offset (iword (&48))) *)
  w 0xa9441b65;         (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&64))) *)
  w 0xa9451f61;         (* arm_LDP X1 X7 X27 (Immediate_Offset (iword (&80))) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b057c6a;         (* arm_MUL X10 X3 X5 *)
  w 0x9bc47c6b;         (* arm_UMULH X11 X3 X4 *)
  w 0x9b067c6c;         (* arm_MUL X12 X3 X6 *)
  w 0x9bc57c6d;         (* arm_UMULH X13 X3 X5 *)
  w 0x9b017c6e;         (* arm_MUL X14 X3 X1 *)
  w 0x9bc67c6f;         (* arm_UMULH X15 X3 X6 *)
  w 0x9bc17c70;         (* arm_UMULH X16 X3 X1 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0xab0b014a;         (* arm_ADDS X10 X10 X11 *)
  w 0xba0d018b;         (* arm_ADCS X11 X12 X13 *)
  w 0xba0f01cc;         (* arm_ADCS X12 X14 X15 *)
  w 0x9b077c6d;         (* arm_MUL X13 X3 X7 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9bc77c6e;         (* arm_UMULH X14 X3 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc57c90;         (* arm_UMULH X16 X4 X5 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x9b017c8f;         (* arm_MUL X15 X4 X1 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0x9bc67c91;         (* arm_UMULH X17 X4 X6 *)
  w 0x9bc17c93;         (* arm_UMULH X19 X4 X1 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9b067cb5;         (* arm_MUL X21 X5 X6 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x9a1401ef;         (* arm_ADC X15 X15 X20 *)
  w 0x9b017cb0;         (* arm_MUL X16 X5 X1 *)
  w 0x9bc67cb1;         (* arm_UMULH X17 X5 X6 *)
  w 0x9b047c73;         (* arm_MUL X19 X3 X4 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0x9bc17cb4;         (* arm_UMULH X20 X5 X1 *)
  w 0x9bc37c75;         (* arm_UMULH X21 X3 X3 *)
  w 0x9bc77cb6;         (* arm_UMULH X22 X5 X7 *)
  w 0x9b017cd7;         (* arm_MUL X23 X6 X1 *)
  w 0xab1101ce;         (* arm_ADDS X14 X14 X17 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x9a160210;         (* arm_ADC X16 X16 X22 *)
  w 0x9b047c91;         (* arm_MUL X17 X4 X4 *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab1701ef;         (* arm_ADDS X15 X15 X23 *)
  w 0x9b077cd4;         (* arm_MUL X20 X6 X7 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160210;         (* arm_ADDS X16 X16 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a160294;         (* arm_ADC X20 X20 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x9b057cab;         (* arm_MUL X11 X5 X5 *)
  w 0xba0b018b;         (* arm_ADCS X11 X12 X11 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x9b067ccc;         (* arm_MUL X12 X6 X6 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba0601e6;         (* arm_ADCS X6 X15 X6 *)
  w 0x9b017c2d;         (* arm_MUL X13 X1 X1 *)
  w 0xba0d020d;         (* arm_ADCS X13 X16 X13 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba010281;         (* arm_ADCS X1 X20 X1 *)
  w 0x9b077cee;         (* arm_MUL X14 X7 X7 *)
  w 0xba0e02ce;         (* arm_ADCS X14 X22 X14 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0x9b037c63;         (* arm_MUL X3 X3 X3 *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0x93cc80d0;         (* arm_EXTR X16 X6 X12 32 *)
  w 0x93c681b1;         (* arm_EXTR X17 X13 X6 32 *)
  w 0xab0c0063;         (* arm_ADDS X3 X3 X12 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba010084;         (* arm_ADCS X4 X4 X1 *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0x9a1f0134;         (* arm_ADC X20 X9 XZR *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100273;         (* arm_SBCS X19 X19 X16 *)
  w 0xfa11014a;         (* arm_SBCS X10 X10 X17 *)
  w 0x93cd8035;         (* arm_EXTR X21 X1 X13 32 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x93c181d6;         (* arm_EXTR X22 X14 X1 32 *)
  w 0xfa16016b;         (* arm_SBCS X11 X11 X22 *)
  w 0x93ce80f7;         (* arm_EXTR X23 X7 X14 32 *)
  w 0xfa1700a5;         (* arm_SBCS X5 X5 X23 *)
  w 0xd360fcf8;         (* arm_LSR X24 X7 32 *)
  w 0xfa180294;         (* arm_SBCS X20 X20 X24 *)
  w 0xda1f03f9;         (* arm_NGC X25 XZR *)
  w 0xab0c020c;         (* arm_ADDS X12 X16 X12 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0xba0d02ad;         (* arm_ADCS X13 X21 X13 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xba0e02ee;         (* arm_ADCS X14 X23 X14 *)
  w 0xba070307;         (* arm_ADCS X7 X24 X7 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xab0f026f;         (* arm_ADDS X15 X19 X15 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0xba060084;         (* arm_ADCS X4 X4 X6 *)
  w 0xba0d0166;         (* arm_ADCS X6 X11 X13 *)
  w 0xba0100a1;         (* arm_ADCS X1 X5 X1 *)
  w 0xba0e0285;         (* arm_ADCS X5 X20 X14 *)
  w 0xba070327;         (* arm_ADCS X7 X25 X7 *)
  w 0x9a10032b;         (* arm_ADC X11 X25 X16 *)
  w 0xd3607cac;         (* arm_LSL X12 X5 32 *)
  w 0x93c580ed;         (* arm_EXTR X13 X7 X5 32 *)
  w 0xab0c00ee;         (* arm_ADDS X14 X7 X12 *)
  w 0xba0d00b0;         (* arm_ADCS X16 X5 X13 *)
  w 0x93c78171;         (* arm_EXTR X17 X11 X7 32 *)
  w 0xba1100e7;         (* arm_ADCS X7 X7 X17 *)
  w 0x9a1f0173;         (* arm_ADC X19 X11 XZR *)
  w 0xeb0c00a5;         (* arm_SUBS X5 X5 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b022b;         (* arm_SUB X11 X17 X11 *)
  w 0xfa0b020b;         (* arm_SBCS X11 X16 X11 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f026d;         (* arm_SBC X13 X19 XZR *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0xba0c01e5;         (* arm_ADCS X5 X15 X12 *)
  w 0xba0b014a;         (* arm_ADCS X10 X10 X11 *)
  w 0xba070084;         (* arm_ADCS X4 X4 X7 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0b;         (* arm_AND X11 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90c;         (* arm_AND X12 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0xba0b00a5;         (* arm_ADCS X5 X5 X11 *)
  w 0xba0c0147;         (* arm_ADCS X7 X10 X12 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0x9a080021;         (* arm_ADC X1 X1 X8 *)
  w 0xa90017e3;         (* arm_STP X3 X5 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90113e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90207e6;         (* arm_STP X6 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0xa94e2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94a37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b3be2;         (* arm_LDP X2 X14 SP (Immediate_Offset (iword (&176))) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x9a1f014f;         (* arm_ADC X15 X10 XZR *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xd360fc57;         (* arm_LSR X23 X2 32 *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x9a1f03f8;         (* arm_ADC X24 XZR XZR *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0xa90f1be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9100be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91117e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9432367;         (* arm_LDP X7 X8 X27 (Immediate_Offset (iword (&48))) *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0xa9452fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xa944376c;         (* arm_LDP X12 X13 X27 (Immediate_Offset (iword (&64))) *)
  w 0xa9453b62;         (* arm_LDP X2 X14 X27 (Immediate_Offset (iword (&80))) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x9a1f014f;         (* arm_ADC X15 X10 XZR *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xd360fc57;         (* arm_LSR X23 X2 32 *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x9a1f03f8;         (* arm_ADC X24 XZR XZR *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0xa9061b41;         (* arm_STP X1 X6 X26 (Immediate_Offset (iword (&96))) *)
  w 0xa9070b43;         (* arm_STP X3 X2 X26 (Immediate_Offset (iword (&112))) *)
  w 0xa9081744;         (* arm_STP X4 X5 X26 (Immediate_Offset (iword (&128))) *)
  w 0xa94f07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9500fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95117e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  w 0x9240000c;         (* arm_AND X12 X0 (rvalue (word 1)) *)
  w 0xcb0c03ec;         (* arm_NEG X12 X12 *)
  w 0x92407d8d;         (* arm_AND X13 X12 (rvalue (word 4294967295)) *)
  w 0xab0d0006;         (* arm_ADDS X6 X0 X13 *)
  w 0x92607d8d;         (* arm_AND X13 X12 (rvalue (word 18446744069414584320)) *)
  w 0xba0d0027;         (* arm_ADCS X7 X1 X13 *)
  w 0x927ff98d;         (* arm_AND X13 X12 (rvalue (word 18446744073709551614)) *)
  w 0xba0d0048;         (* arm_ADCS X8 X2 X13 *)
  w 0xba0c0069;         (* arm_ADCS X9 X3 X12 *)
  w 0xba0c008a;         (* arm_ADCS X10 X4 X12 *)
  w 0xba0c00ab;         (* arm_ADCS X11 X5 X12 *)
  w 0x9a1f03ec;         (* arm_ADC X12 XZR XZR *)
  w 0x93c604e6;         (* arm_EXTR X6 X7 X6 1 *)
  w 0x93c70507;         (* arm_EXTR X7 X8 X7 1 *)
  w 0x93c80528;         (* arm_EXTR X8 X9 X8 1 *)
  w 0x93c90549;         (* arm_EXTR X9 X10 X9 1 *)
  w 0x93ca056a;         (* arm_EXTR X10 X11 X10 1 *)
  w 0x93cb058b;         (* arm_EXTR X11 X12 X11 1 *)
  w 0xab060000;         (* arm_ADDS X0 X0 X6 *)
  w 0xba070021;         (* arm_ADCS X1 X1 X7 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba090063;         (* arm_ADCS X3 X3 X9 *)
  w 0xba0a0084;         (* arm_ADCS X4 X4 X10 *)
  w 0xba0b00a5;         (* arm_ADCS X5 X5 X11 *)
  w 0x9a1f03e6;         (* arm_ADC X6 XZR XZR *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xeb070007;         (* arm_SUBS X7 X0 X7 *)
  w 0xb2607fe8;         (* arm_MOV X8 (rvalue (word 18446744069414584320)) *)
  w 0xfa080028;         (* arm_SBCS X8 X1 X8 *)
  w 0x92800029;         (* arm_MOVN X9 (word 1) 0 *)
  w 0xfa090049;         (* arm_SBCS X9 X2 X9 *)
  w 0xba1f006a;         (* arm_ADCS X10 X3 XZR *)
  w 0xba1f008b;         (* arm_ADCS X11 X4 XZR *)
  w 0xba1f00ac;         (* arm_ADCS X12 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0x9a873000;         (* arm_CSEL X0 X0 X7 Condition_CC *)
  w 0x9a883021;         (* arm_CSEL X1 X1 X8 Condition_CC *)
  w 0x9a893042;         (* arm_CSEL X2 X2 X9 Condition_CC *)
  w 0x9a8a3063;         (* arm_CSEL X3 X3 X10 Condition_CC *)
  w 0x9a8b3084;         (* arm_CSEL X4 X4 X11 Condition_CC *)
  w 0x9a8c30a5;         (* arm_CSEL X5 X5 X12 Condition_CC *)
  w 0xa90307e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9040fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90517e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94023e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&0))) *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0xa9482fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94137ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9423be2;         (* arm_LDP X2 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x9a1f014f;         (* arm_ADC X15 X10 XZR *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xd360fc57;         (* arm_LSR X23 X2 32 *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x9a1f03f8;         (* arm_ADC X24 XZR XZR *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0xa90f1be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9100be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91117e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9451fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b057c6a;         (* arm_MUL X10 X3 X5 *)
  w 0x9bc47c6b;         (* arm_UMULH X11 X3 X4 *)
  w 0x9b067c6c;         (* arm_MUL X12 X3 X6 *)
  w 0x9bc57c6d;         (* arm_UMULH X13 X3 X5 *)
  w 0x9b017c6e;         (* arm_MUL X14 X3 X1 *)
  w 0x9bc67c6f;         (* arm_UMULH X15 X3 X6 *)
  w 0x9bc17c70;         (* arm_UMULH X16 X3 X1 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0xab0b014a;         (* arm_ADDS X10 X10 X11 *)
  w 0xba0d018b;         (* arm_ADCS X11 X12 X13 *)
  w 0xba0f01cc;         (* arm_ADCS X12 X14 X15 *)
  w 0x9b077c6d;         (* arm_MUL X13 X3 X7 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9bc77c6e;         (* arm_UMULH X14 X3 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc57c90;         (* arm_UMULH X16 X4 X5 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x9b017c8f;         (* arm_MUL X15 X4 X1 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0x9bc67c91;         (* arm_UMULH X17 X4 X6 *)
  w 0x9bc17c93;         (* arm_UMULH X19 X4 X1 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9b067cb5;         (* arm_MUL X21 X5 X6 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x9a1401ef;         (* arm_ADC X15 X15 X20 *)
  w 0x9b017cb0;         (* arm_MUL X16 X5 X1 *)
  w 0x9bc67cb1;         (* arm_UMULH X17 X5 X6 *)
  w 0x9b047c73;         (* arm_MUL X19 X3 X4 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0x9bc17cb4;         (* arm_UMULH X20 X5 X1 *)
  w 0x9bc37c75;         (* arm_UMULH X21 X3 X3 *)
  w 0x9bc77cb6;         (* arm_UMULH X22 X5 X7 *)
  w 0x9b017cd7;         (* arm_MUL X23 X6 X1 *)
  w 0xab1101ce;         (* arm_ADDS X14 X14 X17 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x9a160210;         (* arm_ADC X16 X16 X22 *)
  w 0x9b047c91;         (* arm_MUL X17 X4 X4 *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab1701ef;         (* arm_ADDS X15 X15 X23 *)
  w 0x9b077cd4;         (* arm_MUL X20 X6 X7 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160210;         (* arm_ADDS X16 X16 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a160294;         (* arm_ADC X20 X20 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x9b057cab;         (* arm_MUL X11 X5 X5 *)
  w 0xba0b018b;         (* arm_ADCS X11 X12 X11 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x9b067ccc;         (* arm_MUL X12 X6 X6 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba0601e6;         (* arm_ADCS X6 X15 X6 *)
  w 0x9b017c2d;         (* arm_MUL X13 X1 X1 *)
  w 0xba0d020d;         (* arm_ADCS X13 X16 X13 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba010281;         (* arm_ADCS X1 X20 X1 *)
  w 0x9b077cee;         (* arm_MUL X14 X7 X7 *)
  w 0xba0e02ce;         (* arm_ADCS X14 X22 X14 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0x9b037c63;         (* arm_MUL X3 X3 X3 *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0x93cc80d0;         (* arm_EXTR X16 X6 X12 32 *)
  w 0x93c681b1;         (* arm_EXTR X17 X13 X6 32 *)
  w 0xab0c0063;         (* arm_ADDS X3 X3 X12 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba010084;         (* arm_ADCS X4 X4 X1 *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0x9a1f0134;         (* arm_ADC X20 X9 XZR *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100273;         (* arm_SBCS X19 X19 X16 *)
  w 0xfa11014a;         (* arm_SBCS X10 X10 X17 *)
  w 0x93cd8035;         (* arm_EXTR X21 X1 X13 32 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x93c181d6;         (* arm_EXTR X22 X14 X1 32 *)
  w 0xfa16016b;         (* arm_SBCS X11 X11 X22 *)
  w 0x93ce80f7;         (* arm_EXTR X23 X7 X14 32 *)
  w 0xfa1700a5;         (* arm_SBCS X5 X5 X23 *)
  w 0xd360fcf8;         (* arm_LSR X24 X7 32 *)
  w 0xfa180294;         (* arm_SBCS X20 X20 X24 *)
  w 0xda1f03f9;         (* arm_NGC X25 XZR *)
  w 0xab0c020c;         (* arm_ADDS X12 X16 X12 *)
  w 0xba060226;         (* arm_ADCS X6 X17 X6 *)
  w 0xba0d02ad;         (* arm_ADCS X13 X21 X13 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0xba0e02ee;         (* arm_ADCS X14 X23 X14 *)
  w 0xba070307;         (* arm_ADCS X7 X24 X7 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0xab0f026f;         (* arm_ADDS X15 X19 X15 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0xba060084;         (* arm_ADCS X4 X4 X6 *)
  w 0xba0d0166;         (* arm_ADCS X6 X11 X13 *)
  w 0xba0100a1;         (* arm_ADCS X1 X5 X1 *)
  w 0xba0e0285;         (* arm_ADCS X5 X20 X14 *)
  w 0xba070327;         (* arm_ADCS X7 X25 X7 *)
  w 0x9a10032b;         (* arm_ADC X11 X25 X16 *)
  w 0xa94f37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
  w 0xa95043ee;         (* arm_LDP X14 X16 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9514ff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&272))) *)
  w 0xd37ffe74;         (* arm_LSR X20 X19 63 *)
  w 0x93d1fe73;         (* arm_EXTR X19 X19 X17 63 *)
  w 0x93d0fe31;         (* arm_EXTR X17 X17 X16 63 *)
  w 0x93cefe10;         (* arm_EXTR X16 X16 X14 63 *)
  w 0x93cdfdce;         (* arm_EXTR X14 X14 X13 63 *)
  w 0x93ccfdad;         (* arm_EXTR X13 X13 X12 63 *)
  w 0xd37ff98c;         (* arm_LSL X12 X12 1 *)
  w 0xab0c0063;         (* arm_ADDS X3 X3 X12 *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba100084;         (* arm_ADCS X4 X4 X16 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba1400a5;         (* arm_ADCS X5 X5 X20 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607cac;         (* arm_LSL X12 X5 32 *)
  w 0x93c580ed;         (* arm_EXTR X13 X7 X5 32 *)
  w 0xab0c00ee;         (* arm_ADDS X14 X7 X12 *)
  w 0xba0d00b0;         (* arm_ADCS X16 X5 X13 *)
  w 0x93c78171;         (* arm_EXTR X17 X11 X7 32 *)
  w 0xba1100e7;         (* arm_ADCS X7 X7 X17 *)
  w 0x9a1f0173;         (* arm_ADC X19 X11 XZR *)
  w 0xeb0c00a5;         (* arm_SUBS X5 X5 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b022b;         (* arm_SUB X11 X17 X11 *)
  w 0xfa0b020b;         (* arm_SBCS X11 X16 X11 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f026d;         (* arm_SBC X13 X19 XZR *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0xba0c01e5;         (* arm_ADCS X5 X15 X12 *)
  w 0xba0b014a;         (* arm_ADCS X10 X10 X11 *)
  w 0xba070084;         (* arm_ADCS X4 X4 X7 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xba1f0021;         (* arm_ADCS X1 X1 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0b;         (* arm_AND X11 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90c;         (* arm_AND X12 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0xba0b00a5;         (* arm_ADCS X5 X5 X11 *)
  w 0xba0c0147;         (* arm_ADCS X7 X10 X12 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0x9a080021;         (* arm_ADC X1 X1 X8 *)
  w 0xa9001743;         (* arm_STP X3 X5 X26 (Immediate_Offset (iword (&0))) *)
  w 0xa9011347;         (* arm_STP X7 X4 X26 (Immediate_Offset (iword (&16))) *)
  w 0xa9020746;         (* arm_STP X6 X1 X26 (Immediate_Offset (iword (&32))) *)
  w 0xa94f27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&240))) *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0xba0900a5;         (* arm_ADCS X5 X5 X9 *)
  w 0xa95027e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&256))) *)
  w 0xba0800e7;         (* arm_ADCS X7 X7 X8 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0xa95127e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&272))) *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0xba090021;         (* arm_ADCS X1 X1 X9 *)
  w 0xda9f33e9;         (* arm_CSETM X9 Condition_CS *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0x8a090108;         (* arm_AND X8 X8 X9 *)
  w 0xeb080063;         (* arm_SUBS X3 X3 X8 *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xfa0800a5;         (* arm_SBCS X5 X5 X8 *)
  w 0x92800028;         (* arm_MOVN X8 (word 1) 0 *)
  w 0x8a090108;         (* arm_AND X8 X8 X9 *)
  w 0xfa0800e7;         (* arm_SBCS X7 X7 X8 *)
  w 0xfa090084;         (* arm_SBCS X4 X4 X9 *)
  w 0xfa0900c6;         (* arm_SBCS X6 X6 X9 *)
  w 0xda090021;         (* arm_SBC X1 X1 X9 *)
  w 0xa90617e3;         (* arm_STP X3 X5 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90713e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&112))) *)
  w 0xa90807e6;         (* arm_STP X6 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9421fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b057c6a;         (* arm_MUL X10 X3 X5 *)
  w 0x9bc47c6b;         (* arm_UMULH X11 X3 X4 *)
  w 0x9b067c6c;         (* arm_MUL X12 X3 X6 *)
  w 0x9bc57c6d;         (* arm_UMULH X13 X3 X5 *)
  w 0x9b017c6e;         (* arm_MUL X14 X3 X1 *)
  w 0x9bc67c6f;         (* arm_UMULH X15 X3 X6 *)
  w 0x9bc17c70;         (* arm_UMULH X16 X3 X1 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0xab0b014a;         (* arm_ADDS X10 X10 X11 *)
  w 0xba0d018b;         (* arm_ADCS X11 X12 X13 *)
  w 0xba0f01cc;         (* arm_ADCS X12 X14 X15 *)
  w 0x9b077c6d;         (* arm_MUL X13 X3 X7 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9bc77c6e;         (* arm_UMULH X14 X3 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc57c90;         (* arm_UMULH X16 X4 X5 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x9b017c8f;         (* arm_MUL X15 X4 X1 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0x9bc67c91;         (* arm_UMULH X17 X4 X6 *)
  w 0x9bc17c93;         (* arm_UMULH X19 X4 X1 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9b067cb5;         (* arm_MUL X21 X5 X6 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0x9a1401ef;         (* arm_ADC X15 X15 X20 *)
  w 0x9b017cb0;         (* arm_MUL X16 X5 X1 *)
  w 0x9bc67cb1;         (* arm_UMULH X17 X5 X6 *)
  w 0x9b047c73;         (* arm_MUL X19 X3 X4 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xab1501ad;         (* arm_ADDS X13 X13 X21 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x9a1f03f0;         (* arm_ADC X16 XZR XZR *)
  w 0x9bc17cb4;         (* arm_UMULH X20 X5 X1 *)
  w 0x9bc37c75;         (* arm_UMULH X21 X3 X3 *)
  w 0x9bc77cb6;         (* arm_UMULH X22 X5 X7 *)
  w 0x9b017cd7;         (* arm_MUL X23 X6 X1 *)
  w 0xab1101ce;         (* arm_ADDS X14 X14 X17 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0x9a160210;         (* arm_ADC X16 X16 X22 *)
  w 0x9b047c91;         (* arm_MUL X17 X4 X4 *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab1701ef;         (* arm_ADDS X15 X15 X23 *)
  w 0x9b077cd4;         (* arm_MUL X20 X6 X7 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160210;         (* arm_ADDS X16 X16 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a160294;         (* arm_ADC X20 X20 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab130273;         (* arm_ADDS X19 X19 X19 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba040164;         (* arm_ADCS X4 X11 X4 *)
  w 0x9b057cab;         (* arm_MUL X11 X5 X5 *)
  w 0xba0b018b;         (* arm_ADCS X11 X12 X11 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x9b067ccc;         (* arm_MUL X12 X6 X6 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba0601e6;         (* arm_ADCS X6 X15 X6 *)
  w 0x9b017c2d;         (* arm_MUL X13 X1 X1 *)
  w 0xba0d020d;         (* arm_ADCS X13 X16 X13 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba010281;         (* arm_ADCS X1 X20 X1 *)
  w 0x9b077cee;         (* arm_MUL X14 X7 X7 *)
  w 0xba0e02ce;         (* arm_ADCS X14 X22 X14 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0x9b037c63;         (* arm_MUL X3 X3 X3 *)
  w 0xa9094fe3;         (* arm_STP X3 X19 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a13ea;         (* arm_STP X10 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b17eb;         (* arm_STP X11 X5 SP (Immediate_Offset (iword (&176))) *)
  w 0xa90c1bec;         (* arm_STP X12 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d07ed;         (* arm_STP X13 X1 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e1fee;         (* arm_STP X14 X7 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94623e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&96))) *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0xa9452fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94737ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9483be2;         (* arm_LDP X2 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc77c70;         (* arm_UMULH X16 X3 X7 *)
  w 0x9b077cb1;         (* arm_MUL X17 X5 X7 *)
  w 0x9bc77c93;         (* arm_UMULH X19 X4 X7 *)
  w 0x9bc77cb4;         (* arm_UMULH X20 X5 X7 *)
  w 0x9b087c75;         (* arm_MUL X21 X3 X8 *)
  w 0x9b087c96;         (* arm_MUL X22 X4 X8 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0xba130230;         (* arm_ADCS X16 X17 X19 *)
  w 0x9b077cd1;         (* arm_MUL X17 X6 X7 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9b077c33;         (* arm_MUL X19 X1 X7 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9b077d74;         (* arm_MUL X20 X11 X7 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bc77d77;         (* arm_UMULH X23 X11 X7 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b087cb8;         (* arm_MUL X24 X5 X8 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b087cd5;         (* arm_MUL X21 X6 X8 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9b087c35;         (* arm_MUL X21 X1 X8 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9b087d75;         (* arm_MUL X21 X11 X8 *)
  w 0xba1502f5;         (* arm_ADCS X21 X23 X21 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0c7c77;         (* arm_MUL X23 X3 X12 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x9bc87c79;         (* arm_UMULH X25 X3 X8 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bc87c99;         (* arm_UMULH X25 X4 X8 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bc87cb9;         (* arm_UMULH X25 X5 X8 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0x9bc87cd9;         (* arm_UMULH X25 X6 X8 *)
  w 0xba190294;         (* arm_ADCS X20 X20 X25 *)
  w 0x9bc87c39;         (* arm_UMULH X25 X1 X8 *)
  w 0xba1902b5;         (* arm_ADCS X21 X21 X25 *)
  w 0x9bc87d68;         (* arm_UMULH X8 X11 X8 *)
  w 0x9a0802c8;         (* arm_ADC X8 X22 X8 *)
  w 0xab170210;         (* arm_ADDS X16 X16 X23 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9b0c7cb6;         (* arm_MUL X22 X5 X12 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0c7c36;         (* arm_MUL X22 X1 X12 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0c7d76;         (* arm_MUL X22 X11 X12 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9b0d7c77;         (* arm_MUL X23 X3 X13 *)
  w 0x9b077c67;         (* arm_MUL X7 X3 X7 *)
  w 0x9bcc7c78;         (* arm_UMULH X24 X3 X12 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x9bcc7c98;         (* arm_UMULH X24 X4 X12 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x9bcc7cb8;         (* arm_UMULH X24 X5 X12 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bcc7cd8;         (* arm_UMULH X24 X6 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9bcc7c38;         (* arm_UMULH X24 X1 X12 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02cc;         (* arm_ADC X12 X22 X12 *)
  w 0xab170231;         (* arm_ADDS X17 X17 X23 *)
  w 0x9b0d7c96;         (* arm_MUL X22 X4 X13 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x9b0d7cb6;         (* arm_MUL X22 X5 X13 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b0d7cd6;         (* arm_MUL X22 X6 X13 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0d7c36;         (* arm_MUL X22 X1 X13 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0d7d76;         (* arm_MUL X22 X11 X13 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bcd7c77;         (* arm_UMULH X23 X3 X13 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0x9bcd7c97;         (* arm_UMULH X23 X4 X13 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9bcd7cb7;         (* arm_UMULH X23 X5 X13 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bcd7cd7;         (* arm_UMULH X23 X6 X13 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bcd7c37;         (* arm_UMULH X23 X1 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02cd;         (* arm_ADC X13 X22 X13 *)
  w 0x9b027c76;         (* arm_MUL X22 X3 X2 *)
  w 0xab160273;         (* arm_ADDS X19 X19 X22 *)
  w 0x9b027c96;         (* arm_MUL X22 X4 X2 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b027cb6;         (* arm_MUL X22 X5 X2 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b027cd6;         (* arm_MUL X22 X6 X2 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b027c36;         (* arm_MUL X22 X1 X2 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b027d76;         (* arm_MUL X22 X11 X2 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bc27c77;         (* arm_UMULH X23 X3 X2 *)
  w 0xab170294;         (* arm_ADDS X20 X20 X23 *)
  w 0x9bc27c97;         (* arm_UMULH X23 X4 X2 *)
  w 0xba1702b5;         (* arm_ADCS X21 X21 X23 *)
  w 0x9bc27cb7;         (* arm_UMULH X23 X5 X2 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0x9bc27cd7;         (* arm_UMULH X23 X6 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9bc27c37;         (* arm_UMULH X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0x9b0e7c76;         (* arm_MUL X22 X3 X14 *)
  w 0x9bce7c63;         (* arm_UMULH X3 X3 X14 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9b0e7c96;         (* arm_MUL X22 X4 X14 *)
  w 0xba1602b5;         (* arm_ADCS X21 X21 X22 *)
  w 0x9b0e7cb6;         (* arm_MUL X22 X5 X14 *)
  w 0xba160108;         (* arm_ADCS X8 X8 X22 *)
  w 0x9b0e7cd6;         (* arm_MUL X22 X6 X14 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x9b0e7c36;         (* arm_MUL X22 X1 X14 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x9b0e7d76;         (* arm_MUL X22 X11 X14 *)
  w 0xba160042;         (* arm_ADCS X2 X2 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0x9bce7c84;         (* arm_UMULH X4 X4 X14 *)
  w 0xab0302a3;         (* arm_ADDS X3 X21 X3 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9bce7ca5;         (* arm_UMULH X5 X5 X14 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bce7c21;         (* arm_UMULH X1 X1 X14 *)
  w 0xba010041;         (* arm_ADCS X1 X2 X1 *)
  w 0x9bce7d62;         (* arm_UMULH X2 X11 X14 *)
  w 0x9a0202c2;         (* arm_ADC X2 X22 X2 *)
  w 0xa9492fe8;         (* arm_LDP X8 X11 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b57ee;         (* arm_LDP X14 X21 SP (Immediate_Offset (iword (&176))) *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0xba0b01ef;         (* arm_ADCS X15 X15 X11 *)
  w 0xba0c0210;         (* arm_ADCS X16 X16 X12 *)
  w 0xba0d0231;         (* arm_ADCS X17 X17 X13 *)
  w 0xba0e0273;         (* arm_ADCS X19 X19 X14 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xa94c2fe8;         (* arm_LDP X8 X11 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e57ee;         (* arm_LDP X14 X21 SP (Immediate_Offset (iword (&224))) *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0xba0c00a5;         (* arm_ADCS X5 X5 X12 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xba0e0021;         (* arm_ADCS X1 X1 X14 *)
  w 0xba150042;         (* arm_ADCS X2 X2 X21 *)
  w 0x9a1f03f9;         (* arm_ADC X25 XZR XZR *)
  w 0xab0300e7;         (* arm_ADDS X7 X7 X3 *)
  w 0xba0401e8;         (* arm_ADCS X8 X15 X4 *)
  w 0xba05020b;         (* arm_ADCS X11 X16 X5 *)
  w 0xba06022c;         (* arm_ADCS X12 X17 X6 *)
  w 0xba01026d;         (* arm_ADCS X13 X19 X1 *)
  w 0xba02028e;         (* arm_ADCS X14 X20 X2 *)
  w 0x9a0a032f;         (* arm_ADC X15 X25 X10 *)
  w 0xd3607c70;         (* arm_LSL X16 X3 32 *)
  w 0x93c38091;         (* arm_EXTR X17 X4 X3 32 *)
  w 0xab030223;         (* arm_ADDS X3 X17 X3 *)
  w 0x93c480b3;         (* arm_EXTR X19 X5 X4 32 *)
  w 0xba040264;         (* arm_ADCS X4 X19 X4 *)
  w 0x93c580d4;         (* arm_EXTR X20 X6 X5 32 *)
  w 0xba050285;         (* arm_ADCS X5 X20 X5 *)
  w 0x93c68035;         (* arm_EXTR X21 X1 X6 32 *)
  w 0xba0602a6;         (* arm_ADCS X6 X21 X6 *)
  w 0x93c18056;         (* arm_EXTR X22 X2 X1 32 *)
  w 0xba0102c1;         (* arm_ADCS X1 X22 X1 *)
  w 0x93c28337;         (* arm_EXTR X23 X25 X2 32 *)
  w 0xba0202e2;         (* arm_ADCS X2 X23 X2 *)
  w 0x9a1f0338;         (* arm_ADC X24 X25 XZR *)
  w 0xab100108;         (* arm_ADDS X8 X8 X16 *)
  w 0xba030163;         (* arm_ADCS X3 X11 X3 *)
  w 0xba040184;         (* arm_ADCS X4 X12 X4 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0601c6;         (* arm_ADCS X6 X14 X6 *)
  w 0xba0101e1;         (* arm_ADCS X1 X15 X1 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0x9a1f030b;         (* arm_ADC X11 X24 XZR *)
  w 0xeb1000e7;         (* arm_SUBS X7 X7 X16 *)
  w 0xfa110108;         (* arm_SBCS X8 X8 X17 *)
  w 0xfa130063;         (* arm_SBCS X3 X3 X19 *)
  w 0xfa140084;         (* arm_SBCS X4 X4 X20 *)
  w 0xfa1500a5;         (* arm_SBCS X5 X5 X21 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0xfa170021;         (* arm_SBCS X1 X1 X23 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f016b;         (* arm_SBC X11 X11 XZR *)
  w 0xd3607c2c;         (* arm_LSL X12 X1 32 *)
  w 0x93c1804d;         (* arm_EXTR X13 X2 X1 32 *)
  w 0xab0c004e;         (* arm_ADDS X14 X2 X12 *)
  w 0xba0d002f;         (* arm_ADCS X15 X1 X13 *)
  w 0x93c28170;         (* arm_EXTR X16 X11 X2 32 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0171;         (* arm_ADC X17 X11 XZR *)
  w 0xeb0c0021;         (* arm_SUBS X1 X1 X12 *)
  w 0xfa0d01cc;         (* arm_SBCS X12 X14 X13 *)
  w 0xcb0b020b;         (* arm_SUB X11 X16 X11 *)
  w 0xfa0b01eb;         (* arm_SBCS X11 X15 X11 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f022d;         (* arm_SBC X13 X17 XZR *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0xba0c0107;         (* arm_ADCS X7 X8 X12 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba020082;         (* arm_ADCS X2 X4 X2 *)
  w 0xba0d00a4;         (* arm_ADCS X4 X5 X13 *)
  w 0xba1f00c5;         (* arm_ADCS X5 X6 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0x92607d0a;         (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  w 0x927ff90b;         (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  w 0xab090021;         (* arm_ADDS X1 X1 X9 *)
  w 0xba0a00e6;         (* arm_ADCS X6 X7 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0xa9031b41;         (* arm_STP X1 X6 X26 (Immediate_Offset (iword (&48))) *)
  w 0xa9040b43;         (* arm_STP X3 X2 X26 (Immediate_Offset (iword (&64))) *)
  w 0xa9051744;         (* arm_STP X4 X5 X26 (Immediate_Offset (iword (&80))) *)
  w 0xa95253f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9535bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&304))) *)
  w 0xa95463f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9556bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9567ffb;         (* arm_LDP X27 XZR SP (Immediate_Offset (iword (&352))) *)
  w 0x9105c3ff;         (* arm_ADD SP SP (rvalue (word 368)) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let p384_jscalarmulbase_alt_table_data =
  last p384_jscalarmulbase_alt_const_data_list;;

let P384_JSCALARMULBASE_ALT_EXEC =
  ARM_MK_EXEC_RULE p384_jscalarmulbase_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* The mixed addition with the base-point table scan interleaved:            *)
(* Lp384_jscalarmulbase_alt_p384_jmixadd_scan in                             *)
(* arm/p384/p384_jscalarmulbase_alt.S, the 3402 instructions (13608 bytes)   *)
(* at .text offset 0xfac, read from arm/p384/p384_jscalarmulbase_alt.o. They *)
(* have no relocations.                                                      *)
(*                                                                           *)
(* The routine is p384_jmixadd_alt, all 2514 of its instructions in order    *)
(* (register saves and restores included), with the 888 NEON instructions of *)
(* the constant-time selection of entry bf - 1 of the 64-entry row at x28    *)
(* into v0-v5 interleaved one at a time: six direct loads of entry 0, then   *)
(* for each entry 1..63 six ldr q, cmhi, add and six bit.                    *)
(*                                                                           *)
(* Theorems, the subroutine forms named ..._LEMMA rather than                *)
(* ..._SUBROUTINE_CORRECT / ..._SUBROUTINE_SAFE so that                      *)
(* tools/collect-specs.sh does not take them for function specifications:    *)
(*   P384_JSCALARMULBASE_ALT_MIXADD_SCAN_CORRECT (body)                      *)
(*   P384_JSCALARMULBASE_ALT_MIXADD_SCAN_SUBROUTINE_LEMMA (subroutine)       *)
(*   P384_JSCALARMULBASE_ALT_MIXADD_SCAN_SAFE (body)                         *)
(*   P384_JSCALARMULBASE_ALT_MIXADD_SCAN_SAFE_SUBROUTINE_LEMMA (subroutine)  *)
(*                                                                           *)
(* Proof: that of P384_JMIXADD_ALT_CORRECT, with each field operation        *)
(* instance (ARM_MACRO_SIM_ABBREV_TAC) extended by the scan state at its     *)
(* ends, and the core tactics (copies of those of bignum_sqr_p384_alt,       *)
(* bignum_mul_p384_alt and the sub instances) stepping the scan instructions *)
(* on the way (HMB_SCAN_STEPS_TAC, HMB_SCAN_ACCSTEPS_TAC). The scan state at *)
(* each point is computed from the code by abstract interpretation of its    *)
(* scan instructions (hmb_scan_analyse in                                    *)
(* arm/proofs/utils/p384_scalarmulbase_common.ml, with the other scan        *)
(* machinery).                                                               *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmulbase_alt_mixadd_scan_mc =
  let text,_,_ =
    load_elf_arm (load_file "arm/p384/p384_jscalarmulbase_alt.o") in
  define_word_list "p384_jscalarmulbase_alt_mixadd_scan_mc"
    (term_of_bytes (Bytes.sub text 0xfac 0x3528));;

let P384_JSCALARMULBASE_ALT_MIXADD_SCAN_EXEC =
  ARM_MK_EXEC_RULE p384_jscalarmulbase_alt_mixadd_scan_mc;;

(* ------------------------------------------------------------------------- *)
(* The core tactics of bignum_sqr_p384_alt.ml and bignum_mul_p384_alt.ml     *)
(* (BIGNUM_SQR_P384_ALT_TAC, BIGNUM_MUL_P384_ALT_TAC), copied unchanged      *)
(* except for the names, the scan description sc in place of the EXEC, and   *)
(* ARM_ACCSTEPS_TAC / ARM_STEPS_TAC replaced by the scan-aware               *)
(* HMB_SCAN_ACCSTEPS_TAC / HMB_SCAN_STEPS_TAC. The lemmas they use           *)
(* (p384_shl32_lemma etc.) are the ones loaded with those files.             *)
(* ------------------------------------------------------------------------- *)

let HMB_SCAN_SQR_P384_ALT_TAC sc =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** The 12-word square l + 2^384 * h, doubling the cross products ***)

  HMB_SCAN_ACCSTEPS_TAC sc (1--97) (1--97) THEN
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

  HMB_SCAN_ACCSTEPS_TAC sc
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

  HMB_SCAN_ACCSTEPS_TAC sc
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

  HMB_SCAN_ACCSTEPS_TAC sc (158--163) (154--166) THEN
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

let HMB_SCAN_MUL_P384_ALT_TAC sc =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** The 12-word product l + 2^384 * h, by operand scanning ***)

  HMB_SCAN_ACCSTEPS_TAC sc (1--150) (1--150) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `m * n =
    bignum_of_wordlist
     [mullo_s9; sum_s28; sum_s52; sum_s77; sum_s102; sum_s128;
      sum_s141; sum_s142; sum_s144; sum_s146; sum_s148; sum_s150]`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The first fold r1 = l + c * h + 2^384, with s = 2^32 * h in the   ***)
  (*** shifts. The 2^384 is the constant 1 added into the carry out of   ***)
  (*** l + h, and that addition (step 157) never carries. The top        ***)
  (*** carries are in effect discarded, which is justified by both sides ***)
  (*** being < 2^576 (they are in fact both zero here).                  ***)

  HMB_SCAN_ACCSTEPS_TAC sc
   ((151--157) @ [160;162;164;166;168;170] @ (172--188))
   (151--188) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s180; sum_s181; sum_s182; sum_s183; sum_s184; sum_s185;
        sum_s186; sum_s187; sum_s188]):real =
    &(bignum_of_wordlist
       [mullo_s9; sum_s28; sum_s52; sum_s77; sum_s102; sum_s128]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist
       [sum_s141; sum_s142; sum_s144; sum_s146; sum_s148; sum_s150]) +
    &2 pow 384`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`576`; `carry_s188:bool`; `carry_s179:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL [`sum_s141:int64`; `sum_s142:int64`; `sum_s144:int64`;
                    `sum_s146:int64`; `sum_s148:int64`; `sum_s150:int64`]
             p384_shift6_lemma) THEN
      ACCUMULATOR_POP_ASSUM_LIST(fun ths ->
        let ths1,ths2 =
          partition (fun th -> mem `carry_s157:bool` (frees(concl th))) ths in
        MP_TAC(end_itlist CONJ (DECARRY_RULE ths1 @ ths2))) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The part g = r1 DIV 2^384 has a top word g2 <= 1, and g >= 1 ***)

  SUBGOAL_THEN `val(sum_s188:int64) <= 1` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; GSYM REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c + d`) o
      concl)) THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`mullo_s9:int64`; `sum_s28:int64`; `sum_s52:int64`; `sum_s77:int64`;
      `sum_s102:int64`; `sum_s128:int64`; `sum_s141:int64`; `sum_s142:int64`;
      `sum_s144:int64`; `sum_s146:int64`; `sum_s148:int64`;
      `sum_s150:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= bignum_of_wordlist [sum_s186; sum_s187; sum_s188]`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c + d`) o
      concl)) THEN
    MP_TAC(ISPEC
     `[sum_s180:int64; sum_s181; sum_s182; sum_s183; sum_s184; sum_s185]`
     BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_X_ASSUM(MP_TAC o
      check (fun th -> is_eq(concl th) && rand(concl th) = `0`)) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The second fold t = r + c * g where r = r1 MOD 2^384 ***)

  HMB_SCAN_ACCSTEPS_TAC sc
   [191;192;194;195;196;197;199;200;201;202;203;204;205;206;207]
   (189--207) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  FIRST_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_sub_lemma th])) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s202; sum_s203; sum_s204; sum_s205; sum_s206; sum_s207]) +
    &2 pow 384 * &(bitval carry_s207):real =
    &(bignum_of_wordlist
       [sum_s180; sum_s181; sum_s182; sum_s183; sum_s184; sum_s185]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist [sum_s186; sum_s187; sum_s188])`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`sum_s186:int64`; `sum_s187:int64`; `sum_s188:int64`]
           p384_shift3_lemma) THEN
    UNDISCH_TAC `val(sum_s188:int64) <= 1` THEN
    DISCH_THEN(fun bth ->
      ANTS_TAC THENL [MP_TAC bth THEN ARITH_TAC; ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        GEN_DECARRY_RULE [REWRITE_RULE[GSYM REAL_OF_NUM_LE] bth])) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The final correction, adding p_384 modulo 2^384 when the carry ***)
  (*** out of t is clear, i.e. returning t - c if t < 2^384, else     ***)
  (*** t - 2^384. The mask from csetm is turned into a bitval form.   ***)

  HMB_SCAN_STEPS_TAC sc [208] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
  HMB_SCAN_ACCSTEPS_TAC sc (212--217) (209--220) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN

  (*** Since m * n = (h + g - 1) * p_384 + t - c, the quotient is      ***)
  (*** h + g - 1 + b and the remainder t - c * (1 - b) where b is the  ***)
  (*** carry, i.e. bit 384 of t; c <= t < 2^384 + c * g gives its range ***)

  CONV_TAC SYM_CONV THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_REM] THEN
  MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC
   `&(bignum_of_wordlist
       [sum_s141; sum_s142; sum_s144; sum_s146; sum_s148; sum_s150]) +
    &(bignum_of_wordlist [sum_s186; sum_s187; sum_s188]) - &1 +
    &(bitval carry_s207):int` THEN
  REWRITE_TAC[INT_ABS_NUM; INT_POS] THEN
  REWRITE_TAC[int_eq; int_lt; int_add_th; int_mul_th; int_sub_th;
              int_of_num_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!a:real. x = q * p + a /\ (&0 <= a /\ a < p) /\ p < &2 pow 384 /\
             (&0 <= z /\ z < &2 pow 384) /\
             ((&0 <= z /\ z < &2 pow 384) /\ (&0 <= a /\ a < &2 pow 384)
              ==> z = a)
             ==> x = q * p + z /\ z < p`) THEN
  EXISTS_TAC
   `&(bignum_of_wordlist
       [sum_s202; sum_s203; sum_s204; sum_s205; sum_s206; sum_s207]) -
    (&1 - &(bitval carry_s207)) *
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1):real` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,6)] THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c + d`) o
      concl)) THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l) + b:real = a`) o concl)) THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,3)] THEN
    REWRITE_TAC[p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l) + b:real = a`) o concl)) THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `1 <= bignum_of_wordlist l`) o concl)) THEN
    MAP_EVERY (fun l -> MP_TAC(ISPEC l BIGNUM_OF_WORDLIST_BOUND_LENGTH))
     [`[sum_s186:int64; sum_s187; sum_s188]`;
      `[sum_s180:int64; sum_s181; sum_s182; sum_s183; sum_s184; sum_s185]`;
      `[sum_s202:int64; sum_s203; sum_s204; sum_s205; sum_s206;
        sum_s207]`] THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    BOOL_CASES_TAC `carry_s207:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  BOOL_CASES_TAC `carry_s207:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

(* ------------------------------------------------------------------------- *)
(* The scan registers: the selected entry in v0-v5, the mask in v22, the     *)
(* counter in v23, bf in v24 and 1 in v25, and the entries loaded by the two *)
(* scan loops of the main code in v16-v21. The scan of the mixed addition:   *)
(* its 888 scan instructions, with the row pointer in x28.                   *)
(* ------------------------------------------------------------------------- *)

let hmb_regs =
  {scan_acc = 0; scan_ld = 16; scan_mask = 22; scan_cnt = 23;
   scan_bf = 24; scan_one = 25};;

let hmb_mixadd_scan =
  hmb_scan_analyse hmb_regs "X28" p384_jscalarmulbase_alt_mixadd_scan_mc
    P384_JSCALARMULBASE_ALT_MIXADD_SCAN_EXEC 888;;

let hmb_scan_qmaych =
  "MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23]";;

(* ------------------------------------------------------------------------- *)
(* Local variables and field operation instances, as in p384_jmixadd_alt.ml  *)
(* with the scan state at the ends of each instance.                         *)
(* ------------------------------------------------------------------------- *)

let hmb_scan_lvs =
 ["x_1",[`X26`;`0`];
  "y_1",[`X26`;`48`];
  "z_1",[`X26`;`96`];
  "x_2",[`X27`;`0`];
  "y_2",[`X27`;`48`];
  "x_3",[`X0`;`0`];
  "y_3",[`X0`;`48`];
  "z_3",[`X0`;`96`];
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

let hmb_scan_sqr_template p0 p1 = parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1.
    !n. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,0x3528) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_jscalarmulbase_alt_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X0 s = read X0 t /\\
              read X26 s = read X26 t /\\
              read X27 s = read X27 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              n)
         (\\s. read PC s = pcout /\\
              read(memory :> bytes(word_add (read p3 t) (word n3),
                   8 * 6)) s = (n EXP 2) MOD p_384 /\\
              %s)
         (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10;
                     X11; X12; X13; X14; X15; X16; X17; X19; X20;
                     X21; X22; X23; X24; X25] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  (hmb_scan_state hmb_mixadd_scan p0 "s")
  (hmb_scan_state hmb_mixadd_scan p1 "s") hmb_scan_qmaych);;

let hmb_scan_mul_template p0 p1 = parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,0x3528) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_jscalarmulbase_alt_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X0 s = read X0 t /\\
              read X26 s = read X26 t /\\
              read X27 s = read X27 t /\\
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
                     X20; X21; X22; X23; X24; X25] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  (hmb_scan_state hmb_mixadd_scan p0 "s")
  (hmb_scan_state hmb_mixadd_scan p1 "s") hmb_scan_qmaych);;

let hmb_scan_sub_template p0 p1 = parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,0x3528) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_jscalarmulbase_alt_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X0 s = read X0 t /\\
              read X26 s = read X26 t /\\
              read X27 s = read X27 t /\\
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
  (hmb_scan_state hmb_mixadd_scan p0 "s")
  (hmb_scan_state hmb_mixadd_scan p1 "s") hmb_scan_qmaych);;

(* The core of LOCAL_SUB_P384_TAC in p384_jmixadd_alt.ml, with the
   scan-aware stepping *)

let HMB_SCAN_SUB_P384_TAC sc =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  HMB_SCAN_ACCSTEPS_TAC sc (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST
     (MP_TAC o end_itlist CONJ o HMB_SCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  HMB_SCAN_STEPS_TAC sc [13] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN

  HMB_SCAN_ACCSTEPS_TAC sc (14--27) (14--27) THEN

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
  ACCUMULATOR_POP_ASSUM_LIST
   (MP_TAC o end_itlist CONJ o HMB_SCAN_DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

let LOCAL_SQR_SCAN_TAC =
  HMB_SCAN_MACRO_SIM_ABBREV_TAC hmb_mixadd_scan hmb_scan_lvs 166
    hmb_scan_sqr_template
    (HMB_SCAN_CORE_PREP_TAC THEN
     HMB_SCAN_SQR_P384_ALT_TAC hmb_mixadd_scan);;

let LOCAL_MUL_SCAN_TAC =
  HMB_SCAN_MACRO_SIM_ABBREV_TAC hmb_mixadd_scan hmb_scan_lvs 220
    hmb_scan_mul_template
    (HMB_SCAN_CORE_PREP_TAC THEN
     HMB_SCAN_MUL_P384_ALT_TAC hmb_mixadd_scan);;

let LOCAL_SUB_SCAN_TAC =
  HMB_SCAN_MACRO_SIM_ABBREV_TAC hmb_mixadd_scan hmb_scan_lvs 27
    hmb_scan_sub_template
    (HMB_SCAN_CORE_PREP_TAC THEN
     HMB_SCAN_SUB_P384_TAC hmb_mixadd_scan);;

(* ------------------------------------------------------------------------- *)
(* The mixed addition with the scan, the body (after the register saves).    *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_ALT_MIXADD_SCAN_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,288))
            [(word pc,0x3528); (p1,144); (p2,96); (p3,144); (row,6144)] /\
        nonoverlapping (p3,144) (word pc,0x3528) /\
        nonoverlapping (p3,144) (row,6144) /\
        1 <= val bf /\ val bf <= 64
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    p384_jscalarmulbase_alt_mixadd_scan_mc /\
                  read PC s = word(pc + 0x18) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  read X28 s = row /\
                  read Q24 s = word_duplicate (bf:int64) /\
                  read Q23 s = word_duplicate (word 1:int64) /\
                  read Q25 s = word_duplicate (word 1:int64) /\
                  bignum_triple_from_memory (p1,6) s = t1 /\
                  bignum_pair_from_memory (p2,6) s = t2)
             (\s. read PC s = word (pc + 0x350c) /\
                  (!P1 P2. represents_plain_p384 P1 t1 /\
                           represents2_plain_p384 P2 t2 /\
                           ~(P1 = P2)
                           ==> represents_plain_p384
                                (group_mul p384_group P1 P2)
                                (bignum_triple_from_memory(p3,6) s)) /\
                  read Q0 s = hmb_sel_entry row (val bf) 0 s /\
                  read Q1 s = hmb_sel_entry row (val bf) 1 s /\
                  read Q2 s = hmb_sel_entry row (val bf) 2 s /\
                  read Q3 s = hmb_sel_entry row (val bf) 3 s /\
                  read Q4 s = hmb_sel_entry row (val bf) 4 s /\
                  read Q5 s = hmb_sel_entry row (val bf) 5 s /\
                  read Q24 s = word_duplicate bf /\
                  read Q25 s = word_duplicate (word 1:int64))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20;
                      X21; X22; X23; X24; X25; X26; X27] ,,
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
   `read (memory :> bytes (stackpointer,8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "resy_"
   `read (memory :> bytes (word_add stackpointer (word 192),8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "resz_"
   `read (memory :> bytes (word_add stackpointer (word 240),8 * 6)) s20` THEN
  HMB_SCAN_STEPS_TAC hmb_mixadd_scan (21--72) THEN
  HMB_SCAN_SEL_TO_ENTRY_TAC THEN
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
(* hmb_sel_entry is expanded in both the goal and the body theorem first, so *)
(* that the epilogue steps carry the memory reads to the final state.        *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_ALT_MIXADD_SCAN_SUBROUTINE_LEMMA = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word 368),368))
          [(word pc,0x3528); (p1,144); (p2,96); (p3,144); (row,6144)] /\
      nonoverlapping (p3,144) (word pc,0x3528) /\
      nonoverlapping (p3,144) (row,6144) /\
      1 <= val bf /\ val bf <= 64
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc)
                  p384_jscalarmulbase_alt_mixadd_scan_mc /\
                read PC s = word pc /\ read SP s = stackpointer /\
                read X30 s = returnaddress /\ C_ARGUMENTS [p3; p1; p2] s /\
                read X28 s = row /\ read Q24 s = word_duplicate (bf:int64) /\
                read Q23 s = word_duplicate (word 1:int64) /\
                read Q25 s = word_duplicate (word 1:int64) /\
                bignum_triple_from_memory (p1,6) s = t1 /\
                bignum_pair_from_memory (p2,6) s = t2)
           (\s. read PC s = returnaddress /\
                (!P1 P2. represents_plain_p384 P1 t1 /\
                         represents2_plain_p384 P2 t2 /\ ~(P1 = P2)
                         ==> represents_plain_p384 (group_mul p384_group P1 P2)
                               (bignum_triple_from_memory(p3,6) s)) /\
                read Q0 s = hmb_sel_entry row (val bf) 0 s /\
                read Q1 s = hmb_sel_entry row (val bf) 1 s /\
                read Q2 s = hmb_sel_entry row (val bf) 2 s /\
                read Q3 s = hmb_sel_entry row (val bf) 3 s /\
                read Q4 s = hmb_sel_entry row (val bf) 4 s /\
                read Q5 s = hmb_sel_entry row (val bf) 5 s /\
                read Q24 s = word_duplicate bf /\
                read Q25 s = word_duplicate (word 1:int64))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(p3,144);
                       memory :> bytes(word_sub stackpointer (word 368),368)])`,
  REWRITE_TAC[hmb_sel_entry] THEN
  ARM_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_ALT_MIXADD_SCAN_EXEC
   (REWRITE_RULE[hmb_sel_entry] P384_JSCALARMULBASE_ALT_MIXADD_SCAN_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27]` 368);;

(* ------------------------------------------------------------------------- *)
(* The straight-line pieces of the main code, by the proofs of the shared    *)
(* file: the scalar preparation (HMB_PREP_A, HMB_PREP_B), the digit          *)
(* computation (HMB_DIGITS), the two scan loops for the first two lookups    *)
(* (HMB_SEL_TOP, HMB_SEL_ROW6) and the five storeentry blocks, which store   *)
(* the selected entry in v0-v5 to the stack, negating y (p_384 - y) if the   *)
(* mask is all ones: to acc after the first scan loop, to tabent after the   *)
(* second, at the head of the outer loop and after its first addition, and   *)
(* in the inner loop. The last two follow a mixed addition with scan, so     *)
(* they are in the form of HMB_STOREENTRY_RULE.                              *)
(* ------------------------------------------------------------------------- *)

let HMB_PREP_A = HMB_PREP_A_PROVE P384_JSCALARMULBASE_ALT_EXEC;;
let HMB_PREP_B = HMB_PREP_B_PROVE P384_JSCALARMULBASE_ALT_EXEC;;
let HMB_DIGITS = HMB_DIGITS_PROVE P384_JSCALARMULBASE_ALT_EXEC;;

let HMB_SEL_TOP =
  HMB_SEL_PROVE hmb_regs P384_JSCALARMULBASE_ALT_EXEC 0xb30 32;;
let HMB_SEL_ROW6 =
  HMB_SEL_PROVE hmb_regs P384_JSCALARMULBASE_ALT_EXEC 0xc0c 64;;

let HMB_STOREENTRY_ACC =
  HMB_STOREENTRY_PROVE hmb_regs P384_JSCALARMULBASE_ALT_EXEC 0xb68 0 `X2`;;
let HMB_STOREENTRY_ROW6 =
  HMB_STOREENTRY_PROVE hmb_regs P384_JSCALARMULBASE_ALT_EXEC 0xc44 144 `X2`;;
let HMB_STOREENTRY_HEAD =
  HMB_STOREENTRY_PROVE hmb_regs P384_JSCALARMULBASE_ALT_EXEC 0xcb8 144 `X29`;;
let HMB_STOREENTRY_OUTER =
  HMB_STOREENTRY_RULE
   (HMB_STOREENTRY_PROVE hmb_regs P384_JSCALARMULBASE_ALT_EXEC 0xd4c 144
     `X29`);;
let HMB_STOREENTRY_INNER =
  HMB_STOREENTRY_RULE
   (HMB_STOREENTRY_PROVE hmb_regs P384_JSCALARMULBASE_ALT_EXEC 0xddc 144
     `X29`);;

(* ------------------------------------------------------------------------- *)
(* The precomputed table: the top row (block 7, 32 entries), rows for the    *)
(* blocks 6, 5, ..., 0 (64 entries each) and -G.                             *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_ALT_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p384_jscalarmulbase_alt_table_data <=>
   read (memory :> bytes(tab,46176)) s =
   num_of_bytelist p384_jscalarmulbase_alt_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` p384_jscalarmulbase_alt_table_data)]);;

let hmb_entry_represents2_thms =
  HMB_NEG_G_REPRESENTS2 ::
  flat(map (fun m -> map (HMB_ENTRY_REPRESENTS2 m)
                         (0--(1 lsl (hmb_teeth_ml m - 1) - 1)))
           (0--7));;

let P384_JSCALARMULBASE_ALT_TABLE_LEMMA = time prove
 (`read (memory :> bytes(wpc,46176)) s =
   num_of_bytelist p384_jscalarmulbase_alt_table_data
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
  HMB_TABLE_TAC P384_JSCALARMULBASE_ALT_BYTES_LOADED_DATA
    p384_jscalarmulbase_alt_table_data hmb_entry_represents2_thms);;

(* The storeentry blocks of the main proof (HMB_STORE_ENTRY_TAC), with this  *)
(* table and the frame at stackpointer + 368.                                *)

let HMB_STORE_TAC =
  HMB_STORE_ENTRY_TAC P384_JSCALARMULBASE_ALT_EXEC
   P384_JSCALARMULBASE_ALT_TABLE_LEMMA represents2_plain_p384 368;;

(* ------------------------------------------------------------------------- *)
(* The two local subroutines: the copy of p384_jdouble_alt and the mixed     *)
(* addition with the interleaved table scan.                                 *)
(* ------------------------------------------------------------------------- *)

let hmb_jdouble_offset = 0x44d4 and hmb_mixadd_scan_offset = 0xfac;;

let hmb_mc = SPECL [`pc:num`; `tables:num`] p384_jscalarmulbase_alt_mc;;

(* p384_jdouble_alt with the return and stack frame added, as in
   P384_JDOUBLE_ALT_SUBROUTINE_CORRECT, but with the exact frame of
   P384_JDOUBLE_ALT_CORRECT, which leaves the SIMD registers alone. *)

let HMB_JDOUBLE_LEMMA = prove
 (`!p3 p1 t1 pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 368),368))
            [(word pc,0x1a68); (p1,144); (p3,144)] /\
        nonoverlapping (p3,144) (word pc,0x1a68)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [p3; p1] s /\
                  bignum_triple_from_memory (p1,6) s = t1)
             (\s. read PC s = returnaddress /\
                  !P. represents_plain_p384 P t1
                      ==> represents_plain_p384 (group_mul p384_group P P)
                            (bignum_triple_from_memory(p3,6) s))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(word_sub stackpointer (word 368),368)])`,
  ARM_ADD_RETURN_STACK_TAC P384_JDOUBLE_ALT_EXEC
   P384_JDOUBLE_ALT_CORRECT
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27]` 368);;

let LOCAL_JDOUBLE_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory] HMB_JDOUBLE_LEMMA) in
  ARM_SUBROUTINE_SIM_TAC
   (hmb_mc,P384_JSCALARMULBASE_ALT_EXEC,hmb_jdouble_offset,
    p384_jdouble_alt_mc,th)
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
      (REWRITE_RULE[hmb_sel_entry; bignum_triple_from_memory;
                    bignum_pair_from_memory; HMB_DUP1]
       P384_JSCALARMULBASE_ALT_MIXADD_SCAN_SUBROUTINE_LEMMA) in
  fun bf ->
    ARM_SUBROUTINE_SIM_TAC
     (hmb_mc,P384_JSCALARMULBASE_ALT_EXEC,hmb_mixadd_scan_offset,
      p384_jscalarmulbase_alt_mixadd_scan_mc,th)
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

(* ------------------------------------------------------------------------- *)
(* The stack frame of the main body, whose stack pointer is stackpointer +   *)
(* 368: acc (XA, YA, ZA), tabent (XT, YT), fixup (XB, YB, ZB) and the        *)
(* digits, at the offsets 0, 144, 240 and 384 from it as in the code.        *)
(* ------------------------------------------------------------------------- *)

let HMB_DIGITS_READ_SP = SPEC `752` HMB_DIGITS_READ_OFFSET;;

let HMB_ABBREV_ACC_TAB_TAC =
  HMB_ABBREV_STACK_TAC "s0"
   [("XA",368); ("YA",416); ("ZA",464); ("XT",512); ("YT",560)];;

let HMB_ABBREV_ACC_TAC sname suffix =
  HMB_ABBREV_STACK_TAC sname
   (map (fun (v,ofs) -> v ^ suffix,ofs)
        [("XA",368); ("YA",416); ("ZA",464)]);;

let HMB_ABBREV_ACCB_TAC sname =
  HMB_ABBREV_STACK_TAC sname [("XB",608); ("YB",656); ("ZB",704)];;

(* ------------------------------------------------------------------------- *)
(* The inner loop over the blocks 6, ..., 1 at position i: the additions of  *)
(* d(6,i), ..., d(1,i) with the scans for d(5,i), ..., d(0,i), then the      *)
(* addition of d(0,i) with the scan of the top row for the next position.    *)
(* ------------------------------------------------------------------------- *)

let HMB_INNER = prove
 (`!pc tables stackpointer u i.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (stackpointer,1664))
         [(word pc,0x5f3c); (word tables,46176)] /\
     2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 7
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_jscalarmulbase_alt_mc pc tables) /\
               read PC s = word(pc + 0xdb4) /\
               read SP s = word_add stackpointer (word 368) /\
               read X19 s = word tables /\
               read X28 s = word_add (word tables) (word 3072) /\
               read X22 s =
               word_add stackpointer (word(752 + 16 * (8 * (6 - i) + 2))) /\
               read Q25 s = word_duplicate (word 1:int64) /\
               read (memory :> bytes(word_add stackpointer (word 752),912)) s =
               hmb_digits u /\
               read (memory :> bytes(word tables,46176)) s =
               num_of_bytelist p384_jscalarmulbase_alt_table_data /\
               represents_plain_p384
                (group_zpow p384_group G_384 (hmb_acc u i 7))
                (read (memory :> bytes(word_add stackpointer (word 368),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 416),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s) /\
               represents2_plain_p384
                (group_zpow p384_group G_384 (hmb_comb u 6 i))
                (read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s))
          (\s. read PC s = word(pc + 0xe6c) /\
               read X28 s = word tables /\
               read X22 s =
               word_add stackpointer (word(752 + 16 * (8 * (7 - i) + 1))) /\
               read X29 s = hmb_pmask u (8 * (7 - i)) /\
               read Q0 s = hmb_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 0 s /\
               read Q1 s = hmb_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 1 s /\
               read Q2 s = hmb_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 2 s /\
               read Q3 s = hmb_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 3 s /\
               read Q4 s = hmb_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 4 s /\
               read Q5 s = hmb_sel_entry (word tables)
                             (val(hmb_pbf u (8 * (7 - i)))) 5 s /\
               read Q25 s = word_duplicate (word 1:int64) /\
               represents_plain_p384
                (group_zpow p384_group G_384 (hmb_acc u i 0))
                (read (memory :> bytes(word_add stackpointer (word 368),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 416),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X22; X23; X28; X29; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,608)])`,
  MAP_EVERY X_GEN_TAC
   [`pc:num`; `tables:num`; `stackpointer:int64`; `u:num`; `i:num`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PUP_TAC `6` `pc + 0xdb8` `pc + 0xe48`
   `\t s. (read SP s = word_add stackpointer (word 368) /\
           read X19 s = word tables /\
           read X28 s = word_add (word tables) (word(3072 + 6144 * t)) /\
           read X22 s =
           word_add stackpointer (word(752 + 16 * (8 * (6 - i) + 2 + t))) /\
           read X23 s = word(6 - t) /\
           read Q25 s = word_duplicate (word 1:int64) /\
           read (memory :> bytes(word_add stackpointer (word 752),912)) s =
           hmb_digits u /\
           read (memory :> bytes(word tables,46176)) s =
           num_of_bytelist p384_jscalarmulbase_alt_table_data /\
           represents_plain_p384
            (group_zpow p384_group G_384 (hmb_acc u i (7 - t)))
            (read (memory :> bytes(word_add stackpointer (word 368),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 416),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s) /\
           represents2_plain_p384
            (group_zpow p384_group G_384 (hmb_comb u (6 - t) i))
            (read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s)) /\
          (read ZF s <=> t = 6)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_0] THEN ASM_REWRITE_TAC[];

    (*** The loop body ***)

    X_GEN_TAC `t:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HMB_DUP1]) THEN HMB_ABBREV_ACC_TAB_TAC THEN
    MP_TAC(SPECL [`stackpointer:int64`; `u:num`; `s0:armstate`;
                  `8 * (6 - i) + 2 + t`] HMB_DIGITS_READ_SP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`u:num`; `i:num`; `t:num`] HMB_PAIR_INNER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    ABBREV_TAC `bf:int64 = word(hmb_idx u (5 - t) i + 1)` THEN
    ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (1--9) THEN
    SUBGOAL_THEN
     `word_add (word_add (word tables) (word (3072 + 6144 * t)))
               (word 6144):int64 =
      word_add (word tables) (word(3072 + 6144 * (t + 1))) /\
      word_add (word_add stackpointer
                 (word (752 + 16 * (8 * (6 - i) + 2 + t))))
               (word 16):int64 =
      word_add stackpointer (word(752 + 16 * (8 * (6 - i) + 2 + (t + 1))))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [CONJ_TAC THEN HMB_PTR_EQ_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM HMB_DUP_JOIN]) THEN
    MP_TAC(SPECL [`u:num`; `5 - t`; `i:num`] HMB_VAL_BF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    LOCAL_MIXADD_SCAN_TAC `bf:int64` 10 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
    HMB_STORE_TAC HMB_STOREENTRY_INNER "s10" `u:num` (`5 - t`,`i:num`)
      (Some `t + 1`) THEN
    ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (12--12) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `word_sub (word (6 - t)) (word 1):int64 = word(5 - t)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `6 - t = (5 - t) + 1` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[HMB_DUP1] THEN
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
    ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The exit: the addition of d(0,i) and the scan of the top row ***)

    SUBGOAL_THEN `8 * (6 - i) + 2 + 6 = 8 * (7 - i)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `7 - 6 = 1 /\ 6 - 6 = 0`] THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HMB_DUP1]) THEN HMB_ABBREV_ACC_TAB_TAC THEN
    MP_TAC(SPECL [`stackpointer:int64`; `u:num`; `s0:armstate`;
                  `8 * (7 - i)`] HMB_DIGITS_READ_SP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    ABBREV_TAC `bf = hmb_pbf u (8 * (7 - i))` THEN
    MP_TAC(SPECL [`u:num`; `8 * (7 - i)`] HMB_PBF_RANGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (1--9) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM HMB_DUP_JOIN]) THEN
    LOCAL_MIXADD_SCAN_TAC `bf:int64` 10 THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[hmb_sel_entry; HMB_SEL_OFFSETS] THEN
    ASM_REWRITE_TAC[HMB_DUP1] THEN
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

let HMB_REPRESENTS_NEGATION_ALT = prove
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
  FIRST_ASSUM(MP_TAC o MATCH_MP HMB_REPRESENTS_NEGATION_ALT) THEN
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
 `\j s. (read SP s = word_add stackpointer (word 368) /\
         read X19 s = word tables /\
         read X20 s = word(6 - j) /\
         read X21 s = res /\
         read X22 s =
         word_add stackpointer (word(752 + 16 * (8 * (j + 1) + 1))) /\
         read X24 s = word(bitval(hmb_even n)) /\
         read X25 s = word(bitval(hmb_fold n)) /\
         read X28 s = word tables /\
         read X29 s = hmb_pmask (hmb_u n) (8 * (j + 1)) /\
         read Q0 s = hmb_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 0 s /\
         read Q1 s = hmb_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 1 s /\
         read Q2 s = hmb_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 2 s /\
         read Q3 s = hmb_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 3 s /\
         read Q4 s = hmb_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 4 s /\
         read Q5 s = hmb_sel_entry (word tables)
                       (val(hmb_pbf (hmb_u n) (8 * (j + 1)))) 5 s /\
         read Q25 s = word_duplicate (word 1:int64) /\
         read (memory :> bytes(word_add stackpointer (word 752),912)) s =
         hmb_digits (hmb_u n) /\
         read (memory :> bytes(word tables,46176)) s =
         num_of_bytelist p384_jscalarmulbase_alt_table_data /\
         represents_plain_p384
          (group_zpow p384_group G_384 (hmb_acc (hmb_u n) (6 - j) 0))
          (read (memory :> bytes(word_add stackpointer (word 368),8 * 6)) s,
           read (memory :> bytes(word_add stackpointer (word 416),8 * 6)) s,
           read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s)) /\
        (read ZF s <=> j = 6)`;;

(* ------------------------------------------------------------------------- *)
(* Helpers for the main proof.                                               *)
(* ------------------------------------------------------------------------- *)

let hmb_is_tabmem sname th =
  free_in (mk_var(sname,`:armstate`)) (concl th) &&
  free_in `p384_jscalarmulbase_alt_table_data` (concl th);;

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
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_ALT_EXEC "s1" THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS]
    (SPECL [`res:int64`; `n:num`; `pc:num`; `tables:num`] HMB_PREP_B)) THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_ALT_EXEC "s2" THEN

  (*** The digit recoding ***)

  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),r)))
   [("h0",`read X3 s2`); ("h1",`read X4 s2`); ("h2",`read X5 s2`);
    ("h3",`read X6 s2`); ("h4",`read X7 s2`); ("h5",`read X8 s2`)] THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 368):int64`;
            `h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`; `h4:int64`;
            `h5:int64`; `word 1:int64`] HMB_DIGITS)) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_ALT_EXEC "s3" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HMB_BIGNUM_TOP1]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `bignum_of_wordlist [h0; h1; h2; h3; h4; h5] = hmb_kf n DIV 2`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM hmb_u]) THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (4--5) THEN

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
  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (6--19) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM HMB_DUP_JOIN]) THEN
  MP_TAC(SPECL [`hmb_u n`; `7`; `6`] HMB_VAL_BF) THEN
  MP_TAC(SPECL [`hmb_u n`; `7`; `6`] HMB_IDX_BOUND_ROW) THEN
  MP_TAC(SPECL [`hmb_u n`; `6`; `6`] HMB_VAL_BF) THEN
  MP_TAC(SPECL [`hmb_u n`; `6`; `6`] HMB_IDX_BOUND_ROW) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[HMB_DUP1]
   (SPECL [`pc:num`; `tables:num`; `word tables:int64`; `bf0:int64`]
          HMB_SEL_TOP)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_ALT_EXEC "s20" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_EQ_0; ARITH_EQ]) THEN
  HMB_STATE_ASM_REWRITE_TAC "s20"
   [ASSUME `val(bf0:int64) = hmb_idx (hmb_u n) 7 6 + 1`; ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(7,6) as the initial accumulator, with z = 1 ***)

  HMB_STORE_TAC HMB_STOREENTRY_ACC "s20" `hmb_u n` (`7`,`6`) None THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (22--25) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 464),8 * 6)) s25 = 1`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; VAL_WORD_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `represents_plain_p384
     (group_zpow p384_group G_384 (hmb_acc (hmb_u n) 6 7))
     (read (memory :> bytes(word_add stackpointer (word 368),8 * 6)) s25,
      read (memory :> bytes(word_add stackpointer (word 416),8 * 6)) s25,
      read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s25)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HMB_ACC_FIRST_GROUP; HMB_REPRESENTS_PLAIN_P384_2] THEN
    MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The scan of row 6 for d(6,6) ***)

  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (26--36) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM HMB_DUP_JOIN]) THEN
  MP_TAC(REWRITE_RULE[HMB_DUP1] (SPECL [`pc:num`; `tables:num`;
         `word_add (word tables) (word 3072):int64`; `bf1:int64`]
         HMB_SEL_ROW6)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_ALT_EXEC "s37" THEN
  HMB_STATE_ASM_REWRITE_TAC "s37"
   [ASSUME `val(bf1:int64) = hmb_idx (hmb_u n) 6 6 + 1`; ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(6,6) as the table entry ***)

  HMB_STORE_TAC HMB_STOREENTRY_ROW6 "s37" `hmb_u n` (`6`,`6`) (Some `0`) THEN
  SUBGOAL_THEN
   `represents2_plain_p384
     (group_zpow p384_group G_384 (hmb_comb (hmb_u n) 6 6))
     (read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s38,
      read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s38)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (39--41) THEN

  (*** The inner loop for position 6 ***)

  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; HMB_DUP1;
   ARITH_RULE `6 - 6 = 0 /\ 7 - 6 = 1 /\ 8 * 0 + 2 = 2 /\ 8 * 1 = 8 /\
               8 + 1 = 9 /\ 16 * 2 = 32 /\ 16 * 9 = 144 /\ 752 + 32 = 784 /\
               752 + 144 = 896`]
     (SPECL [`pc:num`; `tables:num`; `stackpointer:int64`; `hmb_u n`; `6`]
       HMB_INNER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_ALT_EXEC "s42" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hmb_sel_entry]) THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (43--44) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[hmb_sel_entry; HMB_DUP1] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The outer loop body for j = 0, ..., 5, at position 5 - j: the addition of *)
(* d(7,5-j) after the doubling, with the scan for d(6,5-j), then the inner   *)
(* loop for position 5 - j.                                                  *)
(* ------------------------------------------------------------------------- *)

let HMB_MAIN_BODY_TAC =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`hmb_u n`; `j:num`] HMB_PAIR_TOP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[HMB_VAL_BF] THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HMB_DUP1]) THEN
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

  HMB_STORE_TAC HMB_STOREENTRY_HEAD "s0" `hmb_u n` (`7`,`5 - j`) None THEN

  (*** The doubling ***)

  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (2--4) THEN
  LOCAL_JDOUBLE_TAC 5 THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `group_zpow p384_group G_384 (hmb_acc (hmb_u n) (6 - j) 0)` o
    check (fun th -> is_forall(concl th) &&
                     free_in `s5:armstate` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  HMB_ABBREV_ACC_TAC "s5" "D" THEN

  (*** The addition of d(7,5-j) with the scan of row 6 ***)

  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (6--13) THEN
  SUBGOAL_THEN
   `word_add (word_add stackpointer
               (word (752 + 16 * (8 * (j + 1) + 1))))
             (word 16):int64 =
    word_add stackpointer (word(752 + 16 * (8 * (j + 1) + 2)))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [HMB_PTR_EQ_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM HMB_DUP_JOIN]) THEN
  LOCAL_MIXADD_SCAN_TAC `bf:int64` 14 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
  SUBGOAL_THEN
   `represents_plain_p384
     (group_zpow p384_group G_384 (hmb_acc (hmb_u n) (5 - j) 7))
     (read (memory :> bytes(word_add stackpointer (word 368),8 * 6)) s14,
      read (memory :> bytes(word_add stackpointer (word 416),8 * 6)) s14,
      read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s14)`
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

  HMB_STORE_TAC HMB_STOREENTRY_OUTER "s14" `hmb_u n` (`6`,`5 - j`)
    (Some `0`) THEN
  SUBGOAL_THEN
   `represents2_plain_p384
     (group_zpow p384_group G_384 (hmb_comb (hmb_u n) 6 (5 - j)))
     (read (memory :> bytes(word_add stackpointer (word 512),8 * 6)) s15,
      read (memory :> bytes(word_add stackpointer (word 560),8 * 6)) s15)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The inner loop for position 5 - j ***)

  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; HMB_DUP1;
   MP (ARITH_RULE `j < 6 ==> 6 - (5 - j) = j + 1 /\ 7 - (5 - j) = (j + 1) + 1`)
      (ASSUME `j < 6`)]
     (SPECL [`pc:num`; `tables:num`; `stackpointer:int64`; `hmb_u n`; `5 - j`]
       HMB_INNER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_JSCALARMULBASE_ALT_EXEC "s16" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hmb_sel_entry]) THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (17--17) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[hmb_sel_entry; HMB_DUP1] THEN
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
(* The postlude: the fixup addition of -G, which is used if the folded       *)
(* scalar is even, and the conditional negation if the scalar was folded.    *)
(* ------------------------------------------------------------------------- *)

(* The mixed addition and scan with the scan index fixed at 1. *)

let LOCAL_MIXADD_SCAN1_TAC =
  let th0 = P384_JSCALARMULBASE_ALT_MIXADD_SCAN_SUBROUTINE_LEMMA in
  let vs = fst(strip_forall(concl th0)) in
  let vs' = filter (fun v -> fst(dest_var v) <> "bf") vs in
  let th1 = GENL vs'
    (SPECL (map (fun v -> if fst(dest_var v) = "bf" then `word 1:int64` else v)
                vs) th0) in
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[hmb_sel_entry; bignum_triple_from_memory;
                    bignum_pair_from_memory; HMB_DUP1; VAL_WORD_1; LE_REFL;
                    ARITH_RULE `1 <= 64`] th1) in
  ARM_SUBROUTINE_SIM_TAC
   (hmb_mc,P384_JSCALARMULBASE_ALT_EXEC,hmb_mixadd_scan_offset,
    p384_jscalarmulbase_alt_mixadd_scan_mc,th)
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

let HMB_POST_COMMON_TAC =
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HMB_DUP1]) THEN
  HMB_ABBREV_ACC_TAC "s0" "" THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P384_JSCALARMULBASE_ALT_TABLE_LEMMA o
              check (hmb_is_tabmem "s0")) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  ABBREV_TAC `gx = read (memory :> bytes (word_add (word tables)
     (word 46080),8 * 6)) s0` THEN
  ABBREV_TAC `gy = read (memory :> bytes (word_add (word tables)
     (word 46128),8 * 6)) s0` THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (1--8) THEN
  LOCAL_MIXADD_SCAN1_TAC 9 THEN
  SUBGOAL_THEN
   `represents_plain_p384
     (group_mul p384_group
       (group_zpow p384_group G_384 (hmb_acc (hmb_u n) 0 0))
       (group_zpow p384_group G_384 (-- &1)))
     (read (memory :> bytes(word_add stackpointer (word 608),8 * 6)) s9,
      read (memory :> bytes(word_add stackpointer (word 656),8 * 6)) s9,
      read (memory :> bytes(word_add stackpointer (word 704),8 * 6)) s9)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HMB_NO_DOUBLING_FIXUP_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  HMB_ABBREV_ACCB_TAC "s9" THEN
  BIGNUM_LDIGITIZE_TAC "xa_"
   `read (memory :> bytes(word_add stackpointer (word 368),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "ya_"
   `read (memory :> bytes(word_add stackpointer (word 416),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "za_"
   `read (memory :> bytes(word_add stackpointer (word 464),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "xb_"
   `read (memory :> bytes(word_add stackpointer (word 608),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "yb_"
   `read (memory :> bytes(word_add stackpointer (word 656),8 * 6)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "zb_"
   `read (memory :> bytes(word_add stackpointer (word 704),8 * 6)) s9` THEN
  ARM_ACCSTEPS_TAC P384_JSCALARMULBASE_ALT_EXEC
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

let P384_JSCALARMULBASE_ALT_CORRECT = time prove
 (`!res scalar n tables pc stackpointer.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
        ALL (nonoverlapping (stackpointer,1664))
            [(word pc,0x5f3c); (word tables,46176); (res,144); (scalar,48)] /\
        nonoverlapping (res,144) (word pc,0x5f3c)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_jscalarmulbase_alt_mc pc tables) /\
                  read PC s = word(pc + 0x1c) /\
                  bytes_loaded s (word tables)
                    p384_jscalarmulbase_alt_table_data /\
                  read SP s = word_add stackpointer (word 368) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read PC s = word (pc + 0xf8c) /\
                  represents_plain_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,1664)])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              P384_JSCALARMULBASE_ALT_BYTES_LOADED_DATA] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MP_TAC(SPEC `n:num` HMB_U_BOUNDS) THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `6` `pc + 0xcb8` `pc + 0xe70` hmb_outer_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; HMB_MAIN_INIT_TAC; HMB_MAIN_BODY_TAC;
    HMB_MAIN_BACK_TAC P384_JSCALARMULBASE_ALT_EXEC; HMB_MAIN_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_ALT_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1760),1760))
            [(word pc,0x5f3c); (word tables,46176); (res,144); (scalar,48)] /\
        nonoverlapping (res,144) (word pc,0x5f3c)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_jscalarmulbase_alt_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p384_jscalarmulbase_alt_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read PC s = returnaddress /\
                  represents_plain_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(word_sub stackpointer (word 1760),1760)])`,
  REWRITE_TAC[P384_JSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst P384_JSCALARMULBASE_ALT_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_ALT_EXEC
   (REWRITE_RULE[P384_JSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst P384_JSCALARMULBASE_ALT_EXEC]
      P384_JSCALARMULBASE_ALT_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1760);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* The mixed addition with the interleaved table scan. The addresses depend  *)
(* only on the pointers: the scan reads [x28, #96e+16k] for fixed e and k.   *)
(* (..._SAFE_SUBROUTINE_LEMMA, not ..._SUBROUTINE_SAFE, for the same reason  *)
(* as ..._SUBROUTINE_LEMMA above.)                                           *)

let P384_JSCALARMULBASE_ALT_MIXADD_SCAN_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,288))
               [(word pc,0x3528); (p1,144); (p2,96); (p3,144); (row,6144)] /\
           nonoverlapping (p3,144) (word pc,0x3528) /\
           nonoverlapping (p3,144) (row,6144)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p384_jscalarmulbase_alt_mixadd_scan_mc /\
                    read PC s = word (pc + 0x18) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X28 s = row /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x350c) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 p3 row pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,144; p2,96; p3,144; row,6144; stackpointer,288]
                          [p3,144; stackpointer,288]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17; X19; X20;
                           X21; X22; X23; X24; X25; X26; X27] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q16; Q17; Q18; Q19; Q20;
                           Q21; Q22; Q23] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(p3,144);
                           memory :> bytes(stackpointer,288)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     REWRITE_TAC[MODIFIABLE_SIMD_REGS; SOME_FLAGS] THEN
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P384_JSCALARMULBASE_ALT_MIXADD_SCAN_EXEC));;

let P384_JSCALARMULBASE_ALT_MIXADD_SCAN_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 368),368))
              [(word pc,0x3528); (p1,144); (p2,96); (p3,144); (row,6144)] /\
          nonoverlapping (p3,144) (word pc,0x3528) /\
          nonoverlapping (p3,144) (row,6144)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p384_jscalarmulbase_alt_mixadd_scan_mc /\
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
                                (word_sub stackpointer (word 368))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,144; p2,96; p3,144; row,6144;
                           word_sub stackpointer (word 368),368]
                          [p3,144; word_sub stackpointer (word 368),368]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,144);
                  memory :> bytes(word_sub stackpointer (word 368),368)])`,
  ARM_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_ALT_MIXADD_SCAN_EXEC
   P384_JSCALARMULBASE_ALT_MIXADD_SCAN_SAFE
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27]` 368 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* ------------------------------------------------------------------------- *)
(* Safety of the main function. The event trace is split along the control   *)
(* flow: the initialization (straight-line code with the two scan loops and  *)
(* the inner loop for position 6), then the outer loop over the positions    *)
(* 5, ..., 0 with the inner loop nested in each iteration, then the final    *)
(* correction and the copy to the output. Each segment of straight-line code *)
(* contains at most one subroutine call.                                     *)
(* ------------------------------------------------------------------------- *)

let HMB_MIXADD_SAFE_TAC n =
  REMOVE_THEN "H_MIXADD_SAFE" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (hmb_mc,P384_JSCALARMULBASE_ALT_EXEC,hmb_mixadd_scan_offset,
       p384_jscalarmulbase_alt_mixadd_scan_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`; `read X2 s`;
       `read X28 s`;
       mk_binop `(+):num->num->num` `pc:num`
                (mk_small_numeral hmb_mixadd_scan_offset);
       `read SP s`; `read X30 s`] n THENL
     [HMB_EXISTS_E2_TAC; LABEL_TAC "H_MIXADD_SAFE" th]);;

let HMB_JDOUBLE_SAFE_TAC n =
  REMOVE_THEN "H_JDOUBLE_SAFE" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (hmb_mc,P384_JSCALARMULBASE_ALT_EXEC,hmb_jdouble_offset,
       p384_jdouble_alt_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       mk_binop `(+):num->num->num` `pc:num`
                (mk_small_numeral hmb_jdouble_offset);
       `read SP s`; `read X30 s`] n THENL
     [HMB_EXISTS_E2_TAC; LABEL_TAC "H_JDOUBLE_SAFE" th]);;

(* The invariants: the outer loop, the inner loop for position 6, the two    *)
(* scan loops, the inner loop of the outer loop and the point after the      *)
(* doubling in the outer loop.                                               *)

let hmb_safe_outer_inv =
 `\i s. read SP s = word_add stackpointer (word 368) /\
        read X19 s = word tables /\
        read X20 s = word(6 - i) /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(896 + 128 * i)) /\
        read X28 s = word tables`;;

let hmb_safe_ib0_inv =
 `\j s. read SP s = word_add stackpointer (word 368) /\
        read X19 s = word tables /\
        read X20 s = word 7 /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(784 + 16 * j)) /\
        read X23 s = word(6 - j) /\
        read X28 s = word_add (word tables) (word(3072 + 6144 * j))`;;

let hmb_safe_s64_inv =
 `\j s. read SP s = word_add stackpointer (word 368) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 784) /\
        read X0 s = word_add (word tables) (word(3072 + 96 * j)) /\
        read X3 s = word(64 - j)`;;

let hmb_safe_s32_inv =
 `\j s. read SP s = word_add stackpointer (word 368) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 768) /\
        read X0 s = word_add (word tables) (word(96 * j)) /\
        read X3 s = word(32 - j)`;;

let hmb_safe_ib_inv =
  subst [`912 + 128 * i`,`b:num`]
  `\j s. read SP s = word_add stackpointer (word 368) /\
         read X19 s = word tables /\
         read X20 s = word(6 - i) /\
         read X21 s = res /\
         read X22 s = word_add stackpointer (word(b + 16 * j)) /\
         read X23 s = word(6 - j) /\
         read X28 s = word_add (word tables) (word(3072 + 6144 * j))`;;

let hmb_safe_mid_inv =
 `\s. read SP s = word_add stackpointer (word 368) /\
      read X19 s = word tables /\
      read X20 s = word(6 - i) /\
      read X21 s = res /\
      read X22 s = word_add stackpointer (word(896 + 128 * i))`;;

(* The initialization, up to the outer loop. *)

let HMB_SAFE_INIT_TAC =
  REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xdb8` `pc + 0xe4c`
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
        HMB_SAFE_INIT_S32_TAC P384_JSCALARMULBASE_ALT_EXEC;
        HMB_SAFE_SCAN_BODY_TAC P384_JSCALARMULBASE_ALT_EXEC `32`;
        HMB_SAFE_STRAIGHT_TAC P384_JSCALARMULBASE_ALT_EXEC 41];
      HMB_SAFE_SCAN_BODY_TAC P384_JSCALARMULBASE_ALT_EXEC `64`;
      HMB_SAFE_STRAIGHT_TAC P384_JSCALARMULBASE_ALT_EXEC 30];
    HMB_SAFE_IB_BODY_TAC P384_JSCALARMULBASE_ALT_EXEC HMB_MIXADD_SAFE_TAC
      `784`;
    HMB_SAFE_POST_IB0_TAC P384_JSCALARMULBASE_ALT_EXEC HMB_MIXADD_SAFE_TAC];;

let HMB_SAFE_OBPRE2_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (1--8) THEN
  HMB_MIXADD_SAFE_TAC 9 THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (10--36) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [HMB_PTR_EQ_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let HMB_SAFE_OUTER_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[ENUMERATEL_ADD1] THEN
  HMB_POST_CONV_TAC(ONCE_REWRITE_CONV[HMB_APPEND_REASSOC]) THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xdb8` `pc + 0xe4c`
    hmb_safe_ib_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    HMB_POST_CONV_TAC(REWRITE_CONV[ENUMERATEL_APPEND_ZERO] THENC
                      ONCE_REWRITE_CONV[GSYM APPEND_ASSOC]) THEN
    ENSURES_EVENTS_SEQUENCE_TAC `pc + 0xd2c` hmb_safe_mid_inv THEN
    CONJ_TAC THENL
     [HMB_SAFE_OBPRE1_TAC P384_JSCALARMULBASE_ALT_EXEC HMB_JDOUBLE_SAFE_TAC;
      HMB_SAFE_OBPRE2_TAC];
    HMB_SAFE_IB_BODY_TAC P384_JSCALARMULBASE_ALT_EXEC HMB_MIXADD_SAFE_TAC
      `912 + 128 * i`;
    HMB_SAFE_OBPOST_TAC P384_JSCALARMULBASE_ALT_EXEC HMB_MIXADD_SAFE_TAC];;

(* After the outer loop: the addition of -G for an even scalar, the          *)
(* negation for a folded scalar and the copy to the output.                  *)

let HMB_SAFE_POST_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (1--7) THEN
  HMB_MIXADD_SAFE_TAC 8 THEN
  ARM_STEPS_TAC P384_JSCALARMULBASE_ALT_EXEC (9--71) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let full_spec,_ = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`46176`]
    ~keep_maychanges:true
    (assoc "p384_jscalarmulbase_alt" subroutine_signatures)
    P384_JSCALARMULBASE_ALT_CORRECT
    P384_JSCALARMULBASE_ALT_EXEC;;

let P384_JSCALARMULBASE_ALT_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
           ALL (nonoverlapping (stackpointer,1664))
               [(word pc,0x5f3c); (word tables,46176); (res,144);
                (scalar,48)] /\
           nonoverlapping (res,144) (word pc,0x5f3c)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p384_jscalarmulbase_alt_mc pc tables) /\
                    read PC s = word(pc + 0x1c) /\
                    bytes_loaded s (word tables)
                      p384_jscalarmulbase_alt_table_data /\
                    read SP s = word_add stackpointer (word 368) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = word(pc + 0xf8c) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                          [scalar,48; res,144; stackpointer,1664;
                           word tables,46176]
                          [res,144; stackpointer,1664]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                           X29; X30] ,,
                MAYCHANGE [memory :> bytes(res,144);
                           memory :> bytes(stackpointer,1664)])`,
  ASSERT_CONCL_TAC full_spec THEN

  (* The safety theorems of the two subroutines, assumed first to keep the
     introduction of metavariables in the right order. *)

  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_JDOUBLE_ALT_SUBROUTINE_SAFE
    "H_JDOUBLE_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    P384_JSCALARMULBASE_ALT_MIXADD_SCAN_SAFE_SUBROUTINE_LEMMA
    "H_MIXADD_SAFE" THEN

  CONCRETIZE_F_EVENTS_TAC hmb_safe_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL;
              SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; P384_JSCALARMULBASE_ALT_BYTES_LOADED_DATA] THEN

  (*** The outer loop over the positions 5, ..., 0 ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xcb8` `pc + 0xe74`
    hmb_safe_outer_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; HMB_SAFE_INIT_TAC; HMB_SAFE_OUTER_BODY_TAC;
    HMB_SAFE_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Safety of the subroutine, including the stack frame.                      *)
(* ------------------------------------------------------------------------- *)

let full_subr_spec,_ = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`46176`]
    ~keep_maychanges:true
    (assoc "p384_jscalarmulbase_alt" subroutine_signatures)
    P384_JSCALARMULBASE_ALT_SUBROUTINE_CORRECT
    P384_JSCALARMULBASE_ALT_EXEC;;

let P384_JSCALARMULBASE_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
           ALL (nonoverlapping (word_sub stackpointer (word 1760),1760))
               [(word pc,0x5f3c); (word tables,46176); (res,144);
                (scalar,48)] /\
           nonoverlapping (res,144) (word pc,0x5f3c)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p384_jscalarmulbase_alt_mc pc tables) /\
                    read PC s = word pc /\
                    bytes_loaded s (word tables)
                      p384_jscalarmulbase_alt_table_data /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc
                                (word_sub stackpointer (word 1760))
                                returnaddress /\
                         memaccess_inbounds e2
                          [scalar,48; res,144;
                           word_sub stackpointer (word 1760),1760;
                           word tables,46176]
                          [res,144; word_sub stackpointer (word 1760),1760]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(res,144);
                  memory :> bytes(word_sub stackpointer (word 1760),1760)])`,
  ASSERT_CONCL_TAC full_subr_spec THEN
  REWRITE_TAC[P384_JSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst P384_JSCALARMULBASE_ALT_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_ALT_EXEC
   (REWRITE_RULE[P384_JSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst P384_JSCALARMULBASE_ALT_EXEC]
    P384_JSCALARMULBASE_ALT_SAFE)
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1760 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
