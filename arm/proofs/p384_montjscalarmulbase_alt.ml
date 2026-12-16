(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the NIST P-384 generator by a folded signed      *)
(* multi-comb ("Hamburg comb") with a 46176-byte table of affine multiples,  *)
(* using Jacobian doublings and mixed additions in Montgomery coordinates.   *)
(* The mathematics of the comb is in common/p384_signed_comb.ml.             *)
(*                                                                           *)
(* The code reduces the scalar mod n_384, folds it, and writes the 57        *)
(* (bf, mask) pairs (bf = index + 1) of the comb digits to the stack. Then   *)
(* for positions i = 6 downto 0 the accumulator is doubled (if i < 6) and    *)
(* the comb digits d(7,i), d(6,i), ..., d(0,i) are added by mixed additions. *)
(* Each table lookup is a constant-time scan of a whole table row: the first *)
(* two by separate loops, the others interleaved with the preceding mixed    *)
(* addition (the local subroutine p384_montjmixadd_scan, which writes the    *)
(* sum over its first input). The doubling is a local copy of                *)
(* p384_montjdouble_alt. Finally -G is added to a copy of the accumulator,   *)
(* the sum being used if the folded scalar is even, and the result is        *)
(* negated if the scalar was folded.                                         *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/p384_montjdouble_alt.ml";;
needs "common/p384_signed_comb.ml";;
needs "arm/proofs/utils/p384_scalarmulbase_common.ml";;

(* ------------------------------------------------------------------------- *)
(* Definitions and lemmas of arm/proofs/p384_montjmixadd_alt.ml used below,  *)
(* copied so as not to load that proof.                                      *)
(* ------------------------------------------------------------------------- *)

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

let represents2_p384 = new_definition
 `represents2_p384 P (x,y) <=>
        x < p_384 /\ y < p_384 /\
        SOME(paired (montgomery_decode (384,p_384)) (x,y)) = P`;;

(* ARM-side bridging, not part of the common file: the Montgomery affine     *)
(* pair representation represents2_p384 of p384_montjmixadd_alt.ml in terms  *)
(* of the SOME(&x,&y) form of HMB_ENTRY_THM and HMB_NEG_G_THM. The table     *)
(* holds the Montgomery forms (2^384 * x) mod p_384 and (2^384 * y) mod      *)
(* p_384 of the coordinates.                                                 *)

let HMB_MONTGOMERY_DECODE_ENCODE = prove
 (`!x. x < p_384
       ==> montgomery_decode (384,p_384) ((2 EXP 384 * x) MOD p_384) = &x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`384`; `p_384`; `&x:int`] MONTGOMERY_DECODE_ENCODE) THEN
  REWRITE_TAC[montgomery_encode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM;
              NUM_OF_INT_OF_NUM; HMB_P384_NZ; INT_POS] THEN
  ASM_REWRITE_TAC[]);;

let HMB_REPRESENTS2_P384 = prove
 (`!P x y. x < p_384 /\ y < p_384 /\ P = SOME(&x,&y)
           ==> represents2_p384 P ((2 EXP 384 * x) MOD p_384,
                                   (2 EXP 384 * y) MOD p_384)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[represents2_p384; paired; HMB_MONTGOMERY_DECODE_ENCODE] THEN
  REWRITE_TAC[MOD_LT_EQ; HMB_P384_NZ]);;

(* From |- P = SOME(&x,&y) with numerals x, y < p_384, prove                 *)
(* |- represents2_p384 P (xm,ym) with xm, ym the numerals of the Montgomery  *)
(* forms.                                                                    *)

let HMB_REPRESENTS2_RULE =
  let red = REWRITE_CONV[p_384] THENC NUM_REDUCE_CONV in
  fun th ->
    let p,r = dest_eq(concl th) in
    let x,y = dest_pair(rand r) in
    let th1 = SPECL [p; rand x; rand y] HMB_REPRESENTS2_P384 in
    let ant = lhand(concl th1) in
    let th2 = MP th1 (CONJ (EQT_ELIM(red(lhand ant)))
                       (CONJ (EQT_ELIM(red(lhand(rand ant)))) th)) in
    CONV_RULE(RAND_CONV(BINOP_CONV red)) th2;;

(* |- represents2_p384 (group_zpow p384_group G_384 (hmb_entry m idx))       *)
(*      (xm,ym) for the table entry, and the same for -G.                    *)

let HMB_ENTRY_REPRESENTS2 m idx = HMB_REPRESENTS2_RULE (HMB_ENTRY_THM m idx);;

let HMB_NEG_G_REPRESENTS2 = HMB_REPRESENTS2_RULE HMB_NEG_G_THM;;

(* The negation of an affine point in Montgomery form is p_384 - y.         *)

let HMB_REPRESENTS2_P384_NEG = prove
 (`!P x y. represents2_p384 P (x,y) /\ ~(y = 0)
           ==> represents2_p384 (group_inv p384_group P) (x,p_384 - y)`,
  REWRITE_TAC[represents2_p384; paired] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[P384_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

(* The selected, possibly negated, entry represents d(m,i) * G: the form     *)
(* consumed by the mixed addition. The negation p_384 - y needs y <> 0,      *)
(* since y = 0 would make the point have order 2.                            *)

let HMB_COMB_REPRESENTS2 = prove
 (`!u m i x y.
        represents2_p384
         (group_zpow p384_group G_384 (hmb_entry m (hmb_idx u m i))) (x,y)
        ==> represents2_p384
             (group_zpow p384_group G_384 (hmb_comb u m i))
             (x,if hmb_neg u m i then p_384 - y else y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HMB_COMB_GROUP] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN MATCH_MP_TAC HMB_REPRESENTS2_P384_NEG THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  POP_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[represents2_p384; paired]) THEN
  MP_TAC(ISPECL [`montgomery_decode (384,p_384) x`;
                 `montgomery_decode (384,p_384) 0`] HMB_P384_Y_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_384] THEN
  REWRITE_TAC[montgomery_decode; MULT_CLAUSES; INT_REM_ZERO]);;

(**** print_literal_relocs_from_elf "arm/p384/p384_montjscalarmulbase_alt.o";;
 ****)

let p384_montjscalarmulbase_alt_mc,p384_montjscalarmulbase_alt_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "p384_montjscalarmulbase_alt_table"
      | "_p384_montjscalarmulbase_alt_table"
        -> "p384_montjscalarmulbase_alt_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "p384_montjscalarmulbase_alt_mc"
    "arm/p384/p384_montjscalarmulbase_alt.o"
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
  ADRP (mk_var("p384_montjscalarmulbase_alt_table_data",`:num`),0,2800,19);
  ADD_rri64 (mk_var("p384_montjscalarmulbase_alt_table_data",`:num`),0,19,19);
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
  w 0x94000fdf;         (* arm_BL (word 16252) *)
  w 0x9130027c;         (* arm_ADD X28 X19 (rvalue (word 3072)) *)
  w 0xa8c176c1;         (* arm_LDP X1 X29 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0xaa1c03e0;         (* arm_MOV X0 X28 *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x940000ab;         (* arm_BL (word 684) *)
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
  w 0xaa1c03e0;         (* arm_MOV X0 X28 *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000087;         (* arm_BL (word 540) *)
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
  w 0xaa1c03e0;         (* arm_MOV X0 X28 *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000063;         (* arm_BL (word 396) *)
  w 0xf1000694;         (* arm_SUBS X20 X20 (rvalue (word 1)) *)
  w 0x54fff241;         (* arm_BNE (word 2096712) *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90f07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94107e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa91007e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&256))) *)
  w 0xa94207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa91107e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94307e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xa91207e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&288))) *)
  w 0xa94407e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xa91307e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&304))) *)
  w 0xa94507e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0xa91407e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&320))) *)
  w 0xa94607e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xa91507e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&336))) *)
  w 0xa94707e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&112))) *)
  w 0xa91607e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&352))) *)
  w 0xa94807e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa91707e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&368))) *)
  w 0x4eb91f38;         (* arm_MOV_VEC Q24 Q25 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0xaa1303e0;         (* arm_MOV X0 X19 *)
  w 0x9103c3e1;         (* arm_ADD X1 SP (rvalue (word 240)) *)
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
  w 0xd10603ff;         (* arm_SUB SP SP (rvalue (word 384)) *)
  w 0xa91253f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9135bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&304))) *)
  w 0xa91463f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9156bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&336))) *)
  w 0xa91673fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9177bfd;         (* arm_STP X29 X30 SP (Immediate_Offset (iword (&368))) *)
  w 0xaa0103fd;         (* arm_MOV X29 X1 *)
  w 0xaa0203fe;         (* arm_MOV X30 X2 *)
  w 0x3dc00000;         (* arm_LDR Q0 X0 (Immediate_Offset (word 0)) *)
  w 0xa94613a3;         (* arm_LDP X3 X4 X29 (Immediate_Offset (iword (&96))) *)
  w 0xa9471ba5;         (* arm_LDP X5 X6 X29 (Immediate_Offset (iword (&112))) *)
  w 0xa9481fa1;         (* arm_LDP X1 X7 X29 (Immediate_Offset (iword (&128))) *)
  w 0x3dc00401;         (* arm_LDR Q1 X0 (Immediate_Offset (word 16)) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x3dc00802;         (* arm_LDR Q2 X0 (Immediate_Offset (word 32)) *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x3dc00c03;         (* arm_LDR Q3 X0 (Immediate_Offset (word 48)) *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x3dc01004;         (* arm_LDR Q4 X0 (Immediate_Offset (word 64)) *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x3dc01405;         (* arm_LDR Q5 X0 (Immediate_Offset (word 80)) *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0x3dc01810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 96)) *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x3dc01c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 112)) *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0x3dc02012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 128)) *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0x3dc02413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 144)) *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0x3dc02814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 160)) *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x3dc02c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 176)) *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x3dc03010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 192)) *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0x3dc03411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 208)) *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0x3dc03812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 224)) *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x3dc03c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 240)) *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0x3dc04014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 256)) *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0x3dc04415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 272)) *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0x3dc04810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 288)) *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x3dc04c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 304)) *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0x3dc05012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 320)) *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0x3dc05413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 336)) *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0x3dc05814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 352)) *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0x3dc05c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 368)) *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0x3dc06010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 384)) *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x3dc06411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 400)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0x3dc06812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 416)) *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x3dc06c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 432)) *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0x3dc07014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 448)) *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x3dc07415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 464)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9000fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90107e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc07810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 480)) *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94613a3;         (* arm_LDP X3 X4 X29 (Immediate_Offset (iword (&96))) *)
  w 0xf9401bc5;         (* arm_LDR X5 X30 (Immediate_Offset (word 48)) *)
  w 0xf9401fc6;         (* arm_LDR X6 X30 (Immediate_Offset (word 56)) *)
  w 0x3dc07c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 496)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9472ba9;         (* arm_LDP X9 X10 X29 (Immediate_Offset (iword (&112))) *)
  w 0x3dc08012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 512)) *)
  w 0xa9482fa1;         (* arm_LDP X1 X11 X29 (Immediate_Offset (iword (&128))) *)
  w 0xf94023cc;         (* arm_LDR X12 X30 (Immediate_Offset (word 64)) *)
  w 0xf94027cd;         (* arm_LDR X13 X30 (Immediate_Offset (word 72)) *)
  w 0xf9402bce;         (* arm_LDR X14 X30 (Immediate_Offset (word 80)) *)
  w 0x3dc08413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 528)) *)
  w 0xf9402fc2;         (* arm_LDR X2 X30 (Immediate_Offset (word 88)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x3dc08814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 544)) *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0x3dc08c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 560)) *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x3dc09010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 576)) *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x3dc09411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 592)) *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0x3dc09812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 608)) *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x3dc09c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 624)) *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x3dc0a014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 640)) *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x3dc0a415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 656)) *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0x3dc0a810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 672)) *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0x3dc0ac11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 688)) *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0x3dc0b012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 704)) *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x3dc0b413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 720)) *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x3dc0b814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 736)) *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x3dc0bc15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 752)) *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0x3dc0c010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 768)) *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0x3dc0c411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 784)) *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0x3dc0c812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 800)) *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x3dc0cc13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 816)) *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x3dc0d014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 832)) *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x3dc0d415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 848)) *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x3dc0d810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 864)) *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0x3dc0dc11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 880)) *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x3dc0e012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 896)) *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0x3dc0e413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 912)) *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0x3dc0e814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 928)) *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x3dc0ec15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 944)) *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0x3dc0f010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 960)) *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0x3dc0f411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 976)) *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0x3dc0f812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 992)) *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0x3dc0fc13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 1008)) *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x3dc10014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 1024)) *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0x3dc10415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 1040)) *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9030fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9050be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xf94003c5;         (* arm_LDR X5 X30 (Immediate_Offset (word 0)) *)
  w 0xf94007c6;         (* arm_LDR X6 X30 (Immediate_Offset (word 8)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9412be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9422fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xf9400bcc;         (* arm_LDR X12 X30 (Immediate_Offset (word 16)) *)
  w 0xf9400fcd;         (* arm_LDR X13 X30 (Immediate_Offset (word 24)) *)
  w 0xf94013ce;         (* arm_LDR X14 X30 (Immediate_Offset (word 32)) *)
  w 0xf94017c2;         (* arm_LDR X2 X30 (Immediate_Offset (word 40)) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x3dc10810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 1056)) *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0x3dc10c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 1072)) *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x3dc11012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 1088)) *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc11413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 1104)) *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x3dc11814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 1120)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x3dc11c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 1136)) *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0x3dc12010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 1152)) *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x3dc12411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 1168)) *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0x3dc12812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 1184)) *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0x3dc12c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 1200)) *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0x3dc13014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 1216)) *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0x3dc13415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 1232)) *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0x3dc13810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 1248)) *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0x3dc13c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 1264)) *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0x3dc14012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 1280)) *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x3dc14413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 1296)) *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x3dc14814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 1312)) *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0x3dc14c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 1328)) *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0x3dc15010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 1344)) *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x3dc15411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 1360)) *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0x3dc15812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 1376)) *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x3dc15c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 1392)) *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x3dc16014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 1408)) *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0x3dc16415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 1424)) *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0x3dc16810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 1440)) *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0x3dc16c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 1456)) *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x3dc17012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 1472)) *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x3dc17413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 1488)) *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0x3dc17814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 1504)) *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x3dc17c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 1520)) *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0x3dc18010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 1536)) *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x3dc18411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 1552)) *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x3dc18812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 1568)) *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9060fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc18c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 1584)) *)
  w 0xa90717e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9080be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xf9401be5;         (* arm_LDR X5 SP (Immediate_Offset (word 48)) *)
  w 0x3dc19014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 1600)) *)
  w 0xf9401fe6;         (* arm_LDR X6 SP (Immediate_Offset (word 56)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0x3dc19415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 1616)) *)
  w 0xa9412be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9422fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf94023ec;         (* arm_LDR X12 SP (Immediate_Offset (word 64)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xf94027ed;         (* arm_LDR X13 SP (Immediate_Offset (word 72)) *)
  w 0xf9402bee;         (* arm_LDR X14 SP (Immediate_Offset (word 80)) *)
  w 0xf9402fe2;         (* arm_LDR X2 SP (Immediate_Offset (word 88)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x3dc19810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 1632)) *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0x3dc19c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 1648)) *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0x3dc1a012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 1664)) *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x3dc1a413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 1680)) *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0x3dc1a814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 1696)) *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x3dc1ac15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 1712)) *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0x3dc1b010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 1728)) *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0x3dc1b411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 1744)) *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0x3dc1b812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 1760)) *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x3dc1bc13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 1776)) *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x3dc1c014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 1792)) *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x3dc1c415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 1808)) *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x3dc1c810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 1824)) *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0x3dc1cc11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 1840)) *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0x3dc1d012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 1856)) *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x3dc1d413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 1872)) *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0x3dc1d814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 1888)) *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x3dc1dc15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 1904)) *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x3dc1e010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 1920)) *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x3dc1e411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 1936)) *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x3dc1e812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 1952)) *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0x3dc1ec13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 1968)) *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x3dc1f014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 1984)) *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0x3dc1f415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 2000)) *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0x3dc1f810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 2016)) *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x3dc1fc11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 2032)) *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0x3dc20012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 2048)) *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x3dc20413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 2064)) *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0x3dc20814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 2080)) *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x3dc20c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 2096)) *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9030fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa9050be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9400fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9410fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&16))) *)
  w 0x3dc21010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 2112)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc21411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 2128)) *)
  w 0xa9420fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x3dc21812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 2144)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0x3dc21c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 2160)) *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x3dc22014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 2176)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x3dc22415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 2192)) *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9431be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9430fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&48))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9440fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9450fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&80))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9031be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc22810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 2208)) *)
  w 0xa9052be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0x3dc22c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 2224)) *)
  w 0xa9511fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&272))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x3dc23012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 2240)) *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x3dc23413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 2256)) *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0x3dc23814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 2272)) *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x3dc23c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 2288)) *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x3dc24010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 2304)) *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x3dc24411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 2320)) *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x3dc24812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 2336)) *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0x3dc24c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 2352)) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0x3dc25014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 2368)) *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0x3dc25415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 2384)) *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0x3dc25810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 2400)) *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x3dc25c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 2416)) *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x3dc26012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 2432)) *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x3dc26413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 2448)) *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0x3dc26814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 2464)) *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0x3dc26c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 2480)) *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x3dc27010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 2496)) *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x3dc27411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 2512)) *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0x3dc27812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 2528)) *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x3dc27c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 2544)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0x3dc28014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 2560)) *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x3dc28415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 2576)) *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0x3dc28810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 2592)) *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0x3dc28c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 2608)) *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0x3dc29012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 2624)) *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0x3dc29413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 2640)) *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x3dc29814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 2656)) *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x3dc29c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 2672)) *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9090fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a07e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90b1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9451fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0x3dc2a010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 2688)) *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x3dc2a411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 2704)) *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x3dc2a812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 2720)) *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x3dc2ac13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 2736)) *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x3dc2b014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 2752)) *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x3dc2b415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 2768)) *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0x3dc2b810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 2784)) *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0x3dc2bc11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 2800)) *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0x3dc2c012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 2816)) *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0x3dc2c413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 2832)) *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x3dc2c814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 2848)) *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0x3dc2cc15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 2864)) *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0x3dc2d010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 2880)) *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x3dc2d411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 2896)) *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x3dc2d812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 2912)) *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0x3dc2dc13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 2928)) *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0x3dc2e014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 2944)) *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x3dc2e415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 2960)) *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0x3dc2e810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 2976)) *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0x3dc2ec11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 2992)) *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x3dc2f012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 3008)) *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x3dc2f413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 3024)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0x3dc2f814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 3040)) *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0x3dc2fc15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 3056)) *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9000fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90107e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xf94003a5;         (* arm_LDR X5 X29 (Immediate_Offset (word 0)) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xf94007a6;         (* arm_LDR X6 X29 (Immediate_Offset (word 8)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0x3dc30010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 3072)) *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xf9400bac;         (* arm_LDR X12 X29 (Immediate_Offset (word 16)) *)
  w 0xf9400fad;         (* arm_LDR X13 X29 (Immediate_Offset (word 24)) *)
  w 0x3dc30411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 3088)) *)
  w 0xf94013ae;         (* arm_LDR X14 X29 (Immediate_Offset (word 32)) *)
  w 0xf94017a2;         (* arm_LDR X2 X29 (Immediate_Offset (word 40)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x3dc30812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 3104)) *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0x3dc30c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 3120)) *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x3dc31014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 3136)) *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x3dc31415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 3152)) *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0x3dc31810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 3168)) *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x3dc31c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 3184)) *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0x3dc32012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 3200)) *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x3dc32413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 3216)) *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0x3dc32814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 3232)) *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x3dc32c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 3248)) *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0x3dc33010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 3264)) *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x3dc33411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 3280)) *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0x3dc33812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 3296)) *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x3dc33c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 3312)) *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0x3dc34014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 3328)) *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x3dc34415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 3344)) *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x3dc34810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 3360)) *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x3dc34c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 3376)) *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0x3dc35012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 3392)) *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x3dc35413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 3408)) *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x3dc35814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 3424)) *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0x3dc35c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 3440)) *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0x3dc36010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 3456)) *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0x3dc36411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 3472)) *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x3dc36812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 3488)) *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x3dc36c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 3504)) *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0x3dc37014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 3520)) *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x3dc37415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 3536)) *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0x3dc37810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 3552)) *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0x3dc37c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 3568)) *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x3dc38012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 3584)) *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0x3dc38413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 3600)) *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0x3dc38814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 3616)) *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x3dc38c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 3632)) *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90c0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&224))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xf94033e5;         (* arm_LDR X5 SP (Immediate_Offset (word 96)) *)
  w 0xf94037e6;         (* arm_LDR X6 SP (Immediate_Offset (word 104)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xf9403bec;         (* arm_LDR X12 SP (Immediate_Offset (word 112)) *)
  w 0xf9403fed;         (* arm_LDR X13 SP (Immediate_Offset (word 120)) *)
  w 0xf94043ee;         (* arm_LDR X14 SP (Immediate_Offset (word 128)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xf94047e2;         (* arm_LDR X2 SP (Immediate_Offset (word 136)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0x3dc39010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 3648)) *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x3dc39411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 3664)) *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x3dc39812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 3680)) *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0x3dc39c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 3696)) *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0x3dc3a014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 3712)) *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0x3dc3a415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 3728)) *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0x3dc3a810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 3744)) *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0x3dc3ac11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 3760)) *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x3dc3b012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 3776)) *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x3dc3b413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 3792)) *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x3dc3b814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 3808)) *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0x3dc3bc15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 3824)) *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x3dc3c010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 3840)) *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x3dc3c411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 3856)) *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0x3dc3c812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 3872)) *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x3dc3cc13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 3888)) *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x3dc3d014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 3904)) *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x3dc3d415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 3920)) *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x3dc3d810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 3936)) *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x3dc3dc11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 3952)) *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0x3dc3e012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 3968)) *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0x3dc3e413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 3984)) *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x3dc3e814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 4000)) *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x3dc3ec15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 4016)) *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0x3dc3f010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 4032)) *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x3dc3f411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 4048)) *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0x3dc3f812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 4064)) *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0x3dc3fc13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 4080)) *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0x3dc40014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 4096)) *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0x3dc40415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 4112)) *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x3dc40810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 4128)) *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9060fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc40c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 4144)) *)
  w 0xa90717e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9080be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc41012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 4160)) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc41413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 4176)) *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc41814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 4192)) *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0x3dc41c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 4208)) *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x3dc42010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 4224)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x3dc42411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 4240)) *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0x3dc42812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 4256)) *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0x3dc42c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 4272)) *)
  w 0xa9091be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0x3dc43014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 4288)) *)
  w 0xf94033a5;         (* arm_LDR X5 X29 (Immediate_Offset (word 96)) *)
  w 0xf94037a6;         (* arm_LDR X6 X29 (Immediate_Offset (word 104)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0x3dc43415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 4304)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9502be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9512fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xf9403bac;         (* arm_LDR X12 X29 (Immediate_Offset (word 112)) *)
  w 0xf9403fad;         (* arm_LDR X13 X29 (Immediate_Offset (word 120)) *)
  w 0xf94043ae;         (* arm_LDR X14 X29 (Immediate_Offset (word 128)) *)
  w 0xf94047a2;         (* arm_LDR X2 X29 (Immediate_Offset (word 136)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x3dc43810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 4320)) *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0x3dc43c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 4336)) *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x3dc44012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 4352)) *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0x3dc44413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 4368)) *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x3dc44814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 4384)) *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0x3dc44c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 4400)) *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0x3dc45010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 4416)) *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x3dc45411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 4432)) *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x3dc45812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 4448)) *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0x3dc45c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 4464)) *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x3dc46014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 4480)) *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x3dc46415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 4496)) *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0x3dc46810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 4512)) *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x3dc46c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 4528)) *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x3dc47012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 4544)) *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0x3dc47413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 4560)) *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x3dc47814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 4576)) *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x3dc47c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 4592)) *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0x3dc48010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 4608)) *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x3dc48411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 4624)) *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0x3dc48812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 4640)) *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x3dc48c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 4656)) *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0x3dc49014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 4672)) *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0x3dc49415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 4688)) *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x3dc49810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 4704)) *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0x3dc49c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 4720)) *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0x3dc4a012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 4736)) *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0x3dc4a413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 4752)) *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0x3dc4a814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 4768)) *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0x3dc4ac15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 4784)) *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa90f0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa91017e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9110be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc4b010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 4800)) *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc4b411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 4816)) *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x3dc4b812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 4832)) *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc4bc13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 4848)) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x3dc4c014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 4864)) *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x3dc4c415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 4880)) *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0x3dc4c810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 4896)) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc4cc11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 4912)) *)
  w 0xf9401ba5;         (* arm_LDR X5 X29 (Immediate_Offset (word 48)) *)
  w 0xf9401fa6;         (* arm_LDR X6 X29 (Immediate_Offset (word 56)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0x3dc4d012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 4928)) *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xf94023ac;         (* arm_LDR X12 X29 (Immediate_Offset (word 64)) *)
  w 0x3dc4d413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 4944)) *)
  w 0xf94027ad;         (* arm_LDR X13 X29 (Immediate_Offset (word 72)) *)
  w 0xf9402bae;         (* arm_LDR X14 X29 (Immediate_Offset (word 80)) *)
  w 0xf9402fa2;         (* arm_LDR X2 X29 (Immediate_Offset (word 88)) *)
  w 0x3dc4d814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 4960)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x3dc4dc15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 4976)) *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x3dc4e010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 4992)) *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x3dc4e411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 5008)) *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x3dc4e812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 5024)) *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0x3dc4ec13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 5040)) *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x3dc4f014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 5056)) *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0x3dc4f415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 5072)) *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x3dc4f810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 5088)) *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x3dc4fc11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 5104)) *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x3dc50012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 5120)) *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0x3dc50413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 5136)) *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x3dc50814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 5152)) *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x3dc50c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 5168)) *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x3dc51010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 5184)) *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0x3dc51411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 5200)) *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x3dc51812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 5216)) *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0x3dc51c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 5232)) *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0x3dc52014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 5248)) *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x3dc52415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 5264)) *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0x3dc52810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 5280)) *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x3dc52c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 5296)) *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0x3dc53012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 5312)) *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x3dc53413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 5328)) *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0x3dc53814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 5344)) *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0x3dc53c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 5360)) *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x3dc54010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 5376)) *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0x3dc54411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 5392)) *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0x3dc54812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 5408)) *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0x3dc54c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 5424)) *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0x3dc55014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 5440)) *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0x3dc55415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 5456)) *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9090fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&160))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90b0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xf94063e5;         (* arm_LDR X5 SP (Immediate_Offset (word 192)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xf94067e6;         (* arm_LDR X6 SP (Immediate_Offset (word 200)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9442be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9452fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xf9406bec;         (* arm_LDR X12 SP (Immediate_Offset (word 208)) *)
  w 0xf9406fed;         (* arm_LDR X13 SP (Immediate_Offset (word 216)) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xf94073ee;         (* arm_LDR X14 SP (Immediate_Offset (word 224)) *)
  w 0xf94077e2;         (* arm_LDR X2 SP (Immediate_Offset (word 232)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0x3dc55810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 5472)) *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x3dc55c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 5488)) *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x3dc56012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 5504)) *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0x3dc56413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 5520)) *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0x3dc56814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 5536)) *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0x3dc56c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 5552)) *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x3dc57010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 5568)) *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0x3dc57411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 5584)) *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x3dc57812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 5600)) *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x3dc57c13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 5616)) *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0x3dc58014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 5632)) *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x3dc58415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 5648)) *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x3dc58810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 5664)) *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0x3dc58c11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 5680)) *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x3dc59012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 5696)) *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x3dc59413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 5712)) *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x3dc59814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 5728)) *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0x3dc59c15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 5744)) *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x3dc5a010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 5760)) *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x3dc5a411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 5776)) *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0x3dc5a812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 5792)) *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0x3dc5ac13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 5808)) *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x3dc5b014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 5824)) *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x3dc5b415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 5840)) *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x3dc5b810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 5856)) *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0x3dc5bc11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 5872)) *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x3dc5c012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 5888)) *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0x3dc5c413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 5904)) *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x3dc5c814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 5920)) *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x3dc5cc15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 5936)) *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0x3dc5d010;         (* arm_LDR Q16 X0 (Immediate_Offset (word 5952)) *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0x3dc5d411;         (* arm_LDR Q17 X0 (Immediate_Offset (word 5968)) *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x3dc5d812;         (* arm_LDR Q18 X0 (Immediate_Offset (word 5984)) *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0x3dc5dc13;         (* arm_LDR Q19 X0 (Immediate_Offset (word 6000)) *)
  w 0xa90c0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&224))) *)
  w 0x3dc5e014;         (* arm_LDR Q20 X0 (Immediate_Offset (word 6016)) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc5e415;         (* arm_LDR Q21 X0 (Immediate_Offset (word 6032)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94a0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94b0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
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
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa94607b8;         (* arm_LDP X24 X1 X29 (Immediate_Offset (iword (&96))) *)
  w 0xa9470fa2;         (* arm_LDP X2 X3 X29 (Immediate_Offset (iword (&112))) *)
  w 0xa94817a4;         (* arm_LDP X4 X5 X29 (Immediate_Offset (iword (&128))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xaa010306;         (* arm_ORR X6 X24 X1 *)
  w 0xaa030047;         (* arm_ORR X7 X2 X3 *)
  w 0xaa050088;         (* arm_ORR X8 X4 X5 *)
  w 0xaa0700c6;         (* arm_ORR X6 X6 X7 *)
  w 0x3dc5e810;         (* arm_LDR Q16 X0 (Immediate_Offset (word 6048)) *)
  w 0xaa0800c6;         (* arm_ORR X6 X6 X8 *)
  w 0xeb1f00df;         (* arm_CMP X6 XZR *)
  w 0xa94007f8;         (* arm_LDP X24 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc5ec11;         (* arm_LDR Q17 X0 (Immediate_Offset (word 6064)) *)
  w 0xa94053d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&0))) *)
  w 0x9a931318;         (* arm_CSEL X24 X24 X19 Condition_NE *)
  w 0x9a941021;         (* arm_CSEL X1 X1 X20 Condition_NE *)
  w 0x3dc5f012;         (* arm_LDR Q18 X0 (Immediate_Offset (word 6080)) *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94153d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&16))) *)
  w 0x9a931042;         (* arm_CSEL X2 X2 X19 Condition_NE *)
  w 0x9a941063;         (* arm_CSEL X3 X3 X20 Condition_NE *)
  w 0x3dc5f413;         (* arm_LDR Q19 X0 (Immediate_Offset (word 6096)) *)
  w 0xa94217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94253d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&32))) *)
  w 0x9a931084;         (* arm_CSEL X4 X4 X19 Condition_NE *)
  w 0x3dc5f814;         (* arm_LDR Q20 X0 (Immediate_Offset (word 6112)) *)
  w 0x9a9410a5;         (* arm_CSEL X5 X5 X20 Condition_NE *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94353d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&48))) *)
  w 0x3dc5fc15;         (* arm_LDR Q21 X0 (Immediate_Offset (word 6128)) *)
  w 0x9a9310c6;         (* arm_CSEL X6 X6 X19 Condition_NE *)
  w 0x9a9410e7;         (* arm_CSEL X7 X7 X20 Condition_NE *)
  w 0xa94d27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94453d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&64))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a931108;         (* arm_CSEL X8 X8 X19 Condition_NE *)
  w 0x9a941129;         (* arm_CSEL X9 X9 X20 Condition_NE *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa94553d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&80))) *)
  w 0x9a93114a;         (* arm_CSEL X10 X10 X19 Condition_NE *)
  w 0x9a94116b;         (* arm_CSEL X11 X11 X20 Condition_NE *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94f37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
  w 0xb26083f3;         (* arm_MOV X19 (rvalue (word 18446744069414584321)) *)
  w 0xb2407ff4;         (* arm_MOV X20 (rvalue (word 4294967295)) *)
  w 0x9a93118c;         (* arm_CSEL X12 X12 X19 Condition_NE *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a9411ad;         (* arm_CSEL X13 X13 X20 Condition_NE *)
  w 0xa9503fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&256))) *)
  w 0xd2800033;         (* arm_MOV X19 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a9311ce;         (* arm_CSEL X14 X14 X19 Condition_NE *)
  w 0x9a9f11ef;         (* arm_CSEL X15 X15 XZR Condition_NE *)
  w 0xa95147f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&272))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a9f1210;         (* arm_CSEL X16 X16 XZR Condition_NE *)
  w 0x9a9f1231;         (* arm_CSEL X17 X17 XZR Condition_NE *)
  w 0xa90007b8;         (* arm_STP X24 X1 X29 (Immediate_Offset (iword (&0))) *)
  w 0xa9010fa2;         (* arm_STP X2 X3 X29 (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0xa90217a4;         (* arm_STP X4 X5 X29 (Immediate_Offset (iword (&32))) *)
  w 0xa9031fa6;         (* arm_STP X6 X7 X29 (Immediate_Offset (iword (&48))) *)
  w 0xa90427a8;         (* arm_STP X8 X9 X29 (Immediate_Offset (iword (&64))) *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xa9052faa;         (* arm_STP X10 X11 X29 (Immediate_Offset (iword (&80))) *)
  w 0xa90637ac;         (* arm_STP X12 X13 X29 (Immediate_Offset (iword (&96))) *)
  w 0xa9073fae;         (* arm_STP X14 X15 X29 (Immediate_Offset (iword (&112))) *)
  w 0xa90847b0;         (* arm_STP X16 X17 X29 (Immediate_Offset (iword (&128))) *)
  w 0xa95253f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9535bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&304))) *)
  w 0xa95463f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9556bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95673fb;         (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9577bfd;         (* arm_LDP X29 X30 SP (Immediate_Offset (iword (&368))) *)
  w 0x910603ff;         (* arm_ADD SP SP (rvalue (word 384)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd106c3ff;         (* arm_SUB SP SP (rvalue (word 432)) *)
  w 0xa91553f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9165bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91763f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9186bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&384))) *)
  w 0xa91973fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&400))) *)
  w 0xa91a7bfd;         (* arm_STP X29 X30 SP (Immediate_Offset (iword (&416))) *)
  w 0xaa0003fd;         (* arm_MOV X29 X0 *)
  w 0xaa0103fe;         (* arm_MOV X30 X1 *)
  w 0xa94613c3;         (* arm_LDP X3 X4 X30 (Immediate_Offset (iword (&96))) *)
  w 0xa9471bc5;         (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&112))) *)
  w 0xa9481fc1;         (* arm_LDP X1 X7 X30 (Immediate_Offset (iword (&128))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9000fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90107e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9431bc5;         (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&48))) *)
  w 0xa9460fc4;         (* arm_LDP X4 X3 X30 (Immediate_Offset (iword (&96))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa94423c7;         (* arm_LDP X7 X8 X30 (Immediate_Offset (iword (&64))) *)
  w 0xa9470fc4;         (* arm_LDP X4 X3 X30 (Immediate_Offset (iword (&112))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa9452bc9;         (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&80))) *)
  w 0xa9480fc4;         (* arm_LDP X4 X3 X30 (Immediate_Offset (iword (&128))) *)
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
  w 0xa9031be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9052be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9401bc5;         (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa94123c7;         (* arm_LDP X7 X8 X30 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa9422bc9;         (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&32))) *)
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
  w 0xa9061be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9082be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9401bc5;         (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123c7;         (* arm_LDP X7 X8 X30 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422bc9;         (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&32))) *)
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
  w 0xa9091be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94313c3;         (* arm_LDP X3 X4 X30 (Immediate_Offset (iword (&48))) *)
  w 0xa9441bc5;         (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&64))) *)
  w 0xa9451fc1;         (* arm_LDP X1 X7 X30 (Immediate_Offset (iword (&80))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa90c0fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d07e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xf9404be5;         (* arm_LDR X5 SP (Immediate_Offset (word 144)) *)
  w 0xf9404fe6;         (* arm_LDR X6 SP (Immediate_Offset (word 152)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9472be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9482fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0xf94053ec;         (* arm_LDR X12 SP (Immediate_Offset (word 160)) *)
  w 0xf94057ed;         (* arm_LDR X13 SP (Immediate_Offset (word 168)) *)
  w 0xf9405bee;         (* arm_LDR X14 SP (Immediate_Offset (word 176)) *)
  w 0xf9405fe2;         (* arm_LDR X2 SP (Immediate_Offset (word 184)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa90f0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91017e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9110be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94013c3;         (* arm_LDP X3 X4 X30 (Immediate_Offset (iword (&0))) *)
  w 0xf94063e5;         (* arm_LDR X5 SP (Immediate_Offset (word 192)) *)
  w 0xf94067e6;         (* arm_LDR X6 SP (Immediate_Offset (word 200)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9412bc9;         (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&16))) *)
  w 0xa9422fc1;         (* arm_LDP X1 X11 X30 (Immediate_Offset (iword (&32))) *)
  w 0xf9406bec;         (* arm_LDR X12 SP (Immediate_Offset (word 208)) *)
  w 0xf9406fed;         (* arm_LDR X13 SP (Immediate_Offset (word 216)) *)
  w 0xf94073ee;         (* arm_LDR X14 SP (Immediate_Offset (word 224)) *)
  w 0xf94077e2;         (* arm_LDR X2 SP (Immediate_Offset (word 232)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9090fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9511fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&272))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9060fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90707e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9081be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9451fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9120fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91307e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9141be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa94607e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0xeb0000c6;         (* arm_SUBS X6 X6 X0 *)
  w 0xb2607fe7;         (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  w 0xfa0100e7;         (* arm_SBCS X7 X7 X1 *)
  w 0xa94707e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&112))) *)
  w 0x92800028;         (* arm_MOVN X8 (word 1) 0 *)
  w 0xfa000108;         (* arm_SBCS X8 X8 X0 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0101a9;         (* arm_SBCS X9 X13 X1 *)
  w 0xa94807e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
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
  w 0xa90307e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9040fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90517e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9521be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9542be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&320))) *)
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
  w 0xa9061be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9082be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e1fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&224))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9000fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90107e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xf9407be5;         (* arm_LDR X5 SP (Immediate_Offset (word 240)) *)
  w 0xf9407fe6;         (* arm_LDR X6 SP (Immediate_Offset (word 248)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9442be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9452fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xf94083ec;         (* arm_LDR X12 SP (Immediate_Offset (word 256)) *)
  w 0xf94087ed;         (* arm_LDR X13 SP (Immediate_Offset (word 264)) *)
  w 0xf9408bee;         (* arm_LDR X14 SP (Immediate_Offset (word 272)) *)
  w 0xf9408fe2;         (* arm_LDR X2 SP (Immediate_Offset (word 280)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9120fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91317e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9140be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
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
  w 0xa9061ba5;         (* arm_STP X5 X6 X29 (Immediate_Offset (iword (&96))) *)
  w 0xa90723a7;         (* arm_STP X7 X8 X29 (Immediate_Offset (iword (&112))) *)
  w 0xa9082ba9;         (* arm_STP X9 X10 X29 (Immediate_Offset (iword (&128))) *)
  w 0xa9490be1;         (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0xd37ef420;         (* arm_LSL X0 X1 2 *)
  w 0xa94323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0xeb070000;         (* arm_SUBS X0 X0 X7 *)
  w 0x93c1f841;         (* arm_EXTR X1 X2 X1 62 *)
  w 0xfa080021;         (* arm_SBCS X1 X1 X8 *)
  w 0xa94423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0x93c2f862;         (* arm_EXTR X2 X3 X2 62 *)
  w 0xfa070042;         (* arm_SBCS X2 X2 X7 *)
  w 0x93c3f883;         (* arm_EXTR X3 X4 X3 62 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x93c4f8a4;         (* arm_EXTR X4 X5 X4 62 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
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
  w 0xa90007a0;         (* arm_STP X0 X1 X29 (Immediate_Offset (iword (&0))) *)
  w 0xa9010fa2;         (* arm_STP X2 X3 X29 (Immediate_Offset (iword (&16))) *)
  w 0xa90217a4;         (* arm_STP X4 X5 X29 (Immediate_Offset (iword (&32))) *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0xeb0000c6;         (* arm_SUBS X6 X6 X0 *)
  w 0xb2607fe7;         (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  w 0xfa0100e7;         (* arm_SBCS X7 X7 X1 *)
  w 0xa94107e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0x92800028;         (* arm_MOVN X8 (word 1) 0 *)
  w 0xfa000108;         (* arm_SBCS X8 X8 X0 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0101a9;         (* arm_SBCS X9 X13 X1 *)
  w 0xa94207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&32))) *)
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
  w 0xa95227e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9532fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&304))) *)
  w 0xa95437ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&320))) *)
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
  w 0xa90307a0;         (* arm_STP X0 X1 X29 (Immediate_Offset (iword (&48))) *)
  w 0xa9040fa2;         (* arm_STP X2 X3 X29 (Immediate_Offset (iword (&64))) *)
  w 0xa90517a4;         (* arm_STP X4 X5 X29 (Immediate_Offset (iword (&80))) *)
  w 0xa95553f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9565bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95763f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9586bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95973fb;         (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a7bfd;         (* arm_LDP X29 X30 SP (Immediate_Offset (iword (&416))) *)
  w 0x9106c3ff;         (* arm_ADD SP SP (rvalue (word 432)) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let p384_montjscalarmulbase_alt_table_data =
  last p384_montjscalarmulbase_alt_const_data_list;;

let P384_MONTJSCALARMULBASE_ALT_EXEC =
  ARM_MK_EXEC_RULE p384_montjscalarmulbase_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* The mixed addition with the base-point table scan interleaved:            *)
(* Lp384_montjscalarmulbase_alt_p384_montjmixadd_scan in                     *)
(* arm/p384/p384_montjscalarmulbase_alt.S, the 3884 instructions (15536      *)
(* bytes) at .text offset 0xffc, read from                                   *)
(* arm/p384/p384_montjscalarmulbase_alt.o. They have no relocations.         *)
(*                                                                           *)
(* The routine is p384_montjmixadd_alt, all 2996 of its instructions in      *)
(* order (register saves and restores included), with the 888 NEON           *)
(* instructions of the constant-time selection of entry bf - 1 of the        *)
(* 64-entry row at x0 into v0-v5 interleaved one at a time: six direct loads *)
(* of entry 0, then for each entry 1..63 six ldr q, cmhi, add and six bit.   *)
(* Unlike p384_montjmixadd_alt, it takes the row in x0 in place of the       *)
(* output pointer: its 9 final stores go through x29 (its copy of the first  *)
(* input pointer x1), so it writes the sum in place over its first input.    *)
(*                                                                           *)
(* Theorems, the subroutine forms named ..._LEMMA rather than                *)
(* ..._SUBROUTINE_CORRECT / ..._SUBROUTINE_SAFE so that                      *)
(* tools/collect-specs.sh does not take them for function specifications:    *)
(*   P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_CORRECT (body)                  *)
(*   P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_SUBROUTINE_LEMMA (subroutine)   *)
(*   P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_SAFE (body)                     *)
(*   P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_SAFE_SUBROUTINE_LEMMA           *)
(*     (subroutine)                                                          *)
(*                                                                           *)
(* Proof: that of P384_MONTJMIXADD_ALT_CORRECT, with each field operation    *)
(* instance (ARM_MACRO_SIM_ABBREV_TAC) extended by the scan state at its     *)
(* ends, and the core tactics (copies of those of bignum_montsqr_p384_alt,   *)
(* bignum_montmul_p384_alt and the sub instances) stepping the scan          *)
(* instructions on the way (HMB_SCAN_STEPS_TAC, HMB_SCAN_ACCSTEPS_TAC). The  *)
(* scan state at each point is computed from the code by abstract            *)
(* interpretation of its scan instructions (hmb_scan_analyse in              *)
(* arm/proofs/utils/p384_scalarmulbase_common.ml, with the other scan        *)
(* machinery).                                                               *)
(* ------------------------------------------------------------------------- *)

let p384_montjscalarmulbase_alt_mixadd_scan_mc =
  let text,_,_ =
    load_elf_arm (load_file "arm/p384/p384_montjscalarmulbase_alt.o") in
  define_word_list "p384_montjscalarmulbase_alt_mixadd_scan_mc"
    (term_of_bytes (Bytes.sub text 0xffc 0x3cb0));;

let P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_EXEC =
  ARM_MK_EXEC_RULE p384_montjscalarmulbase_alt_mixadd_scan_mc;;

(* ------------------------------------------------------------------------- *)
(* The core tactics of bignum_montsqr_p384_alt.ml and                        *)
(* bignum_montmul_p384_alt.ml (BIGNUM_MONTSQR_P384_ALT_TAC and               *)
(* BIGNUM_MONTMUL_P384_ALT_TAC with their _CORE_TAC and _FINAL_TAC parts),   *)
(* copied unchanged except for the names, the scan description sc in place   *)
(* of the EXEC, and ARM_ACCSTEPS_TAC / ARM_SIM_TAC replaced by the           *)
(* scan-aware HMB_SCAN_ACCSTEPS_TAC / HMB_SCAN_SIM_TAC. The lemmas and       *)
(* tactics they use (P384_ALT_MONTRED_TAC etc., the same in both files) are  *)
(* the ones loaded with those files.                                         *)
(* ------------------------------------------------------------------------- *)

let HMB_SCAN_MONTSQR_P384_ALT_CORE_TAC sc =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** Simulate up to the end of the addition of the w * 2^384 terms ***)

  HMB_SCAN_ACCSTEPS_TAC sc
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

let HMB_SCAN_MONTSQR_P384_ALT_FINAL_TAC sc =
  HMB_SCAN_ACCSTEPS_TAC sc (193--199) (193--208) THEN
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

let HMB_SCAN_MONTSQR_P384_ALT_TAC sc =

  (*** Globalize the a EXP 2 <= 2 EXP 384 * p_384  assumption ***)

  ASM_CASES_TAC `a EXP 2 <= 2 EXP 384 * p_384` THENL
   [ASM_REWRITE_TAC[]; HMB_SCAN_SIM_TAC sc (1--208)] THEN

  (*** The main part and the bound on t ***)

  HMB_SCAN_MONTSQR_P384_ALT_CORE_TAC sc THEN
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

  HMB_SCAN_MONTSQR_P384_ALT_FINAL_TAC sc THEN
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

let HMB_SCAN_MONTMUL_P384_ALT_CORE_TAC sc =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** Simulate up to the end of the addition of the w * 2^384 terms ***)

  HMB_SCAN_ACCSTEPS_TAC sc
   [12; 14; 16; 18; 20; 21; 22; 23; 24; 25; 27; 28; 30; 32; 33; 34; 37; 38;
    39; 40; 41; 43; 44; 45; 47; 48; 49; 50; 51; 52; 53; 54; 55; 56; 59; 60;
    61; 63; 65; 67; 69; 70; 72; 73; 75; 76; 77; 78; 79; 80; 81; 82; 83; 85;
    86; 87; 88; 89; 90; 91; 92; 93; 94; 97; 98; 101; 103; 105; 107; 109;
    111; 112; 113; 114; 115; 116; 117; 118; 119; 120; 122; 123; 124; 125;
    126; 127; 128; 129; 130; 131; 132; 133; 135; 137; 139; 141; 143; 145;
    147; 149; 150; 152; 153; 154; 155; 156; 157; 158; 159; 160; 162; 163;
    164; 165; 166; 167; 168; 169; 170; 171; 172; 175; 176; 178; 181; 183;
    185; 187; 189; 191; 192; 193; 194; 195; 196; 197; 198; 199; 200; 202;
    203; 204; 205; 206; 207; 208; 209; 210; 211; 212; 215; 216; 219; 220;
    222; 224; 226; 228; 229; 230; 231; 232; 233; 234; 235; 236; 237; 238;
    239; 240; 242; 243; 244; 245; 246; 247; 248]
   (1--248) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; COND_SWAP; GSYM WORD_BITVAL]) THEN

  (*** Analyze the Montgomery steps and the non-flag-setting carries ***)

  P384_ALT_MONTRED_TAC THEN
  P384_ALT_DECARRY_TAC
   [32; 69; 80; 111; 117; 147; 157; 191; 197; 228; 234] THEN

  (*** The main identity, with the top word as a signed carry ***)

  SUBGOAL_THEN
   `&2 pow 384 *
    (&(bignum_of_wordlist
        [sum_s242; sum_s243; sum_s244; sum_s245; sum_s246; sum_s247]) +
     &2 pow 384 * (&(bitval carry_s247) - &(bitval carry_s240))):real =
    &a * &b +
    &p_384 * &(bignum_of_wordlist
                 [sum_s33; sum_s72; sum_s97; sum_s149; sum_s175; sum_s215])`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** Hence the top word sum_s248 is that signed carry ***)

  SUBGOAL_THEN
   `&(val(sum_s248:int64)):real =
    &(bitval carry_s247) - &(bitval carry_s240)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P384_ALT_TOPWORD_LEMMA THEN
    MAP_EVERY EXISTS_TAC
     [`carry_s248:bool`;
      `&(bignum_of_wordlist
          [sum_s242; sum_s243; sum_s244; sum_s245; sum_s246;
           sum_s247]):real`] THEN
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
         [sum_s242; sum_s243; sum_s244; sum_s245; sum_s246; sum_s247;
          sum_s248]` THEN
  SUBGOAL_THEN
   `2 EXP 384 * t =
    a * b +
    p_384 * bignum_of_wordlist
             [sum_s33; sum_s72; sum_s97; sum_s149; sum_s175; sum_s215]`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,1);
                BIGNUM_OF_WORDLIST_SING] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&(val(sum_s248:int64)):real = x`) o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&2 pow 384 * x:real = y`) o concl)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The final correction, again shared. Given the bound on t, which is used   *)
(* only in the callers, this sets up the final state with the comparison     *)
(* flag replaced by t < p_384.                                               *)
(* ------------------------------------------------------------------------- *)

let HMB_SCAN_MONTMUL_P384_ALT_FINAL_TAC sc =
  HMB_SCAN_ACCSTEPS_TAC sc (249--255) (249--264) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM WORD_BITVAL; COND_SWAP; REAL_BITVAL_NOT]) THEN
  SUBGOAL_THEN `carry_s255 <=> t < p_384` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
    SUBGOAL_THEN
     `&2 pow 448 * &(bitval carry_s255) + &t - &p_384:real =
      &(bignum_of_wordlist
         [sum_s249; sum_s250; sum_s251; sum_s252; sum_s253; sum_s254;
          sum_s255])`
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

let HMB_SCAN_MONTMUL_P384_ALT_TAC sc =

  (*** Globalize the a * b <= 2 EXP 384 * p_384  assumption ***)

  ASM_CASES_TAC `a * b <= 2 EXP 384 * p_384` THENL
   [ASM_REWRITE_TAC[]; HMB_SCAN_SIM_TAC sc (1--264)] THEN

  (*** The main part and the bound on t ***)

  HMB_SCAN_MONTMUL_P384_ALT_CORE_TAC sc THEN
  SUBGOAL_THEN `t < 2 * p_384 /\ (2 EXP 384 * t == a * b) (mod p_384)`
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

  HMB_SCAN_MONTMUL_P384_ALT_FINAL_TAC sc THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `t MOD p_384` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == a * b) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * a * b) (mod p)`)) THEN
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

(* ------------------------------------------------------------------------- *)
(* The scan registers: the selected entry in v0-v5, the mask in v22, the     *)
(* counter in v23, bf in v24 and 1 in v25, and the entries loaded by the two *)
(* scan loops of the main code in v16-v21. The scan of the mixed addition:   *)
(* its 888 scan instructions, with the row pointer in x0.                    *)
(* ------------------------------------------------------------------------- *)

let hmb_regs =
  {scan_acc = 0; scan_ld = 16; scan_mask = 22; scan_cnt = 23;
   scan_bf = 24; scan_one = 25};;

let hmb_mixadd_scan =
  hmb_scan_analyse hmb_regs "X0" p384_montjscalarmulbase_alt_mixadd_scan_mc
    P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_EXEC 888;;

let hmb_scan_qmaych =
  "MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q16; Q17; Q18; Q19; Q20; Q21; Q22;
              Q23]";;

(* ------------------------------------------------------------------------- *)
(* Local variables and field operation instances, as in                      *)
(* p384_montjmixadd_alt.ml with the scan state at the ends of each instance. *)
(* The output x_3, y_3, z_3 of p384_montjmixadd_alt is here x_1, y_1, z_1    *)
(* (written only by the final stores, not by any instance).                  *)
(* ------------------------------------------------------------------------- *)

let hmb_scan_lvs =
 ["x_1",[`X29`;`0`];
  "y_1",[`X29`;`48`];
  "z_1",[`X29`;`96`];
  "x_2",[`X30`;`0`];
  "y_2",[`X30`;`48`];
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

let hmb_scan_montsqr_template p0 p1 = parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = a
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,0x3cb0) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_montjscalarmulbase_alt_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X0 s = read X0 t /\\
              read X29 s = read X29 t /\\
              read X30 s = read X30 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              a)
         (\\s. read PC s = pcout /\\
              (a EXP 2 <= 2 EXP 384 * p_384
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                    8 * 6)) s =
                   (inverse_mod p_384 (2 EXP 384) * a EXP 2) MOD p_384) /\\
              %s)
         (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10;
                     X11; X12; X13; X14; X15; X16; X17; X19; X20;
                     X21; X22; X23; X24; X25; X26] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  (hmb_scan_state hmb_mixadd_scan p0 "s")
  (hmb_scan_state hmb_mixadd_scan p1 "s") hmb_scan_qmaych);;

let hmb_scan_montmul_template p0 p1 = parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = a
    ==>
    !b. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = b
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,0x3cb0) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_montjscalarmulbase_alt_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X0 s = read X0 t /\\
              read X29 s = read X29 t /\\
              read X30 s = read X30 t /\\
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
         (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                     X10; X11; X12; X13; X14; X15; X16; X17; X19;
                     X20; X21; X22; X23; X24; X25; X26; X27; X28] ,, %s ,,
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
    nonoverlapping (word pc,0x3cb0) (word_add (read p3 t) (word n3),48) /\\
    nonoverlapping (row:int64,6144) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc)
                p384_montjscalarmulbase_alt_mixadd_scan_mc /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X0 s = read X0 t /\\
              read X29 s = read X29 t /\\
              read X30 s = read X30 t /\\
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

(* The core of LOCAL_SUB_P384_TAC in p384_montjmixadd_alt.ml, with the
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

let LOCAL_MONTSQR_SCAN_TAC =
  HMB_SCAN_MACRO_SIM_ABBREV_TAC hmb_mixadd_scan hmb_scan_lvs 208
    hmb_scan_montsqr_template
    (HMB_SCAN_CORE_PREP_TAC THEN
     HMB_SCAN_MONTSQR_P384_ALT_TAC hmb_mixadd_scan);;

let LOCAL_MONTMUL_SCAN_TAC =
  HMB_SCAN_MACRO_SIM_ABBREV_TAC hmb_mixadd_scan hmb_scan_lvs 264
    hmb_scan_montmul_template
    (HMB_SCAN_CORE_PREP_TAC THEN
     HMB_SCAN_MONTMUL_P384_ALT_TAC hmb_mixadd_scan);;

let LOCAL_SUB_SCAN_TAC =
  HMB_SCAN_MACRO_SIM_ABBREV_TAC hmb_mixadd_scan hmb_scan_lvs 27
    hmb_scan_sub_template
    (HMB_SCAN_CORE_PREP_TAC THEN
     HMB_SCAN_SUB_P384_TAC hmb_mixadd_scan);;

(* ------------------------------------------------------------------------- *)
(* The mixed addition with the scan, the body (after the register saves).    *)
(* Unlike p384_montjmixadd_alt, it writes its result in place over its first *)
(* input p1, and the table row to scan is passed in x0.                      *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_CORRECT = time prove
 (`!p1 t1 p2 t2 row bf pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,288))
            [(word pc,0x3cb0); (p1,144); (p2,96); (row,6144)] /\
        nonoverlapping (p1,144) (word pc,0x3cb0) /\
        nonoverlapping (p1,144) (row,6144) /\
        1 <= val bf /\ val bf <= 64
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    p384_montjscalarmulbase_alt_mixadd_scan_mc /\
                  read PC s = word(pc + 0x1c) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [row; p1; p2] s /\
                  read Q24 s = word_duplicate (bf:int64) /\
                  read Q23 s = word_duplicate (word 1:int64) /\
                  read Q25 s = word_duplicate (word 1:int64) /\
                  bignum_triple_from_memory (p1,6) s = t1 /\
                  bignum_pair_from_memory (p2,6) s = t2)
             (\s. read PC s = word (pc + 0x3c90) /\
                  (!P1 P2. represents_p384 P1 t1 /\
                           represents2_p384 P2 t2 /\
                           ~(P1 = P2)
                           ==> represents_p384
                                (group_mul p384_group P1 P2)
                                (bignum_triple_from_memory(p1,6) s)) /\
                  read Q0 s = hmb_sel_entry row (val bf) 0 s /\
                  read Q1 s = hmb_sel_entry row (val bf) 1 s /\
                  read Q2 s = hmb_sel_entry row (val bf) 2 s /\
                  read Q3 s = hmb_sel_entry row (val bf) 3 s /\
                  read Q4 s = hmb_sel_entry row (val bf) 4 s /\
                  read Q5 s = hmb_sel_entry row (val bf) 5 s /\
                  read Q24 s = word_duplicate bf /\
                  read Q25 s = word_duplicate (word 1:int64))
          (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20;
                      X21; X22; X23; X24; X25; X26; X27; X28; X29; X30] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p1,144);
                      memory :> bytes(stackpointer,288)])`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
    `x2:num`; `y2:num`; `row:int64`; `bf:int64`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ;
              bignum_pair_from_memory; bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `tt = read (memory :> bytes(row,6144)) s0` THEN

  LOCAL_MONTSQR_SCAN_TAC 2 ["zp2";"z_1"] THEN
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
  HMB_SCAN_STEPS_TAC hmb_mixadd_scan (21--74) THEN
  HMB_SCAN_SEL_TO_ENTRY_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s74" THEN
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
    REWRITE_TAC[p_384] THEN
    CONV_TAC(LAND_CONV(funpow 3 RAND_CONV
     (ONCE_DEPTH_CONV INVERSE_MOD_CONV))) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    ONCE_REWRITE_TAC[GSYM MOD_MOD_REFL] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MOD_CONV) THEN
    REWRITE_TAC[GSYM p_384; GSYM(NUM_REDUCE_CONV `2 EXP 384`)] THEN
    REWRITE_TAC[MOD_MOD_REFL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[weierstrass_of_affine_p384] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "P1" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P384_GROUP; weierstrass_add];
    ALL_TAC] THEN
  MAP_EVERY (MP_TAC o C SPEC unreplemma)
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
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[lemont; demont]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_REM] THEN
  REWRITE_TAC[pumont; dismont; unmont] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GSYM
    weierstrass_of_affine_p384]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_add THEN ASM_REWRITE_TAC[] THEN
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
(* The subroutine form, with the register saves and restores. (Named         *)
(* ..._SUBROUTINE_LEMMA, not ..._SUBROUTINE_CORRECT, so that it is not       *)
(* taken by tools/collect-specs.sh for the specification of a function.)     *)
(* Unlike p384_montjmixadd_alt, this writes the sum in place over its first  *)
(* input p1 (in x1) and scans the table row at x0. hmb_sel_entry is expanded *)
(* in both the goal and the body theorem first, so that the epilogue steps   *)
(* carry the memory reads to the final state.                                *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_SUBROUTINE_LEMMA = time prove
 (`!p1 t1 p2 t2 row bf pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word 384),384))
          [(word pc,0x3cb0); (p1,144); (p2,96); (row,6144)] /\
      nonoverlapping (p1,144) (word pc,0x3cb0) /\
      nonoverlapping (p1,144) (row,6144) /\
      1 <= val bf /\ val bf <= 64
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc)
                  p384_montjscalarmulbase_alt_mixadd_scan_mc /\
                read PC s = word pc /\ read SP s = stackpointer /\
                read X30 s = returnaddress /\ C_ARGUMENTS [row; p1; p2] s /\
                read Q24 s = word_duplicate (bf:int64) /\
                read Q23 s = word_duplicate (word 1:int64) /\
                read Q25 s = word_duplicate (word 1:int64) /\
                bignum_triple_from_memory (p1,6) s = t1 /\
                bignum_pair_from_memory (p2,6) s = t2)
           (\s. read PC s = returnaddress /\
                (!P1 P2. represents_p384 P1 t1 /\
                         represents2_p384 P2 t2 /\ ~(P1 = P2)
                         ==> represents_p384 (group_mul p384_group P1 P2)
                               (bignum_triple_from_memory(p1,6) s)) /\
                read Q0 s = hmb_sel_entry row (val bf) 0 s /\
                read Q1 s = hmb_sel_entry row (val bf) 1 s /\
                read Q2 s = hmb_sel_entry row (val bf) 2 s /\
                read Q3 s = hmb_sel_entry row (val bf) 3 s /\
                read Q4 s = hmb_sel_entry row (val bf) 4 s /\
                read Q5 s = hmb_sel_entry row (val bf) 5 s /\
                read Q24 s = word_duplicate bf /\
                read Q25 s = word_duplicate (word 1:int64))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(p1,144);
                       memory :> bytes(word_sub stackpointer (word 384),384)])`,
  REWRITE_TAC[hmb_sel_entry] THEN
  ARM_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_EXEC
   (REWRITE_RULE[hmb_sel_entry]
     P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 384);;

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

let HMB_PREP_A = HMB_PREP_A_PROVE P384_MONTJSCALARMULBASE_ALT_EXEC;;
let HMB_PREP_B = HMB_PREP_B_PROVE P384_MONTJSCALARMULBASE_ALT_EXEC;;
let HMB_DIGITS = HMB_DIGITS_PROVE P384_MONTJSCALARMULBASE_ALT_EXEC;;

let HMB_SEL_TOP =
  HMB_SEL_PROVE hmb_regs P384_MONTJSCALARMULBASE_ALT_EXEC 0xb30 32;;
let HMB_SEL_ROW6 =
  HMB_SEL_PROVE hmb_regs P384_MONTJSCALARMULBASE_ALT_EXEC 0xc14 64;;

let HMB_STOREENTRY_ACC =
  HMB_STOREENTRY_PROVE hmb_regs P384_MONTJSCALARMULBASE_ALT_EXEC 0xb68 0 `X2`;;
let HMB_STOREENTRY_ROW6 =
  HMB_STOREENTRY_PROVE hmb_regs P384_MONTJSCALARMULBASE_ALT_EXEC 0xc4c 144
    `X2`;;
let HMB_STOREENTRY_HEAD =
  HMB_STOREENTRY_PROVE hmb_regs P384_MONTJSCALARMULBASE_ALT_EXEC 0xcc0 144
    `X29`;;
let HMB_STOREENTRY_OUTER =
  HMB_STOREENTRY_RULE
   (HMB_STOREENTRY_PROVE hmb_regs P384_MONTJSCALARMULBASE_ALT_EXEC 0xd54 144
     `X29`);;
let HMB_STOREENTRY_INNER =
  HMB_STOREENTRY_RULE
   (HMB_STOREENTRY_PROVE hmb_regs P384_MONTJSCALARMULBASE_ALT_EXEC 0xde4 144
     `X29`);;

(* ------------------------------------------------------------------------- *)
(* The precomputed table: the top row (block 7, 32 entries), rows for the    *)
(* blocks 6, 5, ..., 0 (64 entries each) and -G.                             *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p384_montjscalarmulbase_alt_table_data <=>
   read (memory :> bytes(tab,46176)) s =
   num_of_bytelist p384_montjscalarmulbase_alt_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` p384_montjscalarmulbase_alt_table_data)]);;

let hmb_entry_represents2_thms =
  HMB_NEG_G_REPRESENTS2 ::
  flat(map (fun m -> map (HMB_ENTRY_REPRESENTS2 m)
                         (0--(1 lsl (hmb_teeth_ml m - 1) - 1)))
           (0--7));;

let P384_MONTJSCALARMULBASE_ALT_TABLE_LEMMA = time prove
 (`read (memory :> bytes(wpc,46176)) s =
   num_of_bytelist p384_montjscalarmulbase_alt_table_data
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
  HMB_TABLE_TAC P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA
    p384_montjscalarmulbase_alt_table_data hmb_entry_represents2_thms);;

(* The storeentry blocks of the main proof (HMB_STORE_ENTRY_TAC), with this  *)
(* table and the frame at stackpointer + 432.                                *)

let HMB_STORE_TAC =
  HMB_STORE_ENTRY_TAC P384_MONTJSCALARMULBASE_ALT_EXEC
   P384_MONTJSCALARMULBASE_ALT_TABLE_LEMMA represents2_p384 432;;

(* ------------------------------------------------------------------------- *)
(* The two local subroutines: the copy of p384_montjdouble_alt and the       *)
(* mixed addition with the interleaved table scan.                           *)
(* ------------------------------------------------------------------------- *)

let hmb_jdouble_offset = 0x4cac and hmb_mixadd_scan_offset = 0xffc;;

let hmb_mc = SPECL [`pc:num`; `tables:num`] p384_montjscalarmulbase_alt_mc;;

(* p384_montjdouble_alt with the return and stack frame added, as in
   P384_MONTJDOUBLE_ALT_SUBROUTINE_CORRECT, but with the exact frame of
   P384_MONTJDOUBLE_ALT_CORRECT, which leaves the SIMD registers alone. *)

let HMB_JDOUBLE_LEMMA = prove
 (`!p3 p1 t1 pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 432),432))
            [(word pc,0x225c); (p1,144); (p3,144)] /\
        nonoverlapping (p3,144) (word pc,0x225c)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [p3; p1] s /\
                  bignum_triple_from_memory (p1,6) s = t1)
             (\s. read PC s = returnaddress /\
                  !P. represents_p384 P t1
                      ==> represents_p384 (group_mul p384_group P P)
                            (bignum_triple_from_memory(p3,6) s))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(word_sub stackpointer (word 432),432)])`,
  ARM_ADD_RETURN_STACK_TAC P384_MONTJDOUBLE_ALT_EXEC
   P384_MONTJDOUBLE_ALT_CORRECT
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 432);;

let LOCAL_JDOUBLE_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory] HMB_JDOUBLE_LEMMA) in
  ARM_SUBROUTINE_SIM_TAC
   (hmb_mc,P384_MONTJSCALARMULBASE_ALT_EXEC,hmb_jdouble_offset,
    p384_montjdouble_alt_mc,th)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
   mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral hmb_jdouble_offset);
   `read SP s`; `read X30 s`];;

(* The mixed addition and scan; bf is the scan index, a term without s.      *)
(* The row is passed in x0 and the sum is written over the first input.      *)

let LOCAL_MIXADD_SCAN_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[hmb_sel_entry; bignum_triple_from_memory;
                    bignum_pair_from_memory; HMB_DUP1]
       P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_SUBROUTINE_LEMMA) in
  fun bf ->
    ARM_SUBROUTINE_SIM_TAC
     (hmb_mc,P384_MONTJSCALARMULBASE_ALT_EXEC,hmb_mixadd_scan_offset,
      p384_montjscalarmulbase_alt_mixadd_scan_mc,th)
    [`read X1 s`;
     `read(memory :> bytes(read X1 s,8 * 6)) s,
      read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
      read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
     `read X2 s`;
     `read(memory :> bytes(read X2 s,8 * 6)) s,
      read(memory :> bytes(word_add (read X2 s) (word 48),8 * 6)) s`;
     `read X0 s`; bf;
     mk_binop `(+):num->num->num` `pc:num`
              (mk_small_numeral hmb_mixadd_scan_offset);
     `read SP s`; `read X30 s`];;

(* ------------------------------------------------------------------------- *)
(* The stack frame of the main body, whose stack pointer is stackpointer +   *)
(* 432: acc (XA, YA, ZA), tabent (XT, YT), fixup (XB, YB, ZB) and the        *)
(* digits, at the offsets 0, 144, 240 and 384 from it as in the code.        *)
(* ------------------------------------------------------------------------- *)

let HMB_DIGITS_READ_SP = SPEC `816` HMB_DIGITS_READ_OFFSET;;

let HMB_ABBREV_ACC_TAB_TAC =
  HMB_ABBREV_STACK_TAC "s0"
   [("XA",432); ("YA",480); ("ZA",528); ("XT",576); ("YT",624)];;

let HMB_ABBREV_ACC_TAC sname suffix =
  HMB_ABBREV_STACK_TAC sname
   (map (fun (v,ofs) -> v ^ suffix,ofs)
        [("XA",432); ("YA",480); ("ZA",528)]);;

let HMB_ABBREV_ACCB_TAC sname =
  HMB_ABBREV_STACK_TAC sname [("XB",672); ("YB",720); ("ZB",768)];;

(* ------------------------------------------------------------------------- *)
(* The inner loop over the blocks 6, ..., 1 at position i: the additions of  *)
(* d(6,i), ..., d(1,i) with the scans for d(5,i), ..., d(0,i), then the      *)
(* addition of d(0,i) with the scan of the top row for the next position.    *)
(* ------------------------------------------------------------------------- *)

let HMB_INNER = prove
 (`!pc tables stackpointer u i.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (stackpointer,1728))
         [(word pc,0x6f08); (word tables,46176)] /\
     2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 7
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_montjscalarmulbase_alt_mc pc tables) /\
               read PC s = word(pc + 0xdbc) /\
               read SP s = word_add stackpointer (word 432) /\
               read X19 s = word tables /\
               read X28 s = word_add (word tables) (word 3072) /\
               read X22 s =
               word_add stackpointer (word(816 + 16 * (8 * (6 - i) + 2))) /\
               read Q25 s = word_duplicate (word 1:int64) /\
               read (memory :> bytes(word_add stackpointer (word 816),912)) s =
               hmb_digits u /\
               read (memory :> bytes(word tables,46176)) s =
               num_of_bytelist p384_montjscalarmulbase_alt_table_data /\
               represents_p384
                (group_zpow p384_group G_384 (hmb_acc u i 7))
                (read (memory :> bytes(word_add stackpointer (word 432),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s) /\
               represents2_p384
                (group_zpow p384_group G_384 (hmb_comb u 6 i))
                (read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 624),8 * 6)) s))
          (\s. read PC s = word(pc + 0xe74) /\
               read X28 s = word tables /\
               read X22 s =
               word_add stackpointer (word(816 + 16 * (8 * (7 - i) + 1))) /\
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
               represents_p384
                (group_zpow p384_group G_384 (hmb_acc u i 0))
                (read (memory :> bytes(word_add stackpointer (word 432),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s,
                 read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X22; X23; X28; X29; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,672)])`,
  MAP_EVERY X_GEN_TAC
   [`pc:num`; `tables:num`; `stackpointer:int64`; `u:num`; `i:num`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PUP_TAC `6` `pc + 0xdc0` `pc + 0xe50`
   `\t s. (read SP s = word_add stackpointer (word 432) /\
           read X19 s = word tables /\
           read X28 s = word_add (word tables) (word(3072 + 6144 * t)) /\
           read X22 s =
           word_add stackpointer (word(816 + 16 * (8 * (6 - i) + 2 + t))) /\
           read X23 s = word(6 - t) /\
           read Q25 s = word_duplicate (word 1:int64) /\
           read (memory :> bytes(word_add stackpointer (word 816),912)) s =
           hmb_digits u /\
           read (memory :> bytes(word tables,46176)) s =
           num_of_bytelist p384_montjscalarmulbase_alt_table_data /\
           represents_p384
            (group_zpow p384_group G_384 (hmb_acc u i (7 - t)))
            (read (memory :> bytes(word_add stackpointer (word 432),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s) /\
           represents2_p384
            (group_zpow p384_group G_384 (hmb_comb u (6 - t) i))
            (read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s,
             read (memory :> bytes(word_add stackpointer (word 624),8 * 6)) s)) /\
          (read ZF s <=> t = 6)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (1--1) THEN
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
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (1--9) THEN
    SUBGOAL_THEN
     `word_add (word_add (word tables) (word (3072 + 6144 * t)))
               (word 6144):int64 =
      word_add (word tables) (word(3072 + 6144 * (t + 1))) /\
      word_add (word_add stackpointer
                 (word (816 + 16 * (8 * (6 - i) + 2 + t))))
               (word 16):int64 =
      word_add stackpointer (word(816 + 16 * (8 * (6 - i) + 2 + (t + 1))))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [CONJ_TAC THEN HMB_PTR_EQ_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM HMB_DUP_JOIN]) THEN
    MP_TAC(SPECL [`u:num`; `5 - t`; `i:num`] HMB_VAL_BF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    LOCAL_MIXADD_SCAN_TAC `bf:int64` 10 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
    HMB_STORE_TAC HMB_STOREENTRY_INNER "s10" `u:num` (`5 - t`,`i:num`)
      (Some `t + 1`) THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (12--12) THEN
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
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (1--1) THEN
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
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (1--9) THEN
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
(* Representation lemmas: affine as Jacobian with z = 1 (in Montgomery form, *)
(* 2^384 mod p_384), uniqueness, and the negation p_384 - y of a point other *)
(* than the identity.                                                        *)
(* ------------------------------------------------------------------------- *)

let HMB_REPRESENTS_P384_2 = prove
 (`!P x y. represents_p384 P (x,y,2 EXP 384 MOD p_384) <=>
           represents2_p384 P (x,y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents2_p384; represents_p384; paired; tripled] THEN
  SUBGOAL_THEN `montgomery_decode (384,p_384) (2 EXP 384 MOD p_384) =
                ring_1 (integer_mod_ring p_384)`
  SUBST1_TAC THENL
   [REWRITE_TAC[montgomery_decode; INTEGER_MOD_RING_CLAUSES; p_384] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP 384 MOD p_384 < p_384` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p_384`;
                 `SOME(montgomery_decode (384,p_384) x,
                       montgomery_decode (384,p_384) y)`]
         WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS) THEN
  REWRITE_TAC[jacobian_of_weierstrass] THEN ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384; weierstrass_point;
                IN_INTEGER_MOD_RING_CARRIER] THEN
    SIMP_TAC[MONTGOMERY_DECODE; HMB_P384_NZ];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let HMB_REPRESENTS_UNIQUE = prove
 (`!P Q t. represents_p384 P t /\ represents_p384 Q t ==> P = Q`,
  REWRITE_TAC[FORALL_PAIR_THM; represents_p384] THEN MESON_TAC[]);;

(* As REPRESENTS_P384_NEGATION_ALT in arm/proofs/p384_montjscalarmul_alt.ml. *)

let HMB_REPRESENTS_NEGATION_ALT = prove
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
    CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(--x:int == y) (mod n) ==> (--(a * x) == a * y) (mod n)`) THEN
    REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_LNEG] THEN
    REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    ASM_SIMP_TAC[MOD_LT] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MOD_0] THEN
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; LT_IMP_LE] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let HMB_REPRESENTS_NEG = prove
 (`!P x y z.
        represents_p384 P (x,y,z) /\
        P IN group_carrier p384_group /\ ~(P = group_id p384_group)
        ==> represents_p384 (group_inv p384_group P) (x,p_384 - y,z)`,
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
 `\j s. (read SP s = word_add stackpointer (word 432) /\
         read X19 s = word tables /\
         read X20 s = word(6 - j) /\
         read X21 s = res /\
         read X22 s =
         word_add stackpointer (word(816 + 16 * (8 * (j + 1) + 1))) /\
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
         read (memory :> bytes(word_add stackpointer (word 816),912)) s =
         hmb_digits (hmb_u n) /\
         read (memory :> bytes(word tables,46176)) s =
         num_of_bytelist p384_montjscalarmulbase_alt_table_data /\
         represents_p384
          (group_zpow p384_group G_384 (hmb_acc (hmb_u n) (6 - j) 0))
          (read (memory :> bytes(word_add stackpointer (word 432),8 * 6)) s,
           read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s,
           read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s)) /\
        (read ZF s <=> j = 6)`;;

(* ------------------------------------------------------------------------- *)
(* Helpers for the main proof.                                               *)
(* ------------------------------------------------------------------------- *)

let hmb_is_tabmem sname th =
  free_in (mk_var(sname,`:armstate`)) (concl th) &&
  free_in `p384_montjscalarmulbase_alt_table_data` (concl th);;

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
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_ALT_EXEC "s1" THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS]
    (SPECL [`res:int64`; `n:num`; `pc:num`; `tables:num`] HMB_PREP_B)) THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_ALT_EXEC "s2" THEN

  (*** The digit recoding ***)

  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),r)))
   [("h0",`read X3 s2`); ("h1",`read X4 s2`); ("h2",`read X5 s2`);
    ("h3",`read X6 s2`); ("h4",`read X7 s2`); ("h5",`read X8 s2`)] THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 432):int64`;
            `h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`; `h4:int64`;
            `h5:int64`; `word 1:int64`] HMB_DIGITS)) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_ALT_EXEC "s3" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HMB_BIGNUM_TOP1]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `bignum_of_wordlist [h0; h1; h2; h3; h4; h5] = hmb_kf n DIV 2`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM hmb_u]) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (4--5) THEN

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
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (6--19) THEN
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
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_ALT_EXEC "s20" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_EQ_0; ARITH_EQ]) THEN
  HMB_STATE_ASM_REWRITE_TAC "s20"
   [ASSUME `val(bf0:int64) = hmb_idx (hmb_u n) 7 6 + 1`; ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(7,6) as the initial accumulator, with z = 1 (Montgomery) ***)

  HMB_STORE_TAC HMB_STOREENTRY_ACC "s20" `hmb_u n` (`7`,`6`) None THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (22--27) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 528),8 * 6)) s27 =
    2 EXP 384 MOD p_384`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; p_384] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `represents_p384
     (group_zpow p384_group G_384 (hmb_acc (hmb_u n) 6 7))
     (read (memory :> bytes(word_add stackpointer (word 432),8 * 6)) s27,
      read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s27,
      read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s27)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HMB_ACC_FIRST_GROUP; HMB_REPRESENTS_P384_2] THEN
    MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The scan of row 6 for d(6,6) ***)

  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (28--38) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM HMB_DUP_JOIN]) THEN
  MP_TAC(REWRITE_RULE[HMB_DUP1] (SPECL [`pc:num`; `tables:num`;
         `word_add (word tables) (word 3072):int64`; `bf1:int64`]
         HMB_SEL_ROW6)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_ALT_EXEC "s39" THEN
  HMB_STATE_ASM_REWRITE_TAC "s39"
   [ASSUME `val(bf1:int64) = hmb_idx (hmb_u n) 6 6 + 1`; ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(6,6) as the table entry ***)

  HMB_STORE_TAC HMB_STOREENTRY_ROW6 "s39" `hmb_u n` (`6`,`6`) (Some `0`) THEN
  SUBGOAL_THEN
   `represents2_p384
     (group_zpow p384_group G_384 (hmb_comb (hmb_u n) 6 6))
     (read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s40,
      read (memory :> bytes(word_add stackpointer (word 624),8 * 6)) s40)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HMB_COMB_REPRESENTS2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (41--43) THEN

  (*** The inner loop for position 6 ***)

  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; HMB_DUP1;
   ARITH_RULE `6 - 6 = 0 /\ 7 - 6 = 1 /\ 8 * 0 + 2 = 2 /\ 8 * 1 = 8 /\
               8 + 1 = 9 /\ 16 * 2 = 32 /\ 16 * 9 = 144 /\ 816 + 32 = 848 /\
               816 + 144 = 960`]
     (SPECL [`pc:num`; `tables:num`; `stackpointer:int64`; `hmb_u n`; `6`]
       HMB_INNER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_ALT_EXEC "s44" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hmb_sel_entry]) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (45--46) THEN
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

  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (2--4) THEN
  LOCAL_JDOUBLE_TAC 5 THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `group_zpow p384_group G_384 (hmb_acc (hmb_u n) (6 - j) 0)` o
    check (fun th -> is_forall(concl th) &&
                     free_in `s5:armstate` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  HMB_ABBREV_ACC_TAC "s5" "D" THEN

  (*** The addition of d(7,5-j) with the scan of row 6 ***)

  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (6--13) THEN
  SUBGOAL_THEN
   `word_add (word_add stackpointer
               (word (816 + 16 * (8 * (j + 1) + 1))))
             (word 16):int64 =
    word_add stackpointer (word(816 + 16 * (8 * (j + 1) + 2)))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [HMB_PTR_EQ_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM HMB_DUP_JOIN]) THEN
  LOCAL_MIXADD_SCAN_TAC `bf:int64` 14 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
  SUBGOAL_THEN
   `represents_p384
     (group_zpow p384_group G_384 (hmb_acc (hmb_u n) (5 - j) 7))
     (read (memory :> bytes(word_add stackpointer (word 432),8 * 6)) s14,
      read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s14,
      read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s14)`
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
   `represents2_p384
     (group_zpow p384_group G_384 (hmb_comb (hmb_u n) 6 (5 - j)))
     (read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s15,
      read (memory :> bytes(word_add stackpointer (word 624),8 * 6)) s15)`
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
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_ALT_EXEC "s16" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hmb_sel_entry]) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (17--17) THEN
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
  let th0 = P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_SUBROUTINE_LEMMA in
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
   (hmb_mc,P384_MONTJSCALARMULBASE_ALT_EXEC,hmb_mixadd_scan_offset,
    p384_montjscalarmulbase_alt_mixadd_scan_mc,th)
  [`read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
   `read X2 s`;
   `read(memory :> bytes(read X2 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X2 s) (word 48),8 * 6)) s`;
   `read X0 s`;
   mk_binop `(+):num->num->num` `pc:num`
            (mk_small_numeral hmb_mixadd_scan_offset);
   `read SP s`; `read X30 s`];;

let HMB_POST_COMMON_TAC =
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HMB_DUP1]) THEN
  HMB_ABBREV_ACC_TAC "s0" "" THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P384_MONTJSCALARMULBASE_ALT_TABLE_LEMMA o
              check (hmb_is_tabmem "s0")) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  ABBREV_TAC `gx = read (memory :> bytes (word_add (word tables)
     (word 46080),8 * 6)) s0` THEN
  ABBREV_TAC `gy = read (memory :> bytes (word_add (word tables)
     (word 46128),8 * 6)) s0` THEN

  (*** The copy of the accumulator to the fixup point ***)

  BIGNUM_LDIGITIZE_TAC "xa_"
   `read (memory :> bytes(word_add stackpointer (word 432),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "ya_"
   `read (memory :> bytes(word_add stackpointer (word 480),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "za_"
   `read (memory :> bytes(word_add stackpointer (word 528),8 * 6)) s0` THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (1--26) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 672),8 * 6)) s26 = XA /\
    read (memory :> bytes(word_add stackpointer (word 720),8 * 6)) s26 = YA /\
    read (memory :> bytes(word_add stackpointer (word 768),8 * 6)) s26 = ZA`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The addition of -G, in place on the copy ***)

  LOCAL_MIXADD_SCAN1_TAC 27 THEN
  SUBGOAL_THEN
   `represents_p384
     (group_mul p384_group
       (group_zpow p384_group G_384 (hmb_acc (hmb_u n) 0 0))
       (group_zpow p384_group G_384 (-- &1)))
     (read (memory :> bytes(word_add stackpointer (word 672),8 * 6)) s27,
      read (memory :> bytes(word_add stackpointer (word 720),8 * 6)) s27,
      read (memory :> bytes(word_add stackpointer (word 768),8 * 6)) s27)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HMB_NO_DOUBLING_FIXUP_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The selection and the conditional negation ***)

  HMB_ABBREV_ACCB_TAC "s27" THEN
  BIGNUM_LDIGITIZE_TAC "xb_"
   `read (memory :> bytes(word_add stackpointer (word 672),8 * 6)) s27` THEN
  BIGNUM_LDIGITIZE_TAC "yb_"
   `read (memory :> bytes(word_add stackpointer (word 720),8 * 6)) s27` THEN
  BIGNUM_LDIGITIZE_TAC "zb_"
   `read (memory :> bytes(word_add stackpointer (word 768),8 * 6)) s27` THEN
  ARM_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC
    [72;74;76;78;79;80] (28--90) THEN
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
   `bignum_of_wordlist [sum_s72; sum_s74; sum_s76; sum_s78; sum_s79; sum_s80] =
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

let P384_MONTJSCALARMULBASE_ALT_CORRECT = time prove
 (`!res scalar n tables pc stackpointer.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
        ALL (nonoverlapping (stackpointer,1728))
            [(word pc,0x6f08); (word tables,46176); (res,144); (scalar,48)] /\
        nonoverlapping (res,144) (word pc,0x6f08)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_alt_mc pc tables) /\
                  read PC s = word(pc + 0x1c) /\
                  bytes_loaded s (word tables)
                    p384_montjscalarmulbase_alt_table_data /\
                  read SP s = word_add stackpointer (word 432) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read PC s = word (pc + 0xfdc) /\
                  represents_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,1728)])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MP_TAC(SPEC `n:num` HMB_U_BOUNDS) THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `6` `pc + 0xcc0` `pc + 0xe78` hmb_outer_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; HMB_MAIN_INIT_TAC; HMB_MAIN_BODY_TAC;
    HMB_MAIN_BACK_TAC P384_MONTJSCALARMULBASE_ALT_EXEC; HMB_MAIN_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_ALT_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1824),1824))
            [(word pc,0x6f08); (word tables,46176); (res,144); (scalar,48)] /\
        nonoverlapping (res,144) (word pc,0x6f08)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_alt_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p384_montjscalarmulbase_alt_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read PC s = returnaddress /\
                  represents_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(word_sub stackpointer (word 1824),1824)])`,
  REWRITE_TAC[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_ALT_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_ALT_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_ALT_EXEC]
      P384_MONTJSCALARMULBASE_ALT_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1824);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety. The addresses depend only on the         *)
(* pointers: the scan reads [x0, #96e+16k] for fixed e and k.                *)
(* (..._SAFE_SUBROUTINE_LEMMA, not ..._SUBROUTINE_SAFE, for the same reason  *)
(* as above.) As for correctness, the sum is written over the first input    *)
(* p1 and the row to scan is passed in x0.                                   *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_SAFE = time prove
 (`exists f_events.
       forall e p1 p2 row pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,288))
               [(word pc,0x3cb0); (p1,144); (p2,96); (row,6144)] /\
           nonoverlapping (p1,144) (word pc,0x3cb0) /\
           nonoverlapping (p1,144) (row,6144)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p384_montjscalarmulbase_alt_mixadd_scan_mc /\
                    read PC s = word (pc + 0x1c) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [row; p1; p2] s /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x3c90) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 row pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,144; p2,96; row,6144; stackpointer,288]
                          [p1,144; stackpointer,288]))
               (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17; X19; X20;
                           X21; X22; X23; X24; X25; X26; X27; X28; X29;
                           X30] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q16; Q17; Q18; Q19; Q20;
                           Q21; Q22; Q23] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(p1,144);
                           memory :> bytes(stackpointer,288)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     REWRITE_TAC[MODIFIABLE_SIMD_REGS; SOME_FLAGS] THEN
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_EXEC));;

let P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p1 p2 row pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 384),384))
              [(word pc,0x3cb0); (p1,144); (p2,96); (row,6144)] /\
          nonoverlapping (p1,144) (word pc,0x3cb0) /\
          nonoverlapping (p1,144) (row,6144)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p384_montjscalarmulbase_alt_mixadd_scan_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [row; p1; p2] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 row pc
                                (word_sub stackpointer (word 384))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,144; p2,96; row,6144;
                           word_sub stackpointer (word 384),384]
                          [p1,144; word_sub stackpointer (word 384),384]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p1,144);
                  memory :> bytes(word_sub stackpointer (word 384),384)])`,
  ARM_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_EXEC
   P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_SAFE
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 384 THEN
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
      (hmb_mc,P384_MONTJSCALARMULBASE_ALT_EXEC,hmb_mixadd_scan_offset,
       p384_montjscalarmulbase_alt_mixadd_scan_mc,th)
      [`e:(uarch_event)list`; `read X1 s`; `read X2 s`; `read X0 s`;
       mk_binop `(+):num->num->num` `pc:num`
                (mk_small_numeral hmb_mixadd_scan_offset);
       `read SP s`; `read X30 s`] n THENL
     [HMB_EXISTS_E2_TAC; LABEL_TAC "H_MIXADD_SAFE" th]);;

let HMB_JDOUBLE_SAFE_TAC n =
  REMOVE_THEN "H_JDOUBLE_SAFE" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (hmb_mc,P384_MONTJSCALARMULBASE_ALT_EXEC,hmb_jdouble_offset,
       p384_montjdouble_alt_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       mk_binop `(+):num->num->num` `pc:num`
                (mk_small_numeral hmb_jdouble_offset);
       `read SP s`; `read X30 s`] n THENL
     [HMB_EXISTS_E2_TAC; LABEL_TAC "H_JDOUBLE_SAFE" th]);;

(* The invariants: the outer loop, the inner loop for position 6, the two    *)
(* scan loops, the inner loop of the outer loop and the point after the      *)
(* doubling in the outer loop.                                               *)

let hmb_safe_outer_inv =
 `\i s. read SP s = word_add stackpointer (word 432) /\
        read X19 s = word tables /\
        read X20 s = word(6 - i) /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(960 + 128 * i)) /\
        read X28 s = word tables`;;

let hmb_safe_ib0_inv =
 `\j s. read SP s = word_add stackpointer (word 432) /\
        read X19 s = word tables /\
        read X20 s = word 7 /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(848 + 16 * j)) /\
        read X23 s = word(6 - j) /\
        read X28 s = word_add (word tables) (word(3072 + 6144 * j))`;;

let hmb_safe_s64_inv =
 `\j s. read SP s = word_add stackpointer (word 432) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 848) /\
        read X0 s = word_add (word tables) (word(3072 + 96 * j)) /\
        read X3 s = word(64 - j)`;;

let hmb_safe_s32_inv =
 `\j s. read SP s = word_add stackpointer (word 432) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 832) /\
        read X0 s = word_add (word tables) (word(96 * j)) /\
        read X3 s = word(32 - j)`;;

let hmb_safe_ib_inv =
  subst [`976 + 128 * i`,`b:num`]
  `\j s. read SP s = word_add stackpointer (word 432) /\
         read X19 s = word tables /\
         read X20 s = word(6 - i) /\
         read X21 s = res /\
         read X22 s = word_add stackpointer (word(b + 16 * j)) /\
         read X23 s = word(6 - j) /\
         read X28 s = word_add (word tables) (word(3072 + 6144 * j))`;;

let hmb_safe_mid_inv =
 `\s. read SP s = word_add stackpointer (word 432) /\
      read X19 s = word tables /\
      read X20 s = word(6 - i) /\
      read X21 s = res /\
      read X22 s = word_add stackpointer (word(960 + 128 * i))`;;

(* The initialization, up to the outer loop. *)

let HMB_SAFE_INIT_TAC =
  REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xdc0` `pc + 0xe54`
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
        HMB_SAFE_INIT_S32_TAC P384_MONTJSCALARMULBASE_ALT_EXEC;
        HMB_SAFE_SCAN_BODY_TAC P384_MONTJSCALARMULBASE_ALT_EXEC `32`;
        HMB_SAFE_STRAIGHT_TAC P384_MONTJSCALARMULBASE_ALT_EXEC 43];
      HMB_SAFE_SCAN_BODY_TAC P384_MONTJSCALARMULBASE_ALT_EXEC `64`;
      HMB_SAFE_STRAIGHT_TAC P384_MONTJSCALARMULBASE_ALT_EXEC 30];
    HMB_SAFE_IB_BODY_TAC P384_MONTJSCALARMULBASE_ALT_EXEC HMB_MIXADD_SAFE_TAC
      `848`;
    HMB_SAFE_POST_IB0_TAC P384_MONTJSCALARMULBASE_ALT_EXEC
      HMB_MIXADD_SAFE_TAC];;

let HMB_SAFE_OBPRE2_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (1--8) THEN
  HMB_MIXADD_SAFE_TAC 9 THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (10--36) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [HMB_PTR_EQ_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let HMB_SAFE_OUTER_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[ENUMERATEL_ADD1] THEN
  HMB_POST_CONV_TAC(ONCE_REWRITE_CONV[HMB_APPEND_REASSOC]) THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xdc0` `pc + 0xe54`
    hmb_safe_ib_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    HMB_POST_CONV_TAC(REWRITE_CONV[ENUMERATEL_APPEND_ZERO] THENC
                      ONCE_REWRITE_CONV[GSYM APPEND_ASSOC]) THEN
    ENSURES_EVENTS_SEQUENCE_TAC `pc + 0xd34` hmb_safe_mid_inv THEN
    CONJ_TAC THENL
     [HMB_SAFE_OBPRE1_TAC P384_MONTJSCALARMULBASE_ALT_EXEC
        HMB_JDOUBLE_SAFE_TAC;
      HMB_SAFE_OBPRE2_TAC];
    HMB_SAFE_IB_BODY_TAC P384_MONTJSCALARMULBASE_ALT_EXEC HMB_MIXADD_SAFE_TAC
      `976 + 128 * i`;
    HMB_SAFE_OBPOST_TAC P384_MONTJSCALARMULBASE_ALT_EXEC HMB_MIXADD_SAFE_TAC];;

(* After the outer loop: the addition of -G for an even scalar, the          *)
(* negation for a folded scalar and the copy to the output.                  *)

let HMB_SAFE_POST_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (1--25) THEN
  HMB_MIXADD_SAFE_TAC 26 THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (27--89) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let full_spec,_ = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`46176`]
    ~keep_maychanges:true
    (assoc "p384_montjscalarmulbase_alt" subroutine_signatures)
    P384_MONTJSCALARMULBASE_ALT_CORRECT
    P384_MONTJSCALARMULBASE_ALT_EXEC;;

let P384_MONTJSCALARMULBASE_ALT_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
           ALL (nonoverlapping (stackpointer,1728))
               [(word pc,0x6f08); (word tables,46176); (res,144);
                (scalar,48)] /\
           nonoverlapping (res,144) (word pc,0x6f08)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p384_montjscalarmulbase_alt_mc pc tables) /\
                    read PC s = word(pc + 0x1c) /\
                    bytes_loaded s (word tables)
                      p384_montjscalarmulbase_alt_table_data /\
                    read SP s = word_add stackpointer (word 432) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = word(pc + 0xfdc) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                          [scalar,48; res,144; stackpointer,1728;
                           word tables,46176]
                          [res,144; stackpointer,1728]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                           X29; X30] ,,
                MAYCHANGE [memory :> bytes(res,144);
                           memory :> bytes(stackpointer,1728)])`,
  ASSERT_CONCL_TAC full_spec THEN

  (* The safety theorems of the two subroutines, assumed first to keep the
     introduction of metavariables in the right order. *)

  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_MONTJDOUBLE_ALT_SUBROUTINE_SAFE
    "H_JDOUBLE_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    P384_MONTJSCALARMULBASE_ALT_MIXADD_SCAN_SAFE_SUBROUTINE_LEMMA
    "H_MIXADD_SAFE" THEN

  CONCRETIZE_F_EVENTS_TAC hmb_safe_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL;
              SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA] THEN

  (*** The outer loop over the positions 5, ..., 0 ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `6` `pc + 0xcc0` `pc + 0xe7c`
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
    (assoc "p384_montjscalarmulbase_alt" subroutine_signatures)
    P384_MONTJSCALARMULBASE_ALT_SUBROUTINE_CORRECT
    P384_MONTJSCALARMULBASE_ALT_EXEC;;

let P384_MONTJSCALARMULBASE_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0xaf0)) /\
           ALL (nonoverlapping (word_sub stackpointer (word 1824),1824))
               [(word pc,0x6f08); (word tables,46176); (res,144);
                (scalar,48)] /\
           nonoverlapping (res,144) (word pc,0x6f08)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p384_montjscalarmulbase_alt_mc pc tables) /\
                    read PC s = word pc /\
                    bytes_loaded s (word tables)
                      p384_montjscalarmulbase_alt_table_data /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc
                                (word_sub stackpointer (word 1824))
                                returnaddress /\
                         memaccess_inbounds e2
                          [scalar,48; res,144;
                           word_sub stackpointer (word 1824),1824;
                           word tables,46176]
                          [res,144; word_sub stackpointer (word 1824),1824]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(res,144);
                  memory :> bytes(word_sub stackpointer (word 1824),1824)])`,
  ASSERT_CONCL_TAC full_subr_spec THEN
  REWRITE_TAC[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_ALT_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_ALT_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_ALT_EXEC]
    P384_MONTJSCALARMULBASE_ALT_SAFE)
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1824 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
