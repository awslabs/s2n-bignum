(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Functional correctness of poly_chknorm:                                   *)
(* Check if any polynomial coefficient has absolute value >= bound           *)
(* Returns 1 if norm check fails (|coeff| >= bound), 0 otherwise             *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/mlkem_mldsa.ml";;

(**** print_literal_from_elf "arm/mldsa/mldsa_chknorm.o";;
 ****)

let mldsa_chknorm_mc = define_assert_from_elf "mldsa_chknorm_mc" "arm/mldsa/mldsa_chknorm.o"
(*** BYTECODE START ***)
[
  0x4f00e415;       (* arm_MOVI Q21 (word 0) *)
  0xd2800202;       (* arm_MOV X2 (rvalue (word 16)) *)
  0xad400400;       (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  0xad410c02;       (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  0x91010000;       (* arm_ADD X0 X0 (rvalue (word 64)) *)
  0x4ea0b800;       (* arm_ABS_VEC Q0 Q0 32 128 *)
  0x4ea0b821;       (* arm_ABS_VEC Q1 Q1 32 128 *)
  0x4ea0b842;       (* arm_ABS_VEC Q2 Q2 32 128 *)
  0x4ea0b863;       (* arm_ABS_VEC Q3 Q3 32 128 *)
  0x6ea16400;       (* arm_UMAX_VEC Q0 Q0 Q1 32 128 *)
  0x6ea36441;       (* arm_UMAX_VEC Q1 Q2 Q3 32 128 *)
  0x6ea16400;       (* arm_UMAX_VEC Q0 Q0 Q1 32 128 *)
  0x6ea066b5;       (* arm_UMAX_VEC Q21 Q21 Q0 32 128 *)
  0xf1000442;       (* arm_SUBS X2 X2 (rvalue (word 1)) *)
  0x54fffe81;       (* arm_BNE (word 2097104) *)
  0x6eb0aab5;       (* arm_UMAXV Q21 Q21 4 32 *)
  0x1e2602a0;       (* arm_FMOV_FtoI W0 Q21 0 32 *)
  0x6b01001f;       (* arm_CMP W0 W1 *)
  0x1a9f37e0;       (* arm_CSET W0 Condition_CS *)
  0xd65f03c0        (* arm_RET X30 *)
];;
(*** BYTECODE END ***)

let MLDSA_CHKNORM_EXEC = ARM_MK_EXEC_RULE mldsa_chknorm_mc;;

(* ------------------------------------------------------------------------- *)
(* Code length constants                                                     *)
(* ------------------------------------------------------------------------- *)

let LENGTH_MLDSA_CHKNORM_MC =
  REWRITE_CONV[mldsa_chknorm_mc] `LENGTH mldsa_chknorm_mc`
  |> CONV_RULE (RAND_CONV LENGTH_CONV);;

let MLDSA_CHKNORM_PREAMBLE_LENGTH = new_definition
  `MLDSA_CHKNORM_PREAMBLE_LENGTH = 0`;;

let MLDSA_CHKNORM_POSTAMBLE_LENGTH = new_definition
  `MLDSA_CHKNORM_POSTAMBLE_LENGTH = 4`;;

let MLDSA_CHKNORM_CORE_START = new_definition
  `MLDSA_CHKNORM_CORE_START = MLDSA_CHKNORM_PREAMBLE_LENGTH`;;

let MLDSA_CHKNORM_CORE_END = new_definition
  `MLDSA_CHKNORM_CORE_END = LENGTH mldsa_chknorm_mc - MLDSA_CHKNORM_POSTAMBLE_LENGTH`;;

let CHKNORM_LENGTH_SIMPLIFY_CONV =
  REWRITE_CONV[LENGTH_MLDSA_CHKNORM_MC;
              MLDSA_CHKNORM_CORE_START; MLDSA_CHKNORM_CORE_END;
              MLDSA_CHKNORM_PREAMBLE_LENGTH; MLDSA_CHKNORM_POSTAMBLE_LENGTH] THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV [ADD_0];;

(* ------------------------------------------------------------------------- *)
(* Helper lemmas                                                             *)
(* ------------------------------------------------------------------------- *)

let IVAL_INT64_AS_INT32 = prove
 (`!b:int64. &0 <= ival b /\ ival b < &2 pow 31
             ==> ?b32:int32. b = word_zx b32 /\ ival b = ival b32`,
  GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `word_zx(b:int64):int32` THEN
  SUBGOAL_THEN `val(b:int64) < 2147483648` ASSUME_TAC THENL
   [MP_TAC(ISPEC `b:int64` VAL_BOUND) THEN
    MAP_EVERY UNDISCH_TAC [`&0 <= ival(b:int64)`; `ival(b:int64) < &2 pow 31`] THEN
    REWRITE_TAC[INT_IVAL; DIMINDEX_64] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN
    COND_CASES_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_zx(b:int64):int32) = val b` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    GEN_REWRITE_TAC RAND_CONV [VAL_WORD_ZX_GEN] THEN
    ASM_REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `word_zx(b:int64):int32` IVAL_EQ_VAL) THEN
  MP_TAC(ISPEC `b:int64` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

let WORD_ZX_SUBWORD_VAL_32 = prove
 (`(word_zx:64 word->32 word)
    (word_zx (word_subword (word(val(x:32 word)):128 word) (0,32):32 word)) = x`,
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
  SIMP_TAC[WORD_SUBWORD_WORD; DIMINDEX_128; ARITH_RULE `0 + 32 <= 128`] THEN
  REWRITE_TAC[EXP; DIV_1; GSYM DIMINDEX_32; VAL_MOD_REFL; WORD_VAL]);;

let WORD_UMAX_ZERO = prove(
  `word_umax (word 0) (x:32 word) = x /\
   word_umax x (word 0) = x`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_UMAX; VAL_WORD_0] THEN ARITH_TAC);;

let MAX_VAL_WORD_UMAX32 =
  SYM(ISPECL [`x:32 word`; `y:32 word`] VAL_WORD_UMAX);;

let CHKNORM_CARRY_LE = prove(
  `(&(val(x:32 word)) - &(val(y:32 word)):int = &(val(word_sub x y))) <=>
   val y <= val x`,
  REWRITE_TAC[INT_VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let CHKNORM_CSET = prove(
  `(word_zx:32 word->64 word) (if ~p then word 0 else word 1) = word(bitval p)`,
  BOOL_CASES_TAC `p:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let CHKNORM_NONNEG_VAL = prove(
  `&0 <= ival(b:32 word) ==> &(val b) = ival b`,
  DISCH_TAC THEN
  SUBGOAL_THEN `~(ival(b:32 word) < &0)` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `b:32 word` IVAL_VAL) THEN
  ASM_REWRITE_TAC[MSB_IVAL; BITVAL_CLAUSES; INT_MUL_RZERO; INT_SUB_RZERO] THEN
  MESON_TAC[]);;

let CHKNORM_ABS_VAL_BOUND = prove(
  `abs(ival(x:32 word)) < &2 pow 31 /\ &0 <= ival(b:32 word)
   ==> (val b <= val(iword(abs(ival x)):32 word) <=>
        abs(ival x) >= ival b)`,
  STRIP_TAC THEN
  SUBGOAL_THEN `&(val(iword(abs(ival(x:32 word))):32 word)) = abs(ival x)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_VAL_IWORD THEN REWRITE_TAC[DIMINDEX_32; INT_ABS_POS] THEN
    UNDISCH_TAC `abs(ival(x:32 word)) < &2 pow 31` THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&(val(b:32 word)) = ival b` ASSUME_TAC THENL
   [MATCH_MP_TAC CHKNORM_NONNEG_VAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Core correctness theorem                                                  *)
(* ------------------------------------------------------------------------- *)

let MLDSA_CHKNORM_CORRECT = prove(
 `!a (x:num->int32) (bound:int64) pc.
        nonoverlapping (word pc, LENGTH mldsa_chknorm_mc) (a, 1024)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) mldsa_chknorm_mc /\
                  read PC s = word(pc + MLDSA_CHKNORM_CORE_START) /\
                  C_ARGUMENTS [a; bound] s /\
                  &0 <= ival bound /\ ival bound < &2 pow 31 /\
                  (!i. i < 256 ==>
                     read(memory :> bytes32(word_add a (word(4 * i)))) s = x i) /\
                  (!i. i < 256 ==> abs(ival(x i)) < &2 pow 31))
             (\s. read PC s = word(pc + MLDSA_CHKNORM_CORE_END) /\
                  read X0 s = word(bitval(?i. i < 256 /\ abs(ival(x i)) >= ival bound)))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`,
  CONV_TAC CHKNORM_LENGTH_SIMPLIFY_CONV THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `x:num->int32`; `bound:int64`; `pc:num`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; C_ARGUMENTS;
              NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Expand bounded foralls in precondition to 256 explicit cases *)
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPEC `bound:int64` IVAL_INT64_AS_INT32) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int32` (fun th ->
    SUBST_ALL_TAC(CONJUNCT2 th) THEN SUBST_ALL_TAC(CONJUNCT1 th))) THEN
  UNDISCH_TAC `forall i. i < 256 ==> read (memory :> bytes32 (word_add a (word (4 * i)))) s0 = x i` THEN
  CONV_TAC(ONCE_DEPTH_CONV (EXPAND_CASES_CONV THENC ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN REPEAT STRIP_TAC THEN
  (* Merge bytes32 reads into bytes128 reads (64 merges for 256 coefficients) *)
  MP_TAC(end_itlist CONJ (map (fun n -> READ_MEMORY_MERGE_CONV 2
            (subst[mk_small_numeral(16*n),`n:num`]
                  `read (memory :> bytes128(word_add a (word n))) s0`))
            (0--63))) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`read (memory :> bytes32 a) s = x`] THEN
  STRIP_TAC THEN
  (* Symbolically execute all instructions until target PC *)
  MAP_UNTIL_TARGET_PC (fun n ->
    ARM_STEPS_TAC MLDSA_CHKNORM_EXEC [n] THEN
    RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_UMAX_ZERO; MAX_VAL_WORD_UMAX32;
      WORD_BLAST `val(word_subword (x:32 word) (0,32) : 128 word) = val x`;
      WORD_ZX_SUBWORD_VAL_32])) 1 THEN

  (* Close the state relation *)
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`read t s = x`] THEN

  RULE_ASSUM_TAC (CONV_RULE (ONCE_DEPTH_CONV EXPAND_CASES_CONV)) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
  REWRITE_TAC[CHKNORM_CARRY_LE; CHKNORM_CSET] THEN
  REWRITE_TAC[VAL_WORD_UMAX;
    ARITH_RULE `n <= MAX a b <=> n <= a \/ n <= b`] THEN
  IMP_REWRITE_TAC [CHKNORM_ABS_VAL_BOUND] THEN
  POP_ASSUM_LIST (K ALL_TAC) THEN
  GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV)
    [prove (`b = ~ (~ (b : bool))`, REWRITE_TAC[])] THEN
  GEN_REWRITE_TAC TOP_SWEEP_CONV
    [MESON[] `~(?i. i < n /\ P i) <=> (!i. i < n ==> ~P i)`; DE_MORGAN_THM] THEN
  CONV_TAC (ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REPEAT AP_TERM_TAC THEN EQ_TAC THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Subroutine correctness theorem (includes return)                          *)
(* ------------------------------------------------------------------------- *)

let MLDSA_CHKNORM_SUBROUTINE_CORRECT = prove(
 `!a (x:num->int32) (bound:int64) pc returnaddress.
        nonoverlapping (word pc, LENGTH mldsa_chknorm_mc) (a, 1024)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) mldsa_chknorm_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [a; bound] s /\
                  &0 <= ival bound /\ ival bound < &2 pow 31 /\
                  (!i. i < 256 ==>
                     read(memory :> bytes32(word_add a (word(4 * i)))) s = x i) /\
                  (!i. i < 256 ==> abs(ival(x i)) < &2 pow 31))
             (\s. read PC s = returnaddress /\
                  read X0 s = word(bitval(?i. i < 256 /\ abs(ival(x i)) >= ival bound)))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`,
  CONV_TAC CHKNORM_LENGTH_SIMPLIFY_CONV THEN
  let TWEAK_CONV =
    ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC
    ONCE_DEPTH_CONV NUM_MULT_CONV THENC
    PURE_REWRITE_CONV [WORD_ADD_0] in
  CONV_TAC TWEAK_CONV THEN
  ARM_ADD_RETURN_NOSTACK_TAC MLDSA_CHKNORM_EXEC
   (CONV_RULE TWEAK_CONV
     (CONV_RULE CHKNORM_LENGTH_SIMPLIFY_CONV MLDSA_CHKNORM_CORRECT)));;

(* ========================================================================= *)
(* Constant-time and memory safety proof.                                    *)
(* ========================================================================= *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "mldsa_chknorm" subroutine_signatures)
    MLDSA_CHKNORM_SUBROUTINE_CORRECT
    MLDSA_CHKNORM_EXEC;;

let MLDSA_CHKNORM_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e a (bound:int64) pc returnaddress.
           nonoverlapping (word pc,LENGTH mldsa_chknorm_mc) (a,1024)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                    mldsa_chknorm_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [a; bound] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events a pc returnaddress /\
                         memaccess_inbounds e2 [a,1024] []))
               (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars MLDSA_CHKNORM_EXEC);;
