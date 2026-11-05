(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(******************************************************************************
  Prove simple properties of straight-line RV32IM arithmetic.
******************************************************************************)

needs "riscv/proofs/base.ml";;

(* add a2,a0,a1; sub a2,a2,a1 *)
let simple_mc = define_word_list "simple_mc"
 `[word 0x33; word 0x06; word 0xb5; word 0x00;
   word 0x33; word 0x06; word 0xb6; word 0x40]:byte list`;;

let SIMPLE_EXEC = RISCV_MK_EXEC_RULE simple_mc;;

(* addi zero,zero,0 at the final aligned RV32 address. *)
let pc_wrap_mc = define_word_list "pc_wrap_mc"
 `[word 0x13; word 0x00; word 0x00; word 0x00]:byte list`;;

let PC_WRAP_EXEC = RISCV_MK_EXEC_RULE pc_wrap_mc;;

let PC_WRAP_STEP_CORRECT = prove
 (`forall pc.
    ensures riscv
      (\s. aligned_bytes_loaded s (word pc) pc_wrap_mc /\
           read PC s = word pc)
      (\s. read PC s = word (pc + 4))
      (MAYCHANGE [PC])`,
  REWRITE_TAC[fst PC_WRAP_EXEC] THEN
  GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC PC_WRAP_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[]);;

let PC_WRAP_CORRECT =
  let pc_wrap = prove
   (`(word ((2 EXP 32 - 4) + 4):int32) = word 0`,
    CONV_TAC (LAND_CONV (RAND_CONV NUM_REDUCE_CONV)) THEN
    CONV_TAC WORD_REDUCE_CONV) in
  CONV_RULE (ONCE_DEPTH_CONV (REWR_CONV pc_wrap))
    (SPEC `2 EXP 32 - 4` PC_WRAP_STEP_CORRECT);;

let SIMPLE_CORRECT = prove
 (`forall pc a b.
    ensures riscv
      (\s. aligned_bytes_loaded s (word pc) simple_mc /\
           read PC s = word pc /\
           read A0 s = word a /\
           read A1 s = word b)
      (\s. read PC s = word (pc + 8) /\
           read A2 s = word a)
      (MAYCHANGE [PC] ,, MAYCHANGE [A2])`,
  REWRITE_TAC[fst SIMPLE_EXEC] THEN
  REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC SIMPLE_EXEC (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_RULE);;

(* add a2,a0,a1; sltu a3,a2,a0. The sum wraps around exactly when it is
   below an addend, so SLTU recovers the carry out of the addition. *)
let carry_mc = define_word_list "carry_mc"
 `[word 0x33; word 0x06; word 0xb5; word 0x00;
   word 0xb3; word 0x36; word 0xa6; word 0x00]:byte list`;;

let CARRY_EXEC = RISCV_MK_EXEC_RULE carry_mc;;

let CARRY_CORRECT = prove
 (`forall pc (a:int32) (b:int32).
    ensures riscv
      (\s. aligned_bytes_loaded s (word pc) carry_mc /\
           read PC s = word pc /\
           read A0 s = a /\
           read A1 s = b)
      (\s. read PC s = word (pc + 8) /\
           val(read A2 s) + 2 EXP 32 * val(read A3 s) = val a + val b)
      (MAYCHANGE [PC] ,, MAYCHANGE [A2; A3])`,
  REWRITE_TAC[fst CARRY_EXEC] THEN
  REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC CARRY_EXEC (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (MP_TAC o C ISPEC VAL_BOUND) [`a:int32`; `b:int32`] THEN
  REWRITE_TAC[VAL_WORD_ADD_CASES; DIMINDEX_32] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[VAL_WORD_0; VAL_WORD_1] THEN
  ASM_ARITH_TAC);;

(* divu a2,a0,a1; remu a3,a0,a1. The quotient and remainder recombine to the
   dividend even for a zero divisor, where DIVU gives all ones and REMU gives
   the dividend. Each division records its operands as a timing event. *)
let divrem_mc = define_word_list "divrem_mc"
 `[word 0x33; word 0x56; word 0xb5; word 0x02;
   word 0xb3; word 0x76; word 0xb5; word 0x02]:byte list`;;

let DIVREM_EXEC = RISCV_MK_EXEC_RULE divrem_mc;;

let DIVREM_CORRECT = prove
 (`forall pc (a:int32) (b:int32) e.
    ensures riscv
      (\s. aligned_bytes_loaded s (word pc) divrem_mc /\
           read PC s = word pc /\
           read A0 s = a /\
           read A1 s = b /\
           read events s = e)
      (\s. read PC s = word (pc + 8) /\
           val(read A2 s) * val b + val(read A3 s) = val a /\
           read events s =
           CONS (EventDIV (word_zx a,word_zx b))
             (CONS (EventDIV (word_zx a,word_zx b)) e))
      (MAYCHANGE [PC] ,, MAYCHANGE [A2; A3] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst DIVREM_EXEC] THEN
  REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC DIVREM_EXEC (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_UDIV; VAL_WORD_UMOD; VAL_WORD_0; MULT_CLAUSES;
                  ADD_CLAUSES; DIVISION_SIMP]);;
