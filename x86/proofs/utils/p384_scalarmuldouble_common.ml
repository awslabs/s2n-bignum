(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tactics and lemmas shared by the four x86 P-384 double scalar             *)
(* multiplication proofs p384_{j,montj}scalarmuldouble_VARIABLE_TIME{_alt,}; *)
(* what all eight dmul proofs share, ARM and x86, is in                      *)
(* common/p384_scalarmuldouble.ml.                                           *)
(*                                                                           *)
(* Each local point operation of these functions is the library code with    *)
(* every field multiplication and squaring done by a call of a local copy of *)
(* bignum_(mont)mul_p384{_alt,} or bignum_(mont)sqr_p384{_alt,}. Their       *)
(* proofs, on the blob of the local routines, use                            *)
(*                                                                           *)
(*   DMC_ACTIONS_TAC     the simulation of a list of dmc_actions: plain      *)
(*                       steps, a call of the local mul or sqr, or a macro   *)
(*                       tactic for an inline field operation;               *)
(*   DMC_SUB_P384_TAC .. the macro tactics, the core tactics of the library  *)
(*                       point-operation proofs as functions of a            *)
(*                       dmc_routines record (the blob, its execution        *)
(*                       theorem and X86_MACRO_SIM_ABBREV_TAC on it);        *)
(*   DMC_MS_ROUTINE_TAC  the memory safety of a local point operation.       *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "x86/proofs/consttime.ml";;
needs "common/p384_scalarmuldouble.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemmas copied verbatim from x86/proofs/p384_jdouble.ml, for the macro     *)
(* tactics.                                                                  *)
(* ------------------------------------------------------------------------- *)

let p384shortishredlemma = prove
 (`!n. n <= (2 EXP 64 - 1) * (p_384 - 1)
       ==> let q = n DIV 2 EXP 384 + 1 in
           q < 2 EXP 64 /\
           q * p_384 <= n + p_384 /\
           n < q * p_384 + p_384`,
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[p_384] THEN ARITH_TAC);;

let FORALL_INT_CASES' = prove
 (`!P. (!x:int. P x) <=> (!n. P(&n)) /\ (!n. ~(n = 0) ==> P(-- &n))`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [FORALL_INT_CASES] THEN
  MESON_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ]);;

let p384shortintredlemma = prove
 (`!n. --(&p_384) <= n /\ n <= &5 * &p_384
       ==> let q = (&2 pow 384 + n) div &2 pow 384 in
           &0 <= q /\ q < &25 /\
           q < &2 pow 64 /\
           q * &p_384 <= n + &p_384 /\
           n < q * &p_384 + &p_384`,
  ONCE_REWRITE_TAC[INT_ARITH `&2 pow 384 + n:int = &1 * &2 pow 384 + n`] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[FORALL_INT_CASES'; INT_DIV_LNEG] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_DIV; INT_OF_NUM_REM] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[INT_LE_NEG2; INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `n < 2 EXP 384` ASSUME_TAC THENL
   [UNDISCH_TAC `n <= p_384` THEN REWRITE_TAC[p_384] THEN ARITH_TAC;
    ASM_SIMP_TAC[DIV_LT; MOD_LT]] THEN
  UNDISCH_TAC `n <= p_384` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[p_384] THEN INT_ARITH_TAC);;

let DESUM_RULE' = cache DESUM_RULE and DECARRY_RULE' = cache DECARRY_RULE;;

(* ------------------------------------------------------------------------- *)
(* Accumulating steps. In the local routines the stack pointer is            *)
(* word_add stackpointer (word k), and ACCUMULATE_ARITH_TAC would take that  *)
(* sum for the result of a step that computes nothing (it picks the first    *)
(* arithmetic register fact), so these steps exclude RSP. The GEN forms take *)
(* a tactic to apply before each accumulation, as X86_GEN_ACCSTEPS_TAC does. *)
(* ------------------------------------------------------------------------- *)

let DMC_ACCSTEP_TAC th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let DMC_ACCSTEPS_TAC th anums snums =
  MAP_EVERY (fun n -> DMC_ACCSTEP_TAC th (mem n anums) ("s"^string_of_int n))
            snums;;

let DMC_GEN_ACCSTEP_TAC acc_preproc th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then
     acc_preproc THEN TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let DMC_GEN_ACCSTEPS_TAC acc_preproc th anums snums =
  MAP_EVERY (fun n ->
    let sn = "s"^string_of_int n in
    DMC_GEN_ACCSTEP_TAC (acc_preproc sn) th (mem n anums) sn) snums;;

(* ------------------------------------------------------------------------- *)
(* The simulation of a local point operation as a list of actions: k plain   *)
(* steps, a call of the local mul or sqr whose output is named v (a stack    *)
(* temporary at offset off from the routine's stack pointer), or a macro     *)
(* tactic for an inline field operation with its arguments, output first.    *)
(* ------------------------------------------------------------------------- *)

type dmc_action =
    Dmcsteps of int
  | Dmcmul of string * int
  | Dmcsqr of string * int
  | Dmcmacro of (int -> string list -> tactic) * string list;;

(* The number n of the current state sn, from its RIP assumption. *)

let dmc_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

(* Name the output of a call in state sn. After WORD_FORALL_OFFSET_TAC the   *)
(* routine's stack pointer is stackpointer + base, base being the stack used *)
(* by the field operation called (104 for bignum_mul/sqr_p384{_alt,}, 56 for *)
(* bignum_montmul/montsqr_p384{_alt,}, return address included).             *)

let DMC_ABBREV_OUT_TAC base v off n (asl,w) =
  let addr = subst [mk_small_numeral(base + off),`k:num`]
               `word_add stackpointer (word k):int64` in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rd = subst [addr,`a:int64`; sv,`s:x86state`]
             `read (memory :> bytes(a,8 * 6)) s` in
  let avoids = itlist (union o thm_frees o snd) asl (frees w) in
  let abv = mk_primed_var avoids (mk_var(v,`:num`)) in
  ABBREV_TAC(mk_eq(abv,rd)) (asl,w);;

let DMC_ACTIONS_TAC exec base multac sqrtac =
  let act a (asl,w) =
    let n = dmc_state_num (asl,w) in
    match a with
      Dmcsteps k -> X86_STEPS_TAC exec ((n+1)--(n+k)) (asl,w)
    | Dmcmacro(tac,args) -> tac 0 args (asl,w)
    | Dmcmul(v,off) ->
        (multac (n+1) THEN DMC_ABBREV_OUT_TAC base v off (n+1)) (asl,w)
    | Dmcsqr(v,off) ->
        (sqrtac (n+1) THEN DMC_ABBREV_OUT_TAC base v off (n+1)) (asl,w) in
  MAP_EVERY act;;

(* ------------------------------------------------------------------------- *)
(* The macro tactics for the inline field operations of the local point      *)
(* operations: the core tactics of the library point-operation proofs        *)
(* (x86/proofs/p384_{j,montj}{add,double,mixadd}{_alt,}.ml), stated for the  *)
(* blob of the local routines, whose bytes and length are written rmc and    *)
(* rlen in the templates. A dmc_routines record holds the blob, its          *)
(* execution theorem and X86_MACRO_SIM_ABBREV_TAC applied to it, which       *)
(* decodes the blob, so that this is done once per proof.                    *)
(* ------------------------------------------------------------------------- *)

type dmc_routines =
  {dmc_mc: thm;
   dmc_exec: thm * thm option array;
   dmc_macro: int -> (string * term list) list -> term -> tactic ->
              int -> string list -> tactic};;

let mk_dmc_routines mc =
  {dmc_mc = mc; dmc_exec = X86_MK_EXEC_RULE mc;
   dmc_macro = X86_MACRO_SIM_ABBREV_TAC mc};;

let dmc_template r tm =
  let c,l = dest_eq(concl r.dmc_mc) in
  vsubst [c,`rmc:byte list`; mk_small_numeral(length(dest_list l)),`rlen:num`]
         tm;;

(* The modular subtraction of p384_{j,montj}add{_alt,} and                   *)
(* p384_{j,montj}mixadd{_alt,}, and the modular addition, subtraction, weak  *)
(* addition and the three small linear combinations of p384_jdouble_alt and  *)
(* p384_montjdouble_alt (the first three are the same in p384_jdouble).      *)

let DMC_SUB_P384_TAC r lvs =
  r.dmc_macro 32 lvs (dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RCX s = read RCX t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read RIP s = pcout /\
                  (m < p_384 /\ n < p_384
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s) = (&m - &n) rem &p_384))
            (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  DMC_ACCSTEPS_TAC r.dmc_exec (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  DMC_ACCSTEPS_TAC r.dmc_exec [18;20;25;27;29;31] (13--32) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s32" THEN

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
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[WORD_BITVAL_EQ_0; WORD_NEG_EQ_0] THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let DMC_DOUBLE_ADD_P384_TAC r lvs =
  r.dmc_macro 40 lvs (dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < p_384 /\ n < p_384
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 6)) s = (m + n) MOD p_384))
            (MAYCHANGE [RIP; RAX; RBX; RBP; RCX; RDX; R8; R9; R10; R11] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  DMC_ACCSTEPS_TAC r.dmc_exec (1--23) (1--23) THEN
  DMC_ACCSTEPS_TAC r.dmc_exec [29;31;33;35;37;39] (24--40) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN

  SUBGOAL_THEN
   `sum_s23:int64 = word_neg(word(bitval(m + n < p_384))) /\
    (carry_s23 <=> ~(m + n < p_384))`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ONCE_REWRITE_TAC[TAUT `(p <=> ~q) <=> (~p <=> q)`] THEN
    MATCH_MP_TAC FLAG_AND_MASK_FROM_CARRY_LT THEN
    EXISTS_TAC `384` THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    GEN_REWRITE_TAC I [CONJ_ASSOC] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m < p_384`; `n < p_384`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
      REWRITE_TAC[p_384; REAL_BITVAL_NOT; GSYM REAL_OF_NUM_CLAUSES] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_BITVAL; REAL_BITVAL_NOT]) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[]];
    ALL_TAC] THEN

  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s40" THEN
  ASM_SIMP_TAC[MOD_CASES; ARITH_RULE `m < p /\ n < p ==> m + n < 2 * p`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD] THEN
  ONCE_REWRITE_TAC[COND_RAND] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM NOT_LT] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_384`; `n < p_384`] THEN
    REWRITE_TAC[p_384; GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN

  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[WORD_BITVAL_EQ_0; WORD_NEG_EQ_0] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_BITVAL; BITVAL_CLAUSES; REAL_BITVAL_NOT] THEN
  CONV_TAC WORD_REDUCE_CONV THENL
   [ALL_TAC;
    REWRITE_TAC[REAL_ARITH
     `&2 pow 64 * (&1 - &0) + &0:real = b + &18446744073709551615 + c <=>
      c = &1 - b`] THEN
    ASM_CASES_TAC `&(bitval carry_s22):real = &1 - &(bitval carry_s12)` THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[p_384] THEN
  DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE' o CONJUNCTS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let DMC_DOUBLE_CMSUB38_P384_TAC r lvs =
  r.dmc_macro 90 lvs (dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read RIP s = pcout /\
                  (n <= p_384
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s) = (&3 * &m - &8 * &n) rem &p_384))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9;
                        R10; R11; R12; R13; R14] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  ASM_CASES_TAC `n <= p_384` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC r.dmc_exec (1--90)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  SUBGOAL_THEN
   `(&3 * &m - &8 * &n) rem &p_384 =
    (&3 * &m + &8 * (&p_384 - &n)) rem &p_384`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** Initial negation of n ***)

  DMC_ACCSTEPS_TAC r.dmc_exec (1--12) (1--12) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
           [sum_s2; sum_s4; sum_s6; sum_s8; sum_s10; sum_s12]` THEN
  SUBGOAL_THEN `p_384 - n = n'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_384` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES]] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; p_384]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Instantiate the quotient approximation lemma ***)

  MP_TAC(SPEC `3 * m + 8 * n'` p384shortishredlemma) THEN ANTS_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN REWRITE_TAC[p_384] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE
   `x DIV 2 EXP 384 + 1 = (2 EXP 384 + x) DIV 2 EXP 384`]) THEN

  (*** Main sum of products computation +1 ***)

  DMC_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]))
    r.dmc_exec
     [21;24;25;26; 29;30;31;32; 35;36;37;38;
      41;42;43;44; 47;48;49;50; 53;54;55;56] (13--56) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s25; sum_s31; sum_s37; sum_s43; sum_s49; sum_s55; sum_s56]` THEN
  SUBGOAL_THEN `2 EXP 384 + 3 * m + 8 * n'= ca` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REPLICATE_TAC 2
     (CONJ_TAC THENL
       [MAP_EVERY EXPAND_TAC ["m"; "n'"; "ca"] THEN
        REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
        BOUNDER_TAC[];
        ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&8 * &n':real =
      &(bignum_of_wordlist
      [word_shl sum_s2 3;
       word_subword ((word_join:int64->int64->int128) sum_s4 sum_s2) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s6 sum_s4) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s8 sum_s6) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s10 sum_s8) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s12 sum_s10) (61,64);
       word_ushr sum_s12 61])`
    SUBST1_TAC THENL
     [EXPAND_TAC "n'" THEN
      REWRITE_TAC[bignum_of_wordlist; REAL_OF_NUM_CLAUSES] THEN
      CONV_TAC WORD_BLAST;
      MAP_EVERY EXPAND_TAC ["m"; "ca"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        filter (is_ratconst o rand o concl) o DECARRY_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN
      SUBST_ALL_TAC th THEN ASSUME_TAC th THEN DISCH_TAC) THEN
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s56` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s56:int64` o concl))) THEN
  SUBGOAL_THEN `ca DIV 2 EXP 384 = val(q:int64)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  DMC_ACCSTEPS_TAC r.dmc_exec
    [58; 59; 60; 61; 66; 67; 68; 69; 70; 71; 79; 81; 83; 85; 87; 89]
    (57--90) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_NEG_NEG; VAL_WORD_BITVAL]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`val(q:int64)`; `384`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN `3 * m + 8 * n' < val(q:int64) * p_384 <=> ~carry_s71`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `a < b <=> 2 EXP 384 + a < b + 2 EXP 384`] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
    EXISTS_TAC `384` THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ONCE_REWRITE_TAC[REAL_ARITH
     `&(3 * m + 8 * n'):real =
      (&2 pow 384 + &(3 * m + 8 * n')) - &2 pow 384`] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[WORD_AND_MASK; WORD_XOR_MASK] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `carry_s71:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;

let DMC_DOUBLE_CMSUB41_P384_TAC r lvs =
  r.dmc_macro 56 lvs (dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
         (\s. read RIP s = pcout /\
              (n <= p_384
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                          8 * 6)) s) = (&4 * &m - &n) rem &p_384))
         (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9;
                     R10; R11; R12; R13; R14] ,,
          MAYCHANGE
            [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the n <= p_384 assumption ***)

  ASM_CASES_TAC `n <= p_384` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC r.dmc_exec (1--56)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  (*** Instantiate the (integer) quotient approximation lemma ***)

  MP_TAC(SPEC `&4 * &m - &n:int` p384shortintredlemma) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_384` THEN REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
      INT_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[p_384] THEN
      CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[]];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN

  (*** Main shift-subtract block ***)

  DMC_ACCSTEPS_TAC r.dmc_exec (15--22) (1--22) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s16; sum_s17; sum_s18; sum_s19; sum_s20; sum_s21; sum_s22]` THEN
  SUBGOAL_THEN `&2 pow 384 + &4 * &m - &n:int = &ca`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
  THENL
   [REWRITE_TAC[int_eq; int_add_th; int_sub_th; int_pow_th;
                int_mul_th; int_of_num_th] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REPLICATE_TAC 2
     (CONJ_TAC THENL
       [MAP_EVERY EXPAND_TAC ["m"; "n"; "ca"] THEN
        REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
        BOUNDER_TAC[];
        ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&4 * &m:real =
      &(bignum_of_wordlist
         [word_shl m_0 2;
          word_subword ((word_join:int64->int64->int128) m_1 m_0) (62,64);
          word_subword ((word_join:int64->int64->int128) m_2 m_1) (62,64);
          word_subword ((word_join:int64->int64->int128) m_3 m_2) (62,64);
          word_subword ((word_join:int64->int64->int128) m_4 m_3) (62,64);
          word_subword ((word_join:int64->int64->int128) m_5 m_4) (62,64);
          word_ushr m_5 62])`
    SUBST1_TAC THENL
     [EXPAND_TAC "m" THEN
      REWRITE_TAC[bignum_of_wordlist; REAL_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
      REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
      REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
      REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR;
                  BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_RING;
      MAP_EVERY EXPAND_TAC ["n"; "ca"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s22` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s22:int64` o concl))) THEN
  SUBGOAL_THEN `&ca div &2 pow 384 = &(val(q:int64))` SUBST_ALL_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_DIV] THEN
    EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  DMC_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]))
    r.dmc_exec
     [24;25;26;27; 32;33;34;35;36;37; 45;47;49;51;53;55] (23--56) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_NEG_NEG; VAL_WORD_BITVAL]) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ_BALANCED_MOD THEN
  MAP_EVERY EXISTS_TAC [`&(val(q:int64)):int`; `384`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES; p_384] THEN BOUNDER_TAC[]; ALL_TAC]) THEN
  ONCE_REWRITE_TAC[INT_ARITH
   `&4 * m - n:int = (&2 pow 384 + &4 * m - n) - &2 pow 384`] THEN
  ASM_REWRITE_TAC[] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN
    `(&ca - &2 pow 384):int < &(val(q:int64)) * &p_384 <=> ~carry_s37`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_LT_SUB_RADD; INT_OF_NUM_CLAUSES] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
    EXISTS_TAC `384` THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    REWRITE_TAC[INTEGER_RULE
     `(a:int == b + c - p) (mod p) <=> (a == b + c) (mod p)`] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
    REWRITE_TAC[REAL_CONGRUENCE; EXP_EQ_0; ARITH_EQ] THEN
    EXPAND_TAC "ca" THEN REWRITE_TAC[REAL_BITVAL_NOT] THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[WORD_AND_MASK; WORD_XOR_MASK] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `carry_s37:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;

let DMC_DOUBLE_CMSUBC9_P384_TAC r lvs =
  r.dmc_macro 111 lvs (dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
         (\s. read RIP s = pcout /\
              (n <= p_384
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                     8 * 6)) s) = (&12 * &m - &9 * &n) rem &p_384))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9;
                        R10; R11; R12; R13; R14] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  ASM_CASES_TAC `n <= p_384` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC r.dmc_exec (1--111)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  SUBGOAL_THEN
   `(&12 * &m - &9 * &n) rem &p_384 =
    (&12 * &m + &9 * (&p_384 - &n)) rem &p_384`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** Initial negation of n ***)

  DMC_ACCSTEPS_TAC r.dmc_exec (1--12) (1--12) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
           [sum_s2; sum_s4; sum_s6; sum_s8; sum_s10; sum_s12]` THEN
  SUBGOAL_THEN `p_384 - n = n'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_384` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES]] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; p_384]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Instantiate the quotient approximation lemma ***)

  MP_TAC(SPEC `12 * m + 9 * n'` p384shortishredlemma) THEN ANTS_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN REWRITE_TAC[p_384] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE
   `x DIV 2 EXP 384 + 1 = (2 EXP 384 + x) DIV 2 EXP 384`]) THEN

  (*** Main sum of products computation +1 ***)

  DMC_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]))
    r.dmc_exec (13--77) (13--77) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s46; sum_s52; sum_s58; sum_s64; sum_s70; sum_s76; sum_s77]` THEN
  SUBGOAL_THEN `2 EXP 384 + 12 * m + 9 * n'= ca` MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n'"; "ca"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN
       SUBST_ALL_TAC th THEN ASSUME_TAC th THEN DISCH_TAC) THEN
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s77` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s77:int64` o concl))) THEN
  SUBGOAL_THEN `ca DIV 2 EXP 384 = val(q:int64)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  DMC_ACCSTEPS_TAC r.dmc_exec
    [79;80;81;82; 87;88;89;90;91;92; 100;102;104;106;108;110]
    (78--111) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_NEG_NEG; VAL_WORD_BITVAL]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`val(q:int64)`; `384`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN `12 * m + 9 * n' < val(q:int64) * p_384 <=> ~carry_s92`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `a < b <=> 2 EXP 384 + a < b + 2 EXP 384`] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
    EXISTS_TAC `384` THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ONCE_REWRITE_TAC[REAL_ARITH
     `&(12 * m + 9 * n'):real =
      (&2 pow 384 + &(12 * m + 9 * n')) - &2 pow 384`] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `carry_s92:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;

let DMC_DOUBLE_SUB_P384_TAC r lvs =
  r.dmc_macro 32 lvs (dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read RIP s = pcout /\
                  (m < p_384 /\ n < p_384
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s) = (&m - &n) rem &p_384))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9; R10; R11] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  DMC_ACCSTEPS_TAC r.dmc_exec (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  DMC_ACCSTEPS_TAC r.dmc_exec [18;20;25;27;29;31] (13--32) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s32" THEN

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
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[WORD_BITVAL_EQ_0; WORD_NEG_EQ_0] THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let DMC_DOUBLE_WEAKADD_P384_TAC r lvs =
  r.dmc_macro 31 lvs (dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read RIP s = pcout /\
                  (m + n < 2 EXP 384 + p_384
                   ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s < 2 EXP 384 /\
                       (&(read(memory :> bytes(word_add (read p3 t) (word n3),
                               8 * 6)) s):int == &m + &n) (mod &p_384)))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9; R10; R11; RBP] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN
  DMC_ACCSTEPS_TAC r.dmc_exec (1--12) (1--12) THEN
  SUBGOAL_THEN `carry_s12 <=> 2 EXP 384 <= m + n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  DMC_ACCSTEPS_TAC r.dmc_exec [20;22;24;26;28;30] (13--31) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `!x. (x < 2 EXP 384 /\ P x) /\ y = x ==> y < 2 EXP 384 /\ P y`) THEN
  EXISTS_TAC `if m + n < 2 EXP 384 then m + n else (m + n) - p_384` THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `m + n < 2 EXP 384 + p_384` THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; INT_CONG_REFL] THEN
    MATCH_MP_TAC(INTEGER_RULE `y - p:int = x ==> (x == y) (mod p)`) THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN MATCH_MP_TAC INT_OF_NUM_SUB THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_LT]) THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SYM(NUM_REDUCE_CONV `2 EXP 384`)]) THEN
  ABBREV_TAC `b <=> 2 EXP 384 <= m + n` THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[GSYM NOT_LE] THEN DISCARD_STATE_TAC "s27" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; COND_SWAP] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    UNDISCH_TAC `m + n < 2 EXP 384 + p_384` THEN
    EXPAND_TAC "b" THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  SUBGOAL_THEN
   `&(if b then (m + n) - p_384 else m + n):real =
    if b then (&m + &n) - &p_384 else &m + &n`
  SUBST1_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN
    UNDISCH_TAC `b:bool` THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the local point operations, which is all the main        *)
(* safety proofs need (the event trace of the whole function depends on the  *)
(* scalars). The routine is stepped to its return, each call of the local    *)
(* mul or sqr being simulated by the memory-safety form of its subroutine    *)
(* theorem; calls is a list of (blob offset, callee mc, its pointer          *)
(* arguments, theorem).                                                      *)
(* ------------------------------------------------------------------------- *)

let DMC_MS_CALL_TAC r off subtmc args th =
  X86_SUBROUTINE_SIM_TAC (r.dmc_mc,r.dmc_exec,off,subtmc,th)
    ([`read events s`] @ args @
     [mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off);
      `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]);;

let DMC_MS_ROUTINE_TAC r calls frame =
  let entry off =
    mk_comb(`word:num->int64`,
      mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off)) in
  let tacs = map (fun (off,subtmc,args,th) ->
    entry off,DMC_MS_CALL_TAC r off subtmc args th) calls in
  let ripof (asl,w) =
    rand(concl(snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl))) in
  let rec run (asl,w) =
    let rip = ripof (asl,w) in
    if rip = `returnaddress:int64` then ALL_TAC (asl,w) else
    let n = dmc_state_num (asl,w) in
    let tac = match filter (fun (r',_) -> r' = rip) tacs with
                (_,t)::_ -> t (n+1)
              | [] -> X86_STEPS_TAC r.dmc_exec [n+1] in
    (tac THEN run) (asl,w) in
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst r.dmc_exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN run THEN DMUL_MS_FINAL_TAC;;

(* ========================================================================= *)
(* The local wNAF recoding and checked mixed addition subroutines, the same  *)
(* code in all four functions. Each proof states their theorems for its own  *)
(* code, stack frame and representation, and proves them with the tactics    *)
(* below.                                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The recoding subroutine.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The register values set up before the loop, for 2 <= w <= 8. *)

let DMUL_RECODE_INIT = prove
 (`!w. w < 9
       ==> 2 <= w
       ==> word_zx (word_sub (word_zx (word_zx (word_zx (word w:int64):int32)
                                                :int64):int32)
                              (word 1)):int64 = word(w - 1) /\
           word_shl (word 1:int64)
             (val (word (val (word_zx (word_sub (word_zx (word_zx (word_zx
                (word w:int64):int32):int64):int32) (word 1)):int64) MOD 256)
                :byte) MOD 64) =
           word(2 EXP (w - 1)) /\
           word_sub (word_shl (word 1:int64)
             (val (word (val (word_zx (word_zx (word w:int64):int32):int64)
                         MOD 256):byte) MOD 64)) (word 1) =
           word(2 EXP w - 1)`,
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV));;

(* The bit of k shifted into the window (mov rdx,[rsi+8*rdx]; shr rdx,cl;
   and edx,1 with cl the low byte of the bit index j). *)

let DMUL_RECODE_BIT = prove
 (`!k j. word_zx (word_and (word_zx (word_ushr
                    (word (bigdigit k (j DIV 64)):int64)
                    (val (word (j MOD 256):byte) MOD 64)):int32)
                  (word 1)):int64 =
         word(bitval(ODD(k DIV 2 EXP j)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_AND_1; BIT_WORD_ZX; BIT_WORD_USHR; BIT_WORD] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; VAL_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `256 = 2 EXP 8 /\ 64 = 2 EXP 6`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM(ARITH_RULE `2 EXP 6 = 64`); MOD_LT_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DMUL_ODD_BIGDIGIT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* The next window and the current digit, as computed by the loop body. *)

let DMUL_RECODE_WIN = prove
 (`!w k i.
        2 <= w /\ w <= 8 /\ i < 385
        ==> word_add
             (if bit 0 (word_ushr (word (wnaf_win w k i):int64) 0)
              then word_and (word (wnaf_win w k i)) (word (2 EXP (w - 1)))
              else word_ushr (word (wnaf_win w k i)) 1)
             (word_and
               (word_neg
                (word_zx (word_and
                  (word_zx (word_ushr
                             (word (bigdigit k ((i + w) DIV 64)):int64)
                             (val (word ((i + w) MOD 256):byte) MOD 64)):int32)
                  (word 1)):int64))
               (word (2 EXP (w - 1)))) =
            word (wnaf_win w k (i + 1)):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DMUL_RECODE_BIT; WORD_AND_MASK; WORD_USHR_ZERO;
              BIT_LSB_WORD] THEN
  REWRITE_TAC[GSYM ADD1; wnaf_win; GSYM BITVAL_ODD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] WNAF_WIN_BOUND) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ODD(wnaf_win w k i)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THENL
   [ASM_SIMP_TAC[DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
                 ARITH_RULE `w <= 8 ==> w <= 64`];
    SUBGOAL_THEN `wnaf_win w k i < 2 EXP 64` ASSUME_TAC THENL
     [TRANS_TAC LET_TRANS `2 EXP w` THEN ASM_REWRITE_TAC[LT_EXP] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[DMUL_WORD_USHR_WORD_SMALL; EXP_1]]] THEN
  ASM_CASES_TAC `ODD(k DIV 2 EXP (i + w))` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[WORD_ADD]);;

let DMUL_RECODE_DIGIT = prove
 (`!w k i.
        2 <= w /\ w <= 8
        ==> (if ~bit 0 (word_ushr (word (wnaf_win w k i):int64) 0) then word 0
             else word_add
                   (word_neg
                     (word_add
                       (word_and (word (wnaf_win w k i))
                                 (word (2 EXP (w - 1))))
                       (word (val (word_and (word (wnaf_win w k i))
                                            (word (2 EXP (w - 1))):int64)))))
                   (word (wnaf_win w k i))) =
            iword(wnaf_digit w k i):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_USHR_ZERO; BIT_LSB_WORD; wnaf_digit] THEN
  ASM_CASES_TAC `ODD(wnaf_win w k i)` THEN
  ASM_REWRITE_TAC[GSYM WORD_IWORD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
               ARITH_RULE `w <= 8 ==> w <= 64`] THEN
  REWRITE_TAC[WORD_VAL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[GSYM WORD_ADD; GSYM MULT_2; GSYM(CONJUNCT2 EXP)] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= w ==> SUC(w - 1) = w`] THEN
    REWRITE_TAC[WORD_RULE `word_add (word_neg x) y = word_sub y x`] THEN
    REWRITE_TAC[INT_OF_NUM_POW; IWORD_INT_SUB; GSYM WORD_IWORD];
    REWRITE_TAC[WORD_ADD_0; WORD_NEG_0; GSYM WORD_IWORD]]);;

(* The proof of DMUL_LOCAL_RECODE_MEMSAFE, for the subroutine at pc + entry
   of the code with execution theorem exec. *)

let DMC_RECODE_MEMSAFE_TAC exec entry =
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_WHILE_PUP_TAC `385` (pcplus(entry + 0x28)) (pcplus(entry + 0x6f))
   `\i s. (read RDI s = out /\ read RSI s = sc /\ read R8 s = word w /\
           read R9 s = word 0 /\ read R10 s = word(2 EXP (w - 1)) /\
           read RAX s = word(wnaf_win w k i) /\ read R11 s = word i /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read (memory :> bytes(sc,56)) s = k /\
           read (memory :> bytes(out,i)) s = wnaf_bytes w k i /\
           (exists ea. read events s = APPEND ea e /\
                       memaccess_inbounds ea [sc,56; out,385; stackpointer,8]
                                             [out,385])) /\
          (read ZF s <=> i = 385)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes64 sc) s0 = word(bigdigit k 0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `56 = 8 * 7`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; WORD_VAL];
      ALL_TAC] THEN
    X86_STEPS_TAC exec (1--12) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    DMUL_MEMSAFE_CONJ_TAC THEN
    MP_TAC(SPEC `w:num` DMUL_RECODE_INIT) THEN
    ASM_REWRITE_TAC[ARITH_RULE `w < 9 <=> w <= 8`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[WORD_AND_MASK_WORD; wnaf_win; VAL_WORD_BIGDIGIT] THEN
    REWRITE_TAC[wnaf_bytes; bigdigit; MULT_CLAUSES; EXP; DIV_1] THEN
    ASM_SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `w <= 8 ==> MIN 64 w = w`];

    (*** Loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    VAL_INT64_TAC `i:num` THEN VAL_INT64_TAC `w:num` THEN
    REWRITE_TAC[DMUL_READ_MEMORY_BYTES_STEP] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec (1--12) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
    SUBGOAL_THEN `read RDX s12:int64 = word((i + w) DIV 64)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
      ASM_SIMP_TAC[DMUL_WORD_USHR_WORD_SMALL;
                   ARITH_RULE `i < 385 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
      CONV_TAC NUM_REDUCE_CONV;
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read RDX s12 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word((i + w) DIV 64):int64) = (i + w) DIV 64`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 385` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(i + w) DIV 64 < 7` ASSUME_TAC THENL
     [UNDISCH_TAC `i < 385` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes64 (word_add sc (word(8 * ((i + w) DIV 64))))) s12 =
      word(bigdigit k ((i + w) DIV 64))`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `56 = 8 * 7`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 385 /\ w <= 8 ==> (i + w) DIV 64 < 7`] THEN
      REWRITE_TAC[WORD_VAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `read RCX s12:int64 = word(i + w)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD];
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read RCX s12 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 385` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    X86_STEPS_TAC exec (13--20) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC THEN
    ASM_SIMP_TAC[DMUL_RECODE_WIN; DMUL_RECODE_DIGIT; DMUL_ZF_385] THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1; wnaf_bytes] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32;
                DIMINDEX_64; MOD_MOD_EXP_MIN; MOD_MOD_REFL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit and return ***)

    REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC];;

(* The plain correctness DMUL_LOCAL_RECODE_CORRECT from the theorem th of
   DMUL_LOCAL_RECODE_MEMSAFE, whose variables are those of the goal and then
   the initial event trace. *)

let DMC_RECODE_CORRECT_TAC th (asl,w) =
  let vs = fst(strip_forall w) in
  (REPEAT GEN_TAC THEN DISCH_TAC THEN
   REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
   MP_TAC(SPECL (vs @ [`read events s`]) th) THEN
   ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
   ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
   SIMP_TAC[])
  (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The checked mixed addition subroutine.                                    *)
(* ------------------------------------------------------------------------- *)

let DMUL_ADDCHK_SIGN = prove
 (`!neg idx.
        idx < 32
        ==> (ival(if neg then word_neg (word (2 * idx + 1))
                  else word (2 * idx + 1):int64) < &0 <=> neg)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  BOOL_CASES_TAC `neg:bool` THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The table entry offset 96 * (|d| >> 1) as computed by mov; neg; cmovs;
   shr 1; lea [rax+2*rax]; shl 5. *)

let DMUL_ADDCHK_OFFSET =
  CONV_RULE(TOP_DEPTH_CONV let_CONV) (prove
   (`!neg idx.
        idx < 32
        ==> let d = if neg then word_neg(word(2 * idx + 1))
                    else word(2 * idx + 1):int64 in
            let a = word_ushr (if ival(word_neg d) < &0 then d
                               else word_neg d) 1 in
            word_shl (word_add a (word(2 * val a))) 5 = word(96 * idx)`,
    GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
    BOOL_CASES_TAC `neg:bool` THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV)));;

(* The zero test by an OR chain (mov rax,[a]; or rax,[a+8]; ...). *)

let DMUL_OR6_EQ_0 = prove
 (`!a b c d e f:int64.
     val(word_or (word_or (word_or (word_or (word_or a b) c) d) e) f) = 0 <=>
     bignum_of_wordlist [a;b;c;d;e;f] = 0`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
  CONV_TAC TAUT);;

(* Rewrite the (conditional) RIP of state s_n. *)

let RIP_REWRITE_TAC n ths =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = vsubst [s,`s:x86state`] `read RIP s = a` in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE ths o
    check (can (term_match [] pat) o concl));;

(* Case split on the condition of a conditional RIP at state n. *)

let DMUL_BRANCH_TAC n (tac1:tactic) (tac2:tactic) =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = vsubst [s,`s:x86state`] `read RIP s = a` in
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if can (term_match [] pat) tm && is_cond (rand tm) then
      let c,_ = dest_cond(rand tm) in
      ASM_CASES_TAC c THENL
       [RIP_REWRITE_TAC n [ASSUME c] THEN tac1;
        RIP_REWRITE_TAC n [ASSUME (mk_neg c)] THEN tac2]
    else NO_TAC);;

(* The proofs of DMUL_LOCAL_ADDCHK_CORRECT and DMUL_LOCAL_ADDCHK_MEMSAFE     *)
(* take the execution theorem exec of the code and the offset b of RSP at    *)
(* the call from the stack pointer of the main theorem (the return address   *)
(* is at b, the accumulator at b + 8 and the temporaries above it, up to     *)
(* b + 488), and the simulation tactics of the local mixed addition,         *)
(* multiplication and doubling. The correctness proof also takes the         *)
(* representation rep (dmul_plain_representation or                          *)
(* dmul_mont_representation), whose tactics start the proof of the           *)
(* postcondition at the end of each branch, add the comparison of the y      *)
(* coordinates and put the result of a multiplication in the form that the   *)
(* comparison expects.                                                       *)

let dmc_stack_read b n s =
  vsubst [mk_small_numeral(b + n),`n:num`; mk_var(s,`:x86state`),`s:x86state`]
   `read (memory :> bytes (word_add stackpointer (word n),8 * 6)) s`;;

let DMC_ADDCHK_CORRECT_TAC exec b rep (mixadd,mul,double) =
  let prelude = rep.dmr_addchk_prelude_tac
  and eqtac = rep.dmr_addchk_eq_tac
  and mulres = rep.dmr_mul_step_tac in
  let rd = dmc_stack_read b in
  let reread n s v =
    SUBGOAL_THEN (mk_eq(rd n s,v)) ASSUME_TAC THENL
     [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] in

  (*** Initial normalization ***)

  REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP DMUL_IWORD_SIGNED_ODD) THEN
  SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add tab (word(96 * idx + 48)):int64 =
    word_add (word_add tab (word(96 * idx))) (word 48)`] THEN
  ABBREV_TAC `ent = word_add tab (word(96 * idx)):int64` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN

  (*** Pointer computation, copy of x, conditional negation of y ***)

  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "tx_" `read (memory :> bytes (ent,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "ty_"
   `read (memory :> bytes (word_add ent (word 48),8 * 6)) s0` THEN
  X86_STEPS_TAC exec (1--7) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[DMUL_ADDCHK_OFFSET; ASSUME `idx < 32`] o
    check (can (term_match [] `read RDI s7 = a`) o concl)) THEN
  RULE_ASSUM_TAC
   (REWRITE_RULE[ASSUME `word_add tab (word (96 * idx)) = ent`]) THEN
  X86_STEPS_TAC exec (8--19) THEN
  X86_ACCSTEPS_TAC exec [21;23;25;27;29;31] (20--31) THEN
  X86_STEPS_TAC exec (32--32) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[DMUL_ADDCHK_SIGN; ASSUME `idx < 32`] o
    check (can (term_match [] `read SF s32 <=> a`) o concl)) THEN
  X86_STEPS_TAC exec (33--48) THEN

  (*** The mixed addition and the test of its z coordinate ***)

  ABBREV_TAC `tyy = bignum_of_wordlist
   [if ~neg then ty_0 else sum_s21; if ~neg then ty_1 else sum_s23;
    if ~neg then ty_2 else sum_s25; if ~neg then ty_3 else sum_s27;
    if ~neg then ty_4 else sum_s29; if ~neg then ty_5 else sum_s31]` THEN
  SUBGOAL_THEN
   (mk_conj(mk_eq(rd 296 "s48",`tx:num`),mk_eq(rd 344 "s48",`tyy:num`)))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  mixadd 49 THEN
  BIGNUM_LDIGITIZE_TAC "ax_" (rd 152 "s49") THEN
  BIGNUM_LDIGITIZE_TAC "ay_" (rd 200 "s49") THEN
  BIGNUM_LDIGITIZE_TAC "az_" (rd 248 "s49") THEN
  X86_STEPS_TAC exec (50--56) THEN

  (*** Characterize the conditionally negated y coordinate ***)

  SUBGOAL_THEN `ty < p_384 ==> tyy = (if neg then p_384 - ty else ty)`
  ASSUME_TAC THENL
   [DMUL_EXPAND_WL_TAC `tyy:num` THEN DMUL_EXPAND_WL_TAC `ty:num` THEN
    DISCH_TAC THEN BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `2 EXP 384` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[p_384] THEN ARITH_TAC;
      BOUNDER_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE; ASSUME
      `bignum_of_wordlist [ty_0; ty_1; ty_2; ty_3; ty_4; ty_5] < p_384`] THEN
    REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
    REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** Case split on the z coordinate of the sum ***)

  RIP_REWRITE_TAC 56 [DMUL_OR6_EQ_0] THEN
  ASM_CASES_TAC
   `bignum_of_wordlist [az_0; az_1; az_2; az_3; az_4; az_5] = 0` THENL
   [RIP_REWRITE_TAC 56 [ASSUME
     `bignum_of_wordlist [az_0; az_1; az_2; az_3; az_4; az_5] = 0`] THEN

    (*** Zero z: compute y' * z^3 and compare it with y ***)

    X86_STEPS_TAC exec (57--60) THEN
    mul 61 THEN BIGNUM_LDIGITIZE_TAC "zza_" (rd 392 "s61") THEN mulres THEN
    X86_STEPS_TAC exec (62--65) THEN
    reread 392 "s65"
     `bignum_of_wordlist [zza_0; zza_1; zza_2; zza_3; zza_4; zza_5]` THEN
    mul 66 THEN BIGNUM_LDIGITIZE_TAC "zzb_" (rd 440 "s66") THEN mulres THEN
    X86_STEPS_TAC exec (67--70) THEN
    reread 440 "s70"
     `bignum_of_wordlist [zzb_0; zzb_1; zzb_2; zzb_3; zzb_4; zzb_5]` THEN
    mul 71 THEN BIGNUM_LDIGITIZE_TAC "vv_" (rd 392 "s71") THEN mulres THEN
    BIGNUM_LDIGITIZE_TAC "y_" (rd 56 "s71") THEN
    X86_STEPS_TAC exec (72--89) THEN
    RIP_REWRITE_TAC 89 [DMUL_XOR6_EQ_0;
      ASSUME `bignum_of_wordlist [y_0; y_1; y_2; y_3; y_4; y_5] = y`] THEN
    ASM_CASES_TAC
     `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3; vv_4; vv_5] = y` THENL
     [RIP_REWRITE_TAC 89 [ASSUME
       `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3; vv_4; vv_5] = y`] THEN

      (*** Equal: the points coincide so double the accumulator ***)

      X86_STEPS_TAC exec (90--92) THEN
      reread 56 "s92" `y:num` THEN
      double 93 THEN
      BIGNUM_LDIGITIZE_TAC "dqx_" (rd 8 "s93") THEN
      BIGNUM_LDIGITIZE_TAC "dqy_" (rd 56 "s93") THEN
      BIGNUM_LDIGITIZE_TAC "dqz_" (rd 104 "s93") THEN
      X86_STEPS_TAC exec (94--95) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      prelude THEN eqtac THEN
      SUBGOAL_THEN `Q = (if neg then group_inv p384_group E else E)`
       (SUBST1_TAC o SYM) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> is_forall (concl th) &&
                         length(fst(strip_forall(concl th))) = 1)) THEN
      ASM_REWRITE_TAC[];

      RIP_REWRITE_TAC 89 [ASSUME
       `~(bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3; vv_4; vv_5] = y)`] THEN

      (*** Not equal: the points are negatives, copy the zero sum ***)

      X86_STEPS_TAC exec (90--126) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      prelude THEN eqtac THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> is_imp(concl th) && is_neg(lhand(concl th)))) THEN
      ASM_REWRITE_TAC[]];

    RIP_REWRITE_TAC 56 [ASSUME
     `~(bignum_of_wordlist [az_0; az_1; az_2; az_3; az_4; az_5] = 0)`] THEN

    (*** Nonzero z: the points were distinct, copy the sum ***)

    X86_STEPS_TAC exec (57--93) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN prelude THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    FIRST_ASSUM ACCEPT_TAC];;

let DMC_ADDCHK_MEMSAFE_TAC exec b (mixadd,mul,double) =
  let rd = dmc_stack_read b in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP DMUL_IWORD_SIGNED_ODD) THEN
  SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
  ABBREV_TAC `ent = word_add tab (word(96 * idx)):int64` THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC exec (1--7) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[DMUL_ADDCHK_OFFSET; ASSUME `idx < 32`] o
    check (can (term_match [] `read RDI s7 = a`) o concl)) THEN
  RULE_ASSUM_TAC
   (REWRITE_RULE[ASSUME `word_add tab (word (96 * idx)) = ent`]) THEN
  X86_STEPS_TAC exec (8--32) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[DMUL_ADDCHK_SIGN; ASSUME `idx < 32`] o
    check (can (term_match [] `read SF s32 <=> a`) o concl)) THEN
  X86_STEPS_TAC exec (33--48) THEN
  mixadd 49 THEN
  BIGNUM_LDIGITIZE_TAC "az_" (rd 248 "s49") THEN
  X86_STEPS_TAC exec (50--56) THEN
  DMUL_BRANCH_TAC 56
   (X86_STEPS_TAC exec (57--93) THEN DMUL_MS_FINAL_TAC)
   (X86_STEPS_TAC exec (57--60) THEN mul 61 THEN
    X86_STEPS_TAC exec (62--65) THEN mul 66 THEN
    X86_STEPS_TAC exec (67--70) THEN mul 71 THEN
    BIGNUM_LDIGITIZE_TAC "vv_" (rd 392 "s71") THEN
    BIGNUM_LDIGITIZE_TAC "y_" (rd 56 "s71") THEN
    X86_STEPS_TAC exec (72--89) THEN
    DMUL_BRANCH_TAC 89
     (X86_STEPS_TAC exec (90--126) THEN DMUL_MS_FINAL_TAC)
     (X86_STEPS_TAC exec (90--92) THEN double 93 THEN
      X86_STEPS_TAC exec (94--95) THEN DMUL_MS_FINAL_TAC));;
