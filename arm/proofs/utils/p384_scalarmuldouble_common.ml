(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared lemmas and tactics for the proofs of the four ARM double scalar    *)
(* multiplications for NIST P-384, loaded by                                 *)
(*                                                                           *)
(*   arm/proofs/p384_jscalarmuldouble_VARIABLE_TIME_alt.ml                   *)
(*   arm/proofs/p384_jscalarmuldouble_VARIABLE_TIME.ml                       *)
(*   arm/proofs/p384_montjscalarmuldouble_VARIABLE_TIME_alt.ml               *)
(*   arm/proofs/p384_montjscalarmuldouble_VARIABLE_TIME.ml                   *)
(*                                                                           *)
(* The mathematics is in common/p384_scalarmuldouble.ml. The main parts of   *)
(* the four codes are one code apart from the callees, the stack space the   *)
(* callees use and the representation, so the proofs of the local            *)
(* subroutines (recoding and checked addition), the table construction, the  *)
(* main loop and the main body are functions here of a description of the    *)
(* code, a record of type dmul_arm_code. Each proof keeps its code, its      *)
(* record and the statements of its theorems.                                *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/p384_scalarmuldouble.ml";;

(* ------------------------------------------------------------------------- *)
(* The description of a code:                                                *)
(*                                                                           *)
(*  - dac_mc, dac_exec: its mc definition and its EXEC; dac_data: the        *)
(*    definition of its table data (the static table of multiples of G);     *)
(*  - dac_rep: its representation (common/p384_scalarmuldouble.ml);          *)
(*  - dac_frame: the stack space used by the callees, below the frame of     *)
(*    the main code. In the theorems below the stack region starts at        *)
(*    stackpointer and the SP of the main code is stackpointer + dac_frame;  *)
(*  - dac_shift: the number of instructions by which the main code is        *)
(*    longer than the plain one. The Montgomery codes load the Montgomery    *)
(*    form 2^384 mod p_384 of 1 with three instructions instead of one, so   *)
(*    their later labels are 8 bytes and their later states 2 steps on;      *)
(*  - dac_jadd, dac_jdouble, dac_jmixadd, dac_inv, dac_mul: the callees,     *)
(*    each as the offset of its local copy, the mc of the library function,  *)
(*    its correctness theorem (P384_..._SUBROUTINE_CORRECT, for the mixed    *)
(*    addition the strong form P384_..._STRONG_SUBROUTINE_LEMMA, which also  *)
(*    gives z = 0 for equal inputs) and its P384_..._SUBROUTINE_SAFE.        *)
(*                                                                           *)
(* The frame of the main code (NSPACE = 3856 bytes at SP) holds acc (at 0,   *)
(* the accumulator), tmp (144), tabent (288, the table entry), zz2 (384),    *)
(* zz3 (432), jtab (480, the Jacobian table of 1, 3, ..., 15 times the       *)
(* point), atab (1632, its affine form), prodz (2400), invp (2736), invz     *)
(* (2784), invz2 (2832), invz3 (2880), scalarq and scalarg (2928, 2992; the  *)
(* scalars, 7 words each) and digq and digg (3056, 3456; the digits, 385     *)
(* bytes each).                                                              *)
(* ------------------------------------------------------------------------- *)

type dmul_arm_code =
  { dac_mc : thm; dac_exec : thm * thm option array; dac_data : thm;
    dac_rep : dmul_representation; dac_frame : int; dac_shift : int;
    dac_jadd : int * thm * thm * thm; dac_jdouble : int * thm * thm * thm;
    dac_jmixadd : int * thm * thm * thm; dac_inv : int * thm * thm * thm;
    dac_mul : int * thm * thm * thm };;

(* The statements below are templates in which dmul_mc and dmul_size stand   *)
(* for the mc and the length of the code, dmul_data for its table data,      *)
(* dmul_b for dac_frame, dmul_d for the shift 4 * dac_shift of the labels    *)
(* and rep, rep2 and tabok for the representation. dmul_inst code            *)
(* instantiates them, evaluates the sums of numerals this makes, such as     *)
(* dmul_b + 144 and 0x5fc + dmul_d, and fails if a placeholder is left free. *)

let dmul_inst code =
  let mc = fst(strip_comb(rand(lhs(concl(fst code.dac_exec)))))
  and n = rhs(concl(fst code.dac_exec)) and rep = code.dac_rep in
  let sub =
   [mc,`dmul_mc:num->num->byte list`; n,`dmul_size:num`;
    lhs(concl code.dac_data),`dmul_data:byte list`;
    mk_small_numeral code.dac_frame,`dmul_b:num`;
    mk_small_numeral(4 * code.dac_shift),`dmul_d:num`;
    rep.dmr_represents,`rep:(int#int)option->num#num#num->bool`;
    rep.dmr_represents2,`rep2:(int#int)option->num#num->bool`;
    rep.dmr_tabok,`tabok:(int#int)option->num->num->bool`] in
  let names = map (name_of o snd) sub in
  fun tm ->
    let tm' = rand(concl(DEPTH_CONV NUM_ADD_CONV (vsubst sub tm))) in
    match filter (fun v -> mem (name_of v) names) (frees tm') with
      [] -> tm'
    | v::_ -> failwith ("dmul_inst: " ^ name_of v ^ " left in a template");;

(* A read of 6 words at stackpointer + off, and the state term s_n. *)

let dmul_sp_read off s =
  vsubst [mk_small_numeral off,`off:num`; s,`s:armstate`]
   `read (memory :> bytes(word_add stackpointer (word off),8 * 6)) s`;;

let dmul_state n = mk_var("s"^string_of_int n,`:armstate`);;

(* ------------------------------------------------------------------------- *)
(* Simulation of the callees. DMUL_CALL_TAC code (off,mc,th) args n          *)
(* simulates the call at state n - 1 of the local copy at pc + off of a      *)
(* library function, instantiating its theorem th with args (in which s      *)
(* stands for the state before the call), the pc, the SP and the return      *)
(* address. Since ARM_SUBROUTINE_SIM_TAC does some work as soon as it has    *)
(* the code, the tactics below are applied to code once per proof and then   *)
(* used for each call.                                                       *)
(* ------------------------------------------------------------------------- *)

let DMUL_CALL_TAC code (off,mc,th) args =
  ARM_SUBROUTINE_SIM_TAC
   (SPECL [`pc:num`; `tables:num`] code.dac_mc,code.dac_exec,off,mc,th)
   (args @ [mk_comb(`(+) (pc:num)`,mk_small_numeral off);
            `read SP s`; `read X30 s`]);;

let DMUL_POINT_RULE th =
  CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
   (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory] th);;

let dmul_coords n r =
  let rd k = vsubst [mk_small_numeral(48 * k),`k:num`]
    `read(memory :> bytes(word_add (read r s) (word k),8 * 6)) s` in
  vsubst [r,`r:(armstate,int64)component`]
   (end_itlist (curry mk_pair)
     (`read(memory :> bytes(read r s,8 * 6)) s` :: map rd (1--(n-1))));;

let DMUL_JADD_TAC code =
  let off,mc,th,_ = code.dac_jadd in
  DMUL_CALL_TAC code (off,mc,DMUL_POINT_RULE th)
   [`read X0 s`; `read X1 s`; dmul_coords 3 `X1`;
    `read X2 s`; dmul_coords 3 `X2`];;

let DMUL_JDOUBLE_TAC code =
  let off,mc,th,_ = code.dac_jdouble in
  DMUL_CALL_TAC code (off,mc,DMUL_POINT_RULE th)
   [`read X0 s`; `read X1 s`; dmul_coords 3 `X1`];;

let DMUL_JMIXADD_TAC code =
  let off,mc,th,_ = code.dac_jmixadd in
  DMUL_CALL_TAC code (off,mc,DMUL_POINT_RULE th)
   [`read X0 s`; `read X1 s`; dmul_coords 3 `X1`;
    `read X2 s`; dmul_coords 2 `X2`];;

let DMUL_INV_TAC code =
  let off,mc,th,_ = code.dac_inv in
  DMUL_CALL_TAC code (off,mc,th)
   [`read X0 s`; `read X1 s`; dmul_coords 1 `X1`];;

let DMUL_MUL_TAC code =
  let off,mc,th,_ = code.dac_mul in
  DMUL_CALL_TAC code (off,mc,th)
   [`read X0 s`; `read X1 s`; `read X2 s`;
    dmul_coords 1 `X1`; dmul_coords 1 `X2`];;

(* The same for memory safety, with the callee safety theorems without their *)
(* f_events part, since the event trace of the dmul depends on the scalars.  *)

let DMUL_MS_CALL_TAC code (off,mc,_,th) args =
  DMUL_CALL_TAC code (off,mc,DMUL_MEMSAFE_OF_SAFE th) (`read events s`::args);;

let DMUL_JADD_MS_TAC code =
  DMUL_MS_CALL_TAC code code.dac_jadd [`read X0 s`; `read X1 s`; `read X2 s`];;

let DMUL_JDOUBLE_MS_TAC code =
  DMUL_MS_CALL_TAC code code.dac_jdouble [`read X0 s`; `read X1 s`];;

let DMUL_JMIXADD_MS_TAC code =
  DMUL_MS_CALL_TAC code code.dac_jmixadd
   [`read X0 s`; `read X1 s`; `read X2 s`];;

let DMUL_INV_MS_TAC code =
  DMUL_MS_CALL_TAC code code.dac_inv [`read X0 s`; `read X1 s`];;

let DMUL_MUL_MS_TAC code =
  DMUL_MS_CALL_TAC code code.dac_mul [`read X0 s`; `read X1 s`; `read X2 s`];;

(* ------------------------------------------------------------------------- *)
(* Generic tactics. DMUL_PC_REWRITE_TAC n ths rewrites the PC assumption of  *)
(* state n with ths; DMUL_BRANCH_TAC n tac1 tac2 splits on the condition of  *)
(* a conditional PC there. DMUL_LOCAL_SIM_TAC (execth,th) ilist n simulates  *)
(* a call of a local subroutine, whose theorem th is stated on the whole     *)
(* code (PC = word(pc + offset)), instantiating it with ilist (in which s    *)
(* stands for the state before the call); DMUL_LOCAL_MS_SIM_TAC does the     *)
(* same for a memory safety theorem, instantiated with `read events s`,      *)
(* whose addresses must first be normalized as those of the precondition.    *)
(* ------------------------------------------------------------------------- *)

let DMUL_PC_REWRITE_TAC n ths =
  let pat = vsubst [dmul_state n,`s:armstate`] `read PC s = a` in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE ths o
    check (can (term_match [] pat) o concl));;

let DMUL_BRANCH_TAC n (tac1:tactic) (tac2:tactic) =
  let pat = vsubst [dmul_state n,`s:armstate`] `read PC s = a` in
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if can (term_match [] pat) tm && is_cond (rand tm) then
      let c,_ = dest_cond(rand tm) in
      ASM_CASES_TAC c THENL
       [DMUL_PC_REWRITE_TAC n [ASSUME c] THEN tac1;
        DMUL_PC_REWRITE_TAC n [ASSUME (mk_neg c)] THEN tac2]
    else NO_TAC);;

let DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 n =
  let sname' = "s"^string_of_int n in
  let ilist = map (vsubst[dmul_state(n-1),`s:armstate`]) ilist0 in
  MP_TAC(SPECL ilist subth) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
  REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
  TRY(ANTS_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
    (NONOVERLAPPING_TAC ORELSE
     DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
     DISJ2_TAC THEN NONOVERLAPPING_TAC);
    ALL_TAC]) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC execth sname' THEN
  RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV));;

let DMUL_NORMALIZE_EVENTS_TAC n =
  let pat = vsubst [dmul_state n,`s:armstate`] `read events s = e` in
  FIRST_X_ASSUM(ASSUME_TAC o
    CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) o
    check (can (term_match [] pat) o concl));;

let DMUL_LOCAL_MS_SIM_TAC (execth,subth) ilist0 n =
  DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN
  DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 n;;

(* Abbreviate the reads of 6 words at stackpointer + offs in state n. *)

let DMUL_ABBREV_READS_TAC n names offs =
  EVERY (map2 (fun nm off ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),dmul_sp_read off (dmul_state n))))
   names offs);;

(* ------------------------------------------------------------------------- *)
(* The local wNAF recoding subroutine. Its functional correctness and memory *)
(* safety are proved together, since the memory safety of the table lookups  *)
(* in the main loop depends on the digits; the plain correctness form        *)
(* follows.                                                                  *)
(* ------------------------------------------------------------------------- *)

let DMUL_WORD_JSHL_1 = prove
 (`!n. n < 64 ==> word_jshl (word 1:int64) (word n) = word(2 EXP n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_jshl; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 64 ==> n < 2 EXP 64`] THEN
  REWRITE_TAC[word_shl; VAL_WORD_1; MULT_CLAUSES]);;

let DMUL_RECODE_BIT = prove
 (`!k j. j < 2 EXP 64
         ==> word_and (word_jushr (word (bigdigit k (j DIV 64)):int64)
                                  (word j))
                      (word 1) =
             word(bitval(ODD(k DIV 2 EXP j)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_jushr; WORD_AND_1; BIT_WORD_USHR; BIT_WORD;
              DIMINDEX_64] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_LT_EQ; ARITH_EQ; DMUL_ODD_BIGDIGIT] THEN
  REWRITE_TAC[WORD_BITVAL]);;

let DMUL_RECODE_WIN = prove
 (`!w k i.
        2 <= w /\ w <= 8 /\ i < 385
        ==> word_add
             (if ~(val (word_and (word (wnaf_win w k i)) (word 1):int64) = 0)
              then word_and (word (wnaf_win w k i)) (word (2 EXP (w - 1)))
              else word_ushr (word (wnaf_win w k i)) 1)
             (word_and
               (word_sub (word 0)
                 (word_and (word_jushr (word (bigdigit k ((i + w) DIV 64)))
                                       (word (i + w)))
                           (word 1)))
               (word (2 EXP (w - 1)))) =
            word (wnaf_win w k (i + 1)):int64`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DMUL_RECODE_BIT;
               ARITH_RULE `i < 385 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
  REWRITE_TAC[WORD_SUB_LZERO; WORD_AND_MASK; DMUL_VAL_WORD_AND_1] THEN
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
        ==> (if ~(val (word_and (word (wnaf_win w k i)) (word 1):int64) = 0)
             then word_sub (word (wnaf_win w k i))
                   (word_shl (word_and (word (wnaf_win w k i))
                                       (word (2 EXP (w - 1)))) 1)
             else word 0) = iword(wnaf_digit w k i):int64`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DMUL_VAL_WORD_AND_1; wnaf_digit] THEN
  ASM_CASES_TAC `ODD(wnaf_win w k i)` THEN
  ASM_REWRITE_TAC[GSYM WORD_IWORD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
               ARITH_RULE `w <= 8 ==> w <= 64`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `2 EXP (w - 1) < 2 EXP 64` ASSUME_TAC THENL
     [REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[DMUL_WORD_SHL_WORD_SMALL] THEN REWRITE_TAC[GSYM EXP_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= w ==> 1 + (w - 1) = w`] THEN
    REWRITE_TAC[INT_OF_NUM_POW; IWORD_INT_SUB; GSYM WORD_IWORD];
    REWRITE_TAC[WORD_SHL_0; WORD_SUB_0; GSYM WORD_IWORD]]);;

let DMUL_LOCAL_RECODE_MEMSAFE_PROVE code =
  let inst = dmul_inst code and execth = code.dac_exec in
  prove
   (inst
     `!out sc w k pc (tables:num) returnaddress e.
        2 <= w /\ w <= 8 /\ k < 2 EXP 384 /\
        nonoverlapping (out,385) (word pc,dmul_size) /\
        nonoverlapping (out,385) (sc,56)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                  read PC s = word(pc + 0x5fc + dmul_d) /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,7) s = k /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,385)) s = wnaf_bytes w k 385 /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [sc,56; out,385] [out,385])
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,385)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ENSURES_WHILE_PUP_TAC `385`
     (inst `pc + 0x61c + dmul_d`) (inst `pc + 0x660 + dmul_d`)
     `\i s. (read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
             read X5 s = word(2 EXP (w - 1)) /\
             read X7 s = word(wnaf_win w k i) /\ read X8 s = word i /\
             read X30 s = returnaddress /\
             read (memory :> bytes(sc,56)) s = k /\
             read (memory :> bytes(out,i)) s = wnaf_bytes w k i /\
             (exists ea. read events s = APPEND ea e /\
                         memaccess_inbounds ea [sc,56; out,385] [out,385])) /\
            (read ZF s <=> i = 385)` THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;

      (*** Initialization ***)

      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read (memory :> bytes64 sc) s0 = word(bigdigit k 0)`
      ASSUME_TAC THENL
       [EXPAND_TAC "k" THEN
        REWRITE_TAC[ARITH_RULE `56 = 8 * 7`;
                    GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
        REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; WORD_VAL];
        ALL_TAC] THEN
      ARM_STEPS_TAC execth (1--8) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
      DMUL_MEMSAFE_CONJ_TAC THEN
      ASM_SIMP_TAC[DMUL_WORD_JSHL_1;
                   ARITH_RULE `w <= 8 ==> w < 64 /\ w - 1 < 64`;
                   DMUL_WORD_SUB_LE; ARITH_RULE `2 <= w ==> 1 <= w`; LE_1;
                   EXP_EQ_0; ARITH_EQ; WORD_AND_MASK_WORD; wnaf_win;
                   VAL_WORD_BIGDIGIT] THEN
      REWRITE_TAC[wnaf_bytes; bigdigit; MULT_CLAUSES; EXP; DIV_1] THEN
      ASM_SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `w <= 8 ==> MIN 64 w = w`];

      (*** Loop body ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[DMUL_READ_MEMORY_BYTES_STEP] THEN
      ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC execth (1--9) THEN
      SUBGOAL_THEN `read X13 s9:int64 = word((i + w) DIV 64)` MP_TAC THENL
       [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
        ASM_SIMP_TAC[DMUL_WORD_USHR_WORD_SMALL;
                     ARITH_RULE `i < 385 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
        CONV_TAC NUM_REDUCE_CONV;
        FIRST_X_ASSUM(K ALL_TAC o check
         (can (term_match [] `read X13 s9 = a`) o concl)) THEN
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
       `read (memory :> bytes64
               (word_add sc (word(8 * ((i + w) DIV 64))))) s9 =
        word(bigdigit k ((i + w) DIV 64))`
      ASSUME_TAC THENL
       [EXPAND_TAC "k" THEN
        REWRITE_TAC[ARITH_RULE `56 = 8 * 7`;
                    GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
        REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
        ASM_SIMP_TAC[ARITH_RULE
         `i < 385 /\ w <= 8 ==> (i + w) DIV 64 < 7`] THEN
        REWRITE_TAC[WORD_VAL];
        ALL_TAC] THEN
      ARM_STEPS_TAC execth (10--10) THEN
      SUBGOAL_THEN `read X12 s10:int64 = word(i + w)` MP_TAC THENL
       [ASM_REWRITE_TAC[GSYM WORD_ADD];
        FIRST_X_ASSUM(K ALL_TAC o check
         (can (term_match [] `read X12 s10 = a`) o concl)) THEN
        DISCH_TAC] THEN
      SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        UNDISCH_TAC `i < 385` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
        ALL_TAC] THEN
      ARM_STEPS_TAC execth (11--17) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      DMUL_MEMSAFE_CONJ_TAC THEN
      ASM_SIMP_TAC[DMUL_RECODE_WIN; DMUL_RECODE_DIGIT; DMUL_ZF_385] THEN
      REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1; wnaf_bytes] THEN
      REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
                  MOD_MOD_EXP_MIN] THEN
      CONV_TAC NUM_REDUCE_CONV;

      (*** Back edge ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LT_IMP_NE] THEN
      ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC execth [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      DMUL_MEMSAFE_CONJ_TAC;

      (*** Exit ***)

      REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC execth (1--2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      DMUL_MEMSAFE_CONJ_TAC]);;

let DMUL_LOCAL_RECODE_CORRECT_PROVE code ms_th =
  prove
   (dmul_inst code
     `!out sc w k pc (tables:num) returnaddress.
        2 <= w /\ w <= 8 /\ k < 2 EXP 384 /\
        nonoverlapping (out,385) (word pc,dmul_size) /\
        nonoverlapping (out,385) (sc,56)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                  read PC s = word(pc + 0x5fc + dmul_d) /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,7) s = k)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,385)) s = wnaf_bytes w k 385)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,385)])`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`out:int64`; `sc:int64`; `w:num`; `k:num`; `pc:num`;
                  `tables:num`; `returnaddress:int64`; `read events s`]
           ms_th) THEN
    ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
    SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local checked mixed addition subroutine: acc := acc + (+/-)E for the  *)
(* table entry E selected by the odd digit d, doubling instead when the      *)
(* points coincide. The stack region is (stackpointer,dac_frame + 480) and   *)
(* the accumulator is at the SP of the call, stackpointer + dac_frame.       *)
(* ------------------------------------------------------------------------- *)

let DMUL_ADDCHK_SIGN = prove
 (`!neg idx.
        idx < 32
        ==> (ival(word_sub (if neg then word_neg (word (2 * idx + 1))
                            else word (2 * idx + 1)) (word 0):int64) < &0 <=>
             neg)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  BOOL_CASES_TAC `neg:bool` THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let DMUL_ADDCHK_ABS = prove
 (`!neg idx.
        idx < 32
        ==> (if ~(ival(word_sub (if neg then word_neg (word (2 * idx + 1))
                                 else word (2 * idx + 1)) (word 0):int64) < &0)
             then (if neg then word_neg (word (2 * idx + 1))
                   else word (2 * idx + 1))
             else word_neg (if neg then word_neg (word (2 * idx + 1))
                            else word (2 * idx + 1))) =
            word(2 * idx + 1):int64`,
  SIMP_TAC[DMUL_ADDCHK_SIGN] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[WORD_NEG_NEG]);;

let DMUL_ADDCHK_OFFSET = prove
 (`!idx. idx < 32
         ==> word_shl (word_add (word_ushr (word(2 * idx + 1)) 1)
                         (word_shl (word_ushr (word (2 * idx + 1)) 1) 1))
                      5:int64 =
             word(96 * idx)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV);;

let DMUL_OR6_EQ_0 = prove
 (`!a b c d e f:int64.
     val(word_or (word_or (word_or a b) (word_or c d)) (word_or e f)) = 0 <=>
     bignum_of_wordlist [a;b;c;d;e;f] = 0`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
  CONV_TAC TAUT);;

let DMUL_LOCAL_ADDCHK_CORRECT_PROVE code =
  let inst = dmul_inst code and execth = code.dac_exec
  and rep = code.dac_rep and b = code.dac_frame in
  let jmixadd = DMUL_JMIXADD_TAC code and mul = DMUL_MUL_TAC code
  and jdouble = DMUL_JDOUBLE_TAC code in
  let rd off n = dmul_sp_read (b + off) (dmul_state n) in
  prove
   (inst
     `!tab d idx tx ty x y z pc (tables:num) stackpointer returnaddress.
        aligned 16 stackpointer /\ idx < 32 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,dmul_b + 480) (word pc,dmul_size) /\
        nonoverlapping (stackpointer,dmul_b + 480)
                       (word_add tab (word(96 * idx)),96)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                  read PC s = word(pc + 0x668 + dmul_d) /\
                  read SP s = word_add stackpointer (word dmul_b) /\
                  read X30 s = returnaddress /\
                  read X0 s = tab /\ read X1 s = iword d /\
                  bignum_from_memory (word_add tab (word(96 * idx)),6) s =
                  tx /\
                  bignum_from_memory (word_add tab (word(96 * idx + 48)),6) s =
                  ty /\
                  bignum_triple_from_memory
                    (word_add stackpointer (word dmul_b),6) s = (x,y,z))
             (\s. read PC s = returnaddress /\
                  !Q E. Q IN group_carrier p384_group /\ rep Q (x,y,z) /\
                        E IN group_carrier p384_group /\ rep2 E (tx,ty)
                        ==> rep (group_mul p384_group Q
                                  (if d < &0 then group_inv p384_group E
                                   else E))
                                (bignum_triple_from_memory
                                  (word_add stackpointer (word dmul_b),6) s))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
              MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 480)])`,

    (*** Initial normalization, SP preservation ***)

    REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory;
                PAIR_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP DMUL_IWORD_SIGNED_ODD) THEN
    SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_add tab (word(96 * idx + 48)):int64 =
      word_add (word_add tab (word(96 * idx))) (word 48)`] THEN
    ABBREV_TAC `ent = word_add tab (word(96 * idx)):int64` THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN

    (*** Push, pointer computation, copy of x, conditional negation of y ***)

    ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "tx_" `read (memory :> bytes (ent,8 * 6)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "ty_"
     `read (memory :> bytes (word_add ent (word 48),8 * 6)) s0` THEN
    ARM_STEPS_TAC execth (1--6) THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      SIMP_RULE[DMUL_ADDCHK_ABS; DMUL_ADDCHK_OFFSET; ASSUME `idx < 32`] o
      check (can (term_match [] `read X0 s6 = a`) o concl)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ASSUME `word_add tab (word (96 * idx)) = ent:int64`]) THEN
    ARM_STEPS_TAC execth (7--15) THEN
    ARM_ACCSTEPS_TAC execth [17;19;21;23;24;25] (16--25) THEN
    ARM_STEPS_TAC execth (26--26) THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      SIMP_RULE[DMUL_ADDCHK_SIGN; ASSUME `idx < 32`] o
      check (can (term_match [] `read NF s26 <=> a`) o concl)) THEN
    ARM_STEPS_TAC execth (27--39) THEN

    (*** The mixed addition and the test of its z coordinate ***)

    ABBREV_TAC `tyy = bignum_of_wordlist
     [if neg then sum_s17 else ty_0; if neg then sum_s19 else ty_1;
      if neg then sum_s21 else ty_2; if neg then sum_s23 else ty_3;
      if neg then sum_s24 else ty_4; if neg then sum_s25 else ty_5]` THEN
    SUBGOAL_THEN
     (mk_conj(mk_eq(rd 288 39,`tx:num`),mk_eq(rd 336 39,`tyy:num`)))
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    jmixadd 40 THEN
    BIGNUM_LDIGITIZE_TAC "ax_" (rd 144 40) THEN
    BIGNUM_LDIGITIZE_TAC "ay_" (rd 192 40) THEN
    BIGNUM_LDIGITIZE_TAC "az_" (rd 240 40) THEN
    ARM_STEPS_TAC execth (41--49) THEN

    (*** Characterize the conditionally negated y coordinate ***)

    SUBGOAL_THEN `ty < p_384 ==> tyy = (if neg then p_384 - ty else ty)`
    ASSUME_TAC THENL
     [DMUL_EXPAND_WL_TAC `tyy:num` THEN DMUL_EXPAND_WL_TAC `ty:num` THEN
      DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CONG_IMP_EQ THEN
      EXISTS_TAC `2 EXP 384` THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[p_384] THEN ARITH_TAC;
        BOUNDER_TAC[];
        ALL_TAC] THEN
      SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE;
        ASSUME `bignum_of_wordlist [ty_0; ty_1; ty_2; ty_3; ty_4; ty_5] <
                p_384`] THEN
      REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
      REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
      REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
      REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
      ALL_TAC] THEN

    (*** Case split on the z coordinate of the sum ***)

    DMUL_PC_REWRITE_TAC 49 [DMUL_OR6_EQ_0] THEN
    ASM_CASES_TAC
     `bignum_of_wordlist [az_0; az_1; az_2; az_3; az_4; az_5] = 0` THENL
     [DMUL_PC_REWRITE_TAC 49
       [ASSUME
         `bignum_of_wordlist [az_0; az_1; az_2; az_3; az_4; az_5] = 0`] THEN

      (*** Zero z: compute y' * z^3 and compare it with y ***)

      ARM_STEPS_TAC execth (50--53) THEN
      mul 54 THEN BIGNUM_LDIGITIZE_TAC "zza_" (rd 384 54) THEN
      rep.dmr_mul_step_tac THEN
      ARM_STEPS_TAC execth (55--58) THEN
      SUBGOAL_THEN
       (mk_eq(rd 384 58,
              `bignum_of_wordlist [zza_0; zza_1; zza_2; zza_3; zza_4; zza_5]`))
      ASSUME_TAC THENL
       [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      mul 59 THEN BIGNUM_LDIGITIZE_TAC "zzb_" (rd 432 59) THEN
      rep.dmr_mul_step_tac THEN
      ARM_STEPS_TAC execth (60--63) THEN
      SUBGOAL_THEN
       (mk_eq(rd 432 63,
              `bignum_of_wordlist [zzb_0; zzb_1; zzb_2; zzb_3; zzb_4; zzb_5]`))
      ASSUME_TAC THENL
       [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      mul 64 THEN BIGNUM_LDIGITIZE_TAC "vv_" (rd 384 64) THEN
      rep.dmr_mul_step_tac THEN
      BIGNUM_LDIGITIZE_TAC "y_" (rd 48 64) THEN
      ARM_STEPS_TAC execth (65--82) THEN
      DMUL_PC_REWRITE_TAC 82 [DMUL_XOR6_EQ_0;
        ASSUME `bignum_of_wordlist [y_0; y_1; y_2; y_3; y_4; y_5] = y`] THEN
      ASM_CASES_TAC
       `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3; vv_4; vv_5] = y` THENL
       [DMUL_PC_REWRITE_TAC 82 [ASSUME
         `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3; vv_4; vv_5] = y`] THEN

        (*** Equal: the points coincide so double the accumulator ***)

        ARM_STEPS_TAC execth (83--85) THEN
        SUBGOAL_THEN (mk_eq(rd 48 85,`y:num`)) ASSUME_TAC THENL
         [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        jdouble 86 THEN
        BIGNUM_LDIGITIZE_TAC "dx_" (rd 0 86) THEN
        BIGNUM_LDIGITIZE_TAC "dy_" (rd 48 86) THEN
        BIGNUM_LDIGITIZE_TAC "dz_" (rd 96 86) THEN
        ARM_STEPS_TAC execth (87--89) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        rep.dmr_addchk_prelude_tac THEN rep.dmr_addchk_eq_tac THEN
        SUBGOAL_THEN `Q = (if neg then group_inv p384_group E else E)`
         (SUBST1_TAC o SYM) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o
          check (fun th -> is_forall (concl th) &&
                           length(fst(strip_forall(concl th))) = 1)) THEN
        ASM_REWRITE_TAC[];

        DMUL_PC_REWRITE_TAC 82 [ASSUME
         `~(bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3; vv_4; vv_5] = y)`] THEN

        (*** Not equal: the points are negatives, copy the zero sum ***)

        ARM_STEPS_TAC execth (83--102) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        rep.dmr_addchk_prelude_tac THEN rep.dmr_addchk_eq_tac THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o
          check (fun th -> is_imp(concl th) && is_neg(lhand(concl th)))) THEN
        ASM_REWRITE_TAC[]];

      DMUL_PC_REWRITE_TAC 49
       [ASSUME `~(bignum_of_wordlist [az_0; az_1; az_2; az_3; az_4; az_5] =
                  0)`] THEN

      (*** Nonzero z: the points were distinct, copy the sum ***)

      ARM_STEPS_TAC execth (50--69) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      rep.dmr_addchk_prelude_tac THEN ASM_MESON_TAC[]]);;

let DMUL_LOCAL_ADDCHK_MEMSAFE_PROVE code =
  let execth = code.dac_exec and b = code.dac_frame in
  let jmixadd = DMUL_JMIXADD_MS_TAC code and mul = DMUL_MUL_MS_TAC code
  and jdouble = DMUL_JDOUBLE_MS_TAC code in
  let rd off n = dmul_sp_read (b + off) (dmul_state n) in
  prove
   (dmul_inst code
     `!tab d idx pc (tables:num) stackpointer returnaddress e.
        aligned 16 stackpointer /\ idx < 32 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,dmul_b + 480) (word pc,dmul_size) /\
        nonoverlapping (stackpointer,dmul_b + 480)
                       (word_add tab (word(96 * idx)),96)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                  read PC s = word(pc + 0x668 + dmul_d) /\
                  read SP s = word_add stackpointer (word dmul_b) /\
                  read X30 s = returnaddress /\
                  read X0 s = tab /\ read X1 s = iword d /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2
                      [word_add tab (word(96 * idx)),96;
                       stackpointer,dmul_b + 480]
                      [stackpointer,dmul_b + 480])
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
              MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 480)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP DMUL_IWORD_SIGNED_ODD) THEN
    SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
    ABBREV_TAC `ent = word_add tab (word(96 * idx)):int64` THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC execth (1--6) THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      SIMP_RULE[DMUL_ADDCHK_ABS; DMUL_ADDCHK_OFFSET; ASSUME `idx < 32`] o
      check (can (term_match [] `read X0 s6 = a`) o concl)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ASSUME `word_add tab (word (96 * idx)) = ent:int64`]) THEN
    ARM_STEPS_TAC execth (7--39) THEN
    jmixadd 40 THEN BIGNUM_LDIGITIZE_TAC "az_" (rd 240 40) THEN
    ARM_STEPS_TAC execth (41--49) THEN
    DMUL_BRANCH_TAC 49
     (ARM_STEPS_TAC execth (50--69) THEN DMUL_MS_FINAL_TAC)
     (ARM_STEPS_TAC execth (50--53) THEN mul 54 THEN
      ARM_STEPS_TAC execth (55--58) THEN mul 59 THEN
      ARM_STEPS_TAC execth (60--63) THEN mul 64 THEN
      BIGNUM_LDIGITIZE_TAC "vv_" (rd 384 64) THEN
      BIGNUM_LDIGITIZE_TAC "y_" (rd 48 64) THEN
      ARM_STEPS_TAC execth (65--82) THEN
      DMUL_BRANCH_TAC 82
       (ARM_STEPS_TAC execth (83--102) THEN DMUL_MS_FINAL_TAC)
       (ARM_STEPS_TAC execth (83--85) THEN jdouble 86 THEN
        ARM_STEPS_TAC execth (87--89) THEN DMUL_MS_FINAL_TAC)));;

(* ------------------------------------------------------------------------- *)
(* The main loop, from pc + 0x560 to pc + 0x59c in the plain codes. In the   *)
(* iteration for i = 384, ..., 0 the accumulator is doubled and then the     *)
(* signed table entries for digit i of the two scalars are added by the      *)
(* checked addition: the P digit (w = 5) with the table at atab, the G digit *)
(* (w = 7) with the static table.                                            *)
(* ------------------------------------------------------------------------- *)

(* Calls of the checked addition, with theorem th from the two functions     *)
(* above; d is the digit, idx the index of its entry, tx and ty the entry.   *)

let DMUL_LOCAL_ADDCHK_TAC code th dtm idxtm txtm tytm =
  let th' =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
     (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
       (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ] th)) in
  DMUL_LOCAL_SIM_TAC (code.dac_exec,th')
   [`read X0 s`; dtm; idxtm; txtm; tytm;
    `read(memory :> bytes(read SP s,8 * 6)) s`;
    `read(memory :> bytes(word_add (read SP s) (word 48),8 * 6)) s`;
    `read(memory :> bytes(word_add (read SP s) (word 96),8 * 6)) s`;
    `pc:num`; `tables:num`; `stackpointer:int64`; `read X30 s`];;

let DMUL_LOCAL_ADDCHK_MS_TAC code th dtm idxtm =
  DMUL_LOCAL_MS_SIM_TAC (code.dac_exec,th)
   [`read X0 s`; dtm; idxtm; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read X30 s`; `read events s`];;

(* Abbreviate the accumulator in state n. *)

let DMUL_ABBREV_ACC_TAC code n names =
  DMUL_ABBREV_READS_TAC n names (map (fun k -> code.dac_frame + k) [0;48;96]);;

(* Digit i of the scalar k (window w) is read from the digit array at offset *)
(* off of the frame in state n + 1 and sign-extended into X1 in state n + 2; *)
(* the PC of state n + 3 tests it for zero. DMUL_DIGIT_CASES_TAC code w k    *)
(* idx n tac0 tac1 splits on that test at state n: tac0 is for a zero digit, *)
(* tac1 for a digit +/-(2 * idx + 1), from state n + 2.                      *)

let DMUL_DIGIT_X1_TAC code w k n =
  let bth =
    prove(vsubst [w,`w:num`; k,`k:num`] `abs(wnaf_digit w k i) < &128`,
          MATCH_MP_TAC DMUL_DIGIT_SMALL THEN CONV_TAC NUM_REDUCE_CONV) in
  let pat = vsubst [dmul_state n,`s:armstate`] `read X1 s = a` in
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[MATCH_MP DMUL_SX_ZX_IWORD bth] o
    check (can (term_match [] pat) o concl)) THEN
  ARM_STEPS_TAC code.dac_exec [n+1] THEN
  DMUL_PC_REWRITE_TAC (n+1) [MATCH_MP DMUL_IWORD_EQ_0 bth];;

let DMUL_DIGIT_TAC code off w k n =
  let a = vsubst [mk_small_numeral(code.dac_frame + off),`off:num`]
           `word_add stackpointer (word off):int64` in
  ARM_STEPS_TAC code.dac_exec [n+1] THEN
  MP_TAC(SPECL [a; w; k; `385`; `i:num`; dmul_state(n+1)]
         DMUL_READ_WNAF_BYTE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ARM_STEPS_TAC code.dac_exec [n+2] THEN
  DMUL_DIGIT_X1_TAC code w k (n+2);;

let DMUL_DIGIT_CASES_TAC code w k idx n tac0 tac1 =
  let dz = mk_eq(list_mk_comb(`wnaf_digit`,[w; k; `i:num`]),`&0:int`) in
  ASM_CASES_TAC dz THENL
   [DMUL_PC_REWRITE_TAC n [ASSUME dz] THEN tac0;
    DMUL_PC_REWRITE_TAC n [ASSUME(mk_neg dz)] THEN
    MP_TAC(SPECL [w; k; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN idx (CONJUNCTS_THEN ASSUME_TAC)) THEN
    ARM_STEPS_TAC code.dac_exec [n+1;n+2] THEN tac1];;

(* The entry idx of the table of len bytes at a, read as v, in state n. *)

let DMUL_TABLE_ENTRY_TAC a len v idx bnd n =
  MP_TAC(SPECL [a; len; v; idx; dmul_state n] DMUL_READ_TABLE_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [UNDISCH_TAC bnd THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV));;

(* The ghosts of the loop body: the table atv and the accumulator. *)

let DMUL_LOOP_GHOST_TAC code =
  let inst = dmul_inst code in
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [bignum_triple_from_memory] THEN
  CONV_TAC(RATOR_CONV(LAND_CONV(ONCE_DEPTH_CONV NUM_MULT_CONV))) THEN
  CONV_TAC(RATOR_CONV(LAND_CONV
   (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
  GHOST_INTRO_TAC `atv:num`
   (inst `read (memory :> bytes(word_add stackpointer
                                  (word(dmul_b + 1632)),768))`) THEN
  GHOST_INTRO_TAC `Xa:num`
   (inst `bignum_from_memory (word_add stackpointer (word dmul_b),6)`) THEN
  GHOST_INTRO_TAC `Ya:num`
   (inst `bignum_from_memory
           (word_add stackpointer (word(dmul_b + 48)),6)`) THEN
  GHOST_INTRO_TAC `Za:num`
   (inst `bignum_from_memory
           (word_add stackpointer (word(dmul_b + 96)),6)`) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0";;

(* The G digit from state n, and the end of the iteration. *)

let DMUL_GPART_TAC code addchk_th n =
  let execth = code.dac_exec in
  DMUL_DIGIT_TAC code 3456 `7` `m:num` n THEN
  DMUL_DIGIT_CASES_TAC code `7` `m:num` `idx2:num` (n+3)
   (ARM_STEPS_TAC execth [n+4] THEN
    DMUL_LOOP_FINAL_TAC THEN DMUL_BODY_MATH_TAC)
   (DMUL_TABLE_ENTRY_TAC `word tables:int64` `3072` `gtv:num` `idx2:num`
      `idx2 < 32` (n+5) THEN
    DMUL_LOCAL_ADDCHK_TAC code addchk_th `wnaf_digit 7 m i` `idx2:num`
      `(gtv DIV 2 EXP (768 * idx2)) MOD 2 EXP 384`
      `(gtv DIV 2 EXP (768 * idx2 + 384)) MOD 2 EXP 384` (n+6) THEN
    DMUL_ABBREV_ACC_TAC code (n+6) ["X4a";"Y4a";"Z4a"] THEN
    DMUL_FOLD_ADD_TAC code.dac_rep.dmr_inv_addg
     [ASSUME `idx2 < 32`;
      ASSUME `wnaf_digit 7 m i = &(2 * idx2 + 1) \/
              wnaf_digit 7 m i = --(&(2 * idx2 + 1))`;
      ASSUME(list_mk_comb(code.dac_rep.dmr_tabok,
                          [`G_384`; `32`; `gtv:num`]))] THEN
    ARM_STEPS_TAC execth [n+7] THEN
    DMUL_LOOP_FINAL_TAC THEN DMUL_BODY_MATH_TAC);;

let DMUL_MS_GPART_TAC code addchk_th n =
  let execth = code.dac_exec in
  DMUL_DIGIT_TAC code 3456 `7` `m:num` n THEN
  DMUL_DIGIT_CASES_TAC code `7` `m:num` `idx2:num` (n+3)
   (ARM_STEPS_TAC execth [n+4] THEN DMUL_MS_LOOP_FINAL_TAC)
   (DMUL_LOCAL_ADDCHK_MS_TAC code addchk_th `wnaf_digit 7 m i` `idx2:num`
      (n+6) THEN
    ARM_STEPS_TAC execth [n+7] THEN DMUL_MS_LOOP_FINAL_TAC);;

(* The invariant: in iteration i the accumulator represents                  *)
(* top_5(nq,i) * Q + top_7(m,i) * G for each point Q with R Q, which also    *)
(* has the table at atab.                                                    *)

let dmul_loopinv code = dmul_inst code
 `\i s.
   (read SP s = word_add stackpointer (word dmul_b) /\
    read X19 s = word tables /\
    read X24 s = word_sub (word i) (word 1) /\
    read (memory :> bytes(word tables,3072)) s = gtv /\
    read (memory :> bytes(word_add stackpointer
                            (word(dmul_b + 3056)),385)) s =
      wnaf_bytes 5 nq 385 /\
    read (memory :> bytes(word_add stackpointer
                            (word(dmul_b + 3456)),385)) s =
      wnaf_bytes 7 m 385 /\
    !Q. R Q
        ==> Q IN group_carrier p384_group /\
            tabok Q 8
             (read (memory :> bytes(word_add stackpointer
                                      (word(dmul_b + 1632)),768)) s) /\
            rep (group_mul p384_group
                  (group_zpow p384_group Q (wnaf_top 5 nq i))
                  (group_zpow p384_group G_384 (wnaf_top 7 m i)))
                (bignum_triple_from_memory
                  (word_add stackpointer (word dmul_b),6) s)) /\
   (read CF s <=> ~(i = 0))`;;

let DMUL_MAINLOOP_CORRECT_PROVE code addchk_th =
  let inst = dmul_inst code and execth = code.dac_exec
  and rep = code.dac_rep in
  let jdouble = DMUL_JDOUBLE_TAC code in
  prove
   (inst
     `!(R:(int#int)option->bool) nq m gtv tables pc stackpointer.
       aligned 16 stackpointer /\
       nonoverlapping (stackpointer,dmul_b + 3856) (word pc,dmul_size) /\
       nonoverlapping (stackpointer,dmul_b + 3856) (word tables,3072) /\
       nq < 2 EXP 384 /\ m < 2 EXP 384 /\ tabok G_384 32 gtv
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                 read PC s = word(pc + 0x560 + dmul_d) /\
                 read SP s = word_add stackpointer (word dmul_b) /\
                 read X19 s = word tables /\
                 read X24 s = word 384 /\
                 read (memory :> bytes(word tables,3072)) s = gtv /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 3056)),385)) s =
                   wnaf_bytes 5 nq 385 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 3456)),385)) s =
                   wnaf_bytes 7 m 385 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word dmul_b),144)) s = 0 /\
                 !Q. R Q
                     ==> Q IN group_carrier p384_group /\
                         tabok Q 8
                          (read (memory :> bytes(word_add stackpointer
                                     (word(dmul_b + 1632)),768)) s))
            (\s. read PC s = word(pc + 0x59c + dmul_d) /\
                 !Q. R Q
                     ==> rep (group_mul p384_group
                               (group_pow p384_group Q nq)
                               (group_pow p384_group G_384 m))
                             (bignum_triple_from_memory
                               (word_add stackpointer (word dmul_b),6) s))
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X24; X30] ,,
             MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 3856)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_WHILE_PDOWN_TAC `385` (inst `pc + 0x560 + dmul_d`)
     (inst `pc + 0x598 + dmul_d`) (dmul_loopinv code) THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;

      (*** Initialization ***)

      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[WNAF_TOP_385; GROUP_ZPOW_0] THEN
      CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
      X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID; rep.dmr_represents_zero];

      (*** Loop body: double, then the P digit, then the G digit ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[WORD_RULE
       `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
      DMUL_LOOP_GHOST_TAC code THEN
      ARM_STEPS_TAC execth (1--3) THEN jdouble 4 THEN
      DMUL_ABBREV_ACC_TAC code 4 ["X2a";"Y2a";"Z2a"] THEN
      DMUL_FOLD_DOUBLE_TAC rep.dmr_inv_double THEN
      DMUL_DIGIT_TAC code 3056 `5` `nq:num` 4 THEN
      DMUL_DIGIT_CASES_TAC code `5` `nq:num` `idx1:num` 7
       (DMUL_GPART_TAC code addchk_th 7)
       (SUBGOAL_THEN `idx1 < 32` ASSUME_TAC THENL
         [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
        DMUL_TABLE_ENTRY_TAC
          (inst `word_add stackpointer (word(dmul_b + 1632)):int64`)
          `768` `atv:num` `idx1:num` `idx1 < 8` 9 THEN
        DMUL_LOCAL_ADDCHK_TAC code addchk_th `wnaf_digit 5 nq i` `idx1:num`
          `(atv DIV 2 EXP (768 * idx1)) MOD 2 EXP 384`
          `(atv DIV 2 EXP (768 * idx1 + 384)) MOD 2 EXP 384` 10 THEN
        DMUL_ABBREV_ACC_TAC code 10 ["X3a";"Y3a";"Z3a"] THEN
        DMUL_FOLD_ADD_TAC rep.dmr_inv_addq
         [ASSUME `idx1 < 8`;
          ASSUME `wnaf_digit 5 nq i = &(2 * idx1 + 1) \/
                  wnaf_digit 5 nq i = --(&(2 * idx1 + 1))`] THEN
        DMUL_GPART_TAC code addchk_th 10);

      (*** Back edge ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN DMUL_LOOP_GHOST_TAC code THEN
      ARM_STEPS_TAC execth [1] THEN DMUL_LOOP_FINAL_TAC;

      (*** Exit ***)

      DMUL_LOOP_GHOST_TAC code THEN
      ARM_STEPS_TAC execth [1] THEN DMUL_LOOP_FINAL_TAC THEN
      X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
      ASM_SIMP_TAC[WNAF_TOP_0; ARITH; GROUP_ZPOW_POW]]);;

let DMUL_MAINLOOP_MEMSAFE_PROVE code addchk_th =
  let inst = dmul_inst code and execth = code.dac_exec in
  let jdouble = DMUL_JDOUBLE_MS_TAC code in
  let loopinv = inst
   `\i s.
     (read SP s = word_add stackpointer (word dmul_b) /\
      read X19 s = word tables /\
      read X24 s = word_sub (word i) (word 1) /\
      read (memory :> bytes(word_add stackpointer
                              (word(dmul_b + 3056)),385)) s =
        wnaf_bytes 5 nq 385 /\
      read (memory :> bytes(word_add stackpointer
                              (word(dmul_b + 3456)),385)) s =
        wnaf_bytes 7 m 385 /\
      (exists ea. read events s = APPEND ea e /\
                  memaccess_inbounds ea
                    [word tables,3072; stackpointer,dmul_b + 3856]
                    [stackpointer,dmul_b + 3856])) /\
     (read CF s <=> ~(i = 0))` in
  let final_tac =
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC execth [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC in
  time prove
   (inst
     `!nq m pc tables stackpointer e.
       aligned 16 stackpointer /\
       nonoverlapping (stackpointer,dmul_b + 3856) (word pc,dmul_size) /\
       nonoverlapping (stackpointer,dmul_b + 3856) (word tables,3072)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                 read PC s = word(pc + 0x560 + dmul_d) /\
                 read SP s = word_add stackpointer (word dmul_b) /\
                 read X19 s = word tables /\
                 read X24 s = word 384 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 3056)),385)) s =
                   wnaf_bytes 5 nq 385 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 3456)),385)) s =
                   wnaf_bytes 7 m 385 /\
                 read events s = e)
            (\s. read PC s = word(pc + 0x59c + dmul_d) /\
                 exists e2.
                   read events s = APPEND e2 e /\
                   memaccess_inbounds e2
                     [word tables,3072; stackpointer,dmul_b + 3856]
                     [stackpointer,dmul_b + 3856])
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X24; X30] ,,
             MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 3856)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_WHILE_PDOWN_TAC `385` (inst `pc + 0x560 + dmul_d`)
     (inst `pc + 0x598 + dmul_d`) loopinv THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;

      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN DMUL_MEMSAFE_CONJ_TAC THEN
      CONV_TAC WORD_REDUCE_CONV;

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[WORD_RULE
       `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
      ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC execth (1--3) THEN jdouble 4 THEN
      DMUL_DIGIT_TAC code 3056 `5` `nq:num` 4 THEN
      DMUL_DIGIT_CASES_TAC code `5` `nq:num` `idx1:num` 7
       (DMUL_MS_GPART_TAC code addchk_th 7)
       (SUBGOAL_THEN `idx1 < 32` ASSUME_TAC THENL
         [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
        DMUL_LOCAL_ADDCHK_MS_TAC code addchk_th `wnaf_digit 5 nq i` `idx1:num`
          10 THEN
        DMUL_MS_GPART_TAC code addchk_th 10);

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN final_tac;

      final_tac]);;

(* ------------------------------------------------------------------------- *)
(* The table of the odd multiples Q, 3 * Q, ..., 15 * Q of the point (x,y,z) *)
(* at jtab: from pc + 0x160 to pc + 0x538 in the plain codes it is built in  *)
(* Jacobian coordinates, batch-inverted (prodz, invp, invz, invz2, invz3)    *)
(* and stored in affine form at atab.                                        *)
(* ------------------------------------------------------------------------- *)

let DMUL_PTABLE_SIM_TAC code =
  let execth = code.dac_exec and rep = code.dac_rep and b = code.dac_frame in
  let jdouble = DMUL_JDOUBLE_TAC code and jadd = DMUL_JADD_TAC code
  and mul = DMUL_MUL_TAC code and inv = DMUL_INV_TAC code in
  let affine =
    let blk k =
      let sk = string_of_int k and sk1 = string_of_int (k-1) in
      [("iz"^sk,b+2784); ("ip"^sk1,b+2736); ("iza"^sk,b+2832);
       ("izb"^sk,b+2880); ("ax"^sk,b+1632+96*k); ("ay"^sk,b+1680+96*k)] in
    List.concat (map blk [7;6;5;4;3;2;1]) @
    [("iza0",b+2832); ("izb0",b+2880); ("ax0",b+1632); ("ay0",b+1680)] in
  ARM_STEPS_TAC execth (1--3) THEN jdouble 4 THEN
  DMUL_ABBREV_READS_TAC 4 ["dqx";"dqy";"dqz"] [b+144;b+192;b+240] THEN
  EVERY (map (fun k ->
    let sk = string_of_int k in
    ARM_STEPS_TAC execth ((5*k)--(5*k+3)) THEN jadd (5*k+4) THEN
    DMUL_ABBREV_READS_TAC (5*k+4) ["jx"^sk;"jy"^sk;"jz"^sk]
      [b+480+144*k;b+528+144*k;b+576+144*k]) (1--7)) THEN
  EVERY (map (fun j ->
    let nm = "pz"^string_of_int j in
    ARM_STEPS_TAC execth ((40+5*j)--(43+5*j)) THEN mul (44+5*j) THEN
    DMUL_ABBREV_READS_TAC (44+5*j) [nm] [b+2400+48*j] THEN
    rep.dmr_mul_result_tac nm) (0--6)) THEN
  ARM_STEPS_TAC execth (75--77) THEN inv 78 THEN
  DMUL_ABBREV_READS_TAC 78 ["ip7"] [b+2736] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `ip7:num`)) THEN
  EVERY (map2 (fun i (nm,off) ->
    ARM_STEPS_TAC execth ((79+5*i)--(82+5*i)) THEN mul (83+5*i) THEN
    DMUL_ABBREV_READS_TAC (83+5*i) [nm] [off] THEN
    rep.dmr_mul_result_tac nm) (0--45) affine);;

let DMUL_PTABLE_MS_SIM_TAC code =
  let execth = code.dac_exec in
  let jdouble = DMUL_JDOUBLE_MS_TAC code and jadd = DMUL_JADD_MS_TAC code
  and mul = DMUL_MUL_MS_TAC code and inv = DMUL_INV_MS_TAC code in
  ARM_STEPS_TAC execth (1--3) THEN jdouble 4 THEN
  EVERY (map (fun k ->
    ARM_STEPS_TAC execth ((5*k)--(5*k+3)) THEN jadd (5*k+4)) (1--7)) THEN
  EVERY (map (fun j ->
    ARM_STEPS_TAC execth ((40+5*j)--(43+5*j)) THEN mul (44+5*j)) (0--6)) THEN
  ARM_STEPS_TAC execth (75--77) THEN inv 78 THEN
  EVERY (map (fun i ->
    ARM_STEPS_TAC execth ((79+5*i)--(82+5*i)) THEN mul (83+5*i)) (0--45));;

let DMUL_PTABLE_FINAL_TAC code =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q:(int#int)option` THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[ARITH_RULE `96 * 8 = 768`]
   (SPECL [dmul_inst code `word_add stackpointer (word(dmul_b + 1632)):int64`;
           `8`] code.dac_rep.dmr_tabok_memory)) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCARD_ASSUMPTIONS_TAC
   (fun th -> exists (fun v -> type_of v = `:armstate`) (frees(concl th)));;

let DMUL_PTABLE_CORRECT_PROVE code =
  time prove
   (dmul_inst code
     `!x y z pc (tables:num) stackpointer.
       aligned 16 stackpointer /\
       nonoverlapping (stackpointer,dmul_b + 3856) (word pc,dmul_size)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                 read PC s = word(pc + 0x160 + dmul_d) /\
                 read SP s = word_add stackpointer (word dmul_b) /\
                 bignum_triple_from_memory
                   (word_add stackpointer (word(dmul_b + 480)),6) s = (x,y,z))
            (\s. read PC s = word(pc + 0x538 + dmul_d) /\
                 !Q. Q IN group_carrier p384_group /\
                     ~(Q = group_id p384_group) /\ rep Q (x,y,z)
                     ==> tabok Q 8
                          (read (memory :> bytes(word_add stackpointer
                                     (word(dmul_b + 1632)),768)) s))
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
             MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 2928)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory;
                PAIR_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    DMUL_PTABLE_SIM_TAC code THEN DMUL_PTABLE_FINAL_TAC code THEN
    code.dac_rep.dmr_ptable_math_tac);;

let DMUL_PTABLE_MEMSAFE_PROVE code =
  time prove
   (dmul_inst code
     `!pc (tables:num) stackpointer e.
       aligned 16 stackpointer /\
       nonoverlapping (stackpointer,dmul_b + 3856) (word pc,dmul_size)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                 read PC s = word(pc + 0x160 + dmul_d) /\
                 read SP s = word_add stackpointer (word dmul_b) /\
                 read events s = e)
            (\s. read PC s = word(pc + 0x538 + dmul_d) /\
                 exists e2.
                   read events s = APPEND e2 e /\
                   memaccess_inbounds e2 [stackpointer,dmul_b + 2928]
                                         [stackpointer,dmul_b + 2928])
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
             MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 2928)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    DMUL_PTABLE_MS_SIM_TAC code THEN DMUL_MS_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main body, from pc + 0x14 (after the push of the callee-saved         *)
(* registers and the stack allocation) to pc + 0x5e4 in the plain codes.     *)
(* It tests z, and if z = 0 uses G with scalar 0 in place of the point (the  *)
(* first entry of the static table, with z coordinate dmr_one); then it      *)
(* recodes the scalars, builds the table, runs the main loop and copies the  *)
(* accumulator to the output. The tactics take the local lemmas as a triple  *)
(* (recoding, table construction, main loop).                                *)
(* ------------------------------------------------------------------------- *)

let DMUL_LOCAL_RECODE_TAC code th wtm ktm =
  DMUL_LOCAL_SIM_TAC (code.dac_exec,REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] th)
   [`read X0 s`; `read X1 s`; wtm; ktm; `pc:num`; `tables:num`;
    `read X30 s`];;

let DMUL_LOCAL_RECODE_MS_TAC code th wtm ktm =
  DMUL_LOCAL_MS_SIM_TAC
   (code.dac_exec,REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] th)
   [`read X0 s`; `read X1 s`; wtm; ktm; `pc:num`; `tables:num`;
    `read X30 s`; `read events s`];;

(* The bounds of the scalars n and m. *)

let DMUL_SCALAR_BOUNDS_TAC =
  BIGNUM_TERMRANGE_TAC `6` `n:num` THEN BIGNUM_TERMRANGE_TAC `6` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 384 /\ m < 2 EXP 384` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `384 = 64 * 6`]; ALL_TAC];;

(* The setup up to the test of z (state 20); then tac0 if z = 0, else tac1. *)

let DMUL_ZTEST_TAC code (tac0:tactic) (tac1:tactic) =
  let pat = `read ZF s20 <=> a` in
  ARM_STEPS_TAC code.dac_exec (1--3) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC code.dac_exec (4--20) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] pat) o concl)) THEN
  REWRITE_TAC[WORD_SUB_0; DMUL_OR6_EQ_0;
              ASSUME
               `bignum_of_wordlist [z_0; z_1; z_2; z_3; z_4; z_5] = z`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = 0` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV(REWRITE_CONV[th])) o
      check (can (term_match [] pat) o concl)) THEN
    ASSUME_TAC th) THENL [tac0; tac1];;

(* The scalars, stored with a zero top word, and their recoding, with the    *)
(* simulation recode of the recoding calls and the scalar nq of the point.   *)

let DMUL_SCALARS_TAC code recode nq =
  let execth = code.dac_exec and d = code.dac_shift in
  let rd off n =
    vsubst [mk_small_numeral(code.dac_frame + off),`off:num`;
            dmul_state(n + d),`s:armstate`]
     `read (memory :> bytes(word_add stackpointer (word off),8 * 7)) s` in
  ARM_STEPS_TAC execth (21--(79+d)) THEN
  SUBGOAL_THEN (mk_eq(rd 2928 79,nq)) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_WORDLIST7_0] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  recode `5` nq (80+d) THEN
  ARM_STEPS_TAC execth ((81+d)--(84+d)) THEN
  SUBGOAL_THEN (mk_eq(rd 2992 84,`m:num`)) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_WORDLIST7_0];
    ALL_TAC] THEN
  recode `7` `m:num` (85+d);;

(* After the main loop (state n): copy the accumulator to the output. *)

let DMUL_OUTPUT_TAC code n =
  let b = code.dac_frame and s = dmul_state n in
  let fix = CONJ
   (WORD_RULE(dmul_inst code
     `word_add (word_add stackpointer (word dmul_b)) (word (8 * 6)):int64 =
      word_add stackpointer (word(dmul_b + 48))`))
   (WORD_RULE(dmul_inst code
     `word_add (word_add stackpointer (word dmul_b)) (word (16 * 6)):int64 =
      word_add stackpointer (word(dmul_b + 96))`)) in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[fix] o
    check (fun th -> is_forall(concl th) && free_in s (concl th))) THEN
  DMUL_ABBREV_ACC_TAC code n ["rx";"ry";"rz"] THEN
  BIGNUM_LDIGITIZE_TAC "rx_" (dmul_sp_read b s) THEN
  BIGNUM_LDIGITIZE_TAC "ry_" (dmul_sp_read (b + 48) s) THEN
  BIGNUM_LDIGITIZE_TAC "rz_" (dmul_sp_read (b + 96) s) THEN
  ARM_STEPS_TAC code.dac_exec ((n+1)--(n+18)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* The rest after the test of z, for z = 0 (zcase = true) or z <> 0. *)

let DMUL_MAIN_BRANCH_TAC code (recode_th,ptable_th,mainloop_th) zcase =
  let execth = code.dac_exec and rep = code.dac_rep
  and inst = dmul_inst code and b = code.dac_frame and d = code.dac_shift in
  let ptable_th' =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
     (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
       (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
         (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ] ptable_th))) in
  let nq = if zcase then `0` else `n:num` in
  let jx,jy,jz =
    if zcase then `gx:num`,`gy:num`,rep.dmr_one
    else `x:num`,`y:num`,`z:num` in
  let rd off = dmul_sp_read (b + off) (dmul_state(85 + d)) in
  let rtm =
    if zcase then `\Q:(int#int)option. Q = G_384`
    else inst `\Q:(int#int)option.
                 Q IN group_carrier p384_group /\ rep Q (x:num,y:num,z:num)` in
  let rlemma,rhyp =
    if zcase
    then rep.dmr_r_zero,
         list_mk_comb(rep.dmr_represents2,[`G_384`; `gx:num,gy:num`])
    else rep.dmr_r_nonzero,`~(z = 0)` in
  DMUL_SCALARS_TAC code (DMUL_LOCAL_RECODE_TAC code recode_th) nq THEN
  SUBGOAL_THEN
   (list_mk_conj [mk_eq(rd 480,jx); mk_eq(rd 528,jy); mk_eq(rd 576,jz)])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[rep.dmr_one_th];
    ALL_TAC] THEN
  DMUL_LOCAL_SIM_TAC (execth,ptable_th')
   [jx; jy; jz; `pc:num`; `tables:num`; `stackpointer:int64`] (86+d) THEN
  ABBREV_TAC(mk_eq(`atv:num`,
   vsubst [mk_small_numeral(b + 1632),`off:num`; dmul_state(86+d),`s:armstate`]
    `read (memory :> bytes(word_add stackpointer (word off),768)) s`)) THEN
  ARM_STEPS_TAC execth ((87+d)--(96+d)) THEN
  SUBGOAL_THEN
   (vsubst [mk_small_numeral b,`off:num`; dmul_state(96+d),`s:armstate`]
     `read (memory :> bytes(word_add stackpointer (word off),144)) s = 0`)
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `144 = 8 * 18`] THEN
    CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM
   ((fun th -> ASSUME_TAC(MATCH_MP rlemma (CONJ (ASSUME rhyp) th))) o
    check (fun th -> is_forall(concl th) && free_in `atv:num` (concl th))) THEN
  DMUL_LOCAL_SIM_TAC (execth,mainloop_th)
   [rtm; nq; `m:num`; inst `num_of_bytelist dmul_data`;
    `tables:num`; `pc:num`; `stackpointer:int64`] (97+d) THEN
  DMUL_OUTPUT_TAC code (97+d) THEN
  (if zcase then
     MATCH_MP_TAC rep.dmr_final_zero THEN CONJ_TAC THENL
      [REFL_TAC;
       FIRST_ASSUM(MATCH_ACCEPT_TAC o check (fun th ->
         is_forall(concl th) && free_in `rx:num` (concl th)))]
   else ALL_TAC);;

let DMUL_MS_MAIN_BRANCH_TAC code (recode_th,ptable_th,mainloop_th) zcase =
  let execth = code.dac_exec and d = code.dac_shift in
  let nq = if zcase then `0` else `n:num` in
  DMUL_SCALARS_TAC code (DMUL_LOCAL_RECODE_MS_TAC code recode_th) nq THEN
  DMUL_LOCAL_MS_SIM_TAC (execth,ptable_th)
   [`pc:num`; `tables:num`; `stackpointer:int64`; `read events s`] (86+d) THEN
  ARM_STEPS_TAC execth ((87+d)--(96+d)) THEN
  DMUL_LOCAL_MS_SIM_TAC (execth,mainloop_th)
   [nq; `m:num`; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read events s`] (97+d) THEN
  ARM_STEPS_TAC execth ((98+d)--(115+d)) THEN
  DMUL_MS_FINAL_TAC;;

(* The proofs of P384_..._CORRECT and P384_..._MEMSAFE. *)

let DMUL_CORRECT_TAC code ths =
  let rep = code.dac_rep in
  let gtable = DMUL_GTABLE_RULE rep code.dac_data in
  let gtabok = DMUL_GTABLE_TABOK_RULE rep gtable
  and gentry0 = DMUL_GTABLE_ENTRY0_RULE rep gtable in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `n:num`; `x:num`; `y:num`; `z:num`; `m:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              DMUL_BYTES_LOADED_RULE code.dac_data] THEN
  DMUL_SCALAR_BOUNDS_TAC THEN
  REWRITE_TAC[bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP gtabok) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP gentry0) THEN
  ABBREV_TAC `gx = read (memory :> bytes(word tables,8 * 6)) s0` THEN
  ABBREV_TAC
   `gy = read (memory :> bytes(word_add (word tables) (word 48),8 * 6))
         s0` THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes(point,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes(word_add point (word 48),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_add point (word 96),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gx_"
   `read (memory :> bytes(word tables,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gy_"
   `read (memory :> bytes(word_add (word tables) (word 48),8 * 6)) s0` THEN
  DMUL_ZTEST_TAC code
   (DMUL_MAIN_BRANCH_TAC code ths true) (DMUL_MAIN_BRANCH_TAC code ths false);;

let DMUL_MEMSAFE_TAC code ths =
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              DMUL_BYTES_LOADED_RULE code.dac_data] THEN
  GHOST_INTRO_TAC `n:num` `bignum_from_memory (scalar,6)` THEN
  GHOST_INTRO_TAC `m:num` `bignum_from_memory (bscalar,6)` THEN
  GHOST_INTRO_TAC `z:num`
   `bignum_from_memory (word_add point (word 96),6)` THEN
  DMUL_SCALAR_BOUNDS_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_add point (word 96),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 6)) s0` THEN
  DMUL_ZTEST_TAC code
   (DMUL_MS_MAIN_BRANCH_TAC code ths true)
   (DMUL_MS_MAIN_BRANCH_TAC code ths false);;

(* ------------------------------------------------------------------------- *)
(* The proofs of P384_..._SUBROUTINE_CORRECT from P384_..._CORRECT and of    *)
(* P384_..._SUBROUTINE_SAFE from P384_..._MEMSAFE. The code saves X19-X25    *)
(* and X30 and uses dac_frame + 3920 bytes of stack. For the safety theorem  *)
(* the wrapper is done by hand, since the event trace of the code depends on *)
(* the scalars.                                                              *)
(* ------------------------------------------------------------------------- *)

let DMUL_SUBROUTINE_CORRECT_TAC code th =
  let ths = [DMUL_BYTES_LOADED_RULE code.dac_data; fst code.dac_exec] in
  REWRITE_TAC ths THEN
  ARM_ADD_RETURN_STACK_TAC code.dac_exec (REWRITE_RULE ths th)
   `[X19; X20; X21; X22; X23; X24; X25; X30]` (code.dac_frame + 3920);;

let DMUL_SUBROUTINE_SAFE_TAC code th =
  let execth = code.dac_exec in
  let ths = [DMUL_BYTES_LOADED_RULE code.dac_data; fst execth] in
  let th' = REWRITE_RULE ths th in
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS] in
  REWRITE_TAC ths THEN REWRITE_TAC abi THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC (code.dac_frame + 3920) THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; PAIRWISE; ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC execth (1--5) THEN
  FIRST_ASSUM(fun ev ->
    if can (term_match [`s5:armstate`] `read events s5 = e:(uarch_event)list`)
           (concl ev)
    then MP_TAC(SPECL [rand(concl ev); `res:int64`; `scalar:int64`;
                       `point:int64`; `bscalar:int64`; `tables:num`;
                       `pc:num`; `stackpointer:int64`] th')
    else NO_TAC) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  ASM_REWRITE_TAC[] THEN
  TRY(ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ALIGNED_WORD_TAC THEN
    TRY DISJ2_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC]) THEN
  REWRITE_TAC abi THEN
  ARM_BIGSTEP_TAC execth "s6" THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ARM_STEPS_TAC execth (7--12) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DMUL_DISCHARGE_MEMSAFE_TAC;;
