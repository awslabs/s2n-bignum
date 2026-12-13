(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof material shared by the P-384 double scalar multiplications          *)
(* p384_{j,montj}scalarmuldouble_VARIABLE_TIME{_alt,} on ARM and x86.        *)
(* Architecture-independent: load it after arm/proofs/base.ml or             *)
(* x86/proofs/base.ml and the architecture's consttime.ml. It has three      *)
(* parts:                                                                    *)
(*                                                                           *)
(* 1. Generic, used by all eight proofs: the wNAF recoding (with WNAF_VALUE, *)
(*    the value of the digits), the digit and table arrays in memory, word   *)
(*    lemmas, the memory-safety tactics, group, field and batch-inversion    *)
(*    lemmas with the tactics that apply them, and the 32 odd multiples of G *)
(*    of the static table.                                                   *)
(* 2. The plain representation (represents_plain_p384), used by the four     *)
(*    p384_jscalarmuldouble proofs.                                          *)
(* 3. The Montgomery representation (represents_p384), used by the four      *)
(*    p384_montjscalarmuldouble proofs.                                      *)
(*                                                                           *)
(* Each representation is summarized by a record of type dmul_representation *)
(* (dmul_plain_representation, dmul_mont_representation) holding what the    *)
(* code-dependent parts of the proofs use.                                   *)
(* ========================================================================= *)

needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;
needs "Library/isum.ml";;
needs "common/consttime.ml";;
needs "common/p384_signed_comb.ml";;

(* ========================================================================= *)
(* Part 1: generic material, used by all eight double scalar multiplications *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Width-w NAF (wNAF) recoding of a scalar k < 2^384 into the 385 digits     *)
(* d_0, ..., d_384, as computed by the recoding subroutines (w = 5 and       *)
(* w = 7). The window win_j, the digit d_j and the Horner partial sums of    *)
(* the digits from position j upwards. With R_j = win_j + 2^w * (k DIV       *)
(* 2^(j+w)) we have R_0 = k and R_j = 2 * R_(j+1) + d_j, and R_385 = 0 when  *)
(* k < 2^384.                                                                *)
(* ------------------------------------------------------------------------- *)

let wnaf_win = define
 `(wnaf_win w k 0 = k MOD 2 EXP w) /\
  (wnaf_win w k (SUC j) =
     (if ODD(wnaf_win w k j)
      then (if 2 EXP (w - 1) <= wnaf_win w k j then 2 EXP (w - 1) else 0)
      else wnaf_win w k j DIV 2) +
     2 EXP (w - 1) * ((k DIV 2 EXP (j + w)) MOD 2))`;;

let wnaf_digit = new_definition
 `wnaf_digit w k j =
    if ODD(wnaf_win w k j)
    then (if 2 EXP (w - 1) <= wnaf_win w k j
          then &(wnaf_win w k j) - &2 pow w
          else &(wnaf_win w k j))
    else &0:int`;;

let wnaf_top = new_definition
 `wnaf_top w k j = isum (j..384) (\i. wnaf_digit w k i * &2 pow (i - j))`;;

(* Small arithmetic helpers. *)

let WNAF_EXP_SPLIT = prove
 (`!w. 2 <= w
       ==> 2 EXP w = 4 * 2 EXP (w - 2) /\ 2 EXP (w - 1) = 2 * 2 EXP (w - 2)`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `v:num` SUBST1_TAC o
    REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[ARITH_RULE `(2 + v) - 2 = v /\ (2 + v) - 1 = v + 1`] THEN
  REWRITE_TAC[EXP_ADD] THEN ARITH_TAC);;

let WNAF_BIT_CASES = prove
 (`!n. n MOD 2 = 0 \/ n MOD 2 = 1`,
  GEN_TAC THEN MP_TAC(SPECL [`n:num`; `2`] MOD_LT_EQ) THEN ARITH_TAC);;

let WNAF_ODD_NE_DOUBLE = prove
 (`!v x. ODD v ==> ~(v = 2 * x)`,
  REWRITE_TAC[GSYM NOT_EVEN; EVEN_EXISTS] THEN MESON_TAC[]);;

let WNAF_DIV_STEP = prove
 (`!k j w. k DIV 2 EXP ((j + 1) + w) = (k DIV 2 EXP (j + w)) DIV 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DIV_DIV] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `(j + 1) + w = SUC(j + w)`; EXP] THEN ARITH_TAC);;

(* If v is a "negative digit" window then rounding v + 2^b * c up to the     *)
(* next multiple of 2^b keeps the bound 2^a * (...) <= 2^n.                  *)

let WNAF_ROUNDUP = prove
 (`!a b c v n.
        2 EXP (b - 1) < v /\ v < 2 EXP b /\
        2 EXP a * (v + 2 EXP b * c) <= 2 EXP n
        ==> 2 EXP a * 2 EXP b * (c + 1) <= 2 EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a + b <= n` MP_TAC THENL
   [SUBGOAL_THEN `2 EXP (a + (b - 1)) < 2 EXP n /\ 2 EXP (b - 1) < 2 EXP b`
    MP_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      REWRITE_TAC[EXP_ADD] THEN MATCH_MP_TAC LTE_TRANS THEN
      EXISTS_TAC `2 EXP a * (v + 2 EXP b * c)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LTE_TRANS THEN
      EXISTS_TAC `2 EXP a * v` THEN
      ASM_REWRITE_TAC[LT_MULT_LCANCEL; LE_MULT_LCANCEL; EXP_EQ_0;
                      ARITH_EQ] THEN
      ARITH_TAC;
      REWRITE_TAC[LT_EXP] THEN ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      REWRITE_RULE[LE_EXISTS]) THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[EXP_ADD; GSYM MULT_ASSOC; LE_MULT_LCANCEL; EXP_EQ_0;
                ARITH_EQ] THEN
    DISCH_TAC THEN REWRITE_TAC[ARITH_RULE `c + 1 <= d <=> c < d`] THEN
    SUBGOAL_THEN `2 EXP b * c < 2 EXP b * 2 EXP d` MP_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[LT_MULT_LCANCEL; EXP_EQ_0; ARITH_EQ]]]);;

(* Windows and digits. *)

let WNAF_WIN_BOUND = prove
 (`!w k j. 2 <= w ==> wnaf_win w k j <= 2 EXP w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP WNAF_EXP_SPLIT) THEN
  SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THEN REWRITE_TAC[wnaf_win] THENL
   [REWRITE_TAC[LE_LT; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`wnaf_win w k j`,`v:num`) THEN GEN_TAC THEN
  MP_TAC(SPEC `k DIV 2 EXP (j + w)` WNAF_BIT_CASES) THEN
  SPEC_TAC(`(k DIV 2 EXP (j + w)) MOD 2`,`b:num`) THEN
  SPEC_TAC(`2 EXP (w - 2)`,`q:num`) THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ARITH_TAC);;

let WNAF_WIN_ODD_LT = prove
 (`!w k j. 2 <= w /\ ODD(wnaf_win w k j) ==> wnaf_win w k j < 2 EXP w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LT_LE] THEN
  ASM_SIMP_TAC[WNAF_WIN_BOUND] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT1(MATCH_MP WNAF_EXP_SPLIT th)]) THEN
  ASM_MESON_TAC[WNAF_ODD_NE_DOUBLE; ARITH_RULE `4 * x = 2 * (2 * x)`]);;

let WNAF_DIGIT_CASES = prove
 (`!w k j.
        2 <= w
        ==> wnaf_digit w k j = &0 \/
            ?i. i < 2 EXP (w - 2) /\
                (wnaf_digit w k j = &(2 * i + 1) \/
                 wnaf_digit w k j = --(&(2 * i + 1)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] WNAF_WIN_BOUND) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[th] THEN
    STRIP_ASSUME_TAC(MATCH_MP WNAF_EXP_SPLIT th)) THEN
  ASM_REWRITE_TAC[wnaf_digit; INT_OF_NUM_POW] THEN
  SPEC_TAC(`wnaf_win w k j`,`v:num`) THEN
  SPEC_TAC(`2 EXP (w - 2)`,`q:num`) THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    REWRITE_RULE[ODD_EXISTS]) THEN
  DISCH_TAC THEN COND_CASES_TAC THEN DISJ2_TAC THENL
   [EXISTS_TAC `2 * q - m - 1` THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; DISJ2_TAC] THEN
    REWRITE_TAC[INT_ARITH `a - b:int = --c <=> a + c = b`] THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    EXISTS_TAC `m:num` THEN REWRITE_TAC[ADD1] THEN ASM_ARITH_TAC]);;

let WNAF_DIGIT_BOUND = prove
 (`!w k j. 2 <= w ==> abs(wnaf_digit w k j) < &2 pow (w - 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] WNAF_DIGIT_CASES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WNAF_EXP_SPLIT) THEN
  MP_TAC(SPECL [`2`; `w - 2`] EXP_EQ_0) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_POW] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_ABS_NUM; INT_ABS_NEG; INT_OF_NUM_LT] THEN
  ASM_ARITH_TAC);;

(* The remainders R_j = win_j + 2^w * (k DIV 2^(j+w)). *)

let WNAF_REM_0 = prove
 (`!w k. wnaf_win w k 0 + 2 EXP w * k DIV 2 EXP (0 + w) = k`,
  REWRITE_TAC[wnaf_win; ADD_CLAUSES] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[DIVISION_SIMP]);;

let WNAF_REM_STEP = prove
 (`!w k j.
        2 <= w
        ==> &(wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w)):int =
            &2 * &(wnaf_win w k (j + 1) +
                   2 EXP w * k DIV 2 EXP ((j + 1) + w)) +
            wnaf_digit w k j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WNAF_EXP_SPLIT) THEN
  REWRITE_TAC[WNAF_DIV_STEP] THEN
  REWRITE_TAC[GSYM ADD1; wnaf_win; wnaf_digit; INT_OF_NUM_POW] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k DIV 2 EXP (j + w)`; `2`] (CONJUNCT2 DIVISION_SIMP)) THEN
  SPEC_TAC(`k DIV 2 EXP (j + w)`,`c:num`) THEN
  SPEC_TAC(`wnaf_win w k j`,`v:num`) THEN
  SPEC_TAC(`2 EXP (w - 2)`,`q:num`) THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`c DIV 2`,`e:num`) THEN SPEC_TAC(`c MOD 2`,`b:num`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_CASES_TAC `ODD v` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    INT_ARITH_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
      REWRITE_RULE[NOT_ODD; EVEN_EXISTS]) THEN
    REWRITE_TAC[ARITH_RULE `(2 * m) DIV 2 = m`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC]);;

(* 2^j * R_j <= 2^n for every j when k < 2^n: a zero or positive digit at    *)
(* least halves R_j; for a negative digit R_j MOD 2^w = win_j > 2^(w-1),     *)
(* which forces j + w <= n, so rounding up to a multiple of 2^w is safe.     *)

let WNAF_REM_BOUND = prove
 (`!w k n j.
        2 <= w /\ k < 2 EXP n
        ==> 2 EXP j * (wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w))
            <= 2 EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`j:num`,`j:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[WNAF_REM_0; EXP; MULT_CLAUSES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ADD1] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] WNAF_REM_STEP) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] WNAF_WIN_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`wnaf_win w k (j + 1) + 2 EXP w * k DIV 2 EXP ((j + 1) + w)`,
           `r:num`) THEN
  UNDISCH_TAC
   `2 EXP j * (wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w)) <= 2 EXP n` THEN
  REWRITE_TAC[wnaf_digit] THEN
  SPEC_TAC(`k DIV 2 EXP (j + w)`,`c:num`) THEN
  SPEC_TAC(`wnaf_win w k j`,`v:num`) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_OF_NUM_POW; EXP_ADD; EXP_1; GSYM MULT_ASSOC] THEN
  REPEAT DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `ODD v` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `2 EXP (w - 1) <= v` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `2 * r = 2 EXP w * (c + 1)` SUBST1_TAC THENL
       [POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC;
        MATCH_MP_TAC WNAF_ROUNDUP THEN EXISTS_TAC `v:num` THEN
        ASM_REWRITE_TAC[LT_LE] THEN
        MP_TAC(MATCH_MP WNAF_EXP_SPLIT (ASSUME `2 <= w`)) THEN
        ASM_MESON_TAC[WNAF_ODD_NE_DOUBLE; ARITH_RULE `4 * x = 2 * (2 * x)`]];
      DISCH_TAC THEN
      SUBGOAL_THEN `2 * r = 2 EXP w * c` SUBST1_TAC THENL
       [POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC;
        MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `2 EXP j * (v + 2 EXP w * c)` THEN
        ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC]];
    DISCH_TAC THEN
    SUBGOAL_THEN `2 * r = v + 2 EXP w * c` SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[]]]);;

let WNAF_REM_ZERO = prove
 (`!w k n j.
        2 <= w /\ k < 2 EXP n /\ n < j
        ==> wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w) = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `n:num`; `j:num`] WNAF_REM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w)`,`r:num`) THEN
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[NOT_LE] THEN MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `2 EXP j` THEN ASM_REWRITE_TAC[LT_EXP] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x = x * 1`] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

(* The value of the recoding, for any number n + 1 of digits, and the        *)
(* headline fact for the 385 digits of a 384-bit scalar.                     *)

let WNAF_VALUE_GEN = prove
 (`!w k n.
        2 <= w /\ k < 2 EXP n
        ==> isum (0..n) (\j. wnaf_digit w k j * &2 pow j) = &k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. &k = isum (0..m) (\j. wnaf_digit w k j * &2 pow j) +
             &2 pow (m + 1) *
             &(wnaf_win w k (m + 1) + 2 EXP w * k DIV 2 EXP ((m + 1) + w))`
   (MP_TAC o SPEC `n:num`)
  THENL
   [INDUCT_TAC THENL
     [MP_TAC(SPECL [`w:num`; `k:num`] WNAF_REM_0) THEN
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      MP_TAC(SPECL [`w:num`; `k:num`; `0`] WNAF_REM_STEP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ISUM_CLAUSES_NUMSEG] THEN
      CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
      REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0; ADD1] THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      MP_TAC(SPECL [`w:num`; `k:num`; `m + 1`] WNAF_REM_STEP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_POW_ADD; INT_POW_1] THEN INT_ARITH_TAC];
    ASM_SIMP_TAC[WNAF_REM_ZERO; ARITH_RULE `n < n + 1`] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let WNAF_VALUE = prove
 (`!w k. 2 <= w /\ k < 2 EXP 384
         ==> isum (0..384) (\j. wnaf_digit w k j * &2 pow j) = &k`,
  REWRITE_TAC[WNAF_VALUE_GEN]);;

(* The Horner partial sums used by the main loop (j = 384 down to 0), first  *)
(* for any top position n and then for wnaf_top (n = 384).                   *)

let WNAF_TOP_GEN_TRIV = prove
 (`!w k n j.
        n < j ==> isum (j..n) (\i. wnaf_digit w k i * &2 pow (i - j)) = &0`,
  SIMP_TAC[ISUM_TRIV_NUMSEG]);;

let WNAF_TOP_GEN_STEP = prove
 (`!w k n j.
        j <= n
        ==> isum (j..n) (\i. wnaf_digit w k i * &2 pow (i - j)) =
            &2 * isum (j + 1..n)
                      (\i. wnaf_digit w k i * &2 pow (i - (j + 1))) +
            wnaf_digit w k j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_RID; GSYM ISUM_LMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [INT_ADD_SYM] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `i - j = SUC(i - (j + 1))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW] THEN INT_ARITH_TAC]);;

let WNAF_TOP_GEN_0 = prove
 (`!w k n.
        2 <= w /\ k < 2 EXP n
        ==> isum (0..n) (\i. wnaf_digit w k i * &2 pow (i - 0)) = &k`,
  REWRITE_TAC[SUB_0; WNAF_VALUE_GEN]);;

let WNAF_TOP_385 = prove
 (`!w k. wnaf_top w k 385 = &0`,
  REWRITE_TAC[wnaf_top] THEN SIMP_TAC[WNAF_TOP_GEN_TRIV; ARITH]);;

let WNAF_TOP_STEP = prove
 (`!w k j. j <= 384
           ==> wnaf_top w k j = &2 * wnaf_top w k (j + 1) + wnaf_digit w k j`,
  REWRITE_TAC[wnaf_top; WNAF_TOP_GEN_STEP]);;

let WNAF_TOP_0 = prove
 (`!w k. 2 <= w /\ k < 2 EXP 384 ==> wnaf_top w k 0 = &k`,
  REWRITE_TAC[wnaf_top; WNAF_TOP_GEN_0]);;

(* ------------------------------------------------------------------------- *)
(* The digit arrays (one byte per digit) and the tables of odd multiples     *)
(* (entry i: the affine x and y coordinates, 6 words each, at offset 96 * i) *)
(* in memory.                                                                *)
(* ------------------------------------------------------------------------- *)

let wnaf_bytes = define
 `(wnaf_bytes w k 0 = 0) /\
  (wnaf_bytes w k (SUC j) =
     wnaf_bytes w k j +
     2 EXP (8 * j) * val(word_zx(iword(wnaf_digit w k j):int64):byte))`;;

let WNAF_BYTES_BOUND = prove
 (`!w k n. wnaf_bytes w k n < 2 EXP (8 * n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[wnaf_bytes] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC n = 8 * n + 8`; EXP_ADD] THEN
  MP_TAC(ISPEC `word_zx(iword(wnaf_digit w k n):int64):byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  TRANS_TAC LTE_TRANS
   `2 EXP (8 * n) *
    (val(word_zx(iword(wnaf_digit w k n):int64):byte) + 1)` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let WNAF_BYTES_DIGIT = prove
 (`!w k n j.
        j < n
        ==> (wnaf_bytes w k n DIV 2 EXP (8 * j)) MOD 256 =
            val(word_zx(iword(wnaf_digit w k j):int64):byte)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[wnaf_bytes] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `n:num`] WNAF_BYTES_BOUND) THEN
  MP_TAC(ISPEC `word_zx(iword(wnaf_digit w k n):int64):byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ONCE_REWRITE_TAC[ARITH_RULE `a + e * b:num = b * e + a`] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    ASM_SIMP_TAC[DIV_LT; ADD_CLAUSES; MOD_LT];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP th (ASSUME `j < n`))]) THEN
    SUBGOAL_THEN
     `2 EXP (8 * n) = 2 EXP (8 * j) * 256 * 2 EXP (8 * (n - j - 1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 8`); GSYM EXP_ADD] THEN
      AP_TERM_TAC THEN UNDISCH_TAC `j < n` THEN ARITH_TAC;
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[ARITH_RULE
     `a + (e * f * g) * b:num = ((f * g) * b) * e + a`] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `((f * g) * b) + c:num = (g * b) * f + c`] THEN
    REWRITE_TAC[MOD_MULT_ADD]]);;

let DMUL_READ_WNAF_BYTE = prove
 (`!a w k n j s.
        read (memory :> bytes(a,n)) s = wnaf_bytes w k n /\ j < n
        ==> read (memory :> bytes8 (word_add a (word j))) s =
            word_zx(iword(wnaf_digit w k j):int64)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP WNAF_BYTES_DIGIT th)]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_BYTES_DIV; ARITH_RULE `256 = 2 EXP (8 * 1)`] THEN
  REWRITE_TAC[READ_BYTES_MOD] THEN
  AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN ASM_ARITH_TAC);;

let DMUL_READ_TABLE_ENTRY = prove
 (`!a n v i s.
        read (memory :> bytes(a,n)) s = v /\ 96 * i + 96 <= n
        ==> bignum_from_memory (word_add a (word(96 * i)),6) s =
            (v DIV 2 EXP (768 * i)) MOD 2 EXP 384 /\
            bignum_from_memory (word_add a (word(96 * i + 48)),6) s =
            (v DIV 2 EXP (768 * i + 384)) MOD 2 EXP 384`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `768 * i + 384 = 8 * (96 * i + 48)`] THEN
  REWRITE_TAC[ARITH_RULE `768 * i = 8 * (96 * i)`;
              ARITH_RULE `384 = 8 * 48`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONJ_TAC THEN AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN ASM_ARITH_TAC);;

(* DMUL_BYTES_LOADED_RULE data_th, for the definition |- DATA = [...] of a   *)
(* byte-list constant, gives |- bytes_loaded s tab DATA <=>                  *)
(* read (memory :> bytes(tab,n)) s = num_of_bytelist DATA with n its length. *)

let DMUL_BYTES_LOADED_RULE data_th =
  let data_tm = lhs(concl data_th) in
  let len_th = CONV_RULE (RAND_CONV LENGTH_CONV)
                 (AP_TERM `LENGTH:byte list->num` data_th) in
  prove
   (vsubst [data_tm,`d:byte list`; rand(concl len_th),`n:num`]
     `bytes_loaded s tab d <=>
      read (memory :> bytes(tab,n)) s = num_of_bytelist d`,
    REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES; len_th]);;

(* Reading a table of 64-bit words in memory by lookup: after                *)
(* DMUL_FILL_READ_TABLE_TAC, with the conjunction of the                     *)
(* read (memory :> bytes64 a) s = w facts as last assumption, DMUL_READ_CONV *)
(* rewrites each such read.                                                  *)

let dmul_read_tbl : (string, thm) Hashtbl.t = Hashtbl.create 1000;;

let dmul_is_read64 tm =
  match tm with
    Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                   Comb(Const("bytes64",_),_))),_) -> true
  | _ -> false;;

let DMUL_READ_CONV tm =
  if dmul_is_read64 tm then
    try Hashtbl.find dmul_read_tbl (string_of_term tm)
    with Not_found -> failwith "DMUL_READ_CONV: not found"
  else failwith "DMUL_READ_CONV";;

let DMUL_FILL_READ_TABLE_TAC (asl,w) =
  Hashtbl.clear dmul_read_tbl;
  List.iter
   (fun c -> Hashtbl.replace dmul_read_tbl (string_of_term(lhs(concl c))) c)
   (CONJUNCTS(snd(hd asl)));
  ALL_TAC (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Word lemmas for the recoding, the checked addition and the main loop.     *)
(* ------------------------------------------------------------------------- *)

let DMUL_WORD_SUB_LE = prove
 (`!x y. y <= x ==> word_sub (word x) (word y):N word = word(x - y)`,
  SIMP_TAC[WORD_SUB]);;

let DMUL_READ_MEMORY_BYTES_STEP = prove
 (`!a i s. read (memory :> bytes(a,i+1)) s =
           read (memory :> bytes(a,i)) s +
           2 EXP (8 * i) *
           val(read (memory :> bytes8 (word_add a (word i))) s)`,
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE]);;

let DMUL_WORD_USHR_WORD_SMALL = prove
 (`!n k. n < 2 EXP 64 ==> word_ushr (word n:int64) k = word(n DIV 2 EXP k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN ASM_SIMP_TAC[MOD_LT] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  TRANS_TAC LET_TRANS `n:num` THEN ASM_REWRITE_TAC[DIV_LE]);;

let DMUL_WORD_SHL_WORD_SMALL = prove
 (`!n k. n < 2 EXP 64 ==> word_shl (word n:int64) k = word(2 EXP k * n)`,
  SIMP_TAC[word_shl; VAL_WORD; DIMINDEX_64; MOD_LT; MULT_SYM]);;

let DMUL_VAL_WORD_AND_1 = prove
 (`!x. val (word_and (word x) (word 1):int64) = 0 <=> ~ODD x`,
  GEN_TAC THEN REWRITE_TAC[WORD_AND_1; BIT_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0; VAL_WORD_1; ARITH_EQ]);;

let DMUL_WORD_AND_POW2_WIN = prove
 (`!w x. 1 <= w /\ w <= 64 /\ x < 2 EXP w
         ==> word_and (word x) (word (2 EXP (w - 1))):int64 =
             word(if 2 EXP (w - 1) <= x then 2 EXP (w - 1) else 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_AND_POW2; BIT_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= w /\ w <= 64 ==> w - 1 < 64`] THEN
  SUBGOAL_THEN `x DIV 2 EXP (w - 1) = if 2 EXP (w - 1) <= x then 1 else 0`
  SUBST1_TAC THENL
   [COND_CASES_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `x - 2 EXP (w - 1)` THEN
      SUBGOAL_THEN `2 EXP w = 2 * 2 EXP (w - 1)` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC];
    COND_CASES_TAC THEN REWRITE_TAC[BITVAL_CLAUSES; ARITH; MULT_CLAUSES]]);;

let DMUL_ODD_BIGDIGIT = prove
 (`!k j. ODD(bigdigit k (j DIV 64) DIV 2 EXP (j MOD 64)) <=>
         ODD(k DIV 2 EXP j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bigdigit] THEN
  MP_TAC(SPECL [`j:num`; `64`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
  SUBGOAL_THEN `2 EXP 64 = 2 EXP (j MOD 64) * 2 EXP (64 - j MOD 64)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD] THEN
  REWRITE_TAC[ODD_MOD_POW2; DIV_DIV; GSYM EXP_ADD] THEN
  ASM_SIMP_TAC[ARITH_RULE `r < 64 ==> ~(64 - r = 0)`] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let DMUL_ZF_385 = prove
 (`!i. i < 385
       ==> (val (word_add (word i) (word 18446744073709551232):int64) = 0 <=>
            i + 1 = 385)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < 385 ==> i < 18446744073709551616`] THEN
  ASM_CASES_TAC `i = 384` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `i < 385 /\ ~(i = 384)
    ==> i + 18446744073709551232 < 18446744073709551616`] THEN
  ASM_ARITH_TAC);;

let DMUL_SX_ZX_IWORD = prove
 (`!d. abs d < &128 ==> word_sx(word_zx(iword d:int64):byte):int64 = iword d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `word_zx(iword d:int64):byte = iword d` SUBST1_TAC THENL
   [REWRITE_TAC[word_zx; WORD_IWORD; IWORD_EQ; DIMINDEX_8] THEN
    MP_TAC(ISPEC `d:int` (INST_TYPE [`:64`,`:N`] VAL_IWORD_CONG)) THEN
    REWRITE_TAC[DIMINDEX_64] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(m:int) divides n ==> (a == b) (mod n) ==> (a == b) (mod m)`) THEN
    REWRITE_TAC[GSYM(NUM_REDUCE_CONV `8 + 56`); INT_POW_ADD] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

let DMUL_IWORD_EQ_0 = prove
 (`!d. abs d < &128 ==> (val(iword d:int64) = 0 <=> d = &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; GSYM IVAL_EQ_0] THEN
  MATCH_MP_TAC(INT_ARITH `x:int = d ==> (x = &0 <=> d = &0)`) THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

(* The signed odd digit passed to the checked addition, as a word. *)

let DMUL_IWORD_SIGNED_ODD = prove
 (`!d idx. d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))
           ==> iword d:int64 =
               if d < &0 then word_neg(word(2 * idx + 1))
               else word(2 * idx + 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; INT_ARITH `~(&n:int < &0)`;
              ARITH_RULE `0 < 2 * i + 1`] THEN
  REWRITE_TAC[IWORD_INT_NEG; GSYM WORD_IWORD]);;

let DMUL_XOR6_EQ_0 = prove
 (`!a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5:int64.
    val(word_or (word_or (word_or (word_xor a0 b0) (word_xor a1 b1))
                         (word_or (word_xor a2 b2) (word_xor a3 b3)))
                (word_or (word_xor a4 b4) (word_xor a5 b5))) = 0 <=>
    bignum_of_wordlist [a0;a1;a2;a3;a4;a5] =
    bignum_of_wordlist [b0;b1;b2;b3;b4;b5]`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; WORD_XOR_EQ_0;
              BIGNUM_OF_WORDLIST_EQ] THEN
  CONV_TAC TAUT);;

let DMUL_WORDLIST7_0 = prove
 (`!a b c d e f:int64.
     bignum_of_wordlist [a;b;c;d;e;f;word 0] =
     bignum_of_wordlist [a;b;c;d;e;f]`,
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC);;

let DMUL_EXPAND_WL_TAC v =
  FIRST_ASSUM(SUBST1_TAC o SYM o
    check (can (term_match [v] (mk_eq(`bignum_of_wordlist l`,v))) o concl));;

(* ------------------------------------------------------------------------- *)
(* Memory safety. The double scalar multiplications are not constant-time,   *)
(* so we prove memory safety alone, i.e. postconditions of the form          *)
(*                                                                           *)
(*   exists e2. read events s = APPEND e2 e /\ memaccess_inbounds e2 R W     *)
(*                                                                           *)
(* without the usual e2 = f_events ... part. At the end of a segment the     *)
(* event trace is a nest of CONS and APPEND ending in the initial trace e,   *)
(* each APPENDed variable coming from a subroutine with its own              *)
(* memaccess_inbounds assumption. DMUL_E2_WITNESS e tm finds the prefix of   *)
(* such a trace tm before e.                                                 *)
(* ------------------------------------------------------------------------- *)

let DMUL_E2_WITNESS =
  let rec conses t =
    if is_cons t then let h,t' = dest_cons t in let hs,r = conses t' in h::hs,r
    else [],t in
  fun e tm ->
    let ty = type_of e in
    let rec pre t =
      if t = e then mk_const("NIL",[hd(snd(dest_type ty)),aty]) else
      let hs,r = conses t in
      if hs <> [] then
        let l = mk_list(hs,type_of(hd hs)) in
        if r = e then l else list_mk_icomb "APPEND" [l; pre r]
      else
        match t with
          Comb(Comb(Const("APPEND",_),a),t') ->
            if t' = e then a else list_mk_icomb "APPEND" [a; pre t']
        | _ -> failwith "DMUL_E2_WITNESS" in
    pre tm;;

(* Discharge memaccess_inbounds for one piece of such a prefix: a variable
   from a subroutine via its own memaccess_inbounds assumption and region
   containment, or a concrete list of events. *)

let DMUL_MEMACCESS_VAR_TAC:tactic = fun (asl,w) ->
  let v = hd(snd(strip_comb w)) in
  if not (is_var v) then failwith "DMUL_MEMACCESS_VAR_TAC" else
  let th = snd(find (fun (_,th) ->
     let c = concl th in
     try let f,a = strip_comb c in
         fst(dest_const f) = "memaccess_inbounds" && hd a = v
     with Failure _ -> false) asl) in
  (MP_TAC th THEN MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
   DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) (asl,w);;

let DMUL_MEMACCESS_PIECE_TAC =
  DMUL_MEMACCESS_VAR_TAC ORELSE
  (DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) ORELSE
  (REWRITE_TAC[memaccess_inbounds; memaccess_inbounds_def;
               ALL; EX; FST; SND] THEN
   REPEAT CONJ_TAC THEN
   REPEAT ((DISJ1_TAC THEN CONTAINED_ASM_TAC) ORELSE DISJ2_TAC ORELSE
           CONTAINED_ASM_TAC) THEN NO_TAC);;

(* Prove  exists e2. E = APPEND e2 e /\ memaccess_inbounds e2 R W. *)

let DMUL_DISCHARGE_MEMSAFE_TAC:tactic =
  fun (asl,w) ->
    let v,bod = dest_exists w in
    let eqn = lhand bod in
    let etm = rand(rand eqn) and evs = lhs eqn in
    let wit = DMUL_E2_WITNESS etm evs in
    (EXISTS_TAC wit THEN CONJ_TAC THENL
      [REWRITE_TAC[APPEND; GSYM APPEND_ASSOC];
       REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
       DMUL_MEMACCESS_PIECE_TAC]) (asl,w);;

(* Prove the event-trace conjunct of a goal (e.g. of a loop invariant) on
   its own and rewrite it away. *)

let DMUL_MEMSAFE_CONJ_TAC:tactic =
  let evty = `:(uarch_event)list` in
  fun (asl,w) ->
    let x = find (fun c -> is_exists c && type_of(fst(dest_exists c)) = evty)
                 (conjuncts w) in
    (SUBGOAL_THEN x MP_TAC THENL
      [DMUL_DISCHARGE_MEMSAFE_TAC;
       DISCH_THEN(fun th -> REWRITE_TAC[th])]) (asl,w);;

(* Break up the event-trace assumption from a loop invariant. *)

let DMUL_STRIP_EVENTS_TAC =
  let evty = `:(uarch_event)list` in
  FIRST_X_ASSUM(fun th ->
    let tm = concl th in
    if is_exists tm && type_of(fst(dest_exists tm)) = evty then
      CHOOSE_THEN (CONJUNCTS_THEN ASSUME_TAC) th
    else NO_TAC);;

let DMUL_MS_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DMUL_DISCHARGE_MEMSAFE_TAC;;

(* DMUL_MEMSAFE_OF_SAFE th turns the safety theorem th of a subroutine,      *)
(* ?f_events. !... ==> ensures ..., into memory safety alone: every          *)
(* conjunct ?e2. read events s = APPEND e2 e /\ e2 = f_events ... /\ mem     *)
(* of the postcondition loses its middle part.                               *)

let DMUL_MEMSAFE_OF_SAFE th =
  let f,body = dest_exists(concl th) in
  let vs,imp = strip_forall body in
  let ant,ens = dest_imp imp in
  let ensc,args = strip_comb ens in
  let pre = el 1 args and post = el 2 args and frame = el 3 args in
  let s,pbody = dest_abs post in
  let fix c =
    if is_exists c then
      let e2,ebody = dest_exists c in
      let c1,rest = dest_conj ebody in
      let _,c3 = dest_conj rest in
      mk_exists(e2,mk_conj(c1,c3))
    else c in
  let post' = mk_abs(s,list_mk_conj(map fix (conjuncts pbody))) in
  let ens' = list_mk_comb(ensc,[el 0 args;pre;post';frame]) in
  let goal = list_mk_forall(vs,mk_imp(ant,ens')) in
  prove(goal,
    X_CHOOSE_TAC f th THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun ath -> FIRST_X_ASSUM(MP_TAC o C MP ath o SPECL vs)) THEN
    DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC post THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Group and field lemmas: the doubling and the signed table additions of    *)
(* the main loop, the table of odd multiples (none of whose additions is     *)
(* exceptional), the batch inversion and the conversion to affine form.      *)
(* ------------------------------------------------------------------------- *)

let DMUL_RING_CHAR_2 = prove
 (`~(ring_char (integer_mod_ring p_384) divides 2)`,
  REWRITE_TAC[INTEGER_MOD_RING_CHAR; p_384] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let DMUL_FIELD_LEMMA_A = prove
 (`!f Y Z y':A.
        field f /\ Y IN ring_carrier f /\ Z IN ring_carrier f /\
        y' IN ring_carrier f /\ ~(Z = ring_0 f) /\
        ring_div f Y (ring_pow f Z 3) = y'
        ==> ring_mul f y' (ring_mul f (ring_mul f Z Z) Z) = Y`,
  FIELD_TAC);;

let DMUL_FIELD_LEMMA_B = prove
 (`!f Y Z y':A.
        field f /\ Y IN ring_carrier f /\ Z IN ring_carrier f /\
        y' IN ring_carrier f /\ ~(Z = ring_0 f) /\ ~(y' = ring_0 f) /\
        ~(ring_char f divides 2) /\
        ring_div f Y (ring_pow f Z 3) = ring_neg f y'
        ==> ~(ring_mul f y' (ring_mul f (ring_mul f Z Z) Z) = Y)`,
  FIELD_TAC THEN ASM_REWRITE_TAC[]);;

let DMUL_DOUBLE_ZPOW = prove
 (`!Q G0 a b.
        Q IN group_carrier p384_group /\ G0 IN group_carrier p384_group
        ==> group_mul p384_group
             (group_mul p384_group (group_zpow p384_group Q a)
                                   (group_zpow p384_group G0 b))
             (group_mul p384_group (group_zpow p384_group Q a)
                                   (group_zpow p384_group G0 b)) =
            group_mul p384_group (group_zpow p384_group Q (&2 * a))
                                 (group_zpow p384_group G0 (&2 * b))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL] THEN
  ASM_SIMP_TAC[GSYM ABELIAN_GROUP_MUL_ZPOW; ABELIAN_P384_GROUP;
               GROUP_ZPOW] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_2; GROUP_MUL; GROUP_ZPOW]);;

let DMUL_ADD_ZPOW_LEFT = prove
 (`!Q G0 a b d.
        Q IN group_carrier p384_group /\ G0 IN group_carrier p384_group
        ==> group_mul p384_group
             (group_mul p384_group (group_zpow p384_group Q a)
                                   (group_zpow p384_group G0 b))
             (group_zpow p384_group Q d) =
            group_mul p384_group (group_zpow p384_group Q (a + d))
                                 (group_zpow p384_group G0 b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  MP_TAC ABELIAN_P384_GROUP THEN REWRITE_TAC[abelian_group] THEN
  ASM_MESON_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW]);;

let DMUL_ADD_ZPOW_RIGHT = prove
 (`!Q G0 a b d.
        Q IN group_carrier p384_group /\ G0 IN group_carrier p384_group
        ==> group_mul p384_group
             (group_mul p384_group (group_zpow p384_group Q a)
                                   (group_zpow p384_group G0 b))
             (group_zpow p384_group G0 d) =
            group_mul p384_group (group_zpow p384_group Q a)
                                 (group_zpow p384_group G0 (b + d))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  ASM_MESON_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW]);;

let DMUL_SIGNED_ENTRY = prove
 (`!Q idx d.
        Q IN group_carrier p384_group /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1)))
        ==> (if d < &0
             then group_inv p384_group (group_pow p384_group Q (2 * idx + 1))
             else group_pow p384_group Q (2 * idx + 1)) =
            group_zpow p384_group Q d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[GROUP_ZPOW_POW; INT_ARITH `~(&n:int < &0)`] THEN
  REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; ARITH_RULE `0 < 2 * i + 1`]);;

let DMUL_DIGIT_SMALL = prove
 (`!w k j. 2 <= w /\ w <= 8 ==> abs(wnaf_digit w k j) < &128`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] WNAF_DIGIT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(INT_ARITH
   `b <= &128 ==> a < b ==> a:int < &128`) THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LE] THEN
  TRANS_TAC LE_TRANS `2 EXP 7` THEN CONJ_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]);;

let DMUL_DIGIT_ODD_CASES = prove
 (`!w k j. 2 <= w /\ w <= 8 /\ ~(wnaf_digit w k j = &0)
           ==> ?idx. idx < 2 EXP (w - 2) /\
                     (wnaf_digit w k j = &(2 * idx + 1) \/
                      wnaf_digit w k j = --(&(2 * idx + 1)))`,
  MESON_TAC[WNAF_DIGIT_CASES]);;

let DMUL_POW_ODD_NE_ID = prove
 (`!Q k. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\ k < 8
         ==> ~(group_pow p384_group Q (2 * k + 1) = group_id p384_group)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p384_group`; `Q:(int#int)option`; `2 * k + 1`]
         GROUP_POW_EQ_ID) THEN
  ASM_SIMP_TAC[P384_GROUP_ELEMENT_ORDER] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  REWRITE_TAC[n_384] THEN ASM_ARITH_TAC);;

let DMUL_POW_ODD_NE_2 = prove
 (`!Q k. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\ k < 8
         ==> ~(group_pow p384_group Q (2 * k + 1) = group_pow p384_group Q 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_EQ; P384_GROUP_ELEMENT_ORDER; CONG] THEN
  SUBGOAL_THEN `2 * k + 1 < n_384 /\ 2 < n_384` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[n_384] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT] THEN DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH]]);;

let DMUL_BATCH_STEP_GEN = prove
 (`!r a b c:A.
     field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
     c IN ring_carrier r /\ ring_mul r a (ring_mul r b c) = ring_1 r
     ==> ring_mul r (ring_mul r a b) c = ring_1 r /\
         ring_mul r (ring_mul r a c) b = ring_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN FIELD_TAC);;

let DMUL_AFFINE_FIELD = prove
 (`!f x y z iz:A.
     field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
     z IN ring_carrier f /\ iz IN ring_carrier f /\
     ring_mul f iz z = ring_1 f
     ==> weierstrass_of_jacobian f (x,y,z) =
         SOME(ring_mul f x (ring_mul f iz iz),
              ring_mul f y (ring_mul f (ring_mul f iz iz) iz))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[weierstrass_of_jacobian] THEN
  SUBGOAL_THEN `~(z = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_mul f iz z = ring_1 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ]] THEN
  CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the main loop: the final state of the loop body, the wNAF     *)
(* and counter conjuncts of the invariant, and the folding of a doubling or  *)
(* of a signed table addition into the invariant. In the loop body the       *)
(* invariant R, the doubling (an assumption !P. ...) and the addition (an    *)
(* assumption !P1 P2. ...) are recognized by their shape;                    *)
(* DMUL_FOLD_DOUBLE_TAC and DMUL_FOLD_ADD_TAC combine them by the given      *)
(* lemma of the representation (dmr_inv_double, dmr_inv_addq or              *)
(* dmr_inv_addg).                                                            *)
(* ------------------------------------------------------------------------- *)

let DMUL_LOOP_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES];;

let DMUL_BODY_MATH_TAC =
  CONJ_TAC THENL
   [MP_TAC(SPECL [`5`; `nq:num`; `i:num`] WNAF_TOP_STEP) THEN
    MP_TAC(SPECL [`7`; `m:num`; `i:num`] WNAF_TOP_STEP) THEN
    ASM_REWRITE_TAC[ARITH_RULE `i <= 384 <=> i < 385`] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[INT_ADD_RID];
    ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT;
                 ARITH_RULE `i < 385 ==> i < 2 EXP 64`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];;

let DMUL_MS_LOOP_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DMUL_MEMSAFE_CONJ_TAC THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT;
               ARITH_RULE `i < 385 ==> i < 2 EXP 64`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;;

let dmul_is_inv_asm th =
  let tm = concl th in
  is_forall tm &&
  let v,bod = dest_forall tm in
  is_imp bod && lhand bod = mk_comb(`R:(int#int)option->bool`,v);;

let dmul_is_dbl_asm th =
  let tm = concl th in is_forall tm && name_of(fst(dest_forall tm)) = "P";;

let dmul_is_add_asm th =
  let tm = concl th in is_forall tm && is_forall(snd(dest_forall tm));;

let DMUL_FOLD_DOUBLE_TAC inv_double =
  FIRST_X_ASSUM((fun dbl ->
    FIRST_X_ASSUM((fun inv ->
      ASSUME_TAC(MATCH_MP inv_double (CONJ inv dbl))) o check dmul_is_inv_asm))
  o check dmul_is_dbl_asm);;

let DMUL_FOLD_ADD_TAC lemma ths =
  FIRST_X_ASSUM((fun add ->
    FIRST_X_ASSUM((fun inv ->
      ASSUME_TAC(MATCH_MP lemma (end_itlist CONJ (ths @ [inv; add]))))
    o check dmul_is_inv_asm))
  o check dmul_is_add_asm);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the mathematics of the table of odd multiples, once the code  *)
(* has been simulated and its results abbreviated: x, y, z (the point Q),    *)
(* dqx, dqy, dqz (2 * Q), jxk, jyk, jzk (k = 1..7, the point (2 * k + 1) *   *)
(* Q), pzj (j = 0..6, the products of the z coordinates), ipk, izk, izak,    *)
(* izbk (the batch inversion) and axk, ayk (k = 0..7, the affine entries).   *)
(* They are functions of the representation: rep is the predicate            *)
(* represents_plain_p384 or represents_p384, dec the decoding                *)
(* modular_decode(384,p_384) or montgomery_decode(384,p_384), and nz the     *)
(* form of "nonzero modulo p_384" of the results of the multiplications.     *)
(* ------------------------------------------------------------------------- *)

let dmul_find_asm tm asl =
  try snd(find (fun (_,th) -> aconv (concl th) tm) asl)
  with Failure _ -> failwith ("dmul_find_asm: " ^ string_of_term tm);;

let dmul_nv s = mk_var(s,`:num`);;

let dmul_trip k =
  if k = 0 then `x:num,y:num,z:num` else
  let s = string_of_int k in
  mk_pair(dmul_nv("jx"^s),mk_pair(dmul_nv("jy"^s),dmul_nv("jz"^s)));;

let dmul_rep rep n tr =
  list_mk_comb(rep,
    [mk_comb(`group_pow p384_group Q`,mk_small_numeral n); tr]);;

let dmul_deq dec w a b =
  mk_eq(mk_comb(dec,w),
        list_mk_comb(`ring_mul (integer_mod_ring p_384)`,
                     [mk_comb(dec,a); mk_comb(dec,b)]));;

let dmul_inveq dec a b =
  mk_eq(list_mk_comb(`ring_mul (integer_mod_ring p_384)`,
                     [mk_comb(dec,a); mk_comb(dec,b)]),
        `ring_1 (integer_mod_ring p_384)`);;

let dmul_lt t = mk_binop `(<):num->num->bool` t `p_384`;;

(* Propagate one nonzero-ness implication nz a /\ nz b ==> nz w. *)

let DMUL_NZ_FWD_TAC nz (asl,w as gl) =
  let pat = mk_imp(mk_conj(nz `a:num`,nz `b:num`),nz `w:num`) in
  let has t = exists (fun (_,th) -> concl th = nz t) asl in
  let ok (_,th) =
    try let i = term_match [] pat (concl th) in
        has (instantiate i `a:num`) && has (instantiate i `b:num`)
    with Failure _ -> false in
  let _,th = try find ok asl with Failure _ -> failwith "DMUL_NZ_FWD_TAC" in
  let i = term_match [] pat (concl th) in
  let a = instantiate i `a:num` and b = instantiate i `b:num` in
  let res = MP th (CONJ (dmul_find_asm (nz a) asl)
                        (dmul_find_asm (nz b) asl)) in
  (UNDISCH_THEN (concl th) (K ALL_TAC) THEN ASSUME_TAC res) gl;;

(* The representations of the odd multiples Q^(2k+1) and of Q^2, using the   *)
(* representation's DMUL_..._JADD_STEP.                                      *)

let DMUL_PTABLE_POW_TAC rep jadd_step =
  let jstep k =
    REWRITE_RULE[] (CONV_RULE NUM_REDUCE_CONV
     (SPECL [`Q:(int#int)option`; mk_small_numeral k] jadd_step)) in
  let is_add_to tr th =
    let tm = concl th in
    is_forall tm &&
    (try rand(rand(snd(strip_forall tm))) = tr with Failure _ -> false) in
  let dtr = `dqx:num,dqy:num,dqz:num` in
  SUBGOAL_THEN (dmul_rep rep 1 `x:num,y:num,z:num`) ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p384_group`; `Q:(int#int)option`] GROUP_POW_1) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (dmul_rep rep 2 dtr) ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p384_group`; `Q:(int#int)option`] GROUP_POW_2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (is_add_to dtr)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EVERY (map (fun k (asl,w as gl) ->
    let qin = dmul_find_asm `Q IN group_carrier p384_group` asl
    and qne = dmul_find_asm `~(Q = group_id p384_group)` asl
    and ek = dmul_find_asm (dmul_rep rep (2 * k + 1) (dmul_trip k)) asl
    and t = dmul_find_asm (dmul_rep rep 2 dtr) asl
    and add = try snd(find (fun (_,th) -> is_add_to (dmul_trip(k+1)) th) asl)
              with Failure _ -> failwith "DMUL_PTABLE_POW_TAC: add" in
    ASSUME_TAC
     (MATCH_MP (jstep k) (end_itlist CONJ [qin; qne; ek; t; add])) gl)
   (0--6));;

(* Bounds and nonzero z coordinates of the representations, using the        *)
(* representation's DMUL_..._REP_POW_NZ and DMUL_..._REPRESENTS_BOUNDS.      *)

let DMUL_PTABLE_BOUNDS_TAC rep rep_pow_nz rep_bounds (asl,w as gl) =
  let qin = dmul_find_asm `Q IN group_carrier p384_group` asl
  and qne = dmul_find_asm `~(Q = group_id p384_group)` asl in
  let reps =
    map (fun k -> dmul_find_asm (dmul_rep rep (2 * k + 1) (dmul_trip k)) asl)
        (0--7) in
  let nzs = map2 (fun k th ->
     let lem = REWRITE_RULE[] (CONV_RULE NUM_REDUCE_CONV
       (SPECL [`Q:(int#int)option`; mk_small_numeral k] rep_pow_nz)) in
     MATCH_MP lem (end_itlist CONJ [qin; qne; th])) (0--7) reps in
  let dbl = dmul_find_asm (dmul_rep rep 2 `dqx:num,dqy:num,dqz:num`) asl in
  (MAP_EVERY (STRIP_ASSUME_TAC o MATCH_MP rep_bounds) (dbl::reps) THEN
   MAP_EVERY ASSUME_TAC nzs) gl;;

(* The batch inversion: walk back down from ip7 = 1 / pz6, using the         *)
(* representation's DMUL_..._BATCH_STEP.                                     *)

let DMUL_PTABLE_BATCH_TAC dec batch_step =
  let pz j = if j < 0 then `z:num` else dmul_nv("pz"^string_of_int j)
  and ip k = dmul_nv("ip"^string_of_int k)
  and iz k = dmul_nv("iz"^string_of_int k)
  and jz k = dmul_nv("jz"^string_of_int k) in
  EVERY (map (fun k (asl,w as gl) ->
    let a = ip k and q = pz (k-1) and b = pz (k-2) and c = jz k
    and d = iz k and e = ip (k-1) in
    let ths = map (fun t -> dmul_find_asm t asl)
      [dmul_inveq dec a q; dmul_deq dec q b c;
       dmul_deq dec d a b; dmul_deq dec e a c] in
    STRIP_ASSUME_TAC (MATCH_MP batch_step (end_itlist CONJ ths)) gl)
   [7;6;5;4;3;2;1]);;

(* The affine conversion of each entry, using the representation's           *)
(* DMUL_..._AFFINE_ENTRY.                                                    *)

let DMUL_PTABLE_AFFINE_TAC rep dec affine_entry =
  EVERY (map (fun k (asl,w as gl) ->
    let sk = string_of_int k in
    let tr = dmul_trip k in
    let x,r1 = dest_pair tr in let y,z = dest_pair r1 in
    let iz = if k = 0 then dmul_nv "ip0" else dmul_nv("iz"^sk)
    and iza = dmul_nv("iza"^sk) and izb = dmul_nv("izb"^sk)
    and ax = dmul_nv("ax"^sk) and ay = dmul_nv("ay"^sk) in
    let ths = map (fun t -> dmul_find_asm t asl)
      [dmul_rep rep (2 * k + 1) tr; dmul_inveq dec iz z;
       dmul_deq dec iza iz iz; dmul_deq dec izb iza iz;
       dmul_lt ax; dmul_deq dec ax x iza; dmul_lt ay; dmul_deq dec ay y izb] in
    ASSUME_TAC (MATCH_MP affine_entry (end_itlist CONJ ths)) gl)
   (0--7));;

(* ------------------------------------------------------------------------- *)
(* Tactics for the mathematics of the checked mixed addition of the          *)
(* accumulator (x,y,z) (representing Q) and the table entry (tx,ty)          *)
(* (representing E) or its negation: the prelude introduces Q and E and      *)
(* the signed entry, using the predicate rep2 (represents2_plain_p384 or     *)
(* represents2_p384) with its definition rep2_def and the representation's   *)
(* DMUL_..._REPRESENTS2_SIGNED; DMUL_ADDCHK_EQ_TAC applies the               *)
(* representation's equality test lemma to the abbreviated values.           *)
(* ------------------------------------------------------------------------- *)

let DMUL_ADDCHK_PRELUDE_TAC rep2 rep2_def signed_th =
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`Q:(int#int)option`; `E:(int#int)option`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ty < p_384` ASSUME_TAC THENL
   [UNDISCH_TAC
     (list_mk_comb(rep2,[`E:(int#int)option`; `tx:num,ty:num`])) THEN
    SIMP_TAC[rep2_def; paired];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o C MATCH_MP (ASSUME `ty < p_384`)) THEN
  MP_TAC(SPECL [`E:(int#int)option`; `tx:num`; `ty:num`; `neg:bool`]
         signed_th) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`Q:(int#int)option`; `if neg then group_inv p384_group E else E`] o
   check (fun th -> is_forall (concl th) &&
                    length(fst(strip_forall(concl th))) = 2)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let DMUL_ADDCHK_EQ_TAC eq_th =
  MP_TAC(SPECL
   [`Q:(int#int)option`; `if neg then group_inv p384_group E else E`;
    `x:num`; `y:num`; `z:num`; `tx:num`; `if neg then p_384 - ty else ty`;
    `bignum_of_wordlist [ax_0; ax_1; ax_2; ax_3; ax_4; ax_5]`;
    `bignum_of_wordlist [ay_0; ay_1; ay_2; ay_3; ay_4; ay_5]`;
    `bignum_of_wordlist [zza_0; zza_1; zza_2; zza_3; zza_4; zza_5]`;
    `bignum_of_wordlist [zzb_0; zzb_1; zzb_2; zzb_3; zzb_4; zzb_5]`;
    `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3; vv_4; vv_5]`]
   eq_th) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The static table of the odd multiples G, 3 * G, ..., 63 * G of the        *)
(* generator: entry i, at offset 96 * i, holds the affine coordinates of     *)
(* (2 * i + 1) * G (6 words each). DMUL_GPOWS is the list of the theorems    *)
(* |- group_pow p384_group G_384 (2 * i + 1) = SOME(&x,&y), i = 0, ..., 31,  *)
(* made by one tangent and 31 chords with the rules of                       *)
(* common/p384_signed_comb.ml; each representation turns them into           *)
(* represents2 facts with the numerals of its table.                         *)
(* ------------------------------------------------------------------------- *)

let DMUL_GPOWS =
  let g2 = HMB_TANGENT_RULE HMB_G_THM in
  let rec loop i acc =
    if i >= 32 then rev acc
    else loop (i + 1) (HMB_CHORD_RULE (hd acc) g2 :: acc) in
  map (REWRITE_RULE[CONJUNCT1 GROUP_ZPOW_POW]) (loop 1 [HMB_G_THM]);;

(* DMUL_GTABLE_TAC points bl_th data_th proves the statement of              *)
(* DMUL_GTABLE_RULE below for the definition data_th |- DATA = [...] of the  *)
(* table's byte-list constant, with bl_th = DMUL_BYTES_LOADED_RULE data_th   *)
(* and points the represents2 facts of the 32 entries.                       *)

let DMUL_GTABLE_TAC points bl_th data_th =
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM bl_th; data_th] THEN
  W(fun (asl,w) ->
    let a = lhand(lhand w) in
    SUBST1_TAC(WORD_RULE (mk_eq(a,mk_comb(`word:num->int64`,
       mk_binop `(+):num->num->num` (mk_comb(`val:int64->num`,a)) `0`))))
    THEN SPEC_TAC(mk_comb(`val:int64->num`,a),`pc:num`)) THEN
  GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  DMUL_FILL_READ_TABLE_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV DMUL_READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC points;;

(* ------------------------------------------------------------------------- *)
(* A representation of points, as used by the code-dependent proofs: the     *)
(* predicates for Jacobian triples (dmr_represents), affine pairs            *)
(* (dmr_represents2) and tables of odd multiples (dmr_tabok, as numbers),    *)
(* the field element 1 (dmr_one, with dmr_one_th |- bignum_of_wordlist       *)
(* [...] = dmr_one), the entries of the static table, the lemmas used by     *)
(* the table construction, the main loop and the final result, and the       *)
(* tactics that differ between the representations. The plain and the        *)
(* Montgomery sections below define dmul_plain_representation and            *)
(* dmul_mont_representation.                                                 *)
(* ------------------------------------------------------------------------- *)

type dmul_representation =
  { dmr_represents : term; dmr_represents2 : term; dmr_tabok : term;
    dmr_one : term; dmr_one_th : thm; dmr_gtable_points : thm list;
    dmr_tabok_memory : thm; dmr_represents_zero : thm;
    dmr_inv_double : thm; dmr_inv_addq : thm; dmr_inv_addg : thm;
    dmr_r_nonzero : thm; dmr_r_zero : thm; dmr_final_zero : thm;
    dmr_signed : thm; dmr_addchk_prelude_tac : tactic;
    dmr_addchk_eq_tac : tactic; dmr_mul_step_tac : tactic;
    dmr_mul_result_tac : string -> tactic; dmr_ptable_math_tac : tactic };;

(* For the definition data_th |- DATA = [...] of the static table's          *)
(* byte-list constant, DMUL_GTABLE_RULE rep data_th proves                   *)
(*                                                                           *)
(*   !wpc s. read (memory :> bytes(wpc,3072)) s = num_of_bytelist DATA       *)
(*           ==> !i. i < 32                                                  *)
(*                   ==> rep2 (group_pow p384_group G_384 (2 * i + 1))       *)
(*                        (bignum_from_memory                                *)
(*                          (word_add wpc (word(96 * i)),6) s,               *)
(*                         bignum_from_memory                                *)
(*                          (word_add wpc (word(96 * i + 48)),6) s)          *)
(*                                                                           *)
(* with rep2 = rep.dmr_represents2. From that theorem th,                    *)
(* DMUL_GTABLE_TABOK_RULE rep th proves                                      *)
(*                                                                           *)
(*   !wpc s. read (memory :> bytes(wpc,3072)) s = num_of_bytelist DATA       *)
(*           ==> tabok G_384 32 (num_of_bytelist DATA)                       *)
(*                                                                           *)
(* (tabok = rep.dmr_tabok) and DMUL_GTABLE_ENTRY0_RULE rep th the fact for   *)
(* the first entry, G itself:                                                *)
(*                                                                           *)
(*   !wpc s. read (memory :> bytes(wpc,3072)) s = num_of_bytelist DATA       *)
(*           ==> rep2 G_384 (read (memory :> bytes(wpc,8 * 6)) s,            *)
(*                           read (memory :> bytes(word_add wpc (word 48),   *)
(*                                                 8 * 6)) s)                *)

let DMUL_GTABLE_RULE rep data_th =
  let data_tm = lhs(concl data_th) in
  prove
   (vsubst [rep.dmr_represents2,`rep2:(int#int)option->num#num->bool`;
            data_tm,`d:byte list`]
     `!wpc s. read (memory :> bytes(wpc,3072)) s = num_of_bytelist d
              ==> !i. i < 32
                      ==> rep2 (group_pow p384_group G_384 (2 * i + 1))
                           (bignum_from_memory
                             (word_add wpc (word(96 * i)),6) s,
                            bignum_from_memory
                             (word_add wpc (word(96 * i + 48)),6) s)`,
    DMUL_GTABLE_TAC rep.dmr_gtable_points (DMUL_BYTES_LOADED_RULE data_th)
      data_th);;

let DMUL_GTABLE_TABOK_RULE rep th =
  let ant = lhand(snd(strip_forall(concl th))) in
  prove
   (vsubst [rep.dmr_tabok,`tabok:(int#int)option->num->num->bool`;
            rand ant,`t:num`]
     `!wpc s. read (memory :> bytes(wpc,3072)) s = t ==> tabok G_384 32 t`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ARITH_RULE `3072 = 96 * 32`] THEN
    MATCH_MP_TAC rep.dmr_tabok_memory THEN MATCH_MP_TAC th THEN
    FIRST_ASSUM ACCEPT_TAC);;

let DMUL_GTABLE_ENTRY0_RULE rep th =
  let ant = lhand(snd(strip_forall(concl th))) in
  prove
   (vsubst [rep.dmr_represents2,`rep2:(int#int)option->num#num->bool`;
            rand ant,`t:num`]
     `!wpc s. read (memory :> bytes(wpc,3072)) s = t
              ==> rep2 G_384 (read (memory :> bytes(wpc,8 * 6)) s,
                              read (memory :> bytes(word_add wpc (word 48),
                                                    8 * 6)) s)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[WORD_ADD_0] o CONV_RULE NUM_REDUCE_CONV o
               SPEC `0` o MATCH_MP th) THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    SIMP_TAC[GROUP_POW_1; GENERATOR_IN_GROUP_CARRIER_384]);;

(* ========================================================================= *)
(* Part 2: the plain representation, used by the four                        *)
(* p384_jscalarmuldouble proofs. Coordinates are numbers < p_384 decoded by  *)
(* modular_decode(384,p_384).                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The representations of Jacobian triples and affine pairs, as in the       *)
(* proofs of the plain point operations (the same text, so a later           *)
(* definition by one of them is a benign redefinition), and of tables of     *)
(* odd multiples: entry j of a table of n affine entries, read as the        *)
(* number t, represents (2 * j + 1) * P.                                     *)
(* ------------------------------------------------------------------------- *)

let represents_plain_p384 = new_definition
 `represents_plain_p384 P (x,y,z) <=>
        x < p_384 /\ y < p_384 /\ z < p_384 /\
        weierstrass_of_jacobian (integer_mod_ring p_384)
         (tripled (modular_decode (384,p_384)) (x,y,z)) = P`;;

let represents2_plain_p384 = new_definition
 `represents2_plain_p384 P (x,y) <=>
        x < p_384 /\ y < p_384 /\
        SOME(paired (modular_decode (384,p_384)) (x,y)) = P`;;

let dmul_plain_tabok = new_definition
 `dmul_plain_tabok P n t <=>
        !j. j < n
            ==> represents2_plain_p384 (group_pow p384_group P (2 * j + 1))
                 ((t DIV 2 EXP (768 * j)) MOD 2 EXP 384,
                  (t DIV 2 EXP (768 * j + 384)) MOD 2 EXP 384)`;;

let DMUL_PLAIN_ONE = prove
 (`bignum_of_wordlist [word 1; word 0; word 0; word 0; word 0; word 0] = 1`,
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Points: no point of the group has y = 0, the point at infinity, G, the    *)
(* coordinates in the field, the bounds, and the negation of an affine       *)
(* point (the signed table entries).                                         *)
(* ------------------------------------------------------------------------- *)

let DMUL_PLAIN_Y_NONZERO = prove
 (`!P x y. P IN group_carrier p384_group /\ represents2_plain_p384 P (x,y)
           ==> ~(y = 0)`,
  REWRITE_TAC[represents2_plain_p384; paired; modular_decode] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HMB_P384_Y_NONZERO) THEN
  ASM_CASES_TAC `y = 0` THEN ASM_REWRITE_TAC[INT_REM_ZERO]);;

let DMUL_PLAIN_REPRESENTS_EQ_NONE = prove
 (`!P x y z. represents_plain_p384 P (x,y,z) ==> (P = NONE <=> z = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[represents_plain_p384; tripled] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[weierstrass_of_jacobian; modular_decode;
              INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[INT_REM_EQ_0; GSYM num_divides] THEN
  ASM_SIMP_TAC[DIVIDES_EQ_ZERO] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]);;

let DMUL_PLAIN_REPRESENTS_2 = prove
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

let DMUL_PLAIN_DECODE_IN_CARRIER = prove
 (`!k p n. modular_decode (k,p) n IN ring_carrier (integer_mod_ring p)`,
  REWRITE_TAC[modular_decode; INTEGER_MOD_RING_CARRIER_REM]);;

let DMUL_PLAIN_REPRESENTS_BOUNDS = prove
 (`!P x y z. represents_plain_p384 P (x,y,z)
             ==> x < p_384 /\ y < p_384 /\ z < p_384`,
  SIMP_TAC[represents_plain_p384]);;

let DMUL_PLAIN_REPRESENTS_ZERO = prove
 (`!a s. read (memory :> bytes(a,144)) s = 0
         ==> represents_plain_p384 (group_id p384_group)
               (bignum_triple_from_memory (a,6) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `bignum_triple_from_memory (a,6) s = (0,0,0)` SUBST1_TAC THENL
   [REWRITE_TAC[bignum_triple_from_memory; BIGNUM_FROM_MEMORY_BYTES;
                PAIR_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(AP_TERM `\n. n MOD 2 EXP (8 * 48)` th) THEN
      MP_TAC(AP_TERM `\n. (n DIV 2 EXP (8 * 48)) MOD 2 EXP (8 * 48)` th) THEN
      MP_TAC(AP_TERM `\n. (n DIV 2 EXP (8 * 96)) MOD 2 EXP (8 * 48)` th)) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    REWRITE_TAC[represents_plain_p384; P384_GROUP; tripled;
                weierstrass_of_jacobian; modular_decode;
                INTEGER_MOD_RING_CLAUSES; INT_REM_ZERO] THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV]);;

let DMUL_PLAIN_REPRESENTS2_NEG = prove
 (`!P x y. represents2_plain_p384 P (x,y) /\ ~(y = 0)
           ==> represents2_plain_p384 (group_inv p384_group P) (x,p_384 - y)`,
  REWRITE_TAC[represents2_plain_p384; paired] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[P384_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; modular_decode] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  CONV_TAC INTEGER_RULE);;

let DMUL_PLAIN_REPRESENTS2_SIGNED = prove
 (`!E tx ty neg.
        E IN group_carrier p384_group /\ represents2_plain_p384 E (tx,ty)
        ==> (if neg then group_inv p384_group E else E)
            IN group_carrier p384_group /\
            represents2_plain_p384 (if neg then group_inv p384_group E else E)
                             (tx,if neg then p_384 - ty else ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BOOL_CASES_TAC `neg:bool` THEN
  ASM_SIMP_TAC[GROUP_INV] THEN MATCH_MP_TAC DMUL_PLAIN_REPRESENTS2_NEG THEN
  ASM_MESON_TAC[DMUL_PLAIN_Y_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* Modular multiplication and inversion in terms of decoded values.          *)
(* ------------------------------------------------------------------------- *)

let DMUL_PLAIN_MUL_DECODE = prove
 (`!a b. modular_decode(384,p_384) ((a * b) MOD p_384) =
         ring_mul (integer_mod_ring p_384)
           (modular_decode(384,p_384) a) (modular_decode(384,p_384) b)`,
  REWRITE_TAC[modular_decode; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let DMUL_PLAIN_DECODE_INJ = prove
 (`!a b. a < p_384 /\ b < p_384
         ==> (modular_decode(384,p_384) a = modular_decode(384,p_384) b <=>
              a = b)`,
  SIMP_TAC[modular_decode; INT_OF_NUM_REM; INT_OF_NUM_EQ; MOD_LT]);;

let DMUL_PLAIN_DECODE_EQ_0 = prove
 (`!a. a < p_384 ==> (modular_decode(384,p_384) a = &0 <=> a = 0)`,
  SIMP_TAC[modular_decode; INT_OF_NUM_REM; INT_OF_NUM_EQ; MOD_LT]);;

let DMUL_PLAIN_DECODE_MUL = prove
 (`!a b. modular_decode(384,p_384) (a * b) =
         ring_mul (integer_mod_ring p_384)
           (modular_decode(384,p_384) a) (modular_decode(384,p_384) b)`,
  REWRITE_TAC[modular_decode; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let DMUL_PLAIN_DECODE_CONG = prove
 (`!a b. (a == b) (mod p_384)
         ==> modular_decode(384,p_384) a = modular_decode(384,p_384) b`,
  REWRITE_TAC[modular_decode; INT_REM_EQ; GSYM INT_OF_NUM_CLAUSES;
              num_congruent]);;

(* The result of a multiplication, in a form not used for rewriting. *)

let DMUL_PLAIN_MUL_STEP = prove
 (`!a b v. v = (a * b) MOD p_384
           ==> v < p_384 /\ (v == a * b) (mod p_384)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MOD_LT_EQ; CONG_LMOD; CONG_REFL] THEN
  REWRITE_TAC[p_384] THEN ARITH_TAC);;

(* The result w = (a * b) MOD p_384 of each modular multiplication is turned *)
(* into this form as soon as it is computed, so that the equation is never   *)
(* used to rewrite w during the rest of the simulation.                      *)

let DMUL_PLAIN_MUL_DISCH = prove
 (`!a b w.
     w = (a * b) MOD p_384
     ==> w < p_384 /\
         (~(p_384 divides a) /\ ~(p_384 divides b) ==> ~(p_384 divides w)) /\
         modular_decode(384,p_384) w =
         ring_mul (integer_mod_ring p_384)
           (modular_decode(384,p_384) a) (modular_decode(384,p_384) b)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DMUL_PLAIN_MUL_DECODE; MOD_LT_EQ] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[DIVIDES_MOD; MOD_MOD_REFL] THEN
  REWRITE_TAC[GSYM DIVIDES_MOD] THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_P384]);;

(* Turn the equation nm = (a * b) MOD p_384 left by the multiplication just  *)
(* simulated (and abbreviated) into the form of DMUL_PLAIN_MUL_DISCH.        *)

let DMUL_PLAIN_MUL_RESULT_TAC nm =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DMUL_PLAIN_MUL_DISCH o
    check (fun th -> is_eq(concl th) && lhs(concl th) = dmul_nv nm));;

let DMUL_PLAIN_INV_DECODE = prove
 (`!n. ~(p_384 divides n)
       ==> ring_mul (integer_mod_ring p_384)
            (modular_decode(384,p_384) (inverse_mod p_384 n))
            (modular_decode(384,p_384) n) =
           ring_1 (integer_mod_ring p_384)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(inverse_mod p_384 n * n == 1) (mod p_384)` MP_TAC THENL
   [REWRITE_TAC[INVERSE_MOD_LMUL_EQ] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P384];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DMUL_PLAIN_DECODE_MUL] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP DMUL_PLAIN_DECODE_CONG) THEN
  REWRITE_TAC[modular_decode; INTEGER_MOD_RING_CLAUSES; p_384] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INT_RED_CONV)) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The checked mixed addition: the comparison of the accumulator with the    *)
(* table entry.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The computed values zz2, zz3 and v are only known up to congruence (and v *)
(* to be reduced), the form in which the results of the multiplications are  *)
(* kept in the simulation so that they cannot be used for rewriting.         *)

let DMUL_PLAIN_ADDCHK_COMPARE = prove
 (`!Q E x y z tx ty zz2 zz3 v.
        E IN group_carrier p384_group /\
        represents_plain_p384 Q (x,y,z) /\ represents2_plain_p384 E (tx,ty) /\
        (zz2 == z * z) (mod p_384) /\
        (zz3 == zz2 * z) (mod p_384) /\
        v < p_384 /\ (v == ty * zz3) (mod p_384)
        ==> (Q = E ==> v = y) /\
            (Q = group_inv p384_group E ==> ~(v = y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ty = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DMUL_PLAIN_Y_NONZERO]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[represents_plain_p384; represents2_plain_p384;
                              tripled; paired]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  MP_TAC(SPECL [`v:num`; `y:num`] DMUL_PLAIN_DECODE_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `~(modular_decode(384,p_384) ty = ring_0 (integer_mod_ring p_384))`
  MP_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; DMUL_PLAIN_DECODE_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_decode(384,p_384) v =
    ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) ty)
     (ring_mul (integer_mod_ring p_384)
       (ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) z)
                                          (modular_decode(384,p_384) z))
       (modular_decode(384,p_384) z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM DMUL_PLAIN_DECODE_MUL] THEN
    MATCH_MP_TAC DMUL_PLAIN_DECODE_CONG THEN
    MAP_EVERY UNDISCH_TAC
     [`(zz2 == z * z) (mod p_384)`; `(zz3 == zz2 * z) (mod p_384)`;
      `(v == ty * zz3) (mod p_384)`] THEN
    SPEC_TAC(`p_384`,`p:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rand o concl))) THEN
  REWRITE_TAC[P384_GROUP; weierstrass_neg; weierstrass_of_jacobian] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  STRIP_TAC THEN CONJ_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC DMUL_FIELD_LEMMA_A; MATCH_MP_TAC DMUL_FIELD_LEMMA_B] THEN
  ASM_REWRITE_TAC[DMUL_PLAIN_DECODE_IN_CARRIER; FIELD_INTEGER_MOD_RING;
                  PRIME_P384; DMUL_RING_CHAR_2]);;

let DMUL_PLAIN_ADDCHK_EQ = prove
 (`!Q E x y z tx ty t1 t2 zz2 zz3 v.
        Q IN group_carrier p384_group /\ E IN group_carrier p384_group /\
        represents_plain_p384 Q (x,y,z) /\ represents2_plain_p384 E (tx,ty) /\
        (~(Q = E)
         ==> represents_plain_p384 (group_mul p384_group Q E) (t1,t2,0)) /\
        (zz2 == z * z) (mod p_384) /\
        (zz3 == zz2 * z) (mod p_384) /\
        v < p_384 /\ (v == ty * zz3) (mod p_384)
        ==> (Q = E <=> v = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `E:(int#int)option`; `x:num`; `y:num`;
                `z:num`; `tx:num`; `ty:num`; `zz2:num`; `zz3:num`; `v:num`]
         DMUL_PLAIN_ADDCHK_COMPARE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(~p ==> q) ==> (p ==> r) /\ (q ==> ~r) ==> (p <=> r)`) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DMUL_PLAIN_REPRESENTS_EQ_NONE) THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 P384_GROUP))] THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
  ASM_REWRITE_TAC[]);;

let DMUL_PLAIN_ADDCHK_EQ_TAC = DMUL_ADDCHK_EQ_TAC DMUL_PLAIN_ADDCHK_EQ;;

(* ------------------------------------------------------------------------- *)
(* The main loop: tables in memory, and folding one doubling or one signed   *)
(* table addition into the invariant.                                        *)
(* ------------------------------------------------------------------------- *)

let DMUL_PLAIN_TABOK_MEMORY = prove
 (`!a n s P.
        (!j. j < n
             ==> represents2_plain_p384 (group_pow p384_group P (2 * j + 1))
                  (bignum_from_memory (word_add a (word(96 * j)),6) s,
                   bignum_from_memory (word_add a (word(96 * j + 48)),6) s))
        ==> dmul_plain_tabok P n (read (memory :> bytes(a,96 * n)) s)`,
  let v = `read (memory :> bytes(a,96 * n)) s` in
  REPEAT GEN_TAC THEN REWRITE_TAC[dmul_plain_tabok] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `96 * n`; v; `j:num`; rand v]
         DMUL_READ_TABLE_ENTRY) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

let DMUL_PLAIN_INV_DOUBLE = prove
 (`!(R:(int#int)option->bool) atv a b t t'.
     (!Q. R Q ==> Q IN group_carrier p384_group /\ dmul_plain_tabok Q 8 atv /\
                  represents_plain_p384
                   (group_mul p384_group (group_zpow p384_group Q a)
                                         (group_zpow p384_group G_384 b)) t) /\
     (!P. represents_plain_p384 P t
          ==> represents_plain_p384 (group_mul p384_group P P) t')
     ==> !Q. R Q ==> Q IN group_carrier p384_group /\
                     dmul_plain_tabok Q 8 atv /\
                     represents_plain_p384
                      (group_mul p384_group
                        (group_zpow p384_group Q (&2 * a))
                        (group_zpow p384_group G_384 (&2 * b))) t'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "dbl")) THEN
  X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
  REMOVE_THEN "inv" (MP_TAC o SPEC `Q:(int#int)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "dbl" (MP_TAC o SPEC
   `group_mul p384_group (group_zpow p384_group Q a)
                         (group_zpow p384_group G_384 b)`) THEN
  ASM_SIMP_TAC[DMUL_DOUBLE_ZPOW; GENERATOR_IN_GROUP_CARRIER_384]);;

let DMUL_PLAIN_INV_ADDQ = prove
 (`!(R:(int#int)option->bool) atv a b d idx t t'.
     idx < 8 /\ (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     (!Q. R Q ==> Q IN group_carrier p384_group /\ dmul_plain_tabok Q 8 atv /\
                  represents_plain_p384
                   (group_mul p384_group (group_zpow p384_group Q a)
                                         (group_zpow p384_group G_384 b)) t) /\
     (!Q E. Q IN group_carrier p384_group /\ represents_plain_p384 Q t /\
            E IN group_carrier p384_group /\
            represents2_plain_p384 E
             ((atv DIV 2 EXP (768 * idx)) MOD 2 EXP 384,
              (atv DIV 2 EXP (768 * idx + 384)) MOD 2 EXP 384)
            ==> represents_plain_p384
                 (group_mul p384_group Q
                    (if d < &0 then group_inv p384_group E else E)) t')
     ==> !Q. R Q ==> Q IN group_carrier p384_group /\
                     dmul_plain_tabok Q 8 atv /\
                     represents_plain_p384
                      (group_mul p384_group
                        (group_zpow p384_group Q (a + d))
                        (group_zpow p384_group G_384 b)) t'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "add")))) THEN
  X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
  REMOVE_THEN "inv" (MP_TAC o SPEC `Q:(int#int)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "add" (MP_TAC o SPECL
   [`group_mul p384_group (group_zpow p384_group Q a)
                          (group_zpow p384_group G_384 b)`;
    `group_pow p384_group Q (2 * idx + 1)`]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_POW;
               GENERATOR_IN_GROUP_CARRIER_384] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `dmul_plain_tabok Q 8 atv` THEN
    REWRITE_TAC[dmul_plain_tabok] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `idx:num`; `d:int`]
         DMUL_SIGNED_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DMUL_ADD_ZPOW_LEFT; GENERATOR_IN_GROUP_CARRIER_384]);;

let DMUL_PLAIN_INV_ADDG = prove
 (`!(R:(int#int)option->bool) atv gtv a b d idx t t'.
     idx < 32 /\ (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     dmul_plain_tabok G_384 32 gtv /\
     (!Q. R Q ==> Q IN group_carrier p384_group /\ dmul_plain_tabok Q 8 atv /\
                  represents_plain_p384
                   (group_mul p384_group (group_zpow p384_group Q a)
                                         (group_zpow p384_group G_384 b)) t) /\
     (!Q E. Q IN group_carrier p384_group /\ represents_plain_p384 Q t /\
            E IN group_carrier p384_group /\
            represents2_plain_p384 E
             ((gtv DIV 2 EXP (768 * idx)) MOD 2 EXP 384,
              (gtv DIV 2 EXP (768 * idx + 384)) MOD 2 EXP 384)
            ==> represents_plain_p384
                 (group_mul p384_group Q
                    (if d < &0 then group_inv p384_group E else E)) t')
     ==> !Q. R Q ==> Q IN group_carrier p384_group /\
                     dmul_plain_tabok Q 8 atv /\
                     represents_plain_p384
                      (group_mul p384_group
                        (group_zpow p384_group Q a)
                        (group_zpow p384_group G_384 (b + d))) t'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "add"))))) THEN
  X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
  REMOVE_THEN "inv" (MP_TAC o SPEC `Q:(int#int)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "add" (MP_TAC o SPECL
   [`group_mul p384_group (group_zpow p384_group Q a)
                          (group_zpow p384_group G_384 b)`;
    `group_pow p384_group G_384 (2 * idx + 1)`]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_POW;
               GENERATOR_IN_GROUP_CARRIER_384] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `dmul_plain_tabok G_384 32 gtv` THEN
    REWRITE_TAC[dmul_plain_tabok] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`G_384`; `idx:num`; `d:int`] DMUL_SIGNED_ENTRY) THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DMUL_ADD_ZPOW_RIGHT; GENERATOR_IN_GROUP_CARRIER_384]);;

(* ------------------------------------------------------------------------- *)
(* The table of odd multiples of the point: the additions, the batch         *)
(* inversion and the affine conversion, and the tactic for the mathematics   *)
(* of the table construction (see DMUL_PTABLE_POW_TAC and the following).    *)
(* ------------------------------------------------------------------------- *)

let DMUL_PLAIN_JADD_STEP = prove
 (`!Q k e t e'.
     Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\ k < 7 /\
     represents_plain_p384 (group_pow p384_group Q (2 * k + 1)) e /\
     represents_plain_p384 (group_pow p384_group Q 2) t /\
     (!P1 P2. represents_plain_p384 P1 e /\ represents_plain_p384 P2 t /\
              (P1 = P2 ==> P2 = NONE)
              ==> represents_plain_p384 (group_mul p384_group P1 P2) e')
     ==> represents_plain_p384 (group_pow p384_group Q (2 * (k + 1) + 1)) e'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`group_pow p384_group Q (2 * k + 1)`; `group_pow p384_group Q 2`]) THEN
  ASM_SIMP_TAC[DMUL_POW_ODD_NE_2; ARITH_RULE `k < 7 ==> k < 8`] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(2 * k + 1) + 2 = 2 * (k + 1) + 1`]);;

let DMUL_PLAIN_REP_POW_NZ = prove
 (`!Q k x y z.
     Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\ k < 8 /\
     represents_plain_p384 (group_pow p384_group Q (2 * k + 1)) (x,y,z)
     ==> ~(p_384 divides z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `z = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP DMUL_PLAIN_REPRESENTS_BOUNDS) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `k:num`] DMUL_POW_ODD_NE_ID) THEN
  ASM_REWRITE_TAC[P384_GROUP] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP DMUL_PLAIN_REPRESENTS_EQ_NONE) THEN
  ASM_REWRITE_TAC[]);;

let DMUL_PLAIN_BATCH_STEP = prove
 (`!a q b c d e.
     ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) a)
       (modular_decode(384,p_384) q) = ring_1 (integer_mod_ring p_384) /\
     modular_decode(384,p_384) q =
     ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) b)
       (modular_decode(384,p_384) c) /\
     modular_decode(384,p_384) d =
     ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) a)
       (modular_decode(384,p_384) b) /\
     modular_decode(384,p_384) e =
     ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) a)
       (modular_decode(384,p_384) c)
     ==> ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) d)
          (modular_decode(384,p_384) c) = ring_1 (integer_mod_ring p_384) /\
         ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) e)
          (modular_decode(384,p_384) b) = ring_1 (integer_mod_ring p_384)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))) THEN
  DISCH_TAC THEN MATCH_MP_TAC DMUL_BATCH_STEP_GEN THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
                  DMUL_PLAIN_DECODE_IN_CARRIER]);;

let DMUL_PLAIN_AFFINE_ENTRY = prove
 (`!P x y z iz iza izb ax ay.
     represents_plain_p384 P (x,y,z) /\
     ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) iz)
       (modular_decode(384,p_384) z) = ring_1 (integer_mod_ring p_384) /\
     modular_decode(384,p_384) iza =
     ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) iz)
       (modular_decode(384,p_384) iz) /\
     modular_decode(384,p_384) izb =
     ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) iza)
       (modular_decode(384,p_384) iz) /\
     ax < p_384 /\
     modular_decode(384,p_384) ax =
     ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) x)
       (modular_decode(384,p_384) iza) /\
     ay < p_384 /\
     modular_decode(384,p_384) ay =
     ring_mul (integer_mod_ring p_384) (modular_decode(384,p_384) y)
       (modular_decode(384,p_384) izb)
     ==> represents2_plain_p384 P (ax,ay)`,
  REWRITE_TAC[represents_plain_p384; represents2_plain_p384;
              tripled; paired] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (can (term_match []
    `weierstrass_of_jacobian f t = (P:(int#int)option)`) o concl)) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC DMUL_AFFINE_FIELD THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
                  DMUL_PLAIN_DECODE_IN_CARRIER]);;

let dmul_plain_nz t = vsubst [t,`t:num`] `~(p_384 divides t)`;;

(* The inverse computed by the modular inverse call: the inverse call        *)
(* leaves (if p_384 divides pz6 then 0 else inverse_mod p_384 pz6) = ip7.    *)

let DMUL_PLAIN_PTABLE_IP7_INV_TAC (asl,w as gl) =
  let nd = dmul_find_asm `~(p_384 divides pz6)` asl in
  let inv = MATCH_MP DMUL_PLAIN_INV_DECODE nd in
  let eq = snd(find (fun (_,th) ->
              let c = concl th in
              is_eq c && rhs c = `ip7:num` && is_cond(lhs c)) asl) in
  let eq' = REWRITE_RULE[nd] eq in
  ASSUME_TAC (REWRITE_RULE[eq'] inv) gl;;

let DMUL_PLAIN_PTABLE_MATH_TAC =
  let rep = `represents_plain_p384` and dec = `modular_decode(384,p_384)` in
  DMUL_PTABLE_POW_TAC rep DMUL_PLAIN_JADD_STEP THEN
  DMUL_PTABLE_BOUNDS_TAC rep DMUL_PLAIN_REP_POW_NZ
    DMUL_PLAIN_REPRESENTS_BOUNDS THEN
  REPEAT(DMUL_NZ_FWD_TAC dmul_plain_nz) THEN
  DMUL_PLAIN_PTABLE_IP7_INV_TAC THEN
  DMUL_PTABLE_BATCH_TAC dec DMUL_PLAIN_BATCH_STEP THEN
  DMUL_PTABLE_AFFINE_TAC rep dec DMUL_PLAIN_AFFINE_ENTRY THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* The two cases of the input point: z <> 0, and z = 0 (the point at         *)
(* infinity), where the code uses the scalar 0 and G in place of the point.  *)
(* ------------------------------------------------------------------------- *)

let DMUL_PLAIN_R_NONZERO = prove
 (`!x y z t.
     ~(z = 0) /\
     (!Q. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
          represents_plain_p384 Q (x,y,z) ==> dmul_plain_tabok Q 8 t)
     ==> !Q. Q IN group_carrier p384_group /\ represents_plain_p384 Q (x,y,z)
             ==> Q IN group_carrier p384_group /\ dmul_plain_tabok Q 8 t`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[P384_GROUP] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP DMUL_PLAIN_REPRESENTS_EQ_NONE) THEN
  ASM_REWRITE_TAC[]);;

let DMUL_PLAIN_R_ZERO = prove
 (`!gx gy t.
     represents2_plain_p384 G_384 (gx,gy) /\
     (!Q. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
          represents_plain_p384 Q (gx,gy,1) ==> dmul_plain_tabok Q 8 t)
     ==> !Q. Q = G_384
             ==> Q IN group_carrier p384_group /\ dmul_plain_tabok Q 8 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[DMUL_PLAIN_REPRESENTS_2; GENERATOR_IN_GROUP_CARRIER_384] THEN
  REWRITE_TAC[P384_GROUP; G_384; distinctness "option"]);;

let DMUL_PLAIN_FINAL_ZERO = prove
 (`!x y z n m t.
     z = 0 /\
     (!Q. Q = G_384
          ==> represents_plain_p384
               (group_mul p384_group (group_pow p384_group Q 0)
                                     (group_pow p384_group G_384 m)) t)
     ==> !P. P IN group_carrier p384_group /\ represents_plain_p384 P (x,y,z)
             ==> represents_plain_p384
                  (group_mul p384_group (group_pow p384_group P n)
                                        (group_pow p384_group G_384 m)) t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `G_384`)) THEN
  REWRITE_TAC[GROUP_POW_0] THEN DISCH_TAC THEN
  X_GEN_TAC `P:(int#int)option` THEN STRIP_TAC THEN
  SUBGOAL_THEN `P = group_id p384_group` SUBST1_TAC THENL
   [REWRITE_TAC[P384_GROUP] THEN ASM_MESON_TAC[DMUL_PLAIN_REPRESENTS_EQ_NONE];
    ASM_REWRITE_TAC[GROUP_POW_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The static table: from |- P = SOME(&x,&y) with numerals x, y < p_384,     *)
(* DMUL_PLAIN_REPRESENTS2_RULE proves |- represents2_plain_p384 P (x,y).     *)
(* ------------------------------------------------------------------------- *)

let DMUL_PLAIN_REPRESENTS2_SOME = prove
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

let DMUL_PLAIN_REPRESENTS2_RULE th =
  let p,r = dest_eq(concl th) in
  let x,y = dest_pair(rand r) in
  let tm = list_mk_comb(`represents2_plain_p384`,
                        [p; mk_pair(rand x,rand y)]) in
  prove(tm,REWRITE_TAC[DMUL_PLAIN_REPRESENTS2_SOME; th] THEN
           REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let DMUL_PLAIN_GTABLE_POINTS = map DMUL_PLAIN_REPRESENTS2_RULE DMUL_GPOWS;;

(* ------------------------------------------------------------------------- *)
(* The plain representation for the code-dependent proofs.                   *)
(* ------------------------------------------------------------------------- *)

let dmul_plain_representation =
  { dmr_represents = `represents_plain_p384`;
    dmr_represents2 = `represents2_plain_p384`;
    dmr_tabok = `dmul_plain_tabok`;
    dmr_one = `1`; dmr_one_th = DMUL_PLAIN_ONE;
    dmr_gtable_points = DMUL_PLAIN_GTABLE_POINTS;
    dmr_tabok_memory = DMUL_PLAIN_TABOK_MEMORY;
    dmr_represents_zero = DMUL_PLAIN_REPRESENTS_ZERO;
    dmr_inv_double = DMUL_PLAIN_INV_DOUBLE;
    dmr_inv_addq = DMUL_PLAIN_INV_ADDQ;
    dmr_inv_addg = DMUL_PLAIN_INV_ADDG;
    dmr_r_nonzero = DMUL_PLAIN_R_NONZERO;
    dmr_r_zero = DMUL_PLAIN_R_ZERO;
    dmr_final_zero = DMUL_PLAIN_FINAL_ZERO;
    dmr_signed = DMUL_PLAIN_REPRESENTS2_SIGNED;
    dmr_addchk_prelude_tac =
      DMUL_ADDCHK_PRELUDE_TAC `represents2_plain_p384` represents2_plain_p384
        DMUL_PLAIN_REPRESENTS2_SIGNED;
    dmr_addchk_eq_tac = DMUL_PLAIN_ADDCHK_EQ_TAC;
    dmr_mul_step_tac =
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DMUL_PLAIN_MUL_STEP);
    dmr_mul_result_tac = DMUL_PLAIN_MUL_RESULT_TAC;
    dmr_ptable_math_tac = DMUL_PLAIN_PTABLE_MATH_TAC };;

(* ========================================================================= *)
(* Part 3: the Montgomery representation, used by the four                   *)
(* p384_montjscalarmuldouble proofs. Coordinates are numbers < p_384 decoded *)
(* by montgomery_decode(384,p_384), i.e. x represents x / 2^384 mod p_384.   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The representations of Jacobian triples and affine pairs, as in the       *)
(* proofs of the Montgomery point operations (the same text, so a later      *)
(* definition by one of them is a benign redefinition), and of tables of     *)
(* odd multiples, as for the plain representation.                           *)
(* ------------------------------------------------------------------------- *)

let represents_p384 = new_definition
 `represents_p384 P (x,y,z) <=>
        x < p_384 /\ y < p_384 /\ z < p_384 /\
        weierstrass_of_jacobian (integer_mod_ring p_384)
         (tripled (montgomery_decode (384,p_384)) (x,y,z)) = P`;;

let represents2_p384 = new_definition
 `represents2_p384 P (x,y) <=>
        x < p_384 /\ y < p_384 /\
        SOME(paired (montgomery_decode (384,p_384)) (x,y)) = P`;;

let dmul_mont_tabok = new_definition
 `dmul_mont_tabok P n t <=>
        !j. j < n
            ==> represents2_p384 (group_pow p384_group P (2 * j + 1))
                 ((t DIV 2 EXP (768 * j)) MOD 2 EXP 384,
                  (t DIV 2 EXP (768 * j + 384)) MOD 2 EXP 384)`;;

let DMUL_MONT_ONE = prove
 (`bignum_of_wordlist
    [word 18446744069414584321; word 4294967295; word 1; word 0; word 0;
     word 0] = 2 EXP 384 MOD p_384`,
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Points: no point of the group has y = 0, the point at infinity, G, the    *)
(* coordinates in the field, the bounds, and the negation of an affine       *)
(* point (the signed table entries).                                         *)
(* ------------------------------------------------------------------------- *)

let DMUL_MONT_Y_NONZERO = prove
 (`!P x y. P IN group_carrier p384_group /\ represents2_p384 P (x,y)
           ==> ~(y = 0)`,
  REWRITE_TAC[represents2_p384; paired; montgomery_decode] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HMB_P384_Y_NONZERO) THEN
  ASM_CASES_TAC `y = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; INT_REM_ZERO]);;

let DMUL_MONT_REPRESENTS_EQ_NONE = prove
 (`!P x y z. represents_p384 P (x,y,z) ==> (P = NONE <=> z = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[represents_p384; tripled] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[weierstrass_of_jacobian; montgomery_decode;
              INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[INT_REM_EQ_0; GSYM num_divides] THEN
  SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_P384] THEN
  SUBGOAL_THEN `~(p_384 divides inverse_mod p_384 (2 EXP 384))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[p_384] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
    CONV_TAC(RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ASM_SIMP_TAC[DIVIDES_EQ_ZERO]] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]);;

let DMUL_MONT_REPRESENTS_2 = prove
 (`!P x y. represents_p384 P (x,y,(2 EXP 384) MOD p_384) <=>
           represents2_p384 P (x,y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[represents2_p384; represents_p384] THEN
  REWRITE_TAC[paired; tripled; weierstrass_of_jacobian] THEN
  REWRITE_TAC[montgomery_decode; INTEGER_MOD_RING_CLAUSES; p_384] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[ring_div; RING_INV_INTEGER_MOD_RING;
              INTEGER_MOD_RING_CLAUSES; COPRIME_1] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
  REWRITE_TAC[INT_MUL_RID] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[]);;

let DMUL_MONT_DECODE_IN_CARRIER = prove
 (`!k p n. montgomery_decode (k,p) n IN ring_carrier (integer_mod_ring p)`,
  REWRITE_TAC[montgomery_decode; INTEGER_MOD_RING_CARRIER_REM]);;

let DMUL_MONT_REPRESENTS_BOUNDS = prove
 (`!P x y z. represents_p384 P (x,y,z)
             ==> x < p_384 /\ y < p_384 /\ z < p_384`,
  SIMP_TAC[represents_p384]);;

let DMUL_MONT_REPRESENTS_ZERO = prove
 (`!a s. read (memory :> bytes(a,144)) s = 0
         ==> represents_p384 (group_id p384_group)
               (bignum_triple_from_memory (a,6) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `bignum_triple_from_memory (a,6) s = (0,0,0)` SUBST1_TAC THENL
   [REWRITE_TAC[bignum_triple_from_memory; BIGNUM_FROM_MEMORY_BYTES;
                PAIR_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(AP_TERM `\n. n MOD 2 EXP (8 * 48)` th) THEN
      MP_TAC(AP_TERM `\n. (n DIV 2 EXP (8 * 48)) MOD 2 EXP (8 * 48)` th) THEN
      MP_TAC(AP_TERM `\n. (n DIV 2 EXP (8 * 96)) MOD 2 EXP (8 * 48)` th)) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    REWRITE_TAC[represents_p384; P384_GROUP; tripled; weierstrass_of_jacobian;
                montgomery_decode; INTEGER_MOD_RING_CLAUSES; MULT_CLAUSES;
                INT_REM_ZERO; INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV]);;

let DMUL_MONT_REPRESENTS2_NEG = prove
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

let DMUL_MONT_REPRESENTS2_SIGNED = prove
 (`!E tx ty neg.
        E IN group_carrier p384_group /\ represents2_p384 E (tx,ty)
        ==> (if neg then group_inv p384_group E else E)
            IN group_carrier p384_group /\
            represents2_p384 (if neg then group_inv p384_group E else E)
                             (tx,if neg then p_384 - ty else ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BOOL_CASES_TAC `neg:bool` THEN
  ASM_SIMP_TAC[GROUP_INV] THEN MATCH_MP_TAC DMUL_MONT_REPRESENTS2_NEG THEN
  ASM_MESON_TAC[DMUL_MONT_Y_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* Montgomery multiplication and inversion in terms of decoded values.       *)
(* ------------------------------------------------------------------------- *)

let DMUL_MONT_INVERSE_R = prove
 (`(2 EXP 384 * inverse_mod p_384 (2 EXP 384) == 1) (mod p_384)`,
  REWRITE_TAC[CONG; p_384] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)));;

let DMUL_MONT_MUL_DECODE = prove
 (`!a b. montgomery_decode(384,p_384)
           ((inverse_mod p_384 (2 EXP 384) * a * b) MOD p_384) =
         ring_mul (integer_mod_ring p_384)
           (montgomery_decode(384,p_384) a) (montgomery_decode(384,p_384) b)`,
  REWRITE_TAC[montgomery_decode; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let DMUL_MONT_DECODE_INJ = prove
 (`!a b. a < p_384 /\ b < p_384
         ==> (montgomery_decode(384,p_384) a =
              montgomery_decode(384,p_384) b <=> a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  REWRITE_TAC[montgomery_decode; INT_REM_EQ] THEN
  DISCH_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p_384` THEN
  ASM_REWRITE_TAC[num_congruent] THEN
  MP_TAC DMUL_MONT_INVERSE_R THEN REWRITE_TAC[num_congruent] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INTEGER_RULE);;

let DMUL_MONT_DECODE_EQ_0 = prove
 (`!a. a < p_384 ==> (montgomery_decode(384,p_384) a = &0 <=> a = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `0`] DMUL_MONT_DECODE_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_384] THEN ARITH_TAC;
                  DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[montgomery_decode; MULT_CLAUSES; INT_REM_ZERO]);;

let DMUL_MONT_MUL_BOUND = prove
 (`!a b. a <= p_384 /\ b <= p_384 ==> a * b <= 2 EXP 384 * p_384`,
  REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `p_384 * p_384` THEN
  ASM_SIMP_TAC[LE_MULT2] THEN REWRITE_TAC[LE_MULT_RCANCEL; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let DMUL_MOD_P384_LE = prove
 (`!n. n MOD p_384 <= p_384`,
  GEN_TAC THEN MATCH_MP_TAC LT_IMP_LE THEN
  REWRITE_TAC[MOD_LT_EQ; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let DMUL_P384_NDIVIDES_INVR = prove
 (`~(p_384 divides inverse_mod p_384 (2 EXP 384))`,
  REWRITE_TAC[p_384] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
  CONV_TAC(RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let DMUL_P384_NDIVIDES = prove
 (`!a. a < p_384 /\ ~(a = 0) ==> ~(p_384 divides a)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  ASM_ARITH_TAC);;

let DMUL_MONT_MUL_DISCH = prove
 (`!a b w.
     a < p_384 /\ b < p_384 /\
     (a * b <= 2 EXP 384 * p_384
      ==> w = (inverse_mod p_384 (2 EXP 384) * a * b) MOD p_384)
     ==> w < p_384 /\
         (~(a = 0) /\ ~(b = 0) ==> ~(w = 0)) /\
         montgomery_decode(384,p_384) w =
         ring_mul (integer_mod_ring p_384)
           (montgomery_decode(384,p_384) a)
           (montgomery_decode(384,p_384) b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC DMUL_MONT_MUL_BOUND THEN ASM_SIMP_TAC[LT_IMP_LE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DMUL_MONT_MUL_DECODE; MOD_LT_EQ] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM DIVIDES_MOD] THEN
  SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_P384] THEN
  ASM_SIMP_TAC[DMUL_P384_NDIVIDES_INVR; DMUL_P384_NDIVIDES]);;

let DMUL_MONT_INV_DECODE = prove
 (`!n. n < p_384 /\ ~(n = 0)
       ==> ring_mul (integer_mod_ring p_384)
            (montgomery_decode(384,p_384)
               ((2 EXP 768 * inverse_mod p_384 n) MOD p_384))
            (montgomery_decode(384,p_384) n) =
           ring_1 (integer_mod_ring p_384)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n * inverse_mod p_384 n == 1) (mod p_384)` MP_TAC THENL
   [MATCH_MP_TAC INVERSE_MOD_RMUL THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P384; DMUL_P384_NDIVIDES];
    ALL_TAC] THEN
  MP_TAC DMUL_MONT_INVERSE_R THEN
  REWRITE_TAC[montgomery_decode; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM; num_congruent] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[ARITH_RULE `768 = 384 + 384`; INT_POW_ADD] THEN
  SPEC_TAC(`&(inverse_mod p_384 (2 EXP 384)):int`,`a:int`) THEN
  SPEC_TAC(`&(inverse_mod p_384 n):int`,`c:int`) THEN
  SPEC_TAC(`(&2 pow 384):int`,`b:int`) THEN
  SPEC_TAC(`&n:int`,`d:int`) THEN SPEC_TAC(`&p_384:int`,`p:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The checked mixed addition: the comparison of the accumulator with the    *)
(* table entry, with the results of the Montgomery multiplications as the    *)
(* conditional equations left by their simulation.                           *)
(* ------------------------------------------------------------------------- *)

let DMUL_MONT_ADDCHK_COMPARE = prove
 (`!Q E x y z tx ty zz2 zz3 v.
        E IN group_carrier p384_group /\
        represents_p384 Q (x,y,z) /\ represents2_p384 E (tx,ty) /\
        zz2 = (inverse_mod p_384 (2 EXP 384) * z * z) MOD p_384 /\
        zz3 = (inverse_mod p_384 (2 EXP 384) * zz2 * z) MOD p_384 /\
        v = (inverse_mod p_384 (2 EXP 384) * ty * zz3) MOD p_384
        ==> (Q = E ==> v = y) /\
            (Q = group_inv p384_group E ==> ~(v = y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ty = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DMUL_MONT_Y_NONZERO]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[represents_p384; represents2_p384;
                              tripled; paired]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  SUBGOAL_THEN `v < p_384` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ] THEN REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`v:num`; `y:num`] DMUL_MONT_DECODE_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `~(montgomery_decode(384,p_384) ty = ring_0 (integer_mod_ring p_384))`
  MP_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; DMUL_MONT_DECODE_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[DMUL_MONT_MUL_DECODE] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rand o concl))) THEN
  REWRITE_TAC[P384_GROUP; weierstrass_neg; weierstrass_of_jacobian] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  STRIP_TAC THEN CONJ_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC DMUL_FIELD_LEMMA_A; MATCH_MP_TAC DMUL_FIELD_LEMMA_B] THEN
  ASM_REWRITE_TAC[DMUL_MONT_DECODE_IN_CARRIER; FIELD_INTEGER_MOD_RING;
                  PRIME_P384; DMUL_RING_CHAR_2]);;

let DMUL_MONT_ADDCHK_EQ = prove
 (`!Q E x y z tx ty t1 t2 zz2 zz3 v.
        Q IN group_carrier p384_group /\ E IN group_carrier p384_group /\
        represents_p384 Q (x,y,z) /\ represents2_p384 E (tx,ty) /\
        (~(Q = E) ==> represents_p384 (group_mul p384_group Q E) (t1,t2,0)) /\
        zz2 = (inverse_mod p_384 (2 EXP 384) * z * z) MOD p_384 /\
        zz3 = (inverse_mod p_384 (2 EXP 384) * zz2 * z) MOD p_384 /\
        v = (inverse_mod p_384 (2 EXP 384) * ty * zz3) MOD p_384
        ==> (Q = E <=> v = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `E:(int#int)option`; `x:num`; `y:num`;
                `z:num`; `tx:num`; `ty:num`; `zz2:num`; `zz3:num`; `v:num`]
         DMUL_MONT_ADDCHK_COMPARE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(~p ==> q) ==> (p ==> r) /\ (q ==> ~r) ==> (p <=> r)`) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DMUL_MONT_REPRESENTS_EQ_NONE) THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 P384_GROUP))] THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
  ASM_REWRITE_TAC[]);;

let DMUL_MONT_ADDCHK_EQ_COND = prove
 (`!Q E x y z tx ty t1 t2 zz2 zz3 v.
        Q IN group_carrier p384_group /\ E IN group_carrier p384_group /\
        represents_p384 Q (x,y,z) /\ represents2_p384 E (tx,ty) /\
        (~(Q = E) ==> represents_p384 (group_mul p384_group Q E) (t1,t2,0)) /\
        (z * z <= 2 EXP 384 * p_384
         ==> zz2 = (inverse_mod p_384 (2 EXP 384) * z * z) MOD p_384) /\
        (zz2 * z <= 2 EXP 384 * p_384
         ==> zz3 = (inverse_mod p_384 (2 EXP 384) * zz2 * z) MOD p_384) /\
        (ty * zz3 <= 2 EXP 384 * p_384
         ==> v = (inverse_mod p_384 (2 EXP 384) * ty * zz3) MOD p_384)
        ==> (Q = E <=> v = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `z < p_384 /\ ty < p_384` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[represents_p384; represents2_p384;
                                tripled; paired]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `zz2 = (inverse_mod p_384 (2 EXP 384) * z * z) MOD p_384`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC DMUL_MONT_MUL_BOUND THEN
    ASM_SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `zz3 = (inverse_mod p_384 (2 EXP 384) * zz2 * z) MOD p_384`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC DMUL_MONT_MUL_BOUND THEN
    ASM_REWRITE_TAC[DMUL_MOD_P384_LE] THEN ASM_SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `v = (inverse_mod p_384 (2 EXP 384) * ty * zz3) MOD p_384`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC DMUL_MONT_MUL_BOUND THEN
    ASM_REWRITE_TAC[DMUL_MOD_P384_LE] THEN ASM_SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC DMUL_MONT_ADDCHK_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `z:num`; `tx:num`; `ty:num`; `t1:num`; `t2:num`;
    `zz2:num`; `zz3:num`] THEN
  ASM_REWRITE_TAC[]);;

let DMUL_MONT_ADDCHK_EQ_TAC = DMUL_ADDCHK_EQ_TAC DMUL_MONT_ADDCHK_EQ_COND;;

(* ------------------------------------------------------------------------- *)
(* The main loop: tables in memory, and folding one doubling or one signed   *)
(* table addition into the invariant.                                        *)
(* ------------------------------------------------------------------------- *)

let DMUL_MONT_TABOK_MEMORY = prove
 (`!a n s P.
        (!j. j < n
             ==> represents2_p384 (group_pow p384_group P (2 * j + 1))
                  (bignum_from_memory (word_add a (word(96 * j)),6) s,
                   bignum_from_memory (word_add a (word(96 * j + 48)),6) s))
        ==> dmul_mont_tabok P n (read (memory :> bytes(a,96 * n)) s)`,
  let v = `read (memory :> bytes(a,96 * n)) s` in
  REPEAT GEN_TAC THEN REWRITE_TAC[dmul_mont_tabok] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `96 * n`; v; `j:num`; rand v]
         DMUL_READ_TABLE_ENTRY) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

let DMUL_MONT_INV_DOUBLE = prove
 (`!(R:(int#int)option->bool) atv a b t t'.
     (!Q. R Q ==> Q IN group_carrier p384_group /\ dmul_mont_tabok Q 8 atv /\
                  represents_p384
                   (group_mul p384_group (group_zpow p384_group Q a)
                                         (group_zpow p384_group G_384 b)) t) /\
     (!P. represents_p384 P t
          ==> represents_p384 (group_mul p384_group P P) t')
     ==> !Q. R Q ==> Q IN group_carrier p384_group /\
                     dmul_mont_tabok Q 8 atv /\
                     represents_p384
                      (group_mul p384_group
                        (group_zpow p384_group Q (&2 * a))
                        (group_zpow p384_group G_384 (&2 * b))) t'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "dbl")) THEN
  X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
  REMOVE_THEN "inv" (MP_TAC o SPEC `Q:(int#int)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "dbl" (MP_TAC o SPEC
   `group_mul p384_group (group_zpow p384_group Q a)
                         (group_zpow p384_group G_384 b)`) THEN
  ASM_SIMP_TAC[DMUL_DOUBLE_ZPOW; GENERATOR_IN_GROUP_CARRIER_384]);;

let DMUL_MONT_INV_ADDQ = prove
 (`!(R:(int#int)option->bool) atv a b d idx t t'.
     idx < 8 /\ (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     (!Q. R Q ==> Q IN group_carrier p384_group /\ dmul_mont_tabok Q 8 atv /\
                  represents_p384
                   (group_mul p384_group (group_zpow p384_group Q a)
                                         (group_zpow p384_group G_384 b)) t) /\
     (!Q E. Q IN group_carrier p384_group /\ represents_p384 Q t /\
            E IN group_carrier p384_group /\
            represents2_p384 E
             ((atv DIV 2 EXP (768 * idx)) MOD 2 EXP 384,
              (atv DIV 2 EXP (768 * idx + 384)) MOD 2 EXP 384)
            ==> represents_p384
                 (group_mul p384_group Q
                    (if d < &0 then group_inv p384_group E else E)) t')
     ==> !Q. R Q ==> Q IN group_carrier p384_group /\
                     dmul_mont_tabok Q 8 atv /\
                     represents_p384
                      (group_mul p384_group
                        (group_zpow p384_group Q (a + d))
                        (group_zpow p384_group G_384 b)) t'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "add")))) THEN
  X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
  REMOVE_THEN "inv" (MP_TAC o SPEC `Q:(int#int)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "add" (MP_TAC o SPECL
   [`group_mul p384_group (group_zpow p384_group Q a)
                          (group_zpow p384_group G_384 b)`;
    `group_pow p384_group Q (2 * idx + 1)`]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_POW;
               GENERATOR_IN_GROUP_CARRIER_384] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `dmul_mont_tabok Q 8 atv` THEN
    REWRITE_TAC[dmul_mont_tabok] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `idx:num`; `d:int`]
         DMUL_SIGNED_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DMUL_ADD_ZPOW_LEFT; GENERATOR_IN_GROUP_CARRIER_384]);;

let DMUL_MONT_INV_ADDG = prove
 (`!(R:(int#int)option->bool) atv gtv a b d idx t t'.
     idx < 32 /\ (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     dmul_mont_tabok G_384 32 gtv /\
     (!Q. R Q ==> Q IN group_carrier p384_group /\ dmul_mont_tabok Q 8 atv /\
                  represents_p384
                   (group_mul p384_group (group_zpow p384_group Q a)
                                         (group_zpow p384_group G_384 b)) t) /\
     (!Q E. Q IN group_carrier p384_group /\ represents_p384 Q t /\
            E IN group_carrier p384_group /\
            represents2_p384 E
             ((gtv DIV 2 EXP (768 * idx)) MOD 2 EXP 384,
              (gtv DIV 2 EXP (768 * idx + 384)) MOD 2 EXP 384)
            ==> represents_p384
                 (group_mul p384_group Q
                    (if d < &0 then group_inv p384_group E else E)) t')
     ==> !Q. R Q ==> Q IN group_carrier p384_group /\
                     dmul_mont_tabok Q 8 atv /\
                     represents_p384
                      (group_mul p384_group
                        (group_zpow p384_group Q a)
                        (group_zpow p384_group G_384 (b + d))) t'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "add"))))) THEN
  X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
  REMOVE_THEN "inv" (MP_TAC o SPEC `Q:(int#int)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "add" (MP_TAC o SPECL
   [`group_mul p384_group (group_zpow p384_group Q a)
                          (group_zpow p384_group G_384 b)`;
    `group_pow p384_group G_384 (2 * idx + 1)`]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_POW;
               GENERATOR_IN_GROUP_CARRIER_384] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `dmul_mont_tabok G_384 32 gtv` THEN
    REWRITE_TAC[dmul_mont_tabok] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`G_384`; `idx:num`; `d:int`] DMUL_SIGNED_ENTRY) THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DMUL_ADD_ZPOW_RIGHT; GENERATOR_IN_GROUP_CARRIER_384]);;

(* ------------------------------------------------------------------------- *)
(* The table of odd multiples of the point: the additions, the batch         *)
(* inversion and the affine conversion, and the tactic for the mathematics   *)
(* of the table construction (see DMUL_PTABLE_POW_TAC and the following).    *)
(* ------------------------------------------------------------------------- *)

let DMUL_MONT_JADD_STEP = prove
 (`!Q k e t e'.
     Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\ k < 7 /\
     represents_p384 (group_pow p384_group Q (2 * k + 1)) e /\
     represents_p384 (group_pow p384_group Q 2) t /\
     (!P1 P2. represents_p384 P1 e /\ represents_p384 P2 t /\
              (P1 = P2 ==> P2 = NONE)
              ==> represents_p384 (group_mul p384_group P1 P2) e')
     ==> represents_p384 (group_pow p384_group Q (2 * (k + 1) + 1)) e'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`group_pow p384_group Q (2 * k + 1)`; `group_pow p384_group Q 2`]) THEN
  ASM_SIMP_TAC[DMUL_POW_ODD_NE_2; ARITH_RULE `k < 7 ==> k < 8`] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(2 * k + 1) + 2 = 2 * (k + 1) + 1`]);;

let DMUL_MONT_REP_POW_NZ = prove
 (`!Q k x y z.
     Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\ k < 8 /\
     represents_p384 (group_pow p384_group Q (2 * k + 1)) (x,y,z)
     ==> ~(z = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `k:num`] DMUL_POW_ODD_NE_ID) THEN
  ASM_REWRITE_TAC[P384_GROUP] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP DMUL_MONT_REPRESENTS_EQ_NONE) THEN
  ASM_REWRITE_TAC[]);;

let DMUL_MONT_BATCH_STEP = prove
 (`!a q b c d e.
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) a)
       (montgomery_decode(384,p_384) q) = ring_1 (integer_mod_ring p_384) /\
     montgomery_decode(384,p_384) q =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) b)
       (montgomery_decode(384,p_384) c) /\
     montgomery_decode(384,p_384) d =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) a)
       (montgomery_decode(384,p_384) b) /\
     montgomery_decode(384,p_384) e =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) a)
       (montgomery_decode(384,p_384) c)
     ==> ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) d)
          (montgomery_decode(384,p_384) c) = ring_1 (integer_mod_ring p_384) /\
         ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) e)
          (montgomery_decode(384,p_384) b) = ring_1 (integer_mod_ring p_384)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))) THEN
  DISCH_TAC THEN MATCH_MP_TAC DMUL_BATCH_STEP_GEN THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
                  DMUL_MONT_DECODE_IN_CARRIER]);;

let DMUL_MONT_AFFINE_ENTRY = prove
 (`!P x y z iz iza izb ax ay.
     represents_p384 P (x,y,z) /\
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) iz)
       (montgomery_decode(384,p_384) z) = ring_1 (integer_mod_ring p_384) /\
     montgomery_decode(384,p_384) iza =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) iz)
       (montgomery_decode(384,p_384) iz) /\
     montgomery_decode(384,p_384) izb =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) iza)
       (montgomery_decode(384,p_384) iz) /\
     ax < p_384 /\
     montgomery_decode(384,p_384) ax =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) x)
       (montgomery_decode(384,p_384) iza) /\
     ay < p_384 /\
     montgomery_decode(384,p_384) ay =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) y)
       (montgomery_decode(384,p_384) izb)
     ==> represents2_p384 P (ax,ay)`,
  REWRITE_TAC[represents_p384; represents2_p384; tripled; paired] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (can (term_match []
    `weierstrass_of_jacobian f t = (P:(int#int)option)`) o concl)) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC DMUL_AFFINE_FIELD THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
                  DMUL_MONT_DECODE_IN_CARRIER]);;

let dmul_mont_nz t = mk_neg(mk_eq(t,`0`));;

(* Discharge one conditional Montgomery multiplication whose inputs are
   known to be reduced. *)

let DMUL_MONT_MUL_FWD_TAC (asl,w as gl) =
  let pat = `a * b <= 2 EXP 384 * p_384
             ==> w = (inverse_mod p_384 (2 EXP 384) * a * b) MOD p_384` in
  let has t = exists (fun (_,th) -> concl th = dmul_lt t) asl in
  let ok (_,th) =
    try let i = term_match [] pat (concl th) in
        has (instantiate i `a:num`) && has (instantiate i `b:num`)
    with Failure _ -> false in
  let _,th = try find ok asl
             with Failure _ -> failwith "DMUL_MONT_MUL_FWD_TAC" in
  let i = term_match [] pat (concl th) in
  let a = instantiate i `a:num` and b = instantiate i `b:num` in
  let res = MATCH_MP DMUL_MONT_MUL_DISCH
    (end_itlist CONJ [dmul_find_asm (dmul_lt a) asl;
                      dmul_find_asm (dmul_lt b) asl; th]) in
  (UNDISCH_THEN (concl th) (K ALL_TAC) THEN STRIP_ASSUME_TAC res) gl;;

(* The inverse computed by the modular inverse call. *)

let DMUL_MONT_PTABLE_IP7_TAC =
  SUBGOAL_THEN `ip7 < p_384` ASSUME_TAC THENL
   [EXPAND_TAC "ip7" THEN COND_CASES_TAC THEN REWRITE_TAC[MOD_LT_EQ] THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

let DMUL_MONT_PTABLE_IP7_INV_TAC (asl,w as gl) =
  let lt = dmul_find_asm `pz6 < p_384` asl
  and nz = dmul_find_asm `~(pz6 = 0)` asl in
  let nd = MATCH_MP DMUL_P384_NDIVIDES (CONJ lt nz) in
  let inv = MATCH_MP DMUL_MONT_INV_DECODE (CONJ lt nz) in
  let eq = snd(find (fun (_,th) ->
              is_eq(concl th) && rhs(concl th) = `ip7:num`) asl) in
  let eq' = REWRITE_RULE[nd] eq in
  ASSUME_TAC (REWRITE_RULE[eq'] inv) gl;;

let DMUL_MONT_PTABLE_MATH_TAC =
  let rep = `represents_p384` and dec = `montgomery_decode(384,p_384)` in
  DMUL_PTABLE_POW_TAC rep DMUL_MONT_JADD_STEP THEN
  DMUL_PTABLE_BOUNDS_TAC rep DMUL_MONT_REP_POW_NZ
    DMUL_MONT_REPRESENTS_BOUNDS THEN
  DMUL_MONT_PTABLE_IP7_TAC THEN
  REPEAT DMUL_MONT_MUL_FWD_TAC THEN REPEAT(DMUL_NZ_FWD_TAC dmul_mont_nz) THEN
  DMUL_MONT_PTABLE_IP7_INV_TAC THEN
  DMUL_PTABLE_BATCH_TAC dec DMUL_MONT_BATCH_STEP THEN
  DMUL_PTABLE_AFFINE_TAC rep dec DMUL_MONT_AFFINE_ENTRY THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* The two cases of the input point: z <> 0, and z = 0 (the point at         *)
(* infinity), where the code uses the scalar 0 and G in place of the point.  *)
(* ------------------------------------------------------------------------- *)

let DMUL_MONT_R_NONZERO = prove
 (`!x y z t.
     ~(z = 0) /\
     (!Q. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
          represents_p384 Q (x,y,z) ==> dmul_mont_tabok Q 8 t)
     ==> !Q. Q IN group_carrier p384_group /\ represents_p384 Q (x,y,z)
             ==> Q IN group_carrier p384_group /\ dmul_mont_tabok Q 8 t`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[P384_GROUP] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP DMUL_MONT_REPRESENTS_EQ_NONE) THEN
  ASM_REWRITE_TAC[]);;

let DMUL_MONT_R_ZERO = prove
 (`!gx gy t.
     represents2_p384 G_384 (gx,gy) /\
     (!Q. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
          represents_p384 Q (gx,gy,2 EXP 384 MOD p_384)
          ==> dmul_mont_tabok Q 8 t)
     ==> !Q. Q = G_384
             ==> Q IN group_carrier p384_group /\ dmul_mont_tabok Q 8 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[DMUL_MONT_REPRESENTS_2; GENERATOR_IN_GROUP_CARRIER_384] THEN
  REWRITE_TAC[P384_GROUP; G_384; distinctness "option"]);;

let DMUL_MONT_FINAL_ZERO = prove
 (`!x y z n m t.
     z = 0 /\
     (!Q. Q = G_384
          ==> represents_p384
               (group_mul p384_group (group_pow p384_group Q 0)
                                     (group_pow p384_group G_384 m)) t)
     ==> !P. P IN group_carrier p384_group /\ represents_p384 P (x,y,z)
             ==> represents_p384
                  (group_mul p384_group (group_pow p384_group P n)
                                        (group_pow p384_group G_384 m)) t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `G_384`)) THEN
  REWRITE_TAC[GROUP_POW_0] THEN DISCH_TAC THEN
  X_GEN_TAC `P:(int#int)option` THEN STRIP_TAC THEN
  SUBGOAL_THEN `P = group_id p384_group` SUBST1_TAC THENL
   [REWRITE_TAC[P384_GROUP] THEN ASM_MESON_TAC[DMUL_MONT_REPRESENTS_EQ_NONE];
    ASM_REWRITE_TAC[GROUP_POW_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The static table, which holds the Montgomery forms (2^384 * x) mod p_384  *)
(* and (2^384 * y) mod p_384 of the coordinates: from |- P = SOME(&x,&y)     *)
(* with numerals x, y < p_384, DMUL_MONT_REPRESENTS2_RULE proves             *)
(* |- represents2_p384 P (xm,ym) with xm, ym the numerals of the Montgomery  *)
(* forms.                                                                    *)
(* ------------------------------------------------------------------------- *)

let DMUL_MONT_DECODE_ENCODE = prove
 (`!x. x < p_384
       ==> montgomery_decode (384,p_384) ((2 EXP 384 * x) MOD p_384) = &x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`384`; `p_384`; `&x:int`] MONTGOMERY_DECODE_ENCODE) THEN
  REWRITE_TAC[montgomery_encode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM;
              NUM_OF_INT_OF_NUM; HMB_P384_NZ; INT_POS] THEN
  ASM_REWRITE_TAC[]);;

let DMUL_MONT_REPRESENTS2_SOME = prove
 (`!P x y. x < p_384 /\ y < p_384 /\ P = SOME(&x,&y)
           ==> represents2_p384 P ((2 EXP 384 * x) MOD p_384,
                                   (2 EXP 384 * y) MOD p_384)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[represents2_p384; paired; DMUL_MONT_DECODE_ENCODE] THEN
  REWRITE_TAC[MOD_LT_EQ; HMB_P384_NZ]);;

let DMUL_MONT_REPRESENTS2_RULE =
  let red = REWRITE_CONV[p_384] THENC NUM_REDUCE_CONV in
  fun th ->
    let p,r = dest_eq(concl th) in
    let x,y = dest_pair(rand r) in
    let th1 = SPECL [p; rand x; rand y] DMUL_MONT_REPRESENTS2_SOME in
    let ant = lhand(concl th1) in
    let th2 = MP th1 (CONJ (EQT_ELIM(red(lhand ant)))
                       (CONJ (EQT_ELIM(red(lhand(rand ant)))) th)) in
    CONV_RULE(RAND_CONV(BINOP_CONV red)) th2;;

let DMUL_MONT_GTABLE_POINTS = map DMUL_MONT_REPRESENTS2_RULE DMUL_GPOWS;;

(* ------------------------------------------------------------------------- *)
(* The Montgomery representation for the code-dependent proofs.              *)
(* ------------------------------------------------------------------------- *)

let dmul_mont_representation =
  { dmr_represents = `represents_p384`;
    dmr_represents2 = `represents2_p384`;
    dmr_tabok = `dmul_mont_tabok`;
    dmr_one = `2 EXP 384 MOD p_384`; dmr_one_th = DMUL_MONT_ONE;
    dmr_gtable_points = DMUL_MONT_GTABLE_POINTS;
    dmr_tabok_memory = DMUL_MONT_TABOK_MEMORY;
    dmr_represents_zero = DMUL_MONT_REPRESENTS_ZERO;
    dmr_inv_double = DMUL_MONT_INV_DOUBLE;
    dmr_inv_addq = DMUL_MONT_INV_ADDQ;
    dmr_inv_addg = DMUL_MONT_INV_ADDG;
    dmr_r_nonzero = DMUL_MONT_R_NONZERO;
    dmr_r_zero = DMUL_MONT_R_ZERO;
    dmr_final_zero = DMUL_MONT_FINAL_ZERO;
    dmr_signed = DMUL_MONT_REPRESENTS2_SIGNED;
    dmr_addchk_prelude_tac =
      DMUL_ADDCHK_PRELUDE_TAC `represents2_p384` represents2_p384
        DMUL_MONT_REPRESENTS2_SIGNED;
    dmr_addchk_eq_tac = DMUL_MONT_ADDCHK_EQ_TAC;
    dmr_mul_step_tac = ALL_TAC;
    dmr_mul_result_tac = K ALL_TAC;
    dmr_ptable_math_tac = DMUL_MONT_PTABLE_MATH_TAC };;
