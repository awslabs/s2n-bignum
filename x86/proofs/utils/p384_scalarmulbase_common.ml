(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared part of the proofs of the four x86 P-384 fixed-base scalar         *)
(* multiplications p384_{j,montj}scalarmulbase{_alt,}, which compute n * G   *)
(* by the folded signed comb of common/p384_signed_comb.ml. The four codes   *)
(* have the same main code (up to call targets and the stack frame: 600      *)
(* bytes below the main RSP for the plain pair, 504 for the Montgomery       *)
(* pair) and two local routines, a doubling and a mixed addition, that also  *)
(* scan a window of the precomputed table for the next entry: with SSE2 and  *)
(* calls to local copies of bignum_{mul,sqr}_p384_alt (or the montmul and    *)
(* montsqr ones) in the _alt versions, with AVX2 and the non-alt field       *)
(* operations in the others.                                                 *)
(*                                                                           *)
(* This file has what the proofs share:                                      *)
(*  - the few definitions and lemmas of the point-operation proofs that are  *)
(*    used, copied (the point operations themselves are not used);           *)
(*  - the two point representations (plain and Montgomery Jacobian) as       *)
(*    values of type hmb_repr, with the table entries from HMB_ENTRY_THM;    *)
(*  - the digit computation of the main code, as a function of its EXEC;     *)
(*  - for the local routines: the field-operation macro tactics, the local   *)
(*    call tactics, the SSE2 and AVX2 table scans and the selection, as      *)
(*    functions of the routines blob and its EXEC, and the point algebra;    *)
(*  - the mathematics of the main code and its correctness and safety        *)
(*    proofs, as tactics taking a value of type hmb_config.                  *)
(* Each proof keeps its code, its statements and its routine proofs.         *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;
needs "common/p384_signed_comb.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

(* ------------------------------------------------------------------------- *)
(* Definitions and lemmas of the point-operation proofs p384_jdouble.ml,     *)
(* p384_jmixadd.ml, p384_montjdouble.ml and p384_montjmixadd.ml (identical   *)
(* in their _alt versions), copied: the representations, the field-level     *)
(* lemmas used by the macro tactics and the point algebra.                   *)
(* ------------------------------------------------------------------------- *)

(* From p384_jdouble.ml and p384_jmixadd.ml. *)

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

let unilemma0 = prove
 (`x = a MOD p_384 ==> x < p_384 /\ &x = &a rem &p_384`,
  REWRITE_TAC[INT_OF_NUM_REM; p_384] THEN ARITH_TAC);;

let unilemma1 = prove
 (`&x = a rem &p_384 ==> x < p_384 /\ &x = a rem &p_384`,
  SIMP_TAC[GSYM INT_OF_NUM_LT; INT_LT_REM_EQ; p_384] THEN INT_ARITH_TAC);;

let weaklemma = prove
 (`(&x == e) (mod &p_384)
   ==> (!y. (&x * y) rem &p_384 = (e * y) rem &p_384) /\
       (!y. (y * &x) rem &p_384 = (y * e) rem &p_384)`,
  REWRITE_TAC[GSYM INT_REM_EQ] THEN DISCH_TAC THEN
  CONJ_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN
  ASM_REWRITE_TAC[]);;

let weierstrass_of_jacobian_p384_double = prove
 (`!P1 P2 x1 y1 z1 x3 y3 z3.
        jacobian_double_unexceptional nistp384
         (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384) =
        (x3 rem &p_384,y3 rem &p_384,z3 rem &p_384)
       ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384) = P1
            ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                  (x3 rem &p_384,y3 rem &p_384,z3 rem &p_384) =
                group_mul p384_group P1 P1`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[nistp384; P384_GROUP] THEN
  MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384] THEN
  ASM_REWRITE_TAC[jacobian_point; INTEGER_MOD_RING_CHAR;
                  INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p_384; b_384] THEN CONV_TAC INT_REDUCE_CONV);;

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

let weierstrass_of_affine_p384 = prove
 (`weierstrass_of_jacobian (integer_mod_ring p_384)
                           (x rem &p_384,y rem &p_384,&1 rem &p_384) =
   SOME(x rem &p_384,y rem &p_384)`,
  MP_TAC(ISPEC `integer_mod_ring p_384` RING_INV_1) THEN
  REWRITE_TAC[weierstrass_of_jacobian; ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[GSYM p_384; option_INJ; PAIR_EQ; INT_MUL_RID; INT_REM_REM]);;

let represents_plain_p384 = new_definition
 `represents_plain_p384 P (x,y,z) <=>
        x < p_384 /\ y < p_384 /\ z < p_384 /\
        weierstrass_of_jacobian (integer_mod_ring p_384)
         (tripled (modular_decode (384,p_384)) (x,y,z)) = P`;;

let represents2_plain_p384 = new_definition
 `represents2_plain_p384 P (x,y) <=>
        x < p_384 /\ y < p_384 /\
        SOME(paired (modular_decode (384,p_384)) (x,y)) = P`;;

(* From p384_montjdouble.ml and p384_montjmixadd.ml. *)

let lemont = prove
 (`(&i * x * y) rem &p_384 = (&i * x rem &p_384 * y rem &p_384) rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let demont = prove
 (`(&(NUMERAL n) * &x) rem &p_384 = (&(NUMERAL n) * &x rem &p_384) rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let pumont = prove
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

let dismont = prove
 (`((&2 pow 384 * x) rem &p_384 + (&2 pow 384 * y) rem &p_384) rem &p_384 =
   (&2 pow 384 * (x + y)) rem &p_384 /\
   ((&2 pow 384 * x) rem &p_384 - (&2 pow 384 * y) rem &p_384) rem &p_384 =
   (&2 pow 384 * (x - y)) rem &p_384 /\
   (&(NUMERAL n) * (&2 pow 384 * x) rem &p_384) rem &p_384 =
   (&2 pow 384 * (&(NUMERAL n) * x)) rem &p_384`,
  REPEAT CONJ_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let unmont = prove
 (`(&(inverse_mod p_384 (2 EXP 384)) * (&2 pow 384 * x) rem &p_384)
   rem &p_384 = x rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(i * e:int == &1) (mod p) ==> (i * e * x == x) (mod p)`) THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent; INVERSE_MOD_LMUL_EQ] THEN
  REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let unreplemma = prove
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

let represents_p384 = new_definition
 `represents_p384 P (x,y,z) <=>
        x < p_384 /\ y < p_384 /\ z < p_384 /\
        weierstrass_of_jacobian (integer_mod_ring p_384)
         (tripled (montgomery_decode (384,p_384)) (x,y,z)) = P`;;

let represents2_p384 = new_definition
 `represents2_p384 P (x,y) <=>
        x < p_384 /\ y < p_384 /\
        SOME(paired (montgomery_decode (384,p_384)) (x,y)) = P`;;

(* ------------------------------------------------------------------------- *)
(* The two point representations. A hmb_repr gives, for one of them, the     *)
(* representation predicates of Jacobian and affine points with their        *)
(* definitions, the point at infinity as (0,0,0), the negation of both       *)
(* kinds of points, and the affine form of a point with given coordinates.   *)
(* ------------------------------------------------------------------------- *)

(* Negation of an affine point. *)

let REPRESENTS2_PLAIN_P384_NEG = prove
 (`!P x y. represents2_plain_p384 P (x,y) /\ ~(y = 0)
           ==> represents2_plain_p384 (group_inv p384_group P) (x,p_384 - y)`,
  REWRITE_TAC[represents2_plain_p384; paired] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[P384_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; modular_decode] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  CONV_TAC INTEGER_RULE);;

let REPRESENTS2_P384_NEG = prove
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

(* Negation of a point in Jacobian coordinates (as in p384_jscalarmul_alt    *)
(* and p384_montjscalarmul_alt).                                             *)

let HMB_REPRESENTS_PLAIN_P384_NEG = prove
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

let HMB_REPRESENTS_P384_NEG = prove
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

(* The point at infinity, the initial accumulator. *)

let HMB_REPRESENTS_PLAIN_P384_ZERO = prove
 (`represents_plain_p384 (group_id p384_group) (0,0,0)`,
  REWRITE_TAC[represents_plain_p384; P384_GROUP; tripled; modular_decode] THEN
  REWRITE_TAC[INT_REM_ZERO; weierstrass_of_jacobian] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let HMB_REPRESENTS_P384_ZERO = prove
 (`represents_p384 (group_id p384_group) (0,0,0)`,
  REWRITE_TAC[represents_p384; P384_GROUP; tripled; montgomery_decode] THEN
  REWRITE_TAC[MULT_CLAUSES; INT_REM_ZERO; weierstrass_of_jacobian] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The affine form of SOME(&x,&y) for x, y < p_384: (x,y), and the           *)
(* Montgomery forms (2^384 * x MOD p_384, 2^384 * y MOD p_384).              *)

let HMB_REPRESENTS2_PLAIN_P384 = prove
 (`!P x y. x < p_384 /\ y < p_384 /\ P = SOME(&x,&y)
           ==> represents2_plain_p384 P (x,y)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[represents2_plain_p384; paired; modular_decode] THEN
  ASM_SIMP_TAC[INT_REM_LT; INT_POS; INT_OF_NUM_LT]);;

let HMB_REPRESENTS2_P384 = prove
 (`!P x y. x < p_384 /\ y < p_384 /\ P = SOME(&x,&y)
           ==> represents2_p384 P ((2 EXP 384 * x) MOD p_384,
                                   (2 EXP 384 * y) MOD p_384)`,
  SUBGOAL_THEN
   `!x. x < p_384
        ==> montgomery_decode (384,p_384) ((2 EXP 384 * x) MOD p_384) = &x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`384`; `p_384`; `&x:int`] MONTGOMERY_DECODE_ENCODE) THEN
    REWRITE_TAC[montgomery_encode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM;
                NUM_OF_INT_OF_NUM; HMB_P384_NZ; INT_POS] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[represents2_p384; paired] THEN
    REWRITE_TAC[MOD_LT_EQ; HMB_P384_NZ]]);;

(* From |- P = SOME(&x,&y) with numerals x, y < p_384, HMB_REPRESENTS2_RULE  *)
(* applied to one of the lemmas above gives |- rep2 P (x',y') with x', y'    *)
(* numerals.                                                                 *)

let HMB_REPRESENTS2_RULE bth =
  let red = REWRITE_CONV[p_384] THENC NUM_REDUCE_CONV in
  fun th ->
    let p,r = dest_eq(concl th) in
    let x,y = dest_pair(rand r) in
    let th1 = SPECL [p; rand x; rand y] bth in
    let ant = lhand(concl th1) in
    let th2 = MP th1 (CONJ (EQT_ELIM(red(lhand ant)))
                       (CONJ (EQT_ELIM(red(lhand(rand ant)))) th)) in
    CONV_RULE(RAND_CONV(BINOP_CONV red)) th2;;

type hmb_repr =
  {hmbr_rep : term;               (* Jacobian points *)
   hmbr_rep2 : term;              (* affine points *)
   hmbr_def : thm;
   hmbr_def2 : thm;
   hmbr_zero : thm;               (* rep (group_id p384_group) (0,0,0) *)
   hmbr_neg : thm;                (* Jacobian negation *)
   hmbr_neg2 : thm;               (* affine negation, for y <> 0 *)
   hmbr_entry : thm -> thm};;     (* rep2 P (x',y') from |- P = SOME(&x,&y) *)

let hmb_plain_repr =
  {hmbr_rep = `represents_plain_p384`;
   hmbr_rep2 = `represents2_plain_p384`;
   hmbr_def = represents_plain_p384;
   hmbr_def2 = represents2_plain_p384;
   hmbr_zero = HMB_REPRESENTS_PLAIN_P384_ZERO;
   hmbr_neg = HMB_REPRESENTS_PLAIN_P384_NEG;
   hmbr_neg2 = REPRESENTS2_PLAIN_P384_NEG;
   hmbr_entry = HMB_REPRESENTS2_RULE HMB_REPRESENTS2_PLAIN_P384};;

let hmb_mont_repr =
  {hmbr_rep = `represents_p384`;
   hmbr_rep2 = `represents2_p384`;
   hmbr_def = represents_p384;
   hmbr_def2 = represents2_p384;
   hmbr_zero = HMB_REPRESENTS_P384_ZERO;
   hmbr_neg = HMB_REPRESENTS_P384_NEG;
   hmbr_neg2 = REPRESENTS2_P384_NEG;
   hmbr_entry = HMB_REPRESENTS2_RULE HMB_REPRESENTS2_P384};;

(* ------------------------------------------------------------------------- *)
(* The precomputed table (46176 bytes) has entries of 96 bytes (x then y, 6  *)
(* little-endian words each): 32 for the top block m = 7, then 64 for each   *)
(* block m = 6, 5, ..., 0, then -G. Entry idx of block m is the affine form  *)
(* of hmb_entry m idx * G (HMB_ENTRY_THM). The table lemma of each proof     *)
(* states this, with y <> 0 for each entry, and is proved by HMB_TABLE_TAC.  *)
(* ------------------------------------------------------------------------- *)

let HMB_BYTES_LOADED_TAC datadef =
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` datadef)];;

(* The affine forms of all the entries and of -G. *)

let hmb_table_entries r =
  SIMP_RULE[GROUP_ZPOW_NEG; GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_384]
   (r.hmbr_entry HMB_NEG_G_THM) ::
  flat(map (fun m -> map (fun idx -> r.hmbr_entry(HMB_ENTRY_THM m idx))
                         (0--(1 lsl (hmb_teeth_ml m - 1) - 1)))
           (0--7));;

(* The proof of the table lemma, for representation r, the table data        *)
(* definition datadef and its bytes-loaded lemma bldth. The 5772 word reads  *)
(* are resolved through a hash table keyed on the read term: rewriting with  *)
(* the read facts by REWRITE_TAC would be quadratic.                         *)

let HMB_TABLE_TAC r bldth datadef =
  let tbl = Hashtbl.create 10000 in
  let is_read64 tm =
    match tm with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                     Comb(Const("bytes64",_),_))),_) -> true
    | _ -> false in
  let READ_CONV tm =
    if is_read64 tm then
      try Hashtbl.find tbl (string_of_term tm)
      with Not_found -> failwith "HMB_TABLE_TAC: read not found"
    else failwith "HMB_TABLE_TAC" in
  let FILL_TAC (asl,w) =
    Hashtbl.clear tbl;
    List.iter
     (fun c -> Hashtbl.replace tbl (string_of_term(lhs(concl c))) c)
     (CONJUNCTS(snd(hd asl)));
    ALL_TAC (asl,w) in
  REWRITE_TAC[GSYM bldth; datadef] THEN
  SUBST1_TAC(WORD_RULE `wpc:int64 = word(val wpc + 0)`) THEN
  SPEC_TAC(`val(wpc:int64)`,`pc:num`) THEN GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  FILL_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC(hmb_table_entries r) THEN CONV_TAC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The comb digits as computed by the main code. Each digit reads two words  *)
(* a, b of the scalar word w and gathers T teeth at stride 7 from the        *)
(* 64-bit chunk c = word_subword (word_join b a) (r,64); the result is r9 =  *)
(* the negation flag and r8 = index + 1. The values of r8 and r9 in terms    *)
(* of c are taken from a simulation of one occurrence of the code (T = 7 at  *)
(* pc + 0x2af, T = 6 at pc + 0x21a); every occurrence computes the same      *)
(* terms from its own chunk.                                                 *)
(* ------------------------------------------------------------------------- *)

let hmb_dwin = new_definition
 `hmb_dwin x nt =
    nsum (0..nt-1) (\t. ((x DIV 2 EXP (7 * t)) MOD 2) * 2 EXP t)`;;

let hmb_dneg = new_definition
 `hmb_dneg v nt = if v < 2 EXP (nt - 1) then 1 else 0`;;

let hmb_didx = new_definition
 `hmb_didx v nt =
    if v < 2 EXP (nt - 1) then 2 EXP (nt - 1) - 1 - v
    else v - 2 EXP (nt - 1)`;;

let HMB_VAL_BIT = prove
 (`!(x:N word) k. (val x DIV 2 EXP k) MOD 2 = bitval(bit k x)`,
  REWRITE_TAC[BIT_VAL; BITVAL_ODD]);;

let HMB_DIGIT_TAC teeth =
  REWRITE_TAC[hmb_dwin; hmb_dneg; hmb_didx; HMB_VAL_BIT] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV EXPAND_NSUM_CONV THENC
           DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_USHR;
              DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun k ->
    BOOL_CASES_TAC (subst [mk_small_numeral k,`k:num`] `bit k (c:int64)`))
   (map (fun t -> 7 * t) (0--(teeth-1))) THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV);;

(* The r8 and r9 terms of the digit code at pc + off (len bytes, n           *)
(* instructions) reading the scalar words at [rsp + qoff], [rsp + qoff + 8]  *)
(* and shifting by r, as functions of the chunk c, for the trimmed code      *)
(* tmc with its EXEC.                                                        *)

let hmb_digit_terms (tmc,execth) (off,len,qoff,r,n) =
  let tm = subst [tmc,`tmc:num->num->byte list`;
                  mk_small_numeral off,`off:num`;
                  mk_small_numeral (off + len),`offe:num`;
                  mk_small_numeral qoff,`qoff:num`;
                  mk_small_numeral (qoff + 8),`qoff8:num`]
   `!pc tables sp a b.
     ensures x86
      (\s. bytes_loaded s (word pc) (tmc pc (tables:num)) /\
           read RIP s = word(pc + off) /\
           read RSP s = sp /\
           read (memory :> bytes64 (word_add sp (word qoff))) s = a /\
           read (memory :> bytes64 (word_add sp (word qoff8))) s = b)
      (\s. read RIP s = word(pc + offe))
      (MAYCHANGE [RIP; RAX; RCX; RDX; R8; R9] ,, MAYCHANGE SOME_FLAGS)` in
  let _,gls,_ = (REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
                 ENSURES_INIT_TAC "s0" THEN
                 X86_STEPS_TAC execth (1--n)) ([],tm) in
  let asl = map (concl o snd) (fst(hd gls)) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let get r = rand(find (fun t -> is_eq t &&
     lhand t = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                            [r;sv])) asl) in
  let ctm = subst [mk_small_numeral r,`r:num`]
    `word_subword (word_join (b:int64) (a:int64):int128) (r,64):int64` in
  subst [`c:int64`,ctm] (get `R8`), subst [`c:int64`,ctm] (get `R9`);;

(* From the digit chunks to the comb mathematics: with w = 2^(6-i) * u as    *)
(* the 7 words of the scalar word, the chunk of block m gives hmb_window u   *)
(* m i, hence hmb_idx and hmb_neg.                                           *)

let HMB_MOD2_TRUNC = prove
 (`!x k n. k < n
           ==> ((x MOD 2 EXP n) DIV 2 EXP k) MOD 2 = (x DIV 2 EXP k) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DIV_MOD] THEN
  SUBGOAL_THEN `2 EXP k * 2 = 2 EXP (k + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN n (k + 1) = k + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let HMB_VAL_JOIN_64 = prove
 (`!(a:int64) (b:int64).
     val(word_join b a:int128) = val a + 2 EXP 64 * val b`,
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_64; DIMINDEX_128; ARITH; ADD_SYM]);;

let HMB_JOIN_BIT = prove
 (`!(a:int64) (b:int64) k. k < 128
     ==> ((val a + 2 EXP 64 * val b) DIV 2 EXP k) MOD 2 =
         bitval(if k < 64 then bit k a else bit (k - 64) b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM HMB_VAL_JOIN_64; HMB_VAL_BIT] THEN
  ASM_REWRITE_TAC[BIT_WORD_JOIN; DIMINDEX_64; DIMINDEX_128]);;

let HMB_CHUNK_BIT = prove
 (`!W q r t (a:int64) (b:int64).
     (W DIV 2 EXP (64 * q)) MOD 2 EXP 128 = val a + 2 EXP 64 * val b /\
     r < 64 /\ t < 64 /\ r + t < 128
     ==> (val(word_subword (word_join b a:int128) (r,64):int64) DIV
          2 EXP t) MOD 2 =
         (W DIV 2 EXP (64 * q + r + t)) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HMB_VAL_BIT] THEN
  REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `b:int64`; `r + t:num`] HMB_JOIN_BIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MP_TAC(SPECL [`W DIV 2 EXP (64 * q)`; `r + t:num`; `128`]
    HMB_MOD2_TRUNC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; ADD_ASSOC]);;

let HMB_DIV_SHIFT = prove
 (`!u a k. (2 EXP a * u) DIV 2 EXP (a + k) = u DIV 2 EXP k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ]);;

let HMB_DWIN_WINDOW = prove
 (`!W u i m (a:int64) (b:int64) q r.
     i <= 6 /\ W = 2 EXP (6 - i) * u /\
     (W DIV 2 EXP (64 * q)) MOD 2 EXP 128 = val a + 2 EXP 64 * val b /\
     64 * q + r = 6 + 49 * m /\ r < 64 /\
     r + 7 * (hmb_teeth m - 1) < 128 /\ 7 * (hmb_teeth m - 1) < 64
     ==> hmb_dwin (val(word_subword (word_join b a:int128) (r,64):int64))
                 (hmb_teeth m) = hmb_window u m i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hmb_dwin; hmb_window] THEN
  MATCH_MP_TAC NSUM_EQ_NUMSEG THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`W:num`; `q:num`; `r:num`; `7 * t`; `a:int64`; `b:int64`]
    HMB_CHUNK_BIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `64 * q + r + 7 * t = (6 - i) + (49 * m + 7 * t + i)`
  SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[HMB_DIV_SHIFT]]);;

let HMB_DIGIT_IDX_NEG = prove
 (`!u m i. hmb_didx (hmb_window u m i) (hmb_teeth m) = hmb_idx u m i /\
           hmb_dneg (hmb_window u m i) (hmb_teeth m) =
           (if hmb_neg u m i then 1 else 0)`,
  REWRITE_TAC[hmb_didx; hmb_dneg; hmb_idx; hmb_neg] THEN MESON_TAC[]);;

let HMB_WL_CHUNK = prove
 (`!(l:int64 list) a b r.
     (bignum_of_wordlist (APPEND l (CONS a (CONS b r))) DIV
      2 EXP (64 * LENGTH l)) MOD 2 EXP 128 =
     val a + 2 EXP 64 * val b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIGNUM_OF_WORDLIST_APPEND] THEN
  SUBGOAL_THEN
   `(bignum_of_wordlist l +
     2 EXP (64 * LENGTH l) * bignum_of_wordlist (CONS a (CONS b r))) DIV
    2 EXP (64 * LENGTH l) =
    bignum_of_wordlist (CONS a (CONS b r))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `bignum_of_wordlist (l:int64 list)` THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_BOUND_LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `bignum_of_wordlist (r:int64 list)` THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let HMB_VAL_IMP_WORD = prove
 (`!(t:int64) n. val t = n ==> t = word n`,
  MESON_TAC[WORD_VAL]);;

(* The digit theorems of the main code (trimmed code tmcth with EXEC         *)
(* execth), one for each block m:                                            *)
(* at comb iteration 6 - j the window of block m starts at bit r of the      *)
(* scalar word h_q, 64 * q + r = 6 + 49 * m, and                             *)
(*   bignum_of_wordlist [h0; ...; h6] = 2 EXP j * u /\ j <= 6                *)
(*   ==> r8 = word(hmb_idx u m (6 - j) + 1) /\                               *)
(*       r9 = word(if hmb_neg u m (6 - j) then 1 else 0).                    *)

let HMB_DIGIT_THMS tmcth execth =
  let tmc = repeat rator (lhs(snd(strip_forall(concl tmcth)))) in
  let r8_7,r9_7 = hmb_digit_terms (tmc,execth) (0x2af,0x90,416,44,43)
  and r8_6,r9_6 = hmb_digit_terms (tmc,execth) (0x21a,0x7d,424,29,38) in
  let digth teeth r8 r9 =
    let inst = subst [mk_small_numeral teeth,`t:num`] in
    prove(mk_conj(mk_eq(mk_comb(`val:int64->num`,r8),
                    inst `hmb_didx (hmb_dwin (val(c:int64)) t) t + 1`),
                  mk_eq(mk_comb(`val:int64->num`,r9),
                    inst `hmb_dneg (hmb_dwin (val(c:int64)) t) t`)),
          HMB_DIGIT_TAC teeth) in
  let digit7 = digth 7 r8_7 r9_7 and digit6 = digth 6 r8_6 r9_6 in
  let lemma m =
    let p = 6 + 49 * m in
    let q,r = p / 64,p mod 64 in
    let hs = map (fun k -> mk_var("h"^string_of_int k,`:int64`)) (0--6) in
    let ctm = list_mk_comb(`word_subword:int128->num#num->int64`,
                [list_mk_comb(`word_join:int64->int64->int128`,
                              [el (q+1) hs; el q hs]);
                 mk_pair(mk_small_numeral r,`64`)]) in
    let r8t,r9t,dth = if m = 7 then r8_6,r9_6,digit6 else r8_7,r9_7,digit7 in
    let mt = mk_small_numeral m in
    let wl = mk_list(hs,`:int64`) in
    let tm = subst [wl,`wl:int64 list`; mt,`m:num`;
                    vsubst[ctm,`c:int64`] r8t,`r8t:int64`;
                    vsubst[ctm,`c:int64`] r9t,`r9t:int64`]
     `!u j. bignum_of_wordlist wl = 2 EXP j * u /\ j <= 6
            ==> (r8t:int64) = word(hmb_idx u m (6 - j) + 1) /\
                (r9t:int64) = word(if hmb_neg u m (6 - j) then 1 else 0)` in
    let chunkth =
      let l = mk_list(fst(chop_list q hs),`:int64`)
      and rest = mk_list(snd(chop_list (q+2) hs),`:int64`) in
      CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV)
       (REWRITE_RULE[APPEND]
         (ISPECL [l; el q hs; el (q+1) hs; rest] HMB_WL_CHUNK)) in
    prove(tm,
     REPEAT GEN_TAC THEN STRIP_TAC THEN
     CONJ_TAC THEN MATCH_MP_TAC HMB_VAL_IMP_WORD THEN
     REWRITE_TAC[INST [ctm,`c:int64`] dth] THEN
     (MP_TAC(SPECL [mk_comb(`bignum_of_wordlist`,wl); `u:num`; `6 - j`; mt;
                    el q hs; el (q+1) hs;
                    mk_small_numeral q; mk_small_numeral r]
              HMB_DWIN_WINDOW) THEN
      REWRITE_TAC[chunkth; hmb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `6 - (6 - j) = j` (fun th -> REWRITE_TAC[th]) THEN
        ASM_ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`u:num`; mt; `6 - j`] HMB_DIGIT_IDX_NEG) THEN
      REWRITE_TAC[hmb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[])) in
  map lemma (0--7);;

(* ------------------------------------------------------------------------- *)
(* The local routines are verified on their own byte list, the routines      *)
(* blob (the code after the main code, which has no relocations), with its   *)
(* own EXEC. In the routines the stack pointer is word_add stackpointer      *)
(* (word k), and ACCUMULATE_ARITH_TAC would take that sum for the result     *)
(* of a step that computes nothing (it picks the first arithmetic register   *)
(* fact), so the accumulating steps here exclude RSP.                        *)
(* ------------------------------------------------------------------------- *)

let CB_ACCSTEP_TAC th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let CB_ACCSTEPS_TAC th anums snums =
  MAP_EVERY (fun n -> CB_ACCSTEP_TAC th (mem n anums) ("s"^string_of_int n))
            snums;;

(* The same for X86_GEN_ACCSTEPS_TAC (with a preprocessing tactic before     *)
(* each accumulation), used by some of the _alt macro proofs.                *)

let CB_GEN_ACCSTEP_TAC acc_preproc th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then
     acc_preproc THEN TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let CB_GEN_ACCSTEPS_TAC acc_preproc th anums snums =
  MAP_EVERY (fun n ->
    let sn = "s"^string_of_int n in
    CB_GEN_ACCSTEP_TAC (acc_preproc sn) th (mem n anums) sn) snums;;

(* ------------------------------------------------------------------------- *)
(* The inline field-operation macros of the point operations, as the macro   *)
(* tactics of p384_jdouble{_alt,}.ml and p384_jmixadd{_alt,}.ml (the same    *)
(* in the Montgomery versions) on the routines blob. Each takes the          *)
(* partial application X86_MACRO_SIM_ABBREV_TAC mc of the blob mc, its       *)
(* EXEC and the local variables of the routine; cb_blob_inst puts the blob   *)
(* and its length into the template.                                         *)
(* ------------------------------------------------------------------------- *)

let cb_blob_inst execth tm =
  let lth = fst execth in
  subst [rand(lhs(concl lth)),`mc:byte list`; rhs(concl lth),`len:num`] tm;;

let CB_SUB_P384_TAC msim execth lvs =
  msim 32 lvs (cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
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

  CB_ACCSTEPS_TAC execth (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  CB_ACCSTEPS_TAC execth [18;20;25;27;29;31] (13--32) THEN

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

let CB_WEAKADD_P384_TAC msim execth lvs =
  msim 31 lvs (cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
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
  CB_ACCSTEPS_TAC execth (1--12) (1--12) THEN
  SUBGOAL_THEN `carry_s12 <=> 2 EXP 384 <= m + n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  CB_ACCSTEPS_TAC execth [20;22;24;26;28;30] (13--31) THEN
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

let CB_ADD_P384_TAC msim execth lvs =
  msim 40 lvs (cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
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

  CB_ACCSTEPS_TAC execth (1--23) (1--23) THEN
  CB_ACCSTEPS_TAC execth [29;31;33;35;37;39] (24--40) THEN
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

let CB_MSUB_P384_TAC msim execth lvs =
  msim 32 lvs (cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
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

  CB_ACCSTEPS_TAC execth (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  CB_ACCSTEPS_TAC execth [18;20;25;27;29;31] (13--32) THEN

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

let CB_CMSUBC9_P384_ALT_TAC msim execth lvs =
  msim 111 lvs (cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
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
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--111)] THEN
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

  CB_ACCSTEPS_TAC execth (1--12) (1--12) THEN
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

  CB_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]))
    execth (13--77) (13--77) THEN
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

  CB_ACCSTEPS_TAC execth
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

let CB_CMSUB41_P384_ALT_TAC msim execth lvs =
  msim 56 lvs (cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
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
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--56)] THEN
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

  CB_ACCSTEPS_TAC execth (15--22) (1--22) THEN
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

  CB_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]))
    execth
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

let CB_CMSUB38_P384_ALT_TAC msim execth lvs =
  msim 90 lvs (cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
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
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--90)] THEN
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

  CB_ACCSTEPS_TAC execth (1--12) (1--12) THEN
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

  CB_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]))
    execth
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

  CB_ACCSTEPS_TAC execth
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

let CB_CMSUBC9_P384_TAC msim execth lvs =
  msim 81 lvs (cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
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
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--81)] THEN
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

  CB_ACCSTEPS_TAC execth (1--12) (1--12) THEN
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

  CB_ACCSTEPS_TAC execth (13--46) (13--46) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s29; sum_s32; sum_s35; sum_s38; sum_s41; sum_s44; sum_s46]` THEN
  SUBGOAL_THEN `2 EXP 384 + 12 * m + 9 * n'= ca` MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n'"; "ca"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN
       SUBST_ALL_TAC th THEN ASSUME_TAC th THEN DISCH_TAC) THEN
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s46` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s46:int64` o concl))) THEN
  SUBGOAL_THEN `ca DIV 2 EXP 384 = val(q:int64)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  CB_ACCSTEPS_TAC execth
    [49;50;51;53;54;55;56;59;60;61;62; 70;72;74;76;78;80]
    (47--81) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`val(q:int64)`; `384`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN `12 * m + 9 * n' < val(q:int64) * p_384 <=> ~carry_s62`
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
    ASM_CASES_TAC `carry_s62:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;

let CB_CMSUB41_P384_TAC msim execth lvs =
  msim 57 lvs (cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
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
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--57)] THEN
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

  CB_ACCSTEPS_TAC execth (15--22) (1--22) THEN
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
      REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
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

  CB_ACCSTEPS_TAC execth
    [25;26;27;29;30;31;32;35;36;37;38; 46;48;50;52;54;56]
    (23--57) THEN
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
    `(&ca - &2 pow 384):int < &(val(q:int64)) * &p_384 <=> ~carry_s38`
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
    ASM_CASES_TAC `carry_s38:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;

let CB_CMSUB38_P384_TAC msim execth lvs =
  msim 77 lvs (cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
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
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--77)] THEN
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

  CB_ACCSTEPS_TAC execth (1--12) (1--12) THEN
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

  CB_ACCSTEPS_TAC execth
   (21::(24--42)) (13--42) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s25; sum_s28; sum_s31; sum_s34; sum_s37; sum_s40; sum_s42]` THEN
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
      REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
      MAP_EVERY EXPAND_TAC ["m"; "ca"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN REAL_INTEGER_TAC];
    DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN
      SUBST_ALL_TAC th THEN ASSUME_TAC th THEN DISCH_TAC) THEN
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s42` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s42:int64` o concl))) THEN
  SUBGOAL_THEN `ca DIV 2 EXP 384 = val(q:int64)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  CB_ACCSTEPS_TAC execth
   [45;46;47;49;50;51;52;55;56;57;58; 66;68;70;72;74;76]
   (43--77) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`val(q:int64)`; `384`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN `3 * m + 8 * n' < val(q:int64) * p_384 <=> ~carry_s58`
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
    ASM_CASES_TAC `carry_s58:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The calls of the local copies of the field multiplication and squaring    *)
(* in the routines blob (mc,execth): the callee at offset off with trimmed   *)
(* code tmc, NOIBT subroutine theorem noibtth, core theorem coreth and       *)
(* stack use stk, the callee-saved registers promoted to the return stack.   *)
(* ------------------------------------------------------------------------- *)

let CB_LOCAL_CALL_TAC (mc,execth) off (tmc,noibtth,coreth,stk) args =
  let th =
    X86_SIMD_SHARPEN_RULE noibtth
     (X86_PROMOTE_RETURN_STACK_TAC tmc coreth
        `[RBX; RBP; R12; R13; R14; R15]` stk) in
  X86_SUBROUTINE_SIM_TAC (mc,execth,off,tmc,th)
   (args @ [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
            `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]);;

let CB_LOCAL_MUL_TAC blob off callee =
  CB_LOCAL_CALL_TAC blob off callee
   [`read RDI s`; `read RSI s`; `read RDX s`;
    `read(memory :> bytes(read RSI s,8 * 6)) s`;
    `read(memory :> bytes(read RDX s,8 * 6)) s`];;

let CB_LOCAL_SQR_TAC blob off callee =
  CB_LOCAL_CALL_TAC blob off callee
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 6)) s`];;

(* ------------------------------------------------------------------------- *)
(* The SSE2 table scan of the _alt routines. The routine interleaves the     *)
(* scan of its table window with its field arithmetic, in groups of 84       *)
(* instructions: mov rax,[rsp+winoff], then for entries 4g..4g+3 the masks   *)
(* from xmm6 = bf against the index vectors xmm7 = [4g..4g+3] and            *)
(* xmm12 = [4g+1..4g+4], which advance by xmm8 = [4;4;4;4], and six          *)
(* movdqu/pand/pxor per entry into xmm0..xmm5, at displacements 384 * g      *)
(* from rax. After the last group xmm0..xmm5 hold entry bf - 1 (or zero).    *)
(* ------------------------------------------------------------------------- *)

(* The four dword lanes [n; n+1; n+2; n+3] (n lowest) of a 128-bit word.     *)

let cb128_cvec = new_definition
 `cb128_cvec n =
    word_join (word_join (word(n + 3):int32) (word(n + 2):int32):int64)
              (word_join (word(n + 1):int32) (word n:int32):int64):int128`;;

let cb128_chunk = new_definition
 `cb128_chunk (w:num) k = (word((w DIV 2 EXP (8 * k)) MOD 2 EXP 128):int128)`;;

let cb128_scan = new_definition
 `cb128_scan (w:num) (bf:int64) n c =
    if 0 < val bf /\ val bf <= n
    then cb128_chunk w (96 * (val bf - 1) + 16 * c) else word 0`;;

let CB128_READ_BYTES128 = prove
 (`!win n w s k.
     read (memory :> bytes(win,n)) s = w /\ k + 16 <= n
     ==> read (memory :> bytes128 (word_add win (word k))) s =
         cb128_chunk w k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cb128_chunk] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `128 = 8 * 16`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let CB128_SCAN_STEP = prove
 (`!w bf n c.
     word_xor
      (word_xor
        (word_xor
          (word_xor (cb128_scan w bf n c)
           (if val bf = n + 1 then cb128_chunk w (96 * n + 16 * c)
            else word 0))
          (if val bf = n + 2 then cb128_chunk w (96 * (n + 1) + 16 * c)
           else word 0))
        (if val bf = n + 3 then cb128_chunk w (96 * (n + 2) + 16 * c)
         else word 0))
      (if val bf = n + 4 then cb128_chunk w (96 * (n + 3) + 16 * c)
       else word 0) =
     cb128_scan w bf (n + 4) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cb128_scan] THEN
  SUBGOAL_THEN
   `val(bf:int64) <= n \/ val bf = n + 1 \/ val bf = n + 2 \/
    val bf = n + 3 \/ val bf = n + 4 \/ n + 4 < val bf`
  MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `~(val(bf:int64) = n + 1) /\ ~(val bf = n + 2) /\
      ~(val bf = n + 3) /\ ~(val bf = n + 4) /\ val bf <= n + 4`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[WORD_XOR_0]];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
    SUBGOAL_THEN
     `~(val(bf:int64) = n + 1) /\ ~(val bf = n + 2) /\
      ~(val bf = n + 3) /\ ~(val bf = n + 4) /\ ~(val bf <= n + 4) /\
      ~(val bf <= n)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[WORD_XOR_0]]] THEN
  ASM_REWRITE_TAC[EQ_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `~(n + 1 <= n) /\ ~(n + 2 <= n) /\
                          ~(n + 3 <= n) /\ ~(n + 4 <= n)`;
              ARITH_RULE `0 < n + 1 /\ 0 < n + 2 /\ 0 < n + 3 /\ 0 < n + 4`;
              ARITH_RULE `n + 1 <= n + 4 /\ n + 2 <= n + 4 /\
                          n + 3 <= n + 4 /\ n + 4 <= n + 4`;
              ARITH_RULE `(n + 1) - 1 = n /\ (n + 2) - 1 = n + 1 /\
                          (n + 3) - 1 = n + 2 /\ (n + 4) - 1 = n + 3`] THEN
  REWRITE_TAC[WORD_XOR_0]);;

(* The signed dword compare of the zero-extended index with a lane value,    *)
(* the XOR of two compare results, the broadcast of one lane and the mask    *)
(* of a table word (as in the old selection loop).                           *)

let CB128_IGT_ZX = prove
 (`!bf:int64 x. val bf <= 64 /\ x < 2 EXP 31
                ==> (word_igt (word_zx bf:int32) (word x) <=> x < val bf)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_igt; irelational2; INT_GT] THEN
  SUBGOAL_THEN
   `val(word_zx (bf:int64):int32) = val bf /\ val(word x:int32) = x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32] THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `word_zx (bf:int64):int32` IVAL_EQ_VAL) THEN
  MP_TAC(ISPEC `word x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LT]);;

let CB128_XOR_COND = prove
 (`!c d. word_xor (if c then word 4294967295 else word 0:int32)
                  (if d then word 4294967295 else word 0) =
         if (c <=> ~d) then word 4294967295 else word 0`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`c:bool`; `d:bool`] THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let CB128_BCAST = prove
 (`!b. word_join (word_join (if b then word 4294967295 else word 0:int32)
                            (if b then word 4294967295 else word 0:int32)
                            :int64)
                 (word_join (if b then word 4294967295 else word 0:int32)
                            (if b then word 4294967295 else word 0:int32)
                            :int64)
       :int128 =
       if b then word 340282366920938463463374607431768211455 else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let CB128_AND_MASK = prove
 (`!b x:int128.
     word_and x (if b then word 340282366920938463463374607431768211455
                 else word 0) =
     if b then x else word 0`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[WORD_AND_0] THEN CONV_TAC WORD_BLAST);;

let CB128_ZX_JOIN = prove
 (`!(h:N word) (l:int128). word_zx (word_join h l:int256):int128 = l`,
  CONV_TAC WORD_BLAST);;

let CB128_SUBWORD_XOR_CONV =
  GEN_REWRITE_CONV I [WORD_SUBWORD_XOR] THENC
  BINOP_CONV (TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THENC
  TRY_CONV (GEN_REWRITE_CONV I [CB128_XOR_COND]);;

let CB128_SEL_CONVS =
  [CB128_SUBWORD_XOR_CONV; GEN_REWRITE_CONV I [CB128_BCAST; CB128_AND_MASK];
   WORD_SIMPLE_SUBWORD_CONV];;

(* (n < b <=> ~(n + 1 < b)) as b = n + 1, for numerals n. *)

let CB128_EQ_CONV tm =
  match tm with
    Comb(Comb(Const("=",_),l),Comb(Const("~",_),r))
      when is_binary "<" l && is_binary "<" r &&
           is_numeral(lhand l) && is_numeral(lhand r) &&
           rand l = rand r ->
      let n = dest_small_numeral(lhand l) in
      if dest_small_numeral(lhand r) <> n + 1
      then failwith "CB128_EQ_CONV" else
      let tm' = mk_eq(tm, mk_eq(rand l, mk_small_numeral(n + 1))) in
      ARITH_RULE tm'
  | _ -> failwith "CB128_EQ_CONV";;

(* Mapping XMM assumptions into YMM ones, as XMM_EXISTSTOP in                *)
(* mlkem_rej_uniform_VARIABLE_TIME.ml.                                       *)

let CB128_XMM_EXISTSTOP = prove
 (`forall c s:S. read (c :> zerotop_128) s = l
           ==> exists h. read c s = (word_join:int128->int128->int256) h l`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `word_subword (read c (s:S):int256) (128,128):int128` THEN
  REWRITE_TAC[READ_ZEROTOP_128] THEN CONV_TAC WORD_BLAST);;

let CB128_XMM_EXISTSTOP_TAC n =
  let y = mk_const("YMM"^string_of_int n,[])
  and top = mk_var("top"^string_of_int n,`:int128`) in
  let th = REWRITE_RULE (map GSYM
   [XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7;
    XMM8; XMM9; XMM10; XMM11; XMM12; XMM13; XMM14; XMM15])
   (ISPEC y CB128_XMM_EXISTSTOP) in
  FIRST_X_ASSUM(MP_TAC o MATCH_MP th) THEN
  DISCH_THEN(X_CHOOSE_TAC top);;

let CB128_GHOST_YMM_TAC n =
  GHOST_INTRO_TAC (mk_var("ymm"^string_of_int n^"_init",`:int256`))
   (mk_comb(`read:(x86state,int256)component->x86state->int256`,
            mk_const("YMM"^string_of_int n,[])));;

let CB128_XMM_READ_TAC =
  REWRITE_TAC[XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7;
              XMM8; XMM9; XMM10; XMM11; XMM12; READ_ZEROTOP_128] THEN
  ASM_REWRITE_TAC[CB128_ZX_JOIN];;

let cb128_bfvec = `word_join (word_join (word_zx (bf:int64):int32)
                                        (word_zx bf:int32):int64)
                             (word_join (word_zx bf:int32)
                                        (word_zx bf:int32):int64):int128`;;

(* The statement for group g at offset off (len bytes) of the routines       *)
(* blob mc, window pointer at [rsp + winoff], window of nb entries.          *)

let cb128_group_goal mc (off,len) g winoff nb =
  let num n = mk_small_numeral n in
  subst [mc,`mc:byte list`; num off,`off:num`; num (off+len),`offe:num`;
         num (4*g),`n0:num`; num (4*g+1),`n1:num`;
         num (4*g+4),`n4:num`; num (4*g+5),`n5:num`;
         num winoff,`winoff:num`; num (96*nb),`nw:num`; num nb,`nb:num`]
  `!pc sp win w bf.
     val (bf:int64) <= nb
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = sp /\
           read (memory :> bytes64 (word_add sp (word winoff))) s = win /\
           read (memory :> bytes(win,nw)) s = w /\
           read XMM6 s = word_join (word_join (word_zx bf:int32)
                                              (word_zx bf:int32):int64)
                                   (word_join (word_zx bf:int32)
                                              (word_zx bf:int32):int64) /\
           read XMM7 s = cb128_cvec n0 /\
           read XMM12 s = cb128_cvec n1 /\
           read XMM8 s = word 316912650130844326686193876996 /\
           read XMM0 s = cb128_scan w bf n0 0 /\
           read XMM1 s = cb128_scan w bf n0 1 /\
           read XMM2 s = cb128_scan w bf n0 2 /\
           read XMM3 s = cb128_scan w bf n0 3 /\
           read XMM4 s = cb128_scan w bf n0 4 /\
           read XMM5 s = cb128_scan w bf n0 5)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read XMM7 s = cb128_cvec n4 /\
           read XMM12 s = cb128_cvec n5 /\
           read XMM0 s = cb128_scan w bf n4 0 /\
           read XMM1 s = cb128_scan w bf n4 1 /\
           read XMM2 s = cb128_scan w bf n4 2 /\
           read XMM3 s = cb128_scan w bf n4 3 /\
           read XMM4 s = cb128_scan w bf n4 4 /\
           read XMM5 s = cb128_scan w bf n4 5)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM7;
                  ZMM9; ZMM10; ZMM11; ZMM12] ,,
       MAYCHANGE [events])`;;

let CB128_GROUP_READS_TAC g nw =
  let mk (j,c) =
    let k = 96 * (4 * g + j) + 16 * c in
    let th0 = SPECL [`win:int64`; mk_small_numeral nw; `w:num`;
                     `s0:x86state`; mk_small_numeral k] CB128_READ_BYTES128 in
    let th1 = CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th0 in
    let th2 = REWRITE_RULE[] th1 in
    k,CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) th2 in
  let pairs = allpairs (fun j c -> (j,c)) (0--3) (0--5) in
  MAP_EVERY (fun p ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(win,n)) s0 = w`) (concl wth)
      then let k,ith = mk p in
           let th = MP ith wth in
           ASSUME_TAC th THEN
           (if k = 0 then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else ALL_TAC)
      else NO_TAC)) pairs;;

let CB128_SCAN_STEP_INST g c =
  let th = SPECL [`w:num`; `bf:int64`; mk_small_numeral (4 * g);
                  mk_small_numeral c] CB128_SCAN_STEP in
  CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) th;;

let CB128_GROUP_TAC execth g nw =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[cb128_cvec] THEN
  MAP_EVERY CB128_GHOST_YMM_TAC [9;10;11] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY CB128_XMM_EXISTSTOP_TAC [0;1;2;3;4;5;6;7;8;12] THEN
  CB128_GROUP_READS_TAC g nw THEN
  X86_STEPS_TAC execth (1--84) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CB128_XMM_READ_TAC THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`bf:int64`; t] CB128_IGT_ZX) THEN
                      ANTS_TAC THENL [ASM_ARITH_TAC;
                                      DISCH_THEN(fun th -> REWRITE_TAC[th])])
   (map (fun k -> mk_small_numeral(4 * g + k)) (0--4)) THEN
  CONV_TAC(DEPTH_CONV CB128_EQ_CONV) THEN
  REWRITE_TAC(map (CB128_SCAN_STEP_INST g) (0--5));;

(* The group theorems of a routine, for the EXEC execth of the routines      *)
(* blob: groups is the list of (offset,length) of its groups, winoff the     *)
(* offset of the window pointer from the routine's RSP, nb the number of     *)
(* table entries. The simulation needs the selection conversions in          *)
(* extra_word_CONV; they are there only during these proofs.                 *)

let CB128_GROUPS execth groups winoff nb =
  let mc = rand(lhs(concl(fst execth))) in
  let saved = !extra_word_CONV in
  extra_word_CONV := CB128_SEL_CONVS @ saved;
  let prove_group (g,offlen) =
    prove(cb128_group_goal mc offlen g winoff nb,
          CB128_GROUP_TAC execth g (96 * nb)) in
  try let ths = map prove_group (zip (0--(length groups - 1)) groups) in
      extra_word_CONV := saved; Array.of_list ths
  with e -> extra_word_CONV := saved; raise e;;

(* ------------------------------------------------------------------------- *)
(* The AVX2 table scan of the non-alt routines, in groups of 33              *)
(* instructions for entries 4g..4g+3 of the window, as for SSE2 above. The   *)
(* scan state: the lane counter cb256_cvec n (all 16 lanes n), the           *)
(* broadcast index bf in YMM15, and the accumulators YMM0..YMM2 holding      *)
(* chunk c of the selected entry once the first n entries have been          *)
(* scanned.                                                                  *)
(* ------------------------------------------------------------------------- *)

let cb256_cvec = new_definition
 `cb256_cvec n = (word_duplicate (word n:int16)):int256`;;

let cb256_chunk = new_definition
 `cb256_chunk (w:num) k = (word((w DIV 2 EXP (8 * k)) MOD 2 EXP 256):int256)`;;

let cb256_scan = new_definition
 `cb256_scan (w:num) (bf:int64) n c =
    if 0 < val bf /\ val bf <= n
    then cb256_chunk w (96 * (val bf - 1) + 32 * c) else word 0`;;

let CB256_READ_BYTES256 = prove
 (`!win n w s k.
     read (memory :> bytes(win,n)) s = w /\ k + 32 <= n
     ==> read (memory :> bytes256 (word_add win (word k))) s =
         cb256_chunk w k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cb256_chunk] THEN
  REWRITE_TAC[bytes256; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `256 = 8 * 32`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let CB256_WORD16_EQ = prove
 (`!bf:int64 n.
        val bf < 65536 /\ n < 65536
        ==> ((word n:int16) = word_zx bf <=> val bf = n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[EQ_SYM_EQ]);;

(* One group of four entries. Each VPXOR adds a masked entry to an
   accumulator, with the masked entry (YMM11) as the first source operand:
   in that order both GNU as and clang use the two-byte VEX prefix. *)

let CB256_SCAN_STEP = prove
 (`!w bf n c.
     word_xor
      (if val bf = n + 4 then cb256_chunk w (96 * (n + 3) + 32 * c)
       else word 0)
      (word_xor
        (if val bf = n + 3 then cb256_chunk w (96 * (n + 2) + 32 * c)
         else word 0)
        (word_xor
          (if val bf = n + 2 then cb256_chunk w (96 * (n + 1) + 32 * c)
           else word 0)
          (word_xor
            (if val bf = n + 1 then cb256_chunk w (96 * n + 32 * c)
             else word 0)
            (cb256_scan w bf n c)))) =
     cb256_scan w bf (n + 4) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cb256_scan] THEN
  SUBGOAL_THEN
   `val(bf:int64) <= n \/ val bf = n + 1 \/ val bf = n + 2 \/
    val bf = n + 3 \/ val bf = n + 4 \/ n + 4 < val bf`
  MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `~(val(bf:int64) = n + 1) /\ ~(val bf = n + 2) /\
      ~(val bf = n + 3) /\ ~(val bf = n + 4) /\ val bf <= n + 4`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[WORD_XOR_0]];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
    SUBGOAL_THEN
     `~(val(bf:int64) = n + 1) /\ ~(val bf = n + 2) /\
      ~(val bf = n + 3) /\ ~(val bf = n + 4) /\ ~(val bf <= n + 4) /\
      ~(val bf <= n)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[WORD_XOR_0]]] THEN
  ASM_REWRITE_TAC[EQ_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `~(n + 1 <= n) /\ ~(n + 2 <= n) /\
                          ~(n + 3 <= n) /\ ~(n + 4 <= n)`;
              ARITH_RULE `0 < n + 1 /\ 0 < n + 2 /\ 0 < n + 3 /\ 0 < n + 4`;
              ARITH_RULE `n + 1 <= n + 4 /\ n + 2 <= n + 4 /\
                          n + 3 <= n + 4 /\ n + 4 <= n + 4`;
              ARITH_RULE `(n + 1) - 1 = n /\ (n + 2) - 1 = n + 1 /\
                          (n + 3) - 1 = n + 2 /\ (n + 4) - 1 = n + 3`] THEN
  REWRITE_TAC[WORD_XOR_0]);;

(* The 16 lanes of a compare result with a common condition, and the mask
   applied to a table word. *)

let CB256_BCAST16 = prove
 (`!b. (word_join:int128->int128->int256)
        (word_join
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64))
        (word_join
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)) =
       if b then word_not(word 0) else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let CB256_AND_MASK = prove
 (`!b x:int256.
     word_and (if b then word_not(word 0) else word 0) x =
     if b then x else word 0`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[WORD_AND_0] THEN CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* One AVX2 scan group: entries 4g..4g+3 of the window, 33 instructions.     *)
(* ------------------------------------------------------------------------- *)

let cb256_group_goal mc (off,len) g winoff nb =
  let num n = mk_small_numeral n in
  subst [mc,`mc:byte list`; num off,`off:num`; num (off+len),`offe:num`;
         num (4*g),`n0:num`; num (4*g+1),`n1:num`;
         num (4*g+4),`n4:num`; num (4*g+5),`n5:num`;
         num winoff,`winoff:num`; num (96*nb),`nw:num`; num nb,`nb:num`]
  `!pc sp win w bf.
     val (bf:int64) <= nb
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = sp /\
           read (memory :> bytes64 (word_add sp (word winoff))) s = win /\
           read (memory :> bytes(win,nw)) s = w /\
           read YMM13 s = cb256_cvec 1 /\
           read YMM14 s = cb256_cvec n1 /\
           read YMM15 s = word_duplicate (word_zx bf:int16) /\
           read YMM0 s = cb256_scan w bf n0 0 /\
           read YMM1 s = cb256_scan w bf n0 1 /\
           read YMM2 s = cb256_scan w bf n0 2)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read YMM14 s = cb256_cvec n5 /\
           read YMM0 s = cb256_scan w bf n4 0 /\
           read YMM1 s = cb256_scan w bf n4 1 /\
           read YMM2 s = cb256_scan w bf n4 2)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM11; ZMM12; ZMM14] ,,
       MAYCHANGE [events])`;;

let CB256_GROUP_READS_TAC g nw =
  let mk (j,c) =
    let k = 96 * (4 * g + j) + 32 * c in
    let th0 = SPECL [`win:int64`; mk_small_numeral nw; `w:num`;
                     `s0:x86state`; mk_small_numeral k] CB256_READ_BYTES256 in
    let th1 = CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th0 in
    let th2 = REWRITE_RULE[] th1 in
    k,CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) th2 in
  let pairs = allpairs (fun j c -> (j,c)) (0--3) (0--2) in
  MAP_EVERY (fun p ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(win,n)) s0 = w`) (concl wth)
      then let k,ith = mk p in
           let th = MP ith wth in
           ASSUME_TAC th THEN
           (if k = 0 then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else ALL_TAC)
      else NO_TAC)) pairs;;

let CB256_SCAN_STEP_INST g c =
  let th = SPECL [`w:num`; `bf:int64`; mk_small_numeral (4 * g);
                  mk_small_numeral c] CB256_SCAN_STEP in
  CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) th;;

let CB256_GROUP_TAC execth g nw =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[cb256_cvec] THEN
  ENSURES_INIT_TAC "s0" THEN
  CB256_GROUP_READS_TAC g nw THEN
  X86_STEPS_TAC execth (1--33) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[CB256_BCAST16; CB256_AND_MASK] THEN
  SUBGOAL_THEN `val(bf:int64) < 65536` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CB256_WORD16_EQ; ARITH] THEN
  REWRITE_TAC[CB256_SCAN_STEP_INST g 0; CB256_SCAN_STEP_INST g 1;
              CB256_SCAN_STEP_INST g 2];;

(* The group theorems of a routine, as CB128_GROUPS. *)

let CB256_GROUPS execth groups winoff nb =
  let mc = rand(lhs(concl(fst execth))) in
  let prove_group (g,offlen) =
    prove(cb256_group_goal mc offlen g winoff nb,
          CB256_GROUP_TAC execth g (96 * nb)) in
  Array.of_list(map prove_group (zip (0--(length groups - 1)) groups));;

(* ------------------------------------------------------------------------- *)
(* The selection computed by the routines.                                   *)
(* ------------------------------------------------------------------------- *)

(* The selection result for a window w (a number, entry j at bits 768 * j),  *)
(* index bf (entry bf - 1, nothing if bf = 0) and negation flag neg, exactly *)
(* as the code computes it.                                                  *)

let hmb_comb_sel = new_definition
 `hmb_comb_sel (w:num) bf neg =
    let X = if bf = 0 then 0 else (w DIV 2 EXP (768 * (bf - 1))) MOD 2 EXP 384
    and Y = if bf = 0 then 0
            else (w DIV 2 EXP (768 * (bf - 1) + 384)) MOD 2 EXP 384 in
    (X, if neg = 0 then Y else ((2 EXP 384 + p_384) - Y) MOD 2 EXP 384)`;;


(* ------------------------------------------------------------------------- *)
(* The routine proofs follow the code as a list of actions: plain steps,     *)
(* scan groups (by their group theorems), local mul/sqr calls with the       *)
(* output named, and field-operation macros.                                 *)
(* ------------------------------------------------------------------------- *)

type cb_action = Cbsteps of int | Cbgroup of thm |
  Cbmul of string * int | Cbsqr of string * int |
  Cbmacro of (int -> string list -> tactic) * string list;;

let cb_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

(* Apply a scan-group lemma as one big step from the current state, with the
   pc of the blob, the current RSP, the window ghost and bf. *)

let CB_GEN_GROUP_STEP_TAC exec th (asl,w) =
  let n = cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rspth = find (fun th -> let c = concl th in
     is_eq c && lhand c = mk_comb(`read RSP`,sv)) (map snd asl) in
  let sp = rand(concl rspth) in
  let gth = SPECL [`pc:num`; sp; `win:int64`; `w:num`; `bf:int64`] th in
  let gth' = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) gth in
  (FIRST_ASSUM(fun bth ->
     if concl bth = lhand(concl gth') then MP_TAC(MP gth' bth)
     else NO_TAC) THEN
   X86_BIGSTEP_TAC exec
     ("s"^string_of_int(n+1)))
  (asl,w);;

(* Name the output of a local mul/sqr call, a stack temporary at offset off
   from the routine's RSP = stackpointer + base. *)

let CB_ABBREV_OUT_TAC base v off n (asl,w) =
  let addr = subst [mk_small_numeral(base + off),`k:num`]
               `word_add stackpointer (word k):int64` in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rd = subst [addr,`a:int64`; sv,`s:x86state`]
             `read (memory :> bytes(a,8 * 6)) s` in
  let avoids = itlist (union o thm_frees o snd) asl (frees w) in
  let abv = mk_primed_var avoids (mk_var(v,`:num`)) in
  ABBREV_TAC(mk_eq(abv,rd)) (asl,w);;

(* The actions, for the routines EXEC, the local mul and sqr call tactics    *)
(* and the base of the routine frame (see CB_ABBREV_OUT_TAC).                *)

let CB_ACTIONS_TAC exec (multac,sqrtac,base) =
  let act a (asl,w) =
    let n = cb_state_num (asl,w) in
    let out v off = CB_ABBREV_OUT_TAC base v off (n+1) in
    match a with
      Cbsteps k -> X86_STEPS_TAC exec ((n+1)--(n+k)) (asl,w)
    | Cbmacro(tac,args) -> tac 0 args (asl,w)
    | Cbmul(v,off) -> (multac (n+1) THEN out v off) (asl,w)
    | Cbsqr(v,off) -> (sqrtac (n+1) THEN out v off) (asl,w)
    | Cbgroup th -> CB_GEN_GROUP_STEP_TAC exec th (asl,w) in
  MAP_EVERY act;;

let CB_MOD_DIV = prove
 (`!x a b. b <= a
           ==> (x MOD 2 EXP a) DIV 2 EXP b =
               (x DIV 2 EXP b) MOD 2 EXP (a - b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP a = 2 EXP b * 2 EXP (a - b)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM DIV_MOD]]);;

let CB_JOIN6_0 = prove
 (`!x. bignum_of_wordlist
         [word(x MOD 2 EXP 64):int64;
          word((x DIV 2 EXP 64) MOD 2 EXP 64);
          word((x DIV 2 EXP 128) MOD 2 EXP 64);
          word((x DIV 2 EXP 192) MOD 2 EXP 64);
          word((x DIV 2 EXP 256) MOD 2 EXP 64);
          word((x DIV 2 EXP 320) MOD 2 EXP 64)] =
       x MOD 2 EXP 384`,
  GEN_TAC THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64; MOD_MOD_REFL] THEN
  MAP_EVERY (fun k ->
    let tm = if k = 0 then `x:num`
             else subst [mk_small_numeral k,`k:num`] `x DIV 2 EXP k` in
    MP_TAC(SPECL [tm; `2 EXP 64`] (CONJUNCT1 DIVISION_SIMP)))
   [0;64;128;192;256;320] THEN
  MP_TAC(SPECL [`x:num`; `2 EXP 384`] (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let CB_JOIN6 = prove
 (`!x k. bignum_of_wordlist
          [word((x DIV 2 EXP k) MOD 2 EXP 64):int64;
           word((x DIV 2 EXP (k + 64)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 128)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 192)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 256)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 320)) MOD 2 EXP 64)] =
         (x DIV 2 EXP k) MOD 2 EXP 384`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV; CB_JOIN6_0]);;

(* The halves of the selected entry, against hmb_comb_sel. *)

let CB_SEL_XY = prove
 (`!w b. (if b = 0 then 0 else (w DIV 2 EXP (768 * (b - 1))) MOD 2 EXP 768)
         MOD 2 EXP 384 =
         (if b = 0 then 0 else (w DIV 2 EXP (768 * (b - 1))) MOD 2 EXP 384) /\
         ((if b = 0 then 0 else (w DIV 2 EXP (768 * (b - 1))) MOD 2 EXP 768)
          DIV 2 EXP 384) MOD 2 EXP 384 =
         (if b = 0 then 0
          else (w DIV 2 EXP (768 * (b - 1) + 384)) MOD 2 EXP 384)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[MOD_0; DIV_0; MOD_MOD_EXP_MIN;
              ARITH_RULE `MIN 768 384 = 384`] THEN
  SIMP_TAC[CB_MOD_DIV; ARITH_RULE `384 <= 768`] THEN
  REWRITE_TAC[ARITH_RULE `768 - 384 = 384`; MOD_MOD_REFL] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD]);;

(* Replace e0..e11 by their defining terms (the memory facts about the same
   variables must not be used for this). *)

let CB_EXPAND_E_TAC (asl,w) =
  let ths = filter (fun th ->
     let c = concl th in
     is_eq c && is_var(rhs c) &&
     can (term_match [] `word((E DIV 2 EXP k) MOD 2 EXP 64):int64`) (lhs c))
    (map snd asl) in
  REWRITE_TAC(map SYM ths) (asl,w);;

(* The x and y halves of the stored entry against hmb_comb_sel. *)

let CB_SEL_TAC =
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [e0;e1;e2;e3;e4;e5] = E MOD 2 EXP 384 /\
    bignum_of_wordlist [e6;e7;e8;e9;e10;e11] = (E DIV 2 EXP 384) MOD 2 EXP 384`
  STRIP_ASSUME_TAC THENL
   [CB_EXPAND_E_TAC THEN
    REWRITE_TAC[CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                  (SPECL [`E:num`; `0`] CB_JOIN6);
                CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                  (SPECL [`E:num`; `384`] CB_JOIN6)] THEN
    REWRITE_TAC[EXP; DIV_1];
    ALL_TAC] THEN
  REWRITE_TAC[hmb_comb_sel] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "E" THEN REWRITE_TAC[CB_SEL_XY] THEN
  SUBGOAL_THEN
   `(E DIV 2 EXP 384) MOD 2 EXP 384 =
    (if val(bf:int64) = 0 then 0
     else (w DIV 2 EXP (768 * (val bf - 1) + 384)) MOD 2 EXP 384)`
  ASSUME_TAC THENL [EXPAND_TAC "E" THEN REWRITE_TAC[CB_SEL_XY]; ALL_TAC] THEN
  ABBREV_TAC
   `Y = if val(bf:int64) = 0 then 0
        else (w DIV 2 EXP (768 * (val bf - 1) + 384)) MOD 2 EXP 384` THEN
  ASM_CASES_TAC `val(neg:int64) = 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `bignum_of_wordlist [e6;e7;e8;e9;e10;e11] = Y`
   (SUBST1_TAC o SYM) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
     let c = concl th in is_eq c &&
     (rhs c = `Y:num` ||
      can (term_match []
            `bignum_of_wordlist l = (E DIV 2 EXP 384) MOD 2 EXP 384`)
          c)))) THEN
  MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 384` THEN
  REPEAT CONJ_TAC THENL
   [BOUNDER_TAC[];
    REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
    REWRITE_TAC[CONG_RMOD]] THEN
  SUBGOAL_THEN `bignum_of_wordlist [e6;e7;e8;e9;e10;e11] <= 2 EXP 384 + p_384`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x < 2 EXP 384 ==> x <= 2 EXP 384 + p`) THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
  REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

(* The 12 split facts about the selected entry stored at out (6 or 3 stores  *)
(* of the accumulators, then MEMORY_SPLIT_TAC 1) as read(bytes64(out + 8i))  *)
(* = e_i with e_i abbreviating word((E DIV 2 EXP (64 * i)) MOD 2 EXP 64),    *)
(* given the scan-entry and word-of-entry lemmas of the scan and its number  *)
(* nc of chunks per entry.                                                   *)

let CB_SEL_WORDS_TAC (scanth,wordth,nc) nb outv (asl,w) =
  let n = cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let nbtm = mk_small_numeral nb in
  let bound = subst [nbtm,`nb:num`] `val(bf:int64) <= nb` in
  let bth = find (fun th -> concl th = bound) (map snd asl) in
  let eabbr = find (fun th -> let c = concl th in
                    is_eq c && rhs c = `E:num`) (map snd asl) in
  let scans_tac =
    MAP_EVERY (fun c ->
      let ith = SPECL [`w:num`; `bf:int64`; nbtm; mk_small_numeral c]
                      scanth in
      let cth = ARITH_RULE(mk_binop `(<):num->num->bool`
                           (mk_small_numeral c) (mk_small_numeral nc)) in
      MP_TAC(MP ith (CONJ (ASSUME bound) cth))) (0--(nc-1)) THEN
    REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if rhs(concl th) = `E:num`
                            then RULE_ASSUM_TAC(REWRITE_RULE[th])
                            else NO_TAC) THEN
    ASM_REWRITE_TAC[] in
  let addr i = if i = 0 then outv
               else mk_comb(mk_comb(`word_add:int64->int64->int64`,outv),
                            mk_comb(`word:num->int64`,
                                    mk_small_numeral(8*i))) in
  let fix i (asl,w) =
    let lt = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
              [mk_comb(mk_comb(`(:>):(x86state,(int64->byte))component->
                                   ((int64->byte),int64)component->
                                   (x86state,int64)component`,`memory`),
                       mk_comb(`bytes64:int64->((int64->byte),int64)component`,
                               addr i)); sv]) in
    let th = find (fun th -> let c = concl th in is_eq c && lhs c = lt)
                  (map snd asl) in
    let tm = rhs(concl th) in
    let ev = mk_var("e"^string_of_int i,`:int64`) in
    let target = subst [mk_small_numeral(64*i),`k:num`]
                   `word((E DIV 2 EXP k) MOD 2 EXP 64):int64` in
    let gth = prove(mk_imp(mk_conj(bound,concl eabbr),mk_eq(tm,target)),
       STRIP_TAC THEN scans_tac THEN
       W(fun (_,g) ->
         MP_TAC(PART_MATCH (lhs o rand) wordth (lhs g))) THEN
       CONV_TAC(LAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN
       REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
       CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
       REFL_TAC) in
    let eth = MP gth (CONJ bth eabbr) in
    (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
     ASSUME_TAC(TRANS th eth) THEN
     ABBREV_TAC(mk_eq(ev,target))) (asl,w) in
  MAP_EVERY fix (0--11) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The selected entry: 16-byte chunks (the XMM accumulators) and words.      *)
(* ------------------------------------------------------------------------- *)

let CB128_SCAN_ENTRY = prove
 (`!w bf n c. val(bf:int64) <= n /\ c < 6
     ==> cb128_scan w bf n c =
         word(((if val bf = 0 then 0
                else (w DIV 2 EXP (768 * (val bf - 1))) MOD 2 EXP 768)
               DIV 2 EXP (128 * c)) MOD 2 EXP 128)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cb128_scan; cb128_chunk] THEN
  ASM_CASES_TAC `val(bf:int64) = 0` THEN
  ASM_REWRITE_TAC[LT_REFL; DIV_0; MOD_0] THEN
  SUBGOAL_THEN `0 < val(bf:int64)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (96 * b + 16 * c) = 768 * b + 128 * c`] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SUBGOAL_THEN `2 EXP 768 = 2 EXP (128 * c) * 2 EXP (768 - 128 * c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let CB128_WORD_OF_ENTRY = prove
 (`!E c q. c < 6 /\ q + 64 <= 128
           ==> word_subword (word((E DIV 2 EXP (128 * c)) MOD 2 EXP 128)
                             :int128) (q,64):int64 =
               word((E DIV 2 EXP (128 * c + q)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_subword; VAL_WORD; DIMINDEX_128] THEN
  AP_TERM_TAC THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  ASM_SIMP_TAC[CB_MOD_DIV; ARITH_RULE `q + 64 <= 128 ==> q <= 128`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV; GSYM EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let CB128_SEL_WORDS_TAC =
  CB_SEL_WORDS_TAC (CB128_SCAN_ENTRY,CB128_WORD_OF_ENTRY,6);;

(* ------------------------------------------------------------------------- *)
(* The canonical SSE2 scan state for group 0 after the entry, from the       *)
(* simulated register values (the YMM tops are ghosts).                      *)
(* ------------------------------------------------------------------------- *)

let CB128_FIX_XMM_TAC (reg,target,tac) (asl,w) =
  let n = cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let lt = list_mk_comb(`read:(x86state,int128)component->x86state->int128`,
                        [reg; sv]) in
  (SUBGOAL_THEN (mk_eq(lt,target)) ASSUME_TAC THENL [tac; ALL_TAC]) (asl,w);;

let CB128_SCAN_INIT_TAC =
  let xtac = CB128_XMM_READ_TAC THEN
             CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
             REWRITE_TAC[cb128_cvec; cb128_scan;
                         ARITH_RULE `~(0 < n /\ n <= 0)`] THEN
             CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
             TRY(CONV_TAC WORD_BLAST) in
  MAP_EVERY CB128_FIX_XMM_TAC
   [`XMM6`,cb128_bfvec,xtac;
    `XMM7`,`cb128_cvec 0`,xtac;
    `XMM12`,`cb128_cvec 1`,xtac;
    `XMM8`,`word 316912650130844326686193876996:int128`,xtac;
    `XMM0`,`cb128_scan w bf 0 0`,xtac;
    `XMM1`,`cb128_scan w bf 0 1`,xtac;
    `XMM2`,`cb128_scan w bf 0 2`,xtac;
    `XMM3`,`cb128_scan w bf 0 3`,xtac;
    `XMM4`,`cb128_scan w bf 0 4`,xtac;
    `XMM5`,`cb128_scan w bf 0 5`,xtac];;

(* ------------------------------------------------------------------------- *)
(* The canonical AVX2 scan state for group 0 after the entry, and the        *)
(* selected entry: 32-byte chunks (the YMM accumulators) and words.          *)
(* ------------------------------------------------------------------------- *)

(* Put the scan registers into the canonical state for group 0. *)

let CB256_FIX_YMM_TAC (reg,target,tac) (asl,w) =
  let n = cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let lt = list_mk_comb(`read:(x86state,int256)component->x86state->int256`,
                        [reg; sv]) in
  let th = find (fun th -> let c = concl th in is_eq c && lhs c = lt)
                (map snd asl) in
  let eqth = prove(mk_eq(rhs(concl th),target),tac) in
  (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
   ASSUME_TAC(TRANS th eqth)) (asl,w);;

let CB256_SCAN_INIT_TAC =
  let cvtac = REWRITE_TAC[cb256_cvec] THEN CONV_TAC WORD_REDUCE_CONV
  and bftac = AP_TERM_TAC THEN CONV_TAC WORD_BLAST
  and seltac = REWRITE_TAC[cb256_scan; ARITH_RULE `~(0 < n /\ n <= 0)`] in
  MAP_EVERY CB256_FIX_YMM_TAC
   [`YMM13`,`cb256_cvec 1`,cvtac;
    `YMM14`,`cb256_cvec 1`,cvtac;
    `YMM15`,`word_duplicate (word_zx (bf:int64):int16):int256`,bftac;
    `YMM0`,`cb256_scan w bf 0 0`,seltac;
    `YMM1`,`cb256_scan w bf 0 1`,seltac;
    `YMM2`,`cb256_scan w bf 0 2`,seltac];;

let CB256_SCAN_ENTRY = prove
 (`!w bf n c. val(bf:int64) <= n /\ c < 3
     ==> cb256_scan w bf n c =
         word(((if val bf = 0 then 0
                else (w DIV 2 EXP (768 * (val bf - 1))) MOD 2 EXP 768)
               DIV 2 EXP (256 * c)) MOD 2 EXP 256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cb256_scan; cb256_chunk] THEN
  ASM_CASES_TAC `val(bf:int64) = 0` THEN
  ASM_REWRITE_TAC[LT_REFL; DIV_0; MOD_0] THEN
  SUBGOAL_THEN `0 < val(bf:int64)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (96 * b + 32 * c) = 768 * b + 256 * c`] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SUBGOAL_THEN `2 EXP 768 = 2 EXP (256 * c) * 2 EXP (768 - 256 * c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let CB256_SUBWORD_ENTRY = prove
 (`!x p q. p + 128 <= 256 /\ q + 64 <= 128
           ==> word_subword
                (word_subword (word x:int256) (p,128):int128) (q,64):int64 =
               word((x DIV 2 EXP (p + q)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_subword; VAL_WORD; DIMINDEX_256; DIMINDEX_128] THEN
  AP_TERM_TAC THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  ASM_SIMP_TAC[CB_MOD_DIV; ARITH_RULE `p + 128 <= 256 ==> p <= 256`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN (256 - p) 128 = 128` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CB_MOD_DIV; ARITH_RULE `q + 64 <= 128 ==> q <= 128`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV; GSYM EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let CB256_WORD_OF_ENTRY = prove
 (`!E c p q. c < 3 /\ p + 128 <= 256 /\ q + 64 <= 128
             ==> word_subword
                  (word_subword (word((E DIV 2 EXP (256 * c)) MOD 2 EXP 256)
                                 :int256) (p,128):int128) (q,64):int64 =
                 word((E DIV 2 EXP (256 * c + p + q)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CB256_SUBWORD_ENTRY] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[CB_MOD_DIV; ARITH_RULE
   `p + 128 <= 256 /\ q + 64 <= 128 ==> p + q <= 256`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV; GSYM EXP_ADD; ADD_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let CB256_SEL_WORDS_TAC =
  CB_SEL_WORDS_TAC (CB256_SCAN_ENTRY,CB256_WORD_OF_ENTRY,3);;

(* ------------------------------------------------------------------------- *)
(* The opening of a routine proof: the variables vars of the statement       *)
(* (with the input point split), the frame of the given size below the       *)
(* return address, the callee-saved registers, then the tactic pretac (the   *)
(* ghost YMM registers of the SSE2 routines) and the initial state.          *)
(* ------------------------------------------------------------------------- *)

let cb_jd_vars =
  [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `out:int64`;
   `win:int64`; `w:num`; `bf:int64`; `neg:int64`; `pc:num`];;

let cb_jm_vars =
  [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
   `x2:num`; `y2:num`; `win:int64`; `w:num`; `bf:int64`; `neg:int64`;
   `pc:num`];;

let CB_ROUTINE_INTRO_TAC execth vars frame pretac =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC vars THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst execth] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory;
              bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  pretac THEN
  ENSURES_INIT_TAC "s0";;

(* ------------------------------------------------------------------------- *)
(* The point algebra at the end of the routine proofs, as in the proofs of   *)
(* P384_JDOUBLE_CORRECT and P384_JMIXADD_CORRECT (plain) and                 *)
(* P384_MONTJDOUBLE_CORRECT and P384_MONTJMIXADD_CORRECT (Montgomery), from  *)
(* DISCARD_STATE_TAC on, for the final state named sname.                    *)
(* ------------------------------------------------------------------------- *)

let CB_JD_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  X_GEN_TAC `P:(int#int)option` THEN
  REWRITE_TAC[represents_plain_p384; tripled] THEN
  REWRITE_TAC[modular_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if can (term_match [] `(&x:int == e) (mod &p_384)`) (concl th)
    then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP weaklemma th])
    else NO_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_SUB_REM; GSYM INT_ADD_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_MUL_REM]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; INT_REM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_double THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_double_unexceptional; nistp384;
                  INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

let CB_JM_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  REWRITE_TAC[WORD_BITWISE_RULE
    `word_or (word_or (word_or x0 x2) x4)
             (word_or (word_or x1 x3) x5) =
     word_or x0 (word_or x1 (word_or x2 (word_or x3 (word_or x4 x5))))`] THEN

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
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

let CB_MONTJD_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  X_GEN_TAC `P:(int#int)option` THEN
  REWRITE_TAC[represents_p384; tripled] THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (MP_TAC o C SPEC unreplemma) [`z1:num`; `y1:num`; `x1:num`] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN POP_ASSUM(K ALL_TAC))
   [`x1d = inverse_mod p_384 (2 EXP 384) * x1`;
    `y1d = inverse_mod p_384 (2 EXP 384) * y1`;
    `z1d = inverse_mod p_384 (2 EXP 384) * z1`] THEN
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
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_double THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_double_unexceptional; nistp384;
                  INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

let CB_MONTJM_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  REWRITE_TAC[WORD_BITWISE_RULE
    `word_or (word_or (word_or x0 x2) x4)
             (word_or (word_or x1 x3) x5) =
     word_or x0 (word_or x1 (word_or x2 (word_or x3 (word_or x4 x5))))`] THEN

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
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The mathematics of the main code of the comb.                             *)
(* ------------------------------------------------------------------------- *)

(* The accumulator scalar at the head of loop iteration j = 0, ..., 7 (the   *)
(* comb iteration done by loop iteration j is i = 6 - j; the loop starts     *)
(* from the point at infinity).                                              *)

let hmb_loop_acc = new_definition
 `hmb_loop_acc u j = if j = 0 then &0 else hmb_acc u (7 - j) 0`;;

let HMB_LOOP_ACC_NEXT = prove
 (`!u j. j < 7 ==> hmb_loop_acc u (j + 1) = hmb_acc u (6 - j) 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hmb_loop_acc; ADD_EQ_0; ARITH_EQ] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let HMB_LOOP_ACC_TOP = prove
 (`!u j. j < 7
         ==> &2 * hmb_loop_acc u j + hmb_comb u 7 (6 - j) =
             hmb_acc u (6 - j) 7`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hmb_loop_acc] THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[SUB_0; HMB_ACC_FIRST] THEN INT_ARITH_TAC;
    MP_TAC(SPECL [`u:num`; `6 - j`] HMB_ACC_DOUBLE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `6 - j + 1 = 7 - j` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

let HMB_NODOUBLE_TOP = prove
 (`!u j. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ j < 7
         ==> ~(group_zpow p384_group G_384 (&2 * hmb_loop_acc u j) =
               group_zpow p384_group G_384 (hmb_comb u 7 (6 - j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hmb_loop_acc] THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[SUB_0; GSYM HMB_ACC_FIRST; HMB_ZPOW_EQ] THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN MATCH_MP_TAC HMB_NOT_CONG THEN
    MP_TAC(SPECL [`u:num`; `6`; `7`] HMB_ACC_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; INT_ARITH_TAC];
    MP_TAC(SPECL [`u:num`; `6 - j`] HMB_NO_DOUBLING_DOUBLE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `6 - j + 1 = 7 - j` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

(* One routine call: the doubling, the addition of the top block after the   *)
(* doubling, the addition of block m < 7, for any representations rep of     *)
(* Jacobian points and rep2 of affine points.                                *)

let HMB_DOUBLE_STEP = prove
 (`!(rep:(int#int)option->num#num#num->bool) a t1 t3.
     rep (group_zpow p384_group G_384 a) t1 /\
     (!P. rep P t1 ==> rep (group_mul p384_group P P) t3)
     ==> rep (group_zpow p384_group G_384 (&2 * a)) t3`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * a:int = a + a`; GSYM HMB_ZPOW_ADD] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let HMB_ADD_TOP = prove
 (`!(rep:(int#int)option->num#num#num->bool)
    (rep2:(int#int)option->num#num->bool) u j t1 t2 t3.
     2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ j < 7 /\
     rep (group_zpow p384_group G_384 (&2 * hmb_loop_acc u j)) t1 /\
     rep2 (group_zpow p384_group G_384 (hmb_comb u 7 (6 - j))) t2 /\
     (!P1 P2. rep P1 t1 /\ rep2 P2 t2 /\ ~(P1 = P2)
              ==> rep (group_mul p384_group P1 P2) t3)
     ==> rep (group_zpow p384_group G_384 (hmb_acc u (6 - j) 7)) t3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `j:num`] HMB_LOOP_ACC_TOP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM HMB_ZPOW_ADD] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HMB_NODOUBLE_TOP THEN ASM_REWRITE_TAC[]);;

let HMB_ADD_STEP = prove
 (`!(rep:(int#int)option->num#num#num->bool)
    (rep2:(int#int)option->num#num->bool) u i m t1 t2 t3.
     2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 7 /\ m < 7 /\
     rep (group_zpow p384_group G_384 (hmb_acc u i (m + 1))) t1 /\
     rep2 (group_zpow p384_group G_384 (hmb_comb u m i)) t2 /\
     (!P1 P2. rep P1 t1 /\ rep2 P2 t2 /\ ~(P1 = P2)
              ==> rep (group_mul p384_group P1 P2) t3)
     ==> rep (group_zpow p384_group G_384 (hmb_acc u i m)) t3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `m:num`] HMB_ACC_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM HMB_ZPOW_ADD] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HMB_NO_DOUBLING_STEP_GROUP THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The table windows of the routine calls and the selected entries.          *)
(* ------------------------------------------------------------------------- *)

let hmb_toff = new_definition
 `hmb_toff m = if m = 7 then 0 else 3072 + 6144 * (6 - m)`;;

let hmb_tlen = new_definition
 `hmb_tlen m = if m = 7 then 3072 else 6144`;;

(* The window of block m in the table t (as a number).                       *)

let hmb_win = new_definition
 `hmb_win t m = (t DIV 2 EXP (8 * hmb_toff m)) MOD 2 EXP (8 * hmb_tlen m)`;;

let HMB_TOFF_TLEN = prove
 (`!m. m <= 7 ==> hmb_toff m + hmb_tlen m <= 46176`,
  REWRITE_TAC[hmb_toff; hmb_tlen] THEN GEN_TAC THEN COND_CASES_TAC THEN
  ARITH_TAC);;

let HMB_WIN_READ = prove
 (`!s tab t m.
     read (memory :> bytes(tab,46176)) s = t /\ m <= 7
     ==> read (memory :> bytes(word_add tab (word(hmb_toff m)),hmb_tlen m)) s =
         hmb_win t m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hmb_win] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HMB_TOFF_TLEN) THEN ARITH_TAC);;

let HMB_WIN_XY = prove
 (`!s tab t m idx.
     read (memory :> bytes(tab,46176)) s = t /\
     m <= 7 /\ 96 * (idx + 1) <= hmb_tlen m
     ==> (hmb_win t m DIV 2 EXP (768 * idx)) MOD 2 EXP 384 =
         bignum_from_memory (word_add tab (word(hmb_toff m + 96 * idx)),6) s /\
         (hmb_win t m DIV 2 EXP (768 * idx + 384)) MOD 2 EXP 384 =
         bignum_from_memory
          (word_add tab (word(hmb_toff m + 96 * idx + 48)),6) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:x86state`; `tab:int64`; `t:num`; `m:num`] HMB_WIN_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; READ_COMPONENT_COMPOSE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `768 * idx = 8 * (96 * idx)`;
                ARITH_RULE `384 = 8 * 48`];
    REWRITE_TAC[ARITH_RULE `768 * idx + 384 = 8 * (96 * idx + 48)`;
                ARITH_RULE `384 = 8 * 48`]] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN
  (CONJ_TAC THENL [CONV_TAC WORD_RULE; ASM_ARITH_TAC]));;

(* The entry selected by a routine call represents the signed multiple of    *)
(* G, for representation r and the table lemma tableth of the proof (see     *)
(* HMB_TABLE_TAC): the table number t is taken from its antecedent.          *)

let HMB_WIN_SEL r tableth =
  let t = rand(lhand(concl tableth)) in
  let tm = subst [r.hmbr_rep2,`rep2:(int#int)option->num#num->bool`;
                  t,`t:num`]
   `!s tab m idx neg.
     read (memory :> bytes(tab,46176)) s = t /\
     m <= 7 /\ idx < 2 EXP (hmb_teeth m - 1)
     ==> rep2 (group_zpow p384_group G_384
                (if neg then --(hmb_entry m idx) else hmb_entry m idx))
              (hmb_comb_sel (hmb_win t m) (idx + 1) (if neg then 1 else 0))`
  and xytm = subst [r.hmbr_rep2,`rep2:(int#int)option->num#num->bool`]
   `rep2 (group_zpow p384_group G_384 (hmb_entry m idx))
     (bignum_from_memory (word_add tab (word(hmb_toff m + 96 * idx)),6) s,
      bignum_from_memory
       (word_add tab (word(hmb_toff m + 96 * idx + 48)),6) s) /\
    ~(bignum_from_memory
       (word_add tab (word(hmb_toff m + 96 * idx + 48)),6) s = 0)` in
  prove(tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `96 * (idx + 1) <= hmb_tlen m` ASSUME_TAC THENL
   [UNDISCH_TAC `idx < 2 EXP (hmb_teeth m - 1)` THEN
    REWRITE_TAC[hmb_tlen; hmb_teeth] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:x86state`; `tab:int64`; t; `m:num`; `idx:num`]
    HMB_WIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[hmb_comb_sel; ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN xytm MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP tableth) THEN
    ASM_CASES_TAC `m = 7` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REWRITE_TAC[hmb_toff; ADD_CLAUSES] THEN
      DISCH_THEN(MP_TAC o SPEC `idx:num` o CONJUNCT1) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `idx < 2 EXP (hmb_teeth 7 - 1)` THEN
      REWRITE_TAC[hmb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      ASM_REWRITE_TAC[hmb_toff; GSYM ADD_ASSOC] THEN
      DISCH_THEN(MP_TAC o SPEC `m:num` o CONJUNCT1 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `idx:num`) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `idx < 2 EXP (hmb_teeth m - 1)` THEN
      ASM_REWRITE_TAC[hmb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC];
    ALL_TAC] THEN
  SPEC_TAC
   (`bignum_from_memory (word_add tab (word(hmb_toff m + 96 * idx + 48)),6) s`,
    `y:num`) THEN
  SPEC_TAC
   (`bignum_from_memory (word_add tab (word(hmb_toff m + 96 * idx)),6) s`,
    `x:num`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `neg:bool` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_384] THEN
  SUBGOAL_THEN `((2 EXP 384 + p_384) - y) MOD 2 EXP 384 = p_384 - y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
     [r.hmbr_def2]) THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    MATCH_MP_TAC r.hmbr_neg2 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* After the loop: the fix-up addition of -G, the select by the parity and   *)
(* the conditional negation by the fold.                                     *)
(* ------------------------------------------------------------------------- *)

let HMB_GROUP_INV_G = prove
 (`group_inv p384_group G_384 = group_zpow p384_group G_384 (-- &1)`,
  SIMP_TAC[GROUP_ZPOW_NEG; GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_384]);;

let HMB_FIXUP_STEP = prove
 (`!(rep:(int#int)option->num#num#num->bool)
    (rep2:(int#int)option->num#num->bool) u t1 t2 t3.
     2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\
     rep (group_zpow p384_group G_384 (hmb_acc u 0 0)) t1 /\
     rep2 (group_inv p384_group G_384) t2 /\
     (!P1 P2. rep P1 t1 /\ rep2 P2 t2 /\ ~(P1 = P2)
              ==> rep (group_mul p384_group P1 P2) t3)
     ==> rep (group_zpow p384_group G_384 (hmb_acc u 0 0 - &1)) t3`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `a - &1:int = a + -- &1`; GSYM HMB_ZPOW_ADD] THEN
  REWRITE_TAC[GSYM HMB_GROUP_INV_G] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[HMB_GROUP_INV_G] THEN
  MATCH_MP_TAC HMB_NO_DOUBLING_FIXUP_GROUP THEN ASM_REWRITE_TAC[]);;

let HMB_SELECT_KF = prove
 (`!(rep:(int#int)option->num#num#num->bool) n u t a.
     hmb_u n = u /\
     rep (group_zpow p384_group G_384 (hmb_acc u 0 0)) a /\
     rep (group_zpow p384_group G_384 (hmb_acc u 0 0 - &1)) t
     ==> rep (group_zpow p384_group G_384 (&(hmb_kf n)))
          (if hmb_even n then t else a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[HMB_ACC_FINAL; HMB_KODD_ALT; GSYM INT_OF_NUM_ADD] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[INT_ARITH `(x + &1) - &1:int = x`; INT_ADD_RID] THEN
  MESON_TAC[]);;

(* The final negation by the fold, given the negation lemma of rep.          *)

let HMB_FINAL = prove
 (`!(rep:(int#int)option->num#num#num->bool).
     (!P x y z.
        rep P (x,y,z)
        ==> P IN group_carrier p384_group
            ==> rep (group_inv p384_group P)
                  (x,(if y = 0 then 0 else p_384 - y),z))
     ==> !n x y z.
           rep (group_zpow p384_group G_384 (&(hmb_kf n))) (x,y,z)
           ==> rep (group_pow p384_group G_384 n)
                (x,(if hmb_fold n then (if y = 0 then 0 else p_384 - y)
                    else y),z)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow p384_group G_384 n =
    group_zpow p384_group G_384
     (if hmb_fold n then --(&(hmb_kf n)) else &(hmb_kf n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM GROUP_NPOW; HMB_ZPOW_EQ] THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN REWRITE_TAC[HMB_FOLD_CONG];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_384] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP th)) THEN
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_384]);;

(* The scalar word u = kf DIV 2 + 2^384 from the words of kf.                *)

let HMB_SHIFT1 = prove
 (`!s0 s1 s2 s3 s4 s5:int64.
     bignum_of_wordlist
      [word_subword (word_join s1 s0:int128) (1,64);
       word_subword (word_join s2 s1:int128) (1,64);
       word_subword (word_join s3 s2:int128) (1,64);
       word_subword (word_join s4 s3:int128) (1,64);
       word_subword (word_join s5 s4:int128) (1,64);
       word_ushr s5 1; word 1] =
     bignum_of_wordlist [s0; s1; s2; s3; s4; s5] DIV 2 + 2 EXP 384`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [word_subword (word_join s1 s0:int128) (1,64);
      word_subword (word_join s2 s1:int128) (1,64);
      word_subword (word_join s3 s2:int128) (1,64);
      word_subword (word_join s4 s3:int128) (1,64);
      word_subword (word_join s5 s4:int128) (1,64);
      word_ushr s5 1] =
    bignum_of_wordlist [s0; s1; s2; s3; s4; s5] DIV 2`
  (SUBST1_TAC o SYM) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(s0:int64) MOD 2` THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_1] THEN ARITH_TAC]);;

(* The even mask from the low word of kf.                                    *)

let HMB_EVEN_WORD = prove
 (`!(f0:int64) l.
     EVEN(bignum_of_wordlist (CONS f0 l)) <=> ~bit 0 f0`,
  REWRITE_TAC[bignum_of_wordlist; EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH] THEN
  REWRITE_TAC[BIT_LSB; NOT_ODD]);;

(* ------------------------------------------------------------------------- *)
(* The correctness proof of the main code, for a value of type hmb_config:   *)
(* the trimmed main code (|- !pc tables. tmc pc tables = ...) and its EXEC;  *)
(* the routines blob (|- mc = ...), at offset 0xb8b of the trimmed code,     *)
(* with the theorems of its two routines; the frame base fb (the main code   *)
(* runs with RSP = stackpointer + fb, the routines use the fb bytes          *)
(* below); the bytes-loaded and table lemmas of the table; the point         *)
(* representation.                                                           *)
(* ------------------------------------------------------------------------- *)

type hmb_config =
  {hmb_tmc : thm;
   hmb_exec : thm * thm option array;
   hmb_routines : thm;
   hmb_jdsel : thm;
   hmb_jmsel : thm;
   hmb_fb : int;
   hmb_bytes_loaded : thm;
   hmb_table : thm;
   hmb_repr : hmb_repr};;

(* The table as a number, num_of_bytelist of the table data, from the        *)
(* antecedent of the table lemma.                                            *)

let hmb_table_num cfg = rand(lhand(concl cfg.hmb_table));;

(* The stack frame, relative to stackpointer = the RSP of the main code      *)
(* minus fb: fb the accumulator (x,y,z); fb + 144 the selected entry (x,y);  *)
(* fb + 240 the fix-up sum; fb + 384 the scalar word (7 words); fb + 440     *)
(* res; fb + 448 the even mask; fb + 456 the fold mask. Terms are written    *)
(* with fb + k and instantiated by hmb_frame.                                *)

let hmb_frame fb =
  let rec inst tm =
    match tm with
      Comb(Comb(Const("+",_),Var("fb",_)),k) ->
        mk_small_numeral(fb + dest_small_numeral k)
    | Var("fb",_) -> mk_small_numeral fb
    | Comb(s,t) -> mk_comb(inst s,inst t)
    | Abs(v,b) -> mk_abs(v,inst b)
    | _ -> tm in
  inst;;

(* The two routine calls, at the routine entry just after the call           *)
(* instruction (JDOUBLESEL at blob offset 0, JMIXADDSEL further on).         *)

let hmb_call_tacs (tmc',execth,routines_mc,jdth,jmth) =
  let prep th = CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
    (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory] th) in
  X86_SUBROUTINE_SIM_TAC (tmc',execth,0xb8b,routines_mc,prep jdth)
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 6)) s,
     read(memory :> bytes(word_add (read RSI s) (word 48),8 * 6)) s,
     read(memory :> bytes(word_add (read RSI s) (word 96),8 * 6)) s`;
    `read RDX s`; `read RCX s`; `read(memory :> bytes(read RCX s,3072)) s`;
    `read R8 s`; `read R9 s`;
    `pc + 0xb8b`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`],
  X86_SUBROUTINE_SIM_TAC (tmc',execth,0xb8b,routines_mc,prep jmth)
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 6)) s,
     read(memory :> bytes(word_add (read RSI s) (word 48),8 * 6)) s,
     read(memory :> bytes(word_add (read RSI s) (word 96),8 * 6)) s`;
    `read RDX s`;
    `read(memory :> bytes(read RDX s,8 * 6)) s,
     read(memory :> bytes(word_add (read RDX s) (word 48),8 * 6)) s`;
    `read RCX s`; `read(memory :> bytes(read RCX s,6144)) s`;
    `read R8 s`; `read R9 s`;
    `pc + 0xb8b`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* The table window of block m in memory, as a closed term.                  *)

let hmb_window_th t m =
  GEN `s:x86state`
   (REWRITE_RULE[WORD_ADD_0]
     (CONV_RULE NUM_REDUCE_CONV
       (REWRITE_RULE[hmb_toff; hmb_tlen]
         (SPECL [`s:x86state`; `word tables:int64`; t; mk_small_numeral m]
                HMB_WIN_READ))));;

let hmb_acc_rd fb = hmb_frame fb
 `read (memory :> bytes(word_add stackpointer (word fb),8 * 6)) s,
  read (memory :> bytes(word_add stackpointer (word(fb + 48)),8 * 6)) s,
  read (memory :> bytes(word_add stackpointer (word(fb + 96)),8 * 6)) s`;;

let hmb_tab_rd fb = hmb_frame fb
 `read (memory :> bytes(word_add stackpointer (word(fb + 144)),8 * 6)) s,
  read (memory :> bytes(word_add stackpointer (word(fb + 192)),8 * 6)) s`;;

let hmb_common cfg = hmb_frame cfg.hmb_fb (subst [hmb_table_num cfg,`t:num`]
 `read (memory :> bytes(word tables,46176)) s = t /\
  read RSP s = word_add stackpointer (word fb) /\
  read R12 s = word tables /\
  read R13 s = word(7 - j) /\
  read (memory :> bytes64 (word_add stackpointer (word(fb + 440)))) s = res /\
  read (memory :> bytes64 (word_add stackpointer (word(fb + 448)))) s =
  (if hmb_even n then word 18446744073709551615 else word 0) /\
  read (memory :> bytes64 (word_add stackpointer (word(fb + 456)))) s =
  (if hmb_fold n then word 18446744073709551615 else word 0) /\
  read (memory :> bytes(word_add stackpointer (word(fb + 384)),8 * 7)) s =
  2 EXP j * u`);;

let hmb_rep cfg a =
  list_mk_comb(cfg.hmb_repr.hmbr_rep,
   [mk_comb(`group_zpow p384_group G_384`,a); hmb_acc_rd cfg.hmb_fb]);;

let hmb_rep2 cfg a =
  list_mk_comb(cfg.hmb_repr.hmbr_rep2,
   [mk_comb(`group_zpow p384_group G_384`,a); hmb_tab_rd cfg.hmb_fb]);;

let hmb_main_pq cfg =
  list_mk_abs([`j:num`; `s:x86state`],
   mk_conj(list_mk_conj(conjuncts(hmb_common cfg) @
                        [hmb_rep cfg `hmb_loop_acc u j`]),
           `read ZF s <=> j = 7`));;

(* The state after routine call c = 0, ..., 8 of a loop iteration j:         *)
(* call 0 doubles and selects block 7, call c = 1..7 adds block 8 - c and    *)
(* selects block 7 - c, call 8 adds block 0.                                 *)

let hmb_ret = [0x2af; 0x358; 0x401; 0x4aa; 0x553; 0x5fc; 0x6a5; 0x74e; 0x76c];;

let hmb_accval c =
  if c = 0 then `&2 * hmb_loop_acc u j`
  else list_mk_comb(`hmb_acc`,[`u:num`; `6 - j`; mk_small_numeral(8 - c)]);;

let hmb_mid cfg c =
  let tabrep =
    if c <= 7 then
      [hmb_rep2 cfg (list_mk_comb(`hmb_comb`,
                     [`u:num`; mk_small_numeral(7 - c); `6 - j`]))]
    else [] in
  mk_abs(`s:x86state`,
    list_mk_conj(conjuncts(hmb_common cfg) @ [hmb_rep cfg (hmb_accval c)] @
                 tabrep));;

(* ------------------------------------------------------------------------- *)
(* Tactics for one routine call of the loop body. They take a context with   *)
(* the configuration and what HMB_DRIVER_TAC derives from it once: the digit *)
(* theorems, the selection theorem HMB_WIN_SEL and the two call tactics.     *)
(* ------------------------------------------------------------------------- *)

type hmb_context =
  {cx_cfg : hmb_config;
   cx_digits : thm list;
   cx_winsel : thm;
   cx_jd : int -> tactic;
   cx_jm : int -> tactic};;

let HMB_ABBREV_READS_TAC sv l =
  MAP_EVERY (fun (v,a) ->
    ABBREV_TAC(mk_eq(mk_var(v,`:num`),
      subst [mk_small_numeral a,`a:num`; sv,`s:x86state`]
       `read (memory :> bytes(word_add stackpointer (word a),8 * 6)) s`))) l;;

let HMB_DIGIT_FIX_TAC ctx m =
  let th = INST (map (fun k -> mk_var("h_"^string_of_int k,`:int64`),
                               mk_var("h"^string_of_int k,`:int64`)) (0--6))
                (el m ctx.cx_digits) in
  MP_TAC(SPECL [`u:num`; `j:num`] th) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th]) THEN
                       RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 th]));;

let HMB_VAL_WORD_COND = prove
 (`!b. val(word(if b then 1 else 0):int64) = if b then 1 else 0`,
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[VAL_WORD_0; VAL_WORD_1]);;

let HMB_VAL_WORD_IDX = prove
 (`!u m i. m <= 7 ==> val(word(hmb_idx u m i + 1):int64) = hmb_idx u m i + 1 /\
                      hmb_idx u m i + 1 <= 2 EXP (hmb_teeth m - 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASSUME_TAC(SPECL [`u:num`; `m:num`; `i:num`] HMB_IDX_BOUND) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
  TRANS_TAC LET_TRANS `2 EXP (hmb_teeth m - 1)` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LT_EXP; hmb_teeth] THEN ARITH_TAC);;

(* The bound val bf <= 2 EXP (T - 1) needed by the routine call.             *)

let HMB_IDX_BOUND_TAC m =
  let mt = mk_small_numeral m in
  let mle = EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool` mt `7`)) in
  let th = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[hmb_teeth]
             (MP (SPECL [`u:num`; mt; `6 - j`] HMB_VAL_WORD_IDX) mle)) in
  let th1,th2 = CONJ_PAIR th in
  ASSUME_TAC(CONV_RULE(LAND_CONV(REWR_CONV(SYM th1))) th2);;

(* The selected entry after call c represents the comb value.                *)

let HMB_SEL_REP_TAC ctx m sv =
  let mt = mk_small_numeral m in
  let mle = EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool` mt `7`)) in
  let decth = CONJ (SPECL [`u:num`; mt; `6 - j`] HMB_IDX_BOUND)
                   (SPECL [`u:num`; mt; `6 - j`] HMB_COMB_ENTRY) in
  let valth =
    CONJUNCT1(MP (SPECL [`u:num`; mt; `6 - j`] HMB_VAL_WORD_IDX) mle) in
  let gl = subst [mt,`m:num`;
                  ctx.cx_cfg.hmb_repr.hmbr_rep2,
                  `rep2:(int#int)option->num#num->bool`]
   `(rep2:(int#int)option->num#num->bool)
     (group_zpow p384_group G_384 (hmb_comb u m (6 - j))) (xu,yu)` in
  SUBGOAL_THEN gl ASSUME_TAC THENL
   [STRIP_ASSUME_TAC decth THEN ASM_REWRITE_TAC[valth; HMB_VAL_WORD_COND] THEN
    MATCH_MP_TAC(SPECL [sv; `word tables:int64`] ctx.cx_winsel) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `xu:num,yu:num`))];;

(* The accumulator after call c, from the routine's implication.             *)

let HMB_ADD_REP_TAC ctx c =
  let r = ctx.cx_cfg.hmb_repr in
  let gl = list_mk_comb(r.hmbr_rep,
             [mk_comb(`group_zpow p384_group G_384`,hmb_accval c);
              `(xb,yb,zb):num#num#num`]) in
  let th =
    if c = 1 then
      SPECL [`u:num`; `j:num`; `(xa,ya,za):num#num#num`; `(xt,yt):num#num`;
             `(xb,yb,zb):num#num#num`]
       (ISPECL [r.hmbr_rep; r.hmbr_rep2] HMB_ADD_TOP)
    else
      CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
       (SPECL [`u:num`; `6 - j`; mk_small_numeral(8 - c);
               `(xa,ya,za):num#num#num`; `(xt,yt):num#num`;
               `(xb,yb,zb):num#num#num`]
        (ISPECL [r.hmbr_rep; r.hmbr_rep2] HMB_ADD_STEP)) in
  SUBGOAL_THEN gl ASSUME_TAC THENL
   [MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_ARITH_TAC);
    ALL_TAC];;

(* Calls 1..7 of a loop iteration: digit of block m = 7 - c, the routine     *)
(* adding the entry selected by the previous call and selecting block m.     *)

(* The scalar word and the accumulator (and the selected entry) at s0.       *)

let hmb_scalar_rd fb = hmb_frame fb
 `read (memory :> bytes(word_add stackpointer (word(fb + 384)),8 * 7)) s0`;;

let hmb_acc_names fb p =
  map (fun (v,k) -> v^p,fb + k) ["x",0; "y",48; "z",96];;

let hmb_tab_names fb p = map (fun (v,k) -> v^p,fb + k) ["x",144; "y",192];;

let HMB_CHUNK_TAC ctx c =
  let cfg = ctx.cx_cfg in
  let m = 7 - c and fb = cfg.hmb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (hmb_scalar_rd fb) THEN
  HMB_ABBREV_READS_TAC `s0:x86state`
   (hmb_acc_names fb "a" @ hmb_tab_names fb "t") THEN
  X86_STEPS_TAC cfg.hmb_exec (1--48) THEN
  HMB_DIGIT_FIX_TAC ctx m THEN HMB_IDX_BOUND_TAC m THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (hmb_window_th (hmb_table_num cfg) m)) THEN
  ctx.cx_jm 49 THEN
  HMB_ABBREV_READS_TAC `s49:x86state`
   (hmb_acc_names fb "b" @ hmb_tab_names fb "u") THEN
  HMB_SEL_REP_TAC ctx m `s49:x86state` THEN
  HMB_ADD_REP_TAC ctx c THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* Call 8: the addition of the entry of block 0 (selecting nothing).         *)

let HMB_CHUNK8_TAC ctx =
  let cfg = ctx.cx_cfg in
  let fb = cfg.hmb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (hmb_scalar_rd fb) THEN
  HMB_ABBREV_READS_TAC `s0:x86state`
   (hmb_acc_names fb "a" @ hmb_tab_names fb "t") THEN
  X86_STEPS_TAC cfg.hmb_exec (1--7) THEN
  ctx.cx_jm 8 THEN
  HMB_ABBREV_READS_TAC `s8:x86state` (hmb_acc_names fb "b") THEN
  HMB_ADD_REP_TAC ctx 8 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* Accumulating steps that never accumulate RSP, R12 or R13.                 *)

let HMB_ACCSTEPS_TAC execth anums snums =
  MAP_EVERY (fun n ->
    let s = "s"^string_of_int n in
    X86_SINGLE_STEP_TAC execth s THEN
    (if mem n anums then
       TRY(ACCUMULATEX_ARITH_TAC [`RSP`; `R12`; `R13`] s THEN CLARIFY_TAC)
     else ALL_TAC)) snums;;

let HMB_SHIFT_BOUND = prove
 (`!j u. j <= 6 /\ u < 2 EXP 384 + 2 EXP 382
         ==> 2 * (2 EXP j * u) < 2 EXP 448`,
  REPEAT STRIP_TAC THEN TRANS_TAC LET_TRANS `2 * (2 EXP 6 * u)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL; LE_MULT_RCANCEL; LE_EXP] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `u < 2 EXP 384 + 2 EXP 382` THEN ARITH_TAC]);;

(* The end of the loop body: the scalar word doubled, the counter.           *)

let HMB_CHUNK9_TAC ctx =
  let cfg = ctx.cx_cfg in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (hmb_scalar_rd cfg.hmb_fb) THEN
  HMB_ABBREV_READS_TAC `s0:x86state` (hmb_acc_names cfg.hmb_fb "a") THEN
  HMB_ACCSTEPS_TAC cfg.hmb_exec [2;5;8;11;14;17;20] (1--22) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[HMB_LOOP_ACC_NEXT] THEN
  SUBGOAL_THEN `word_sub (word (7 - j)) (word 1):int64 = word (7 - (j + 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `7 - (j + 1) = (7 - j) - 1`] THEN
    MATCH_MP_TAC WORD_SUB2 THEN ASM_ARITH_TAC;
    REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 EXP (j + 1) * u = 2 * bignum_of_wordlist
                    [h_0; h_1; h_2; h_3; h_4; h_5; h_6]`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
      MP_TAC(ISPEC `[sum_s2; sum_s5; sum_s8; sum_s11; sum_s14; sum_s17;
                     sum_s20]:int64 list` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
      REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[REAL_POS];
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HMB_SHIFT_BOUND THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REAL_INTEGER_TAC;
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `7 - (j + 1) < 2 EXP 64`
     (fun th -> SIMP_TAC[MOD_LT; th]) THENL
     [CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ASM_ARITH_TAC]];;

(* Call 0: the digit of block 7 and the doubling, selecting block 7.         *)

let HMB_CHUNK0_TAC ctx =
  let cfg = ctx.cx_cfg in
  let fb = cfg.hmb_fb and rep = cfg.hmb_repr.hmbr_rep in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (hmb_scalar_rd fb) THEN
  HMB_ABBREV_READS_TAC `s0:x86state` (hmb_acc_names fb "a") THEN
  X86_STEPS_TAC cfg.hmb_exec (1--43) THEN
  HMB_DIGIT_FIX_TAC ctx 7 THEN HMB_IDX_BOUND_TAC 7 THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (hmb_window_th (hmb_table_num cfg) 7)) THEN
  ctx.cx_jd 44 THEN
  HMB_ABBREV_READS_TAC `s44:x86state`
   (hmb_acc_names fb "b" @ hmb_tab_names fb "u") THEN
  HMB_SEL_REP_TAC ctx 7 `s44:x86state` THEN
  SUBGOAL_THEN
   (list_mk_comb(rep,[`group_zpow p384_group G_384 (&2 * hmb_loop_acc u j)`;
                      `(xb,yb,zb):num#num#num`])) ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC rep HMB_DOUBLE_STEP) THEN
    EXISTS_TAC `(xa,ya,za):num#num#num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* The loop body: the 9 routine calls, then the doubling of the scalar word.*)

let HMB_BODY_TAC ctx =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MAP_EVERY (fun c ->
    ENSURES_SEQUENCE_TAC
     (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral(el c hmb_ret)))
     (hmb_mid ctx.cx_cfg c) THEN
    CONJ_TAC THENL
     [if c = 0 then HMB_CHUNK0_TAC ctx
      else if c = 8 then HMB_CHUNK8_TAC ctx
      else HMB_CHUNK_TAC ctx c;
      ALL_TAC])
   (0--8) THEN
  HMB_CHUNK9_TAC ctx;;

(* The back edge of the loop.                                                *)

let HMB_BACKEDGE_TAC ctx =
  let cfg = ctx.cx_cfg in
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  HMB_ABBREV_READS_TAC `s0:x86state` (hmb_acc_names cfg.hmb_fb "a") THEN
  X86_STEPS_TAC cfg.hmb_exec (1--1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* After the loop: -G, the fix-up call, the select and the negation.         *)
(* ------------------------------------------------------------------------- *)

let HMB_WORD_AND_ONES = prove
 (`!x:int64. word_and x (word 18446744073709551615) = x`,
  CONV_TAC WORD_BLAST);;

(* The final mathematics, the selected point having prefix sp (xc or xa).    *)

let HMB_TAIL_MATH_TAC ctx sp =
  let r = ctx.cx_cfg.hmb_repr in
  let yv = mk_var("y"^sp,`:num`) in
  let ywl = mk_list(map (fun k -> mk_var("y"^sp^"_"^string_of_int k,`:int64`))
                        (0--5),`:int64`) in
  REWRITE_TAC[bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `u:num`; `(xc,yc,zc):num#num#num`;
                `(xa,ya,za):num#num#num`]
    (ISPEC r.hmbr_rep HMB_SELECT_KF)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (MATCH_MP (ISPEC r.hmbr_rep HMB_FINAL) r.hmbr_neg)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN
  REWRITE_TAC[WORD_AND_0; HMB_WORD_AND_ONES; VAL_WORD_0; VAL_EQ_0;
              WORD_NEG_EQ_0; WORD_BITVAL_EQ_0; COND_SWAP] THEN
  REWRITE_TAC[WORD_OR_EQ_0; GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC ywl BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  ASM_CASES_TAC (mk_eq(yv,`0`)) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool` yv `p_384`) ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] (list_mk_comb(r.hmbr_rep,
             [`P:(int#int)option`; `x:num,y:num,z:num`]))) (concl th) &&
      free_in yv (concl th))) THEN
    SIMP_TAC[r.hmbr_def];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CONG_IMP_EQ THEN
  EXISTS_TAC `2 EXP 384` THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC (mk_binop `(<):num->num->bool` yv `p_384`) THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
  REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = yv &&
    lhs(concl th) = mk_comb(`bignum_of_wordlist`,ywl))) THEN
  REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let HMB_EXIT_TAC ctx =
  let cfg = ctx.cx_cfg in
  let fb = cfg.hmb_fb and r = cfg.hmb_repr in
  let execth = cfg.hmb_exec in
  REWRITE_TAC[ARITH_RULE `7 - 7 = 0`] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP cfg.hmb_table) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  BIGNUM_LDIGITIZE_TAC "gx_"
   `read (memory :> bytes(word_add (word tables) (word 46080),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gy_"
   `read (memory :> bytes(word_add (word tables) (word 46128),8 * 6)) s0` THEN
  HMB_ABBREV_READS_TAC `s0:x86state` (hmb_acc_names fb "a") THEN

  (*** Copy -G to the entry, then add it into the fix-up sum ***)

  X86_STEPS_TAC execth (1--32) THEN
  SUBGOAL_THEN (hmb_frame fb
   `read (memory :> bytes(word_add stackpointer (word(fb + 144)),8 * 6)) s32 =
    bignum_of_wordlist [gx_0; gx_1; gx_2; gx_3; gx_4; gx_5] /\
    read (memory :> bytes(word_add stackpointer (word(fb + 192)),8 * 6)) s32 =
    bignum_of_wordlist [gy_0; gy_1; gy_2; gy_3; gy_4; gy_5]`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ctx.cx_jm 33 THEN
  HMB_ABBREV_READS_TAC `s33:x86state` (hmb_acc_names (fb + 240) "c") THEN
  SUBGOAL_THEN
   (list_mk_comb(r.hmbr_rep,[`group_zpow p384_group G_384 (hmb_acc u 0 0)`;
                            `(xa,ya,za):num#num#num`])) ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (free_in `hmb_loop_acc u 7` o concl)) THEN
    REWRITE_TAC[hmb_loop_acc] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_comb(r.hmbr_rep,
     [`group_zpow p384_group G_384 (hmb_acc u 0 0 - &1)`;
      `(xc,yc,zc):num#num#num`])) ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [r.hmbr_rep; r.hmbr_rep2] HMB_FIXUP_STEP) THEN
    MAP_EVERY EXISTS_TAC
     [`(xa,ya,za):num#num#num`;
      `(bignum_of_wordlist [gx_0; gx_1; gx_2; gx_3; gx_4; gx_5],
        bignum_of_wordlist [gy_0; gy_1; gy_2; gy_3; gy_4; gy_5]):num#num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (p,a) ->
    BIGNUM_LDIGITIZE_TAC p
     (subst [mk_small_numeral a,`a:num`]
       `read (memory :> bytes(word_add stackpointer (word a),8 * 6)) s33`))
   (hmb_acc_names fb "a_" @ hmb_acc_names (fb + 240) "c_") THEN

  (*** The select by the parity, the negation by the fold, the output ***)

  FIRST_X_ASSUM(MP_TAC o check (free_in `hmb_even n` o concl)) THEN
  COND_CASES_TAC THEN DISCH_TAC THEN
  X86_STEPS_TAC execth (34--89) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `hmb_fold n` o concl)) THEN
  COND_CASES_TAC THEN DISCH_TAC THEN
  HMB_ACCSTEPS_TAC execth [111;112;113;114;115;116]
   (90--154) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    HMB_TAIL_MATH_TAC ctx
     (if exists (fun (_,th) -> concl th = `hmb_even n`) asl then "c"
      else "a"));;

(* ------------------------------------------------------------------------- *)
(* Before the loop: k = n MOD n_384, then the fold (kf and the fold mask),   *)
(* then the even mask, the scalar word u and the zero accumulator.           *)
(* ------------------------------------------------------------------------- *)

let hmb_regs_wl =
 `[read R8 s; read R9 s; read R10 s; read R11 s; read R12 s; read R13 s]`;;

let hmb_init_a cfg = mk_abs(`s:x86state`, list_mk_conj
 (map (hmb_frame cfg.hmb_fb o subst [hmb_table_num cfg,`t:num`])
   [`read (memory :> bytes(word tables,46176)) s = t`;
    `read RSP s = word_add stackpointer (word fb)`;
    `read (memory :> bytes64 (word_add stackpointer (word(fb + 440)))) s =
     res`] @
  [mk_eq(mk_comb(`bignum_of_wordlist`,hmb_regs_wl),`n MOD n_384`)]));;

let hmb_init_b cfg = mk_abs(`s:x86state`, list_mk_conj
 (map (hmb_frame cfg.hmb_fb o subst [hmb_table_num cfg,`t:num`])
   [`read (memory :> bytes(word tables,46176)) s = t`;
    `read RSP s = word_add stackpointer (word fb)`;
    `read (memory :> bytes64 (word_add stackpointer (word(fb + 440)))) s =
     res`;
    `read (memory :> bytes64 (word_add stackpointer (word(fb + 456)))) s =
     (if hmb_fold n then word 18446744073709551615 else word 0)`] @
  [mk_eq(mk_comb(`bignum_of_wordlist`,hmb_regs_wl),`hmb_kf n`)]));;

let HMB_ABBREV_REGS_TAC p =
  MAP_EVERY (fun (k,r) ->
    ABBREV_TAC(mk_eq(mk_var(p^string_of_int k,`:int64`),
      list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                   [r;`s0:x86state`]))))
   [0,`R8`; 1,`R9`; 2,`R10`; 3,`R11`; 4,`R12`; 5,`R13`];;

let HMB_INIT_A_TAC execth =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 6)) s0` THEN
  HMB_ACCSTEPS_TAC execth [15;17;19;20;21;22] (1--28) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `carry_s22 <=> n < n_384` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o snd) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `n < 2 EXP (64 * 6)` THEN REWRITE_TAC[n_384] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COND_SWAP] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM NOT_LT] THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

let HMB_INIT_B_TAC execth =
  ENSURES_INIT_TAC "s0" THEN HMB_ABBREV_REGS_TAC "k_" THEN
  HMB_ACCSTEPS_TAC execth
   [2;4;6;8;10;12;16;18;20;22;24;26] (1--33) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_NEG_EQ_0; WORD_BITVAL_EQ_0] THEN
  SUBGOAL_THEN `carry_s12 <=> hmb_fold n` SUBST_ALL_TAC THENL
   [REWRITE_TAC[hmb_fold] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `n MOD n_384`)) THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    REWRITE_TAC[CONJUNCT1 HMB_N384_HALF] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [BOOL_CASES_TAC `hmb_fold n` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[hmb_kf] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n MOD n_384`)) THEN
  SUBGOAL_THEN `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5] < n_384`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[n_384] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~carry_s26` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `carry_s26 <=> n_384 < bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5]`
     SUBST1_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
      REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE; ASSUME
   `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5] < n_384`] THEN
  REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

let HMB_INIT_C_TAC execth zeroth =
  ENSURES_INIT_TAC "s0" THEN HMB_ABBREV_REGS_TAC "f_" THEN
  X86_STEPS_TAC execth (1--39) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhand(concl th) = `read R12 s39`)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[hmb_even] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `hmb_kf n`)) THEN
    REWRITE_TAC[HMB_EVEN_WORD] THEN
    REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_NOT; DIMINDEX_32;
                DIMINDEX_64; ARITH] THEN
    BOOL_CASES_TAC `bit 0 (f_0:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV;
    REWRITE_TAC[EXP; MULT_CLAUSES; HMB_SHIFT1] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `hmb_u n`)) THEN
    REWRITE_TAC[hmb_u] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[hmb_loop_acc; GROUP_ZPOW_0; zeroth]];;

let HMB_INIT_TAC cfg =
  ENSURES_SEQUENCE_TAC `pc + 0x8d` (hmb_init_a cfg) THEN CONJ_TAC THENL
   [HMB_INIT_A_TAC cfg.hmb_exec; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x140` (hmb_init_b cfg) THEN CONJ_TAC THENL
   [HMB_INIT_B_TAC cfg.hmb_exec;
    HMB_INIT_C_TAC cfg.hmb_exec cfg.hmb_repr.hmbr_zero];;

(* ------------------------------------------------------------------------- *)
(* The correctness of the main code from pc + 0x11 to pc + 0xb79.            *)
(* ------------------------------------------------------------------------- *)

let HMB_OPEN_TAC cfg =
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; cfg.hmb_bytes_loaded] THEN
  BIGNUM_TERMRANGE_TAC `6` `n:num` THEN
  ABBREV_TAC `u = hmb_u n` THEN
  SUBGOAL_THEN `2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[HMB_U_BOUNDS]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_WHILE_PUP_TAC `7` `pc + 0x21a` `pc + 0x7f5` (hmb_main_pq cfg) THEN
  REPEAT CONJ_TAC;;

let HMB_DRIVER_TAC cfg =
  let jd,jm =
    hmb_call_tacs (SPECL [`pc:num`; `tables:num`] cfg.hmb_tmc,cfg.hmb_exec,
                  cfg.hmb_routines,cfg.hmb_jdsel,cfg.hmb_jmsel) in
  let ctx = {cx_cfg = cfg;
             cx_digits = HMB_DIGIT_THMS cfg.hmb_tmc cfg.hmb_exec;
             cx_winsel = HMB_WIN_SEL cfg.hmb_repr cfg.hmb_table;
             cx_jd = jd; cx_jm = jm} in
  HMB_OPEN_TAC cfg THENL
   [ARITH_TAC; HMB_INIT_TAC cfg; HMB_BODY_TAC ctx; HMB_BACKEDGE_TAC ctx;
    HMB_EXIT_TAC ctx];;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the main code, for a hmb_config and    *)
(* the safety theorems of the two routines.                                  *)
(* ------------------------------------------------------------------------- *)

(* A routine call in the safety proof, at the routine entry after the call   *)
(* instruction; th_name labels the callee safety theorem.                    *)

let HMB_SAFE_CALL_TAC (tmc',execth,routines_mc) allowed th_name n =
  REMOVE_THEN th_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (tmc',execth,0xb8b,routines_mc,safety_th)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `read RDX s`;
       `read RCX s`; `read R8 s`; `read R9 s`;
       `pc + 0xb8b`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]
      n THENL
     [EXISTS_E2_TAC(ref allowed); LABEL_TAC th_name safety_th]);;

(* The RIP after the jne closing the loop, counted down in r13 from 7:       *)
(* back to the loop head unless i + 1 = 7 (as in the old basemul proof).     *)

let HMB_LOOP_PC_TAC k =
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

let HMB_COUNTER_TAC =
  IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];;

let hmb_safe_inv fb = hmb_frame fb
 `\i s. read RSP s = word_add stackpointer (word fb) /\
        read R12 s = word tables /\
        read R13 s = word(7 - i) /\
        read (memory :> bytes64 (word_add stackpointer (word(fb + 440)))) s =
        res`;;

let hmb_f_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
    APPEND (f_ev_post scalar res tables pc stackpointer)
     (APPEND
       (ENUMERATEL 7 (\i. f_ev_body scalar res tables pc stackpointer i))
       (f_ev_pre scalar res tables pc stackpointer))
    :(uarch_event)list`;;

let hmb_body_allowed =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `i:num`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

let hmb_post_allowed =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

let HMB_SAFE_TAC cfg jdth jmth =
  let execth = cfg.hmb_exec in
  let call = HMB_SAFE_CALL_TAC
   (SPECL [`pc:num`; `tables:num`] cfg.hmb_tmc,execth,cfg.hmb_routines) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC jdth "H_JD_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC jmth "H_JM_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC hmb_f_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; ALL; fst execth] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; cfg.hmb_bytes_loaded] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `7` `pc + 0x21a` `pc + 0x7fb`
    (hmb_safe_inv cfg.hmb_fb) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Before the loop ***)

    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC execth (1--100) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
       lhand(concl th) = `read R12 s100`)) THEN
    IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body: the 9 routine calls, the scalar word, the jne ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC execth (1--43) THEN
    call hmb_body_allowed "H_JD_SAFE" 44 THEN
    MAP_EVERY (fun c ->
      let b = 45 + 49 * (c - 1) in
      X86_STEPS_TAC execth (b--(b+47)) THEN
      call hmb_body_allowed "H_JM_SAFE" (b+48)) (1--7) THEN
    X86_STEPS_TAC execth (388--394) THEN
    call hmb_body_allowed "H_JM_SAFE" 395 THEN
    X86_STEPS_TAC execth (396--418) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [HMB_LOOP_PC_TAC `7` `i:num`; ALL_TAC] THEN
    CONJ_TAC THENL [HMB_COUNTER_TAC; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** After the loop ***)

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC execth (1--31) THEN
    call hmb_post_allowed "H_JM_SAFE" 32 THEN
    X86_STEPS_TAC execth (33--153) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC];;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the two local routines. Each routine   *)
(* is simulated instruction by instruction from its entry to its return,     *)
(* the calls of the local field operations being simulated with their        *)
(* safety theorems. No address and no branch depends on bf or neg: the scan  *)
(* loads every table entry and bf only enters the masks.                     *)
(* ------------------------------------------------------------------------- *)

(* The safety of a local copy of a field operation (trimmed code tmc,        *)
(* NOIBT subroutine safety theorem noibtth, safety theorem safeth, stack     *)
(* use stk), sharpened as the correctness theorems used for the calls.       *)

let CB_LOCAL_SAFE (tmc,noibtth,safeth,stk) =
  X86_SIMD_SHARPEN_RULE noibtth
   (X86_PROMOTE_RETURN_STACK_TAC tmc safeth
      `[RBX; RBP; R12; R13; R14; R15]` stk THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The variables allowed in the event traces passed to the callees.          *)

let cb_safe_allowed =
  [`p3:int64`; `p1:int64`; `p2:int64`; `out:int64`; `win:int64`;
   `pc:num`; `stackpointer:int64`; `returnaddress:int64`];;

(* Simulate a call of the local routine at blob offset off at step n, with   *)
(* the callee safety theorem in the assumption assump_name.                  *)

let CB_SAFE_CALL_TAC mc exec off subtmc args assump_name n =
  REMOVE_THEN assump_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (mc,exec,off,subtmc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off);
        `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]) n
    THENL [EXISTS_E2_TAC(ref cb_safe_allowed);
           LABEL_TAC assump_name safety_th]);;

(* Step from the current state until RIP = stop, simulating a call with the  *)
(* tactic paired with the callee entry address whenever RIP reaches it.      *)

let CB_SAFE_RUN_TAC exec calls stop =
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = cb_state_num (asl,w) in
    let tac = match List.filter (fun (r',_) -> r' = r) calls with
        (_,t)::_ -> t (n+1)
      | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop) (asl,w) in
  loop;;

(* The whole proof for a routine of the blob (mc,exec) with a frame of the   *)
(* given size below the return address, calling the local multiplication     *)
(* and squaring, each given as (offset, trimmed code, safety theorem from    *)
(* CB_LOCAL_SAFE). The f_events of the statement takes the entry stack       *)
(* pointer; it is expressed through f_ev_body of the frame bottom, which     *)
(* is the stack pointer variable after WORD_FORALL_OFFSET_TAC.               *)

let CB_SAFE_ROUTINE_TAC (mc,exec) (muloff,multmc,multh) (sqroff,sqrtmc,sqrth)
                        frame =
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  let calls =
   [entry muloff,
    CB_SAFE_CALL_TAC mc exec muloff multmc
      [`read RDI s`; `read RSI s`; `read RDX s`] "H_MUL_SAFE";
    entry sqroff,
    CB_SAFE_CALL_TAC mc exec sqroff sqrtmc
      [`read RDI s`; `read RSI s`] "H_SQR_SAFE"]
  and callees = [multh,"H_MUL_SAFE"; sqrth,"H_SQR_SAFE"] in
  MAP_EVERY (fun (th,nm) -> ASSUME_CALLEE_SAFETY_TAILED_TAC th nm) callees THEN
  CONCRETIZE_F_EVENTS_TAC
   (subst [mk_small_numeral frame,`n:num`]
     `\(p3:int64) (p1:int64) (p2:int64) (win:int64) (pc:num)
       (stackpointer:int64) (returnaddress:int64).
        f_ev_body p3 p1 p2 win pc (word_sub stackpointer (word n))
          returnaddress :(uarch_event)list`) THEN
  META_EXISTS_TAC THEN
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  CB_SAFE_RUN_TAC exec calls `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* ------------------------------------------------------------------------- *)
(* The subroutine wrappers. The standard ABI subroutine theorems are first   *)
(* proved with the precise SIMD frame ZMM0, ..., ZMMk (k = 12 for the _alt   *)
(* codes, 15 for the others), which the Windows wrappers need since they     *)
(* save only xmm6, ..., xmmk, and the usual theorems with                    *)
(* MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI follow by frame weakening.      *)
(* ------------------------------------------------------------------------- *)

let hmb_simd_frame k =
  let zmms =
    String.concat "; " (map (fun i -> "ZMM"^string_of_int i) (0--k)) in
  let fr = parse_term
   ("MAYCHANGE [RIP] ,,
     MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
     MAYCHANGE [" ^ zmms ^ "] ,,
     MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events]") in
  subst [fr,`MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI`];;

let HMB_FRAME_WEAKEN_TAC th =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC_ALL o MATCH_MP th) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

let HMB_FRAME_WEAKEN_SAFE_TAC th =
  MP_TAC th THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> (p ==> q) ==> (p ==> r)`) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

(* The Windows entry saves rdi, rsi and xmm6, ..., xmmk, moves the two       *)
(* arguments, calls the standard entry at offset off (step n1) and restores  *)
(* them (up to step n2). The tactics take the Windows trimmed code and its   *)
(* EXEC, the standard trimmed code with its EXEC and the theorem with the    *)
(* precise frame, the bytes-loaded lemma of the table, the Windows frame     *)
(* size and k, off, n1, n2.                                                  *)

let HMB_WINDOWS_PRESERVE_TAC k =
  let ymmths = fst(chop_list (k - 5)
    [YMM6; YMM7; YMM8; YMM9; YMM10; YMM11; YMM12; YMM13; YMM14; YMM15]) in
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  MAP_EVERY (fun i ->
    ENSURES_PRESERVED_TAC ("init_xmm"^string_of_int i)
     (parse_term("ZMM"^string_of_int i^" :> bottomhalf :> bottomhalf")))
   (6--k) THEN
  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM ymmths) THEN
  MAP_EVERY (fun i ->
    GHOST_INTRO_TAC (mk_var("init_ymm"^string_of_int i,`:int256`))
     (mk_comb(`read:(x86state,int256)component->x86state->int256`,
              mk_const("YMM"^string_of_int i,[]))))
   (6--k) THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0";;

let HMB_WINDOWS_EPILOG_TAC k n =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  MAP_EVERY (fun i ->
    ABBREV_TAC(mk_eq(mk_var("ymm"^string_of_int i^"_epilog",`:int256`),
      list_mk_comb(`read:(x86state,int256)component->x86state->int256`,
                   [mk_const("YMM"^string_of_int i,[]); sv])))) (6--k);;

let HMB_WINDOWS_TAIL_TAC wexec k (n1,n2) =
  HMB_WINDOWS_EPILOG_TAC k n1 THEN
  X86_STEPS_TAC wexec ((n1+1)--n2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC;;

let HMB_WINDOWS_CORRECT_TAC (wtmc,wexec) (tmc,execth,th) bldth frame
                           (k,off,n1,n2) =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  REWRITE_TAC[bldth; fst wexec] THEN
  REPLICATE_TAC 5 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  HMB_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  X86_SUBROUTINE_SIM_TAC (wtmc,wexec,off,tmc,REWRITE_RULE[bldth] th)
    [`read RDI s`; `read RSI s`;
     `read (memory :> bytes (read RSI s,8 * 6)) s`; `tables:num`;
     pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] n1 THEN
  HMB_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN CONV_TAC WORD_BLAST;;

let HMB_WINDOWS_SAFE_TAC (wtmc,wexec) (tmc,execth,th) bldth frame
                        (k,off,n1,n2) =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[bldth; fst execth] th) "H_CALLEE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REWRITE_TAC[bldth; fst wexec] THEN
  REPLICATE_TAC 4 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  HMB_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (wtmc,wexec,off,tmc,subth)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `tables:num`;
       pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
      n1) THENL
   [EXISTS_E2_TAC(ref [`tables:num`; `pc:num`; `stackpointer:int64`]);
    ALL_TAC] THEN
  HMB_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN TRY(CONV_TAC WORD_BLAST) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;
