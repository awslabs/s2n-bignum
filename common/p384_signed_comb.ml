(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Mathematics of the folded signed multi-comb ("Hamburg comb") for NIST     *)
(* P-384 fixed-base scalar multiplication, as in BoringSSL's                 *)
(* ecp_nistz384_point_mul_base. Architecture-independent: it uses only the   *)
(* HOL Light libraries and is meant to be loaded after arm/proofs/base.ml    *)
(* or x86/proofs/base.ml. All names are hmb_* (definitions, OCaml values)    *)
(* or HMB_* (theorems, rules and conversions).                               *)
(*                                                                           *)
(* The algorithm, for an input scalar s (any natural number):                *)
(*                                                                           *)
(*   k  = s MOD n_384                (one conditional subtraction if s is    *)
(*                                    a 384-bit number, HMB_MOD_REDUCE)      *)
(*   f  = hmb_fold s                 (k > (n_384 - 1) / 2)                   *)
(*   kf = hmb_kf s                   (if f then n_384 - k else k)            *)
(*   e  = hmb_even s                 (kf is even)                            *)
(*   k' = hmb_kodd s                 (kf OR 1 = 2 * (kf DIV 2) + 1)          *)
(*   u  = hmb_u s                    (kf DIV 2 + 2^384 = (k' - 1)/2 + 2^384) *)
(*                                                                           *)
(* so that k' = sum_{p<385} (2 * u_p - 1) * 2^p where hmb_sbit u p is the    *)
(* signed digit 2 * u_p - 1 (HMB_KODD_SBIT). Bit p = 49 * m + 7 * t + i      *)
(* (t < 7, i < 7) of u is tooth t of block m in iteration i; blocks          *)
(* m = 0..6 have 7 teeth, the top block m = 7 has hmb_teeth 7 = 6.           *)
(*                                                                           *)
(*   hmb_comb u m i = sum_t (2 u_{49m+7t+i} - 1) 2^(49m+7t)  ("d(m,i)")      *)
(*   hmb_acc u i m  = the accumulator scalar just after block m has been     *)
(*                    added in iteration i                                   *)
(*                                                                           *)
(* The order of operations (the same as BoringSSL's) is, for i = 6 downto 0: *)
(*                                                                           *)
(*   i = 6: acc := d(7,6)               (a copy: HMB_ACC_FIRST)              *)
(*   i < 6: acc := 2 * acc + d(7,i)     (double, add: HMB_ACC_DOUBLE)        *)
(*   then for m = 6 downto 0: acc := acc + d(m,i)   (HMB_ACC_STEP)           *)
(*                                                                           *)
(* ending with acc = hmb_acc u 0 0 = k' (HMB_ACC_FINAL). Then acc + (-G) is  *)
(* computed and taken if e (HMB_FIXUP_GROUP), and the result is negated if   *)
(* f (HMB_FOLD_GROUP), giving s * G even for unreduced s.                    *)
(*                                                                           *)
(* No addition is ever a doubling or involves equal points: the              *)
(* HMB_NO_DOUBLING_* theorems give A <> B (mod n_384) for every addition     *)
(* A + B above, including the fixup, which is what the mixed-addition        *)
(* specifications require (~(P1 = P2); infinity and P1 = -P2 are allowed).   *)
(*                                                                           *)
(* Digit selection: the T = hmb_teeth m tooth bits of block m in iteration i *)
(* form v = hmb_window u m i; the entry is negated iff the top tooth is 0    *)
(* (hmb_neg u m i), and the index is hmb_idx u m i (v - 2^(T-1), or its      *)
(* complement 2^(T-1) - 1 - v when negating), so that                        *)
(*                                                                           *)
(*   d(m,i) = +/- hmb_entry m (hmb_idx u m i)     (HMB_COMB_ENTRY)           *)
(*                                                                           *)
(* where hmb_entry m idx = 2^(49m) * (2^(7(T-1)) + sum_{t<T-1} (2 b_t - 1)   *)
(* 2^(7t)), b_t the bits of idx. The table point for (m,idx) is the group    *)
(* element group_zpow p384_group G_384 (hmb_entry m idx); HMB_ENTRY_THM m    *)
(* idx proves its affine coordinates by explicit tangents and chords         *)
(* (lazily, with caching; about 3 minutes for all 480 entries), and          *)
(* HMB_ENTRY_CONV, HMB_ENTRY_CHECK and hmb_entry_xy package that for layout  *)
(* lemmas.                                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Interface. Nothing below is architecture-specific: points are elements    *)
(* of p384_group, group_zpow p384_group G_384 c is c * G for an integer c,   *)
(* and affine points are SOME(&x,&y) with numerals x, y < p_384 (plain, not  *)
(* Montgomery). Each port relates its own point representations, table       *)
(* layout and digit-extraction code to these. In the list, G stands for      *)
(* G_384, zpow c for group_zpow p384_group G_384 c,                          *)
(* "u ok" for 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 (true of hmb_u s,  *)
(* HMB_U_BOUNDS) and T for hmb_teeth m. The exact statements are the         *)
(* prove terms below.                                                        *)
(*                                                                           *)
(* 1. Scalar preparation (s is any natural number):                          *)
(*    HMB_MOD_REDUCE   s < 2^384 ==> s MOD n_384 = if s < n_384 then s       *)
(*                     else s - n_384           (one conditional subtract)   *)
(*    HMB_N384_HALF    (n_384 - 1) DIV 2 as a numeral, and 2^383 < n_384 <   *)
(*                     2^384, (n_384 - 1) DIV 2 < 2^383                      *)
(*    HMB_KF_BOUND, HMB_KF_LT, HMB_KF_EQ_0  kf <= (n-1)/2 < 2^383; kf = 0    *)
(*                     <=> s MOD n_384 = 0                                   *)
(*    HMB_KODD_ALT     k' = kf + (if e then 1 else 0)                        *)
(*    HMB_KODD_BOUNDS, HMB_KODD_LT   1 <= k' <= (n-1)/2 < 2^383              *)
(*    HMB_U_BOUNDS     2^384 <= u < 2^384 + 2^382, i.e. "u ok"               *)
(*    HMB_U_KODD       2 * (u - 2^384) + 1 = k'                              *)
(*    HMB_U_TOPBITS    u ok ==> digits 384, 383, 382 are +1, -1, -1          *)
(*    HMB_KODD_SBIT    &k' = sum_{p=0}^{384} hmb_sbit u p * 2^p              *)
(*    HMB_FOLD_CONG    (if f then -- &kf else &kf) == &s (mod &n_384)        *)
(*                                                                           *)
(* 2. Comb decomposition and the accumulator, in the order of the code:      *)
(*    HMB_ACC_FIRST    hmb_acc u 6 7 = hmb_comb u 7 6        (the copy)      *)
(*    HMB_ACC_DOUBLE   i < 6 ==> hmb_acc u i 7 =                             *)
(*                     &2 * hmb_acc u (i + 1) 0 + hmb_comb u 7 i             *)
(*    HMB_ACC_STEP     i < 7 /\ m < 7 ==> hmb_acc u i m =                    *)
(*                     hmb_acc u i (m + 1) + hmb_comb u m i                  *)
(*    HMB_ACC_FINAL    hmb_acc (hmb_u s) 0 0 = &(hmb_kodd s)                 *)
(*    HMB_ACC_FINAL_GEN  u < 2^385 ==> hmb_acc u 0 0 = 2u - (2^385 - 1)      *)
(*    HMB_ACC_RANGE    u ok /\ i < 7 /\ m <= 7 ==> 0 < hmb_acc u i m < 2^383 *)
(*    Group forms: HMB_ACC_FIRST_GROUP, HMB_ACC_STEP_GROUP (group_mul of     *)
(*    zpow (hmb_acc u i (m+1)) and zpow (hmb_comb u m i) is                  *)
(*    zpow (hmb_acc u i m)), HMB_ACC_DOUBLE_GROUP (the same with the         *)
(*    doubling group_mul P P of P = zpow (hmb_acc u (i+1) 0)),               *)
(*    HMB_ACC_NONTRIVIAL_GROUP (u ok ==> zpow (hmb_acc u i m) <> group_id),  *)
(*    and the general HMB_ZPOW_ADD, HMB_ZPOW_DOUBLE, HMB_ZPOW_NEG and        *)
(*    HMB_ZPOW_EQ (zpow a = zpow b <=> (a == b) (mod &n_384)).               *)
(*                                                                           *)
(* 3. Fixup and folding, giving s * G for unreduced s:                       *)
(*    HMB_FIXUP_SCALAR (if e then acc + -- &1 else acc) = &kf, with          *)
(*                     acc = hmb_acc (hmb_u s) 0 0                           *)
(*    HMB_FIXUP_GROUP  (if e then group_mul (zpow acc) (zpow (-- &1))        *)
(*                     else zpow acc) = zpow (&kf)                           *)
(*    HMB_FOLD_GROUP   (if f then group_inv (zpow (&kf)) else zpow (&kf)) =  *)
(*                     group_pow p384_group G_384 s                          *)
(*    HMB_FINAL_GROUP  the two combined                                      *)
(*                                                                           *)
(* 4. No doubling. Each addition A + B of the code has A <> B as points,     *)
(*    which is the side condition ~(P1 = P2) of the mixed additions (they    *)
(*    allow infinity and P1 = -P2); the doubling has no side condition.      *)
(*    HMB_NO_DOUBLING_STEP_GROUP    u ok /\ i < 7 /\ m < 7 ==>               *)
(*      ~(zpow (hmb_acc u i (m + 1)) = zpow (hmb_comb u m i))                *)
(*    HMB_NO_DOUBLING_DOUBLE_GROUP  u ok /\ i < 6 ==>                        *)
(*      ~(zpow (&2 * hmb_acc u (i + 1) 0) = zpow (hmb_comb u 7 i))           *)
(*    HMB_NO_DOUBLING_FIXUP_GROUP   u ok ==>                                 *)
(*      ~(zpow (hmb_acc u 0 0) = zpow (-- &1))                               *)
(*    and the scalar versions HMB_NO_DOUBLING_STEP/_DOUBLE/_FIXUP (not       *)
(*    congruent mod &n_384). The fixup is covered whatever e is.             *)
(*                                                                           *)
(* 5. Digits and selection, from the tooth bits of u:                        *)
(*    HMB_COMB_ENTRY   hmb_comb u m i = if hmb_neg u m i                     *)
(*                     then --(hmb_entry m (hmb_idx u m i))                  *)
(*                     else hmb_entry m (hmb_idx u m i)                      *)
(*    HMB_COMB_GROUP   the same with group_inv on points                     *)
(*    HMB_COMB_AFFINE  zpow (hmb_entry m (hmb_idx u m i)) = SOME(&x,&y) ==>  *)
(*                     zpow (hmb_comb u m i) =                               *)
(*                     SOME(&x,&(if hmb_neg u m i then p_384 - y else y))    *)
(*    HMB_WINDOW_BOUND hmb_window u m i < 2^T                                *)
(*    HMB_IDX_BOUND    hmb_idx u m i < 2^(T-1)                               *)
(*    HMB_NEG_TOPBIT   hmb_neg u m i <=> bit 49m + 7(T-1) + i of u is 0      *)
(*    HMB_WINDOW_SHIFT hmb_window u m i = sum_{t<T} bit 7t of w * 2^t,       *)
(*                     where w = u DIV 2 EXP (49m + i)                       *)
(*    HMB_NEG_SHIFT    hmb_neg u m i <=> bit 7(T-1) of w is 0                *)
(*    HMB_IDX_LOW      hmb_idx u m i = if hmb_neg u m i then 2^(T-1) - 1 - l *)
(*                     else l, where l = sum_{t<T-1} bit 7t of w * 2^t (so   *)
(*                     l XOR mask in T - 1 bits, mask all ones iff negative) *)
(*    HMB_DIGIT_DECODE the bit-level identity behind HMB_COMB_ENTRY          *)
(*    Each port proves that its digit computation gives hmb_neg u m i and    *)
(*    hmb_idx u m i; any encoding of them (such as ARM's bf = idx + 1)       *)
(*    belongs to the port.                                                   *)
(*                                                                           *)
(* 6. Affine points:                                                         *)
(*    HMB_P384_CURVE   SOME(x,y) IN group_carrier p384_group <=> 0 <= x < p, *)
(*                     0 <= y < p and y^2 == x^3 - 3x + b (mod p)            *)
(*    HMB_P384_Y_NONZERO, HMB_P384_2Y_NONZERO  no point has y = 0            *)
(*    HMB_P384_NEG     zpow a = SOME(&x,&y) ==>                              *)
(*                     zpow (--a) = SOME(&x,&(p_384 - y))                    *)
(*    HMB_P384_CHORD, HMB_P384_TANGENT  zpow (a + b) and zpow (&2 * a) from  *)
(*                     explicit slopes and congruences                       *)
(*                                                                           *)
(* 7. Table entries. The point of entry (m,idx), m <= 7, idx < 2^(T-1), is   *)
(*    zpow (hmb_entry m idx). ML functions (computed lazily and cached):     *)
(*    HMB_ENTRY_THM m idx : thm   |- zpow (hmb_entry m idx) = SOME(&x,&y)    *)
(*                     (numerals x, y < p_384; about 3 minutes in all for    *)
(*                     the 480 entries, most of it the 378 doublings)        *)
(*    HMB_ENTRY_CONV   conversion for zpow (hmb_entry m idx), m and idx      *)
(*                     numerals                                              *)
(*    hmb_entry_xy m idx : num * num   the coordinates                       *)
(*    HMB_ENTRY_CHECK m idx (x,y)  the theorem if (x,y) are the right        *)
(*                     coordinates, otherwise failure                        *)
(*    HMB_ALL_ENTRY_THMS ()   all 480 theorems, rows m = 0..7 in order       *)
(*    HMB_NEG_G_THM    |- zpow (-- &1) = SOME(&gx,&gy') with numerals        *)
(*    HMB_G_THM, HMB_CHORD_RULE, HMB_TANGENT_RULE, HMB_NEG_RULE  the         *)
(*                     building blocks, for other fixed points.              *)
(*                                                                           *)
(* Helper lemmas (HMB_SBIT_*, HMB_POS_*, HMB_COND_SPLIT*, HMB_COMB_FLAT,     *)
(* HMB_ISUM_POW2_BOUND, HMB_RANGE_GEN, HMB_FLIP*, HMB_NOT_CONG,              *)
(* HMB_IDX_LOW_GEN, ...) are also exported but are not meant as the          *)
(* interface.                                                                *)
(* ------------------------------------------------------------------------- *)

needs "EC/nistp384.ml";;
needs "Library/isum.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Scalar preparation: reduction, folding, forcing odd and the encoding.    *)
(* ------------------------------------------------------------------------- *)

let hmb_fold = new_definition
 `hmb_fold s <=> (n_384 - 1) DIV 2 < s MOD n_384`;;

let hmb_kf = new_definition
 `hmb_kf s = if hmb_fold s then n_384 - s MOD n_384 else s MOD n_384`;;

let hmb_even = new_definition
 `hmb_even s <=> EVEN(hmb_kf s)`;;

let hmb_kodd = new_definition
 `hmb_kodd s = 2 * (hmb_kf s DIV 2) + 1`;;

let hmb_u = new_definition
 `hmb_u s = hmb_kf s DIV 2 + 2 EXP 384`;;

(* The two constants as numerals, and n_384 = 2 * (n_384 - 1) / 2 + 1. *)

let HMB_N384_HALF = prove
 (`(n_384 - 1) DIV 2 =
   0x7fffffffffffffffffffffffffffffffffffffffffffffffe3b1a6c0fa1b96efac0d06d9245853bd76760cb5666294b9 /\
   n_384 = 2 * (n_384 - 1) DIV 2 + 1 /\
   2 EXP 383 < n_384 /\ n_384 < 2 EXP 384 /\
   (n_384 - 1) DIV 2 < 2 EXP 383`,
  REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV);;

(* One conditional subtraction reduces any 384-bit scalar mod n_384. *)

let HMB_MOD_REDUCE = prove
 (`!s. s < 2 EXP 384 ==> s MOD n_384 = if s < n_384 then s else s - n_384`,
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[MOD_LT] THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
  MP_TAC HMB_N384_HALF THEN ASM_ARITH_TAC);;

let HMB_KF_BOUND = prove
 (`!s. hmb_kf s <= (n_384 - 1) DIV 2`,
  GEN_TAC THEN REWRITE_TAC[hmb_kf; hmb_fold] THEN
  MP_TAC(SPECL [`s:num`; `n_384`] MOD_LT_EQ) THEN
  MP_TAC HMB_N384_HALF THEN
  SPEC_TAC(`(n_384 - 1) DIV 2`,`h:num`) THEN
  SPEC_TAC(`s MOD n_384`,`k:num`) THEN REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let HMB_KF_LT = prove
 (`!s. hmb_kf s < 2 EXP 383`,
  MESON_TAC[HMB_KF_BOUND; HMB_N384_HALF; LET_TRANS]);;

let HMB_KF_EQ_0 = prove
 (`!s. hmb_kf s = 0 <=> s MOD n_384 = 0`,
  GEN_TAC THEN REWRITE_TAC[hmb_kf; hmb_fold] THEN
  MP_TAC(SPECL [`s:num`; `n_384`] MOD_LT_EQ) THEN
  MP_TAC HMB_N384_HALF THEN
  SPEC_TAC(`(n_384 - 1) DIV 2`,`h:num`) THEN
  SPEC_TAC(`s MOD n_384`,`k:num`) THEN REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let HMB_KODD_ALT = prove
 (`!s. hmb_kodd s = hmb_kf s + (if hmb_even s then 1 else 0)`,
  GEN_TAC THEN REWRITE_TAC[hmb_kodd; hmb_even] THEN
  MP_TAC(SPECL [`hmb_kf s`; `2`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ; MOD_2_CASES] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let HMB_KODD_BOUNDS = prove
 (`!s. 1 <= hmb_kodd s /\ hmb_kodd s <= (n_384 - 1) DIV 2`,
  GEN_TAC THEN REWRITE_TAC[hmb_kodd] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `hmb_kf s = (n_384 - 1) DIV 2` THENL
   [ASM_REWRITE_TAC[HMB_N384_HALF] THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPEC `s:num` HMB_KF_BOUND) THEN
    MP_TAC(SPECL [`hmb_kf s`; `2`] DIVISION) THEN
    REWRITE_TAC[ARITH_EQ] THEN ASM_ARITH_TAC]);;

let HMB_KODD_LT = prove
 (`!s. hmb_kodd s < 2 EXP 383`,
  MESON_TAC[HMB_KODD_BOUNDS; HMB_N384_HALF; LET_TRANS]);;

let HMB_U_BOUNDS = prove
 (`!s. 2 EXP 384 <= hmb_u s /\ hmb_u s < 2 EXP 384 + 2 EXP 382`,
  GEN_TAC THEN REWRITE_TAC[hmb_u] THEN
  MP_TAC(SPEC `s:num` HMB_KF_LT) THEN
  MP_TAC(SPECL [`hmb_kf s`; `2`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let HMB_U_KODD = prove
 (`!s. 2 * (hmb_u s - 2 EXP 384) + 1 = hmb_kodd s`,
  REWRITE_TAC[hmb_u; hmb_kodd; ADD_SUB]);;

(* The scalar actually multiplied, kf negated if folded, is s mod n_384. *)

let HMB_FOLD_CONG = prove
 (`!s. ((if hmb_fold s then --(&(hmb_kf s):int) else &(hmb_kf s)) == &s)
       (mod &n_384)`,
  GEN_TAC THEN REWRITE_TAC[hmb_kf] THEN
  SUBGOAL_THEN `s MOD n_384 <= n_384` ASSUME_TAC THENL
   [MESON_TAC[MOD_LT_EQ; HMB_N384_HALF; LT_IMP_LE; ARITH_RULE
     `2 EXP 383 < n ==> ~(n = 0)`];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_NEG_SUB; INTEGER_RULE `(a - n:int == b) (mod n) <=>
                                          (a == b) (mod n)`] THEN
  REWRITE_TAC[INT_CONG_LREM; INT_CONG_RREM; INT_CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The signed digits, the comb values and the accumulator.                  *)
(* ------------------------------------------------------------------------- *)

let hmb_sbit = new_definition
 `hmb_sbit u p:int = &2 * &((u DIV 2 EXP p) MOD 2) - &1`;;

let hmb_teeth = new_definition
 `hmb_teeth m = if m = 7 then 6 else 7`;;

(* d(m,i): the signed comb value of block m at iteration i *)

let hmb_comb = new_definition
 `hmb_comb u m i =
    isum (0..hmb_teeth m - 1)
         (\t. hmb_sbit u (49 * m + 7 * t + i) * &2 pow (49 * m + 7 * t))`;;

(* The accumulator just after block m of iteration i has been added *)

let hmb_acc = new_definition
 `hmb_acc u i m =
    isum (0..384)
     (\p. if i < p MOD 7 \/ p MOD 7 = i /\ m <= p DIV 49
          then hmb_sbit u p * &2 pow (p - i) else &0)`;;

let HMB_SBIT_CASES = prove
 (`!u p. hmb_sbit u p = &1 \/ hmb_sbit u p = -- &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hmb_sbit; MOD_2_CASES] THEN
  COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV);;

(* Sums of terms bounded by distinct powers of 2. *)

let HMB_ISUM_POW2_BOUND = prove
 (`!g n. (!p. p <= n ==> abs(g p) <= &2 pow p)
         ==> abs(isum (0..n) g) <= &2 pow (n + 1) - &1`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL; ADD_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `p <= n ==> p <= SUC n`]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[ADD1; INT_POW_ADD; INT_POW_1] THEN INT_ARITH_TAC]);;

(* The signed-digit value of the low n + 1 bits of u. *)

let HMB_SBIT_SUM = prove
 (`!u n. isum (0..n) (\p. hmb_sbit u p * &2 pow p) =
         &2 * &(u MOD 2 EXP (n + 1)) - (&2 pow (n + 1) - &1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [REWRITE_TAC[hmb_sbit] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[DIV_1] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `u MOD 2 EXP (SUC n + 1) =
                  2 EXP (n + 1) * (u DIV 2 EXP (n + 1)) MOD 2 +
                  u MOD 2 EXP (n + 1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM MOD_MULT_MOD] THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXP_ADD; EXP_1; ADD1];
      ALL_TAC] THEN
    REWRITE_TAC[hmb_sbit; ADD1; GSYM INT_OF_NUM_CLAUSES; INT_POW_ADD;
                INT_POW_1] THEN
    CONV_TAC INT_RING]);;

(* Position p = 49 * (p DIV 49) + 7 * t + p MOD 7 with t < 7, uniquely. *)

let HMB_POS_DECOMP = prove
 (`!p. p = 49 * p DIV 49 + 7 * (p MOD 49) DIV 7 + p MOD 7 /\
       (p MOD 49) DIV 7 < 7 /\ p MOD 7 < 7 /\ p MOD 7 <= p`,
  GEN_TAC THEN
  MP_TAC(SPECL [`p:num`; `49`] DIVISION) THEN
  MP_TAC(SPECL [`p MOD 49`; `7`] DIVISION) THEN
  SUBGOAL_THEN `(p MOD 49) MOD 7 = p MOD 7` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `49 = 7 * 7`; MOD_MOD]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC);;

let HMB_POS_UNIQUE = prove
 (`!m t i. t < 7 /\ i < 7
           ==> (49 * m + 7 * t + i) MOD 7 = i /\
               (49 * m + 7 * t + i) DIV 49 = m /\
               ((49 * m + 7 * t + i) MOD 49) DIV 7 = t`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `7 * m + t` THEN ASM_ARITH_TAC;
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `7 * t + i` THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `(49 * m + 7 * t + i) MOD 49 = 7 * t + i` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `m:num` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC]]);;

let HMB_POS_BLOCK = prove
 (`!p. p <= 384 ==> p DIV 49 <= 7`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `49`] DIVISION) THEN ASM_ARITH_TAC);;

(* The comb value as a sum over all positions. *)

let HMB_COMB_FLAT = prove
 (`!u m i. m <= 7 /\ i < 7
           ==> hmb_comb u m i =
               isum (0..384)
                (\p. if p MOD 7 = i /\ p DIV 49 = m
                     then hmb_sbit u p * &2 pow (p - i) else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{p | p IN 0..384 /\ p MOD 7 = i /\ p DIV 49 = m} =
    IMAGE (\t. 49 * m + 7 * t + i) (0..hmb_teeth m - 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `p:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `(p MOD 49) DIV 7` THEN
      MP_TAC(SPEC `p:num` HMB_POS_DECOMP) THEN
      ASM_REWRITE_TAC[hmb_teeth] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `t < 7` ASSUME_TAC THENL
       [UNDISCH_TAC `t <= hmb_teeth m - 1` THEN REWRITE_TAC[hmb_teeth] THEN
        ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[HMB_POS_UNIQUE] THEN
      UNDISCH_TAC `t <= hmb_teeth m - 1` THEN REWRITE_TAC[hmb_teeth] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[hmb_comb; o_DEF] THEN
  REWRITE_TAC[ARITH_RULE `(49 * m + 7 * t + i) - i = 49 * m + 7 * t`]);;

(* Pointwise splitting of conditional terms. *)

let HMB_COND_SPLIT = prove
 (`!P Q R (x:int).
        ~(Q /\ R) /\ (P <=> Q \/ R)
        ==> (if P then x else &0) =
            (if Q then x else &0) + (if R then x else &0)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`P:bool`; `Q:bool`; `R:bool`] THEN
  REWRITE_TAC[] THEN INT_ARITH_TAC);;

let HMB_COND_SPLIT2 = prove
 (`!P Q R (x:int) y.
        ~(Q /\ R) /\ (P <=> Q \/ R) /\ (Q ==> x = &2 * y)
        ==> (if P then x else &0) =
            &2 * (if Q then y else &0) + (if R then x else &0)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`P:bool`; `Q:bool`; `R:bool`] THEN
  REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* The accumulator recurrences, in the order of the code. *)

let HMB_ACC_FIRST = prove
 (`!u. hmb_acc u 6 7 = hmb_comb u 7 6`,
  GEN_TAC THEN SIMP_TAC[HMB_COMB_FLAT; ARITH] THEN REWRITE_TAC[hmb_acc] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPEC `p:num` HMB_POS_DECOMP) THEN
  MP_TAC(SPEC `p:num` HMB_POS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let HMB_ACC_STEP = prove
 (`!u i m. i < 7 /\ m < 7
           ==> hmb_acc u i m = hmb_acc u i (m + 1) + hmb_comb u m i`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HMB_COMB_FLAT; LT_IMP_LE] THEN
  REWRITE_TAC[hmb_acc; GSYM ISUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC HMB_COND_SPLIT THEN ARITH_TAC);;

let HMB_ACC_DOUBLE = prove
 (`!u i. i < 6
         ==> hmb_acc u i 7 = &2 * hmb_acc u (i + 1) 0 + hmb_comb u 7 i`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HMB_COMB_FLAT; ARITH_RULE `i < 6 ==> i < 7`; LE_REFL] THEN
  REWRITE_TAC[hmb_acc; GSYM ISUM_LMUL; GSYM ISUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC HMB_COND_SPLIT2 THEN
  MP_TAC(SPEC `p:num` HMB_POS_DECOMP) THEN
  MP_TAC(SPEC `p:num` HMB_POS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `p - i = SUC(p - (i + 1))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW] THEN CONV_TAC INT_RING]);;

(* The final accumulator is the signed-digit value of all 385 digits. *)

let HMB_ACC_FINAL_GEN = prove
 (`!u. u < 2 EXP 385 ==> hmb_acc u 0 0 = &2 * &u - (&2 pow 385 - &1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hmb_acc; LE_0; SUB_0; ARITH_RULE `0 < a \/ a = 0`] THEN
  REWRITE_TAC[HMB_SBIT_SUM] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_SIMP_TAC[MOD_LT]);;

let HMB_ACC_FINAL = prove
 (`!s. hmb_acc (hmb_u s) 0 0 = &(hmb_kodd s)`,
  GEN_TAC THEN MP_TAC(SPEC `s:num` HMB_U_BOUNDS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `hmb_u s < 2 EXP 385` ASSUME_TAC THENL
   [UNDISCH_TAC `hmb_u s < 2 EXP 384 + 2 EXP 382` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[HMB_ACC_FINAL_GEN]] THEN
  REWRITE_TAC[GSYM HMB_U_KODD] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(* The signed-digit encoding of k' by the 385 digits of u. *)

let HMB_KODD_SBIT = prove
 (`!s. &(hmb_kodd s) = isum (0..384) (\p. hmb_sbit (hmb_u s) p * &2 pow p)`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM HMB_ACC_FINAL; hmb_acc; LE_0; SUB_0;
              ARITH_RULE `0 < a \/ a = 0`]);;

(* ------------------------------------------------------------------------- *)
(* Bounds on +/-1-digit sums over the positions of an accumulator.          *)
(* ------------------------------------------------------------------------- *)

let HMB_POW2_SPLIT = prove
 (`!i p. i <= p ==> (&2:int) pow i * &2 pow (p - i) = &2 pow p`,
  SIMP_TAC[GSYM INT_POW_ADD; ARITH_RULE `i <= p ==> i + (p - i) = p`]);;

(* Any accumulator-shaped sum with digits +/-1, the top digit (position
   384, which is in every accumulator) equal to +1 and, for i <= 1, the
   digits at 383 and 382 equal to -1, lies strictly between 0 and 2^383. *)

let HMB_RANGE_GEN = prove
 (`!e i m.
     (!p. p <= 384 ==> e p = &1 \/ e p = -- &1) /\
     e 384 = &1 /\ (i <= 1 ==> e 383 = -- &1 /\ e 382 = -- &1) /\
     i <= 6 /\ m <= 7
     ==> &0 < isum (0..384)
               (\p. if i < p MOD 7 \/ p MOD 7 = i /\ m <= p DIV 49
                    then e p * &2 pow (p - i) else &0) /\
         isum (0..384)
          (\p. if i < p MOD 7 \/ p MOD 7 = i /\ m <= p DIV 49
               then e p * &2 pow (p - i) else &0) < &2 pow 383`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = isum (0..384)
    (\p. if i < p MOD 7 \/ p MOD 7 = i /\ m <= p DIV 49
         then e p * &2 pow (p - i) else &0)` THEN
  ABBREV_TAC `g = \p. if i < p MOD 7 \/ p MOD 7 = i /\ m <= p DIV 49
                      then (e:num->int) p * &2 pow p else &0` THEN
  SUBGOAL_THEN `&2 pow i * S = isum (0..384) g` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S"; "g"] THEN REWRITE_TAC[GSYM ISUM_LMUL] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_RZERO] THEN
    SUBGOAL_THEN `i <= p` ASSUME_TAC THENL
     [MP_TAC(SPEC `p:num` HMB_POS_DECOMP) THEN ASM_ARITH_TAC;
      MP_TAC(SPECL [`i:num`; `p:num`] HMB_POW2_SPLIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC INT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p <= 384 ==> abs((g:num->int) p) <= &2 pow p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[INT_ABS_0; INT_POW_LE; INT_POS] THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC o C MATCH_MP
     (ASSUME `p <= 384`)) THEN
    REWRITE_TAC[INT_ABS_MUL; INT_ABS_NEG; INT_ABS_NUM; INT_ABS_POW] THEN
    REWRITE_TAC[INT_MUL_LID; INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p <= 384 /\ i < p MOD 7 ==> (g:num->int) p = e p * &2 pow p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:num->int) 384 = &2 pow 384` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `i < 6 \/ 6 = i /\ m <= 7` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[INT_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `isum (0..384) g = isum (0..383) g + &2 pow 384`
  SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `384 = SUC 383`; ISUM_CLAUSES_NUMSEG; LE_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:num->int`; `383`] HMB_ISUM_POW2_BOUND) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `p <= 383 ==> p <= 384`]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0:int < S` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2:int pow i`; `S:int`] (CONJUNCT1 INT_LT_MUL_EQ)) THEN
    SIMP_TAC[INT_POW_LT; INT_ARITH `&0:int < &2`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `2 <= i` THENL
   [SUBGOAL_THEN `(&2:int) pow 2 * S <= &2 pow i * S` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_RMUL THEN ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
      MATCH_MP_TAC INT_POW_MONO THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC
       `abs(isum (0..383) g) <= &2 pow 384 - &1` THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `i <= 1` (fun th -> FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    C MATCH_MP th)) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `isum (0..383) g = isum (0..381) g - &2 pow 382 - &2 pow 383`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[ARITH_RULE `383 = SUC(SUC 381)`; ISUM_CLAUSES_NUMSEG;
                LE_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `(g:num->int) 382 = e 382 * &2 pow 382 /\
                  (g:num->int) 383 = e 383 * &2 pow 383`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:num->int`; `381`] HMB_ISUM_POW2_BOUND) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `p <= 381 ==> p <= 384`]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&1:int) * S <= &2 pow i * S` MP_TAC THENL
   [MATCH_MP_TAC INT_LE_RMUL THEN ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
    MATCH_MP_TAC INT_POW_LE_1 THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC
     `abs(isum (0..381) g) <= &2 pow 382 - &1` THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The no-doubling property at every mixed addition of the code.            *)
(* ------------------------------------------------------------------------- *)

let HMB_N384_GT = prove
 (`&2 pow 383 < &n_384:int`,
  REWRITE_TAC[n_384] THEN CONV_TAC INT_REDUCE_CONV);;

let HMB_NOT_CONG = prove
 (`!a b:int. &0 < a - b /\ a - b <= &2 pow 383 ==> ~((a == b) (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `a:int = b` MP_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n_384:int` THEN
    ASM_REWRITE_TAC[] THEN MP_TAC HMB_N384_GT THEN ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC]);;

(* The top three digits of any valid encoding are +1, -1, -1. *)

let HMB_U_TOPBITS = prove
 (`!u. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382
       ==> hmb_sbit u 384 = &1 /\ hmb_sbit u 383 = -- &1 /\
           hmb_sbit u 382 = -- &1`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hmb_sbit] THEN
  SUBGOAL_THEN `u DIV 2 EXP 384 = 1 /\ u DIV 2 EXP 383 = 2 /\
                u DIV 2 EXP 382 = 4`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `u - 2 EXP 384` THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV]);;

(* Subtracting twice a comb value from an accumulator containing it gives
   the accumulator-shaped sum with that block's digits negated. *)

let HMB_FLIP = prove
 (`!u i m. i < 7 /\ m <= 7
           ==> hmb_acc u i m - &2 * hmb_comb u m i =
               isum (0..384)
                (\p. if i < p MOD 7 \/ p MOD 7 = i /\ m <= p DIV 49
                     then (if p MOD 7 = i /\ p DIV 49 = m
                           then --(hmb_sbit u p) else hmb_sbit u p) *
                          &2 pow (p - i)
                     else &0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HMB_COMB_FLAT] THEN
  REWRITE_TAC[hmb_acc; GSYM ISUM_LMUL; GSYM ISUM_SUB_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `p MOD 7 = i /\ p DIV 49 = m` THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[LT_REFL; LE_REFL] THEN CONV_TAC INT_RING;
    COND_CASES_TAC THEN CONV_TAC INT_RING]);;

let HMB_FLIP_RANGE = prove
 (`!u i m. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\
           i < 7 /\ m <= 7 /\ ~(i = 6 /\ m = 7)
           ==> &0 < hmb_acc u i m - &2 * hmb_comb u m i /\
               hmb_acc u i m - &2 * hmb_comb u m i < &2 pow 383`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[HMB_FLIP] THEN
  MP_TAC(SPECL
   [`\p. if p MOD 7 = i /\ p DIV 49 = m then --(hmb_sbit u p)
         else hmb_sbit u p`; `i:num`; `m:num`] HMB_RANGE_GEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPEC `u:num` HMB_U_TOPBITS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    DISJ_CASES_THEN SUBST1_TAC (SPECL [`u:num`; `p:num`] HMB_SBIT_CASES) THEN
    INT_ARITH_TAC;
    SUBGOAL_THEN `~(6 = i /\ 7 = m)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `~(5 = i /\ 7 = m) /\ ~(4 = i /\ 7 = m)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* Mixed addition of block m < 7 in iteration i (acc + d(m,i)). *)

let HMB_NO_DOUBLING_STEP = prove
 (`!u i m. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 7 /\ m < 7
           ==> ~((hmb_acc u i (m + 1) == hmb_comb u m i) (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HMB_NOT_CONG THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `m:num`] HMB_FLIP_RANGE) THEN
  ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `m < 7 ==> ~(m = 7)`; HMB_ACC_STEP] THEN
  REWRITE_TAC[INT_ARITH `(a + b) - &2 * b:int = a - b`] THEN
  INT_ARITH_TAC);;

(* Mixed addition of the top block after the doubling (2 * acc + d(7,i)). *)

let HMB_NO_DOUBLING_DOUBLE = prove
 (`!u i. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 6
         ==> ~((&2 * hmb_acc u (i + 1) 0 == hmb_comb u 7 i) (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HMB_NOT_CONG THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `7`] HMB_FLIP_RANGE) THEN
  ASM_SIMP_TAC[LE_REFL; ARITH_RULE `i < 6 ==> i < 7 /\ ~(i = 6)`;
               HMB_ACC_DOUBLE] THEN
  REWRITE_TAC[INT_ARITH `(a + b) - &2 * b:int = a - b`] THEN
  INT_ARITH_TAC);;

(* The final mixed addition of -G (k' + (-1)), done whatever e is. *)

let HMB_NO_DOUBLING_FIXUP = prove
 (`!u. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382
       ==> ~((hmb_acc u 0 0 == -- &1) (mod &n_384))`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HMB_NOT_CONG THEN
  SUBGOAL_THEN `u < 2 EXP 385` ASSUME_TAC THENL
   [UNDISCH_TAC `u < 2 EXP 384 + 2 EXP 382` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[HMB_ACC_FINAL_GEN]] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_LT;
              GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(* Every accumulator value itself is in (0,2^383), so never the identity. *)

let HMB_ACC_RANGE = prove
 (`!u i m. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 7 /\ m <= 7
           ==> &0 < hmb_acc u i m /\ hmb_acc u i m < &2 pow 383`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hmb_acc] THEN
  MATCH_MP_TAC HMB_RANGE_GEN THEN
  MP_TAC(SPEC `u:num` HMB_U_TOPBITS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[HMB_SBIT_CASES] THEN ASM_ARITH_TAC);;

(* The same statements about the points. *)

let HMB_ZPOW_EQ = prove
 (`!a b. group_zpow p384_group G_384 a = group_zpow p384_group G_384 b <=>
         (a == b) (mod &n_384)`,
  SIMP_TAC[GROUP_ZPOW_EQ; GENERATOR_IN_GROUP_CARRIER_384;
           GROUP_ELEMENT_ORDER_G384]);;

let HMB_NO_DOUBLING_STEP_GROUP = prove
 (`!u i m. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 7 /\ m < 7
           ==> ~(group_zpow p384_group G_384 (hmb_acc u i (m + 1)) =
                 group_zpow p384_group G_384 (hmb_comb u m i))`,
  REWRITE_TAC[HMB_ZPOW_EQ; HMB_NO_DOUBLING_STEP]);;

let HMB_NO_DOUBLING_DOUBLE_GROUP = prove
 (`!u i. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 6
         ==> ~(group_zpow p384_group G_384 (&2 * hmb_acc u (i + 1) 0) =
               group_zpow p384_group G_384 (hmb_comb u 7 i))`,
  REWRITE_TAC[HMB_ZPOW_EQ; HMB_NO_DOUBLING_DOUBLE]);;

let HMB_NO_DOUBLING_FIXUP_GROUP = prove
 (`!u. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382
       ==> ~(group_zpow p384_group G_384 (hmb_acc u 0 0) =
             group_zpow p384_group G_384 (-- &1))`,
  REWRITE_TAC[HMB_ZPOW_EQ; HMB_NO_DOUBLING_FIXUP]);;

(* ------------------------------------------------------------------------- *)
(* Table entries and the signed lookups.                                     *)
(* ------------------------------------------------------------------------- *)

(* The T-bit index v gathered for block m at iteration i: bit t of v is    *)
(* tooth t, i.e. bit 49 * m + 7 * t + i of u.                              *)

let hmb_window = new_definition
 `hmb_window u m i =
    nsum (0..hmb_teeth m - 1)
         (\t. ((u DIV 2 EXP (49 * m + 7 * t + i)) MOD 2) * 2 EXP t)`;;

(* The scalar of table entry idx of row m (block m, shift 2^(49 * m)).     *)

let hmb_entry = new_definition
 `hmb_entry m idx =
    &2 pow (49 * m) *
    (&2 pow (7 * (hmb_teeth m - 1)) +
     isum (0..hmb_teeth m - 2)
          (\t. (&2 * &((idx DIV 2 EXP t) MOD 2) - &1) * &2 pow (7 * t)))`;;

(* Negate iff the top tooth is 0; the index is then the complement.        *)

let hmb_neg = new_definition
 `hmb_neg u m i <=> hmb_window u m i < 2 EXP (hmb_teeth m - 1)`;;

let hmb_idx = new_definition
 `hmb_idx u m i =
    if hmb_neg u m i then 2 EXP (hmb_teeth m - 1) - 1 - hmb_window u m i
    else hmb_window u m i - 2 EXP (hmb_teeth m - 1)`;;

(* The decoding identity on T arbitrary bits, by enumeration. *)

let HMB_DIGIT_DECODE = prove
 (`!nt b. (nt = 6 \/ nt = 7) /\ (!t. t < nt ==> b t < 2)
         ==> isum (0..nt-1) (\t. (&2 * &(b t) - &1) * &2 pow (7 * t)) =
             (if nsum (0..nt-1) (\t. b t * 2 EXP t) < 2 EXP (nt - 1)
              then --(&2 pow (7 * (nt - 1)) +
                      isum (0..nt-2)
                       (\t. (&2 * &(((2 EXP (nt - 1) - 1 -
                                      nsum (0..nt-1) (\t. b t * 2 EXP t))
                                     DIV 2 EXP t) MOD 2) - &1) *
                            &2 pow (7 * t)))
              else &2 pow (7 * (nt - 1)) +
                   isum (0..nt-2)
                    (\t. (&2 * &(((nsum (0..nt-1) (\t. b t * 2 EXP t) -
                                   2 EXP (nt - 1)) DIV 2 EXP t) MOD 2) - &1) *
                         &2 pow (7 * t)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV(EXPAND_ISUM_CONV ORELSEC EXPAND_NSUM_CONV)) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REPEAT(W(fun (asl,w) ->
    let t = find_term (fun t -> is_comb t && rator t = `b:num->num`) w in
    SPEC_TAC(t,genvar `:num`))) THEN
  REWRITE_TAC[ARITH_RULE `x < 2 <=> x = 0 \/ x = 1`; IMP_CONJ] THEN
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The selected entry: d(m,i) is +/- the entry at the index. *)

let HMB_COMB_ENTRY = prove
 (`!u m i. hmb_comb u m i =
           if hmb_neg u m i then --(hmb_entry m (hmb_idx u m i))
           else hmb_entry m (hmb_idx u m i)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `hmb_teeth m = 6 \/ hmb_teeth m = 7` ASSUME_TAC THENL
   [REWRITE_TAC[hmb_teeth] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`hmb_teeth m`; `\t. (u DIV 2 EXP (49 * m + 7 * t + i)) MOD 2`]
    HMB_DIGIT_DECODE) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
  REWRITE_TAC[hmb_comb; hmb_neg; hmb_idx; hmb_entry; hmb_window; hmb_sbit] THEN
  DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `&2 pow (49 * m) *
    isum (0..hmb_teeth m - 1)
     (\t. (&2 * &((u DIV 2 EXP (49 * m + 7 * t + i)) MOD 2) - &1) *
          &2 pow (7 * t))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    REWRITE_TAC[INT_POW_ADD] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC INT_RING;
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_RING]);;

let HMB_NSUM_BITS_BOUND = prove
 (`!b n. (!t. t <= n ==> b t < 2)
         ==> nsum (0..n) (\t. b t * 2 EXP t) < 2 EXP (n + 1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0] THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `t <= n ==> t <= SUC n`]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[ADD1; EXP_ADD; EXP_1] THEN
    REWRITE_TAC[ARITH_RULE `b < 2 <=> b = 0 \/ b = 1`] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ARITH_TAC]);;

let HMB_TEETH_CASES = prove
 (`!m. hmb_teeth m - 1 + 1 = hmb_teeth m /\
       2 EXP hmb_teeth m = 2 * 2 EXP (hmb_teeth m - 1) /\
       (hmb_teeth m = 6 \/ hmb_teeth m = 7)`,
  GEN_TAC THEN REWRITE_TAC[hmb_teeth] THEN COND_CASES_TAC THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* Ranges of the window and of the index. *)

let HMB_WINDOW_BOUND = prove
 (`!u m i. hmb_window u m i < 2 EXP (hmb_teeth m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hmb_window] THEN
  MP_TAC(ISPECL [`\t. (u DIV 2 EXP (49 * m + 7 * t + i)) MOD 2`;
                 `hmb_teeth m - 1`] HMB_NSUM_BITS_BOUND) THEN
  REWRITE_TAC[MOD_LT_EQ; ARITH_EQ; HMB_TEETH_CASES]);;

let HMB_IDX_BOUND = prove
 (`!u m i. hmb_idx u m i < 2 EXP (hmb_teeth m - 1)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] HMB_WINDOW_BOUND) THEN
  MP_TAC(SPEC `m:num` HMB_TEETH_CASES) THEN
  REWRITE_TAC[hmb_idx; hmb_neg] THEN
  SUBGOAL_THEN `~(2 EXP (hmb_teeth m - 1) = 0)` MP_TAC THENL
   [REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

(* The sign is given by the top tooth. *)

let HMB_NEG_TOPBIT = prove
 (`!u m i. hmb_neg u m i <=>
           (u DIV 2 EXP (49 * m + 7 * (hmb_teeth m - 1) + i)) MOD 2 = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hmb_neg; hmb_window] THEN
  MP_TAC(SPEC `m:num` HMB_TEETH_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o last o CONJUNCTS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT(W(fun (asl,w) ->
    let t = find_term (fun t -> is_comb t && is_comb(rator t) &&
                                rator(rator t) = `(MOD)` &&
                                rand t = `2` && not(is_var(lhand t))) w in
    MP_TAC(SPECL [lhand t; `2`] MOD_LT_EQ) THEN
    SPEC_TAC(t,genvar `:num`))) THEN
  REWRITE_TAC[ARITH_EQ; ARITH_RULE `x < 2 <=> x = 0 \/ x = 1`] THEN
  REPEAT(GEN_TAC ORELSE DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The window from u shifted right by 49 * m + i: bits 7 * t of that. *)

let HMB_WINDOW_SHIFT = prove
 (`!u m i. hmb_window u m i =
           nsum (0..hmb_teeth m - 1)
                (\t. ((u DIV 2 EXP (49 * m + i)) DIV 2 EXP (7 * t)) MOD 2 *
                     2 EXP t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hmb_window; DIV_DIV; GSYM EXP_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(49 * m + i) + 7 * t = 49 * m + 7 * t + i`]);;

(* The sign and the index from that shifted window w: the digit is negative *)
(* iff bit 7 * (T - 1) of w is 0, and the index is the lower T - 1 teeth    *)
(* (bits 0, 7, ..., 7 * (T - 2) of w), complemented in T - 1 bits if so.    *)

let HMB_NEG_SHIFT = prove
 (`!u m i.
     hmb_neg u m i <=>
     ((u DIV 2 EXP (49 * m + i)) DIV 2 EXP (7 * (hmb_teeth m - 1))) MOD 2 = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HMB_NEG_TOPBIT; DIV_DIV; GSYM EXP_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(49 * m + i) + 7 * t = 49 * m + 7 * t + i`]);;

let HMB_IDX_LOW_GEN = prove
 (`!n b. 2 <= n /\ (!t. b t < 2)
         ==> (if nsum (0..n-1) (\t. b t * 2 EXP t) < 2 EXP (n - 1)
              then 2 EXP (n - 1) - 1 - nsum (0..n-1) (\t. b t * 2 EXP t)
              else nsum (0..n-1) (\t. b t * 2 EXP t) - 2 EXP (n - 1)) =
             (if nsum (0..n-1) (\t. b t * 2 EXP t) < 2 EXP (n - 1)
              then 2 EXP (n - 1) - 1 - nsum (0..n-2) (\t. b t * 2 EXP t)
              else nsum (0..n-2) (\t. b t * 2 EXP t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n - 1 = SUC(n - 2)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0] THEN
  MP_TAC(ISPECL [`b:num->num`; `n - 2`] HMB_NSUM_BITS_BOUND) THEN
  ASM_REWRITE_TAC[ADD1] THEN
  SPEC_TAC(`nsum (0..n-2) (\t. b t * 2 EXP t)`,`l:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - 2 + 1`) THEN
  SPEC_TAC(`(b:num->num)(n - 2 + 1)`,`c:num`) THEN
  SPEC_TAC(`2 EXP (n - 2 + 1)`,`e:num`) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `c < 2 <=> c = 0 \/ c = 1`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let HMB_IDX_LOW = prove
 (`!u m i.
     hmb_idx u m i =
     if hmb_neg u m i
     then 2 EXP (hmb_teeth m - 1) - 1 -
          nsum (0..hmb_teeth m - 2)
               (\t. ((u DIV 2 EXP (49 * m + i)) DIV 2 EXP (7 * t)) MOD 2 *
                    2 EXP t)
     else nsum (0..hmb_teeth m - 2)
               (\t. ((u DIV 2 EXP (49 * m + i)) DIV 2 EXP (7 * t)) MOD 2 *
                    2 EXP t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hmb_idx; hmb_neg; HMB_WINDOW_SHIFT] THEN
  MP_TAC(ISPECL
   [`hmb_teeth m`;
    `\t. ((u DIV 2 EXP (49 * m + i)) DIV 2 EXP (7 * t)) MOD 2`]
   HMB_IDX_LOW_GEN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; hmb_teeth] THEN
    COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The group-level invariants, in the order of the code.                     *)
(* ------------------------------------------------------------------------- *)

let HMB_ZPOW_ADD = prove
 (`!a b. group_mul p384_group (group_zpow p384_group G_384 a)
                              (group_zpow p384_group G_384 b) =
         group_zpow p384_group G_384 (a + b)`,
  SIMP_TAC[GROUP_ZPOW_ADD; GENERATOR_IN_GROUP_CARRIER_384]);;

let HMB_ZPOW_DOUBLE = prove
 (`!a. group_mul p384_group (group_zpow p384_group G_384 a)
                            (group_zpow p384_group G_384 a) =
       group_zpow p384_group G_384 (&2 * a)`,
  REWRITE_TAC[HMB_ZPOW_ADD; INT_ARITH `a + a:int = &2 * a`]);;

let HMB_ZPOW_NEG = prove
 (`!a. group_zpow p384_group G_384 (--a) =
       group_inv p384_group (group_zpow p384_group G_384 a)`,
  SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_384]);;

let HMB_ACC_FIRST_GROUP = prove
 (`!u. group_zpow p384_group G_384 (hmb_acc u 6 7) =
       group_zpow p384_group G_384 (hmb_comb u 7 6)`,
  REWRITE_TAC[HMB_ACC_FIRST]);;

let HMB_ACC_STEP_GROUP = prove
 (`!u i m. i < 7 /\ m < 7
           ==> group_mul p384_group
                 (group_zpow p384_group G_384 (hmb_acc u i (m + 1)))
                 (group_zpow p384_group G_384 (hmb_comb u m i)) =
               group_zpow p384_group G_384 (hmb_acc u i m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HMB_ZPOW_ADD] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HMB_ACC_STEP THEN ASM_REWRITE_TAC[]);;

let HMB_ACC_DOUBLE_GROUP = prove
 (`!u i. i < 6
         ==> group_mul p384_group
               (group_mul p384_group
                 (group_zpow p384_group G_384 (hmb_acc u (i + 1) 0))
                 (group_zpow p384_group G_384 (hmb_acc u (i + 1) 0)))
               (group_zpow p384_group G_384 (hmb_comb u 7 i)) =
             group_zpow p384_group G_384 (hmb_acc u i 7)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HMB_ACC_DOUBLE] THEN
  REWRITE_TAC[HMB_ZPOW_ADD] THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let HMB_COMB_GROUP = prove
 (`!u m i. group_zpow p384_group G_384 (hmb_comb u m i) =
           if hmb_neg u m i
           then group_inv p384_group
                 (group_zpow p384_group G_384 (hmb_entry m (hmb_idx u m i)))
           else group_zpow p384_group G_384 (hmb_entry m (hmb_idx u m i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HMB_COMB_ENTRY] THEN
  COND_CASES_TAC THEN REWRITE_TAC[HMB_ZPOW_NEG]);;

(* The fixup: acc + (-G) taken iff kf is even, giving kf. *)

let HMB_FIXUP_SCALAR = prove
 (`!s. (if hmb_even s then hmb_acc (hmb_u s) 0 0 + -- &1
        else hmb_acc (hmb_u s) 0 0) = &(hmb_kf s)`,
  GEN_TAC THEN REWRITE_TAC[HMB_ACC_FINAL; HMB_KODD_ALT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let HMB_FIXUP_GROUP = prove
 (`!s. (if hmb_even s
        then group_mul p384_group
               (group_zpow p384_group G_384 (hmb_acc (hmb_u s) 0 0))
               (group_zpow p384_group G_384 (-- &1))
        else group_zpow p384_group G_384 (hmb_acc (hmb_u s) 0 0)) =
       group_zpow p384_group G_384 (&(hmb_kf s))`,
  GEN_TAC THEN REWRITE_TAC[GSYM HMB_FIXUP_SCALAR] THEN
  COND_CASES_TAC THEN REWRITE_TAC[HMB_ZPOW_ADD]);;

(* The fold: negating iff folded gives s * G. *)

let HMB_FOLD_GROUP = prove
 (`!s. (if hmb_fold s
        then group_inv p384_group (group_zpow p384_group G_384 (&(hmb_kf s)))
        else group_zpow p384_group G_384 (&(hmb_kf s))) =
       group_pow p384_group G_384 s`,
  GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  MP_TAC(SPEC `s:num` HMB_FOLD_CONG) THEN REWRITE_TAC[GSYM HMB_ZPOW_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN COND_CASES_TAC THEN
  REWRITE_TAC[HMB_ZPOW_NEG]);;

let HMB_ACC_NONTRIVIAL_GROUP = prove
 (`!u i m. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 7 /\ m <= 7
           ==> ~(group_zpow p384_group G_384 (hmb_acc u i m) =
                 group_id p384_group)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HMB_ACC_RANGE) THEN
  SIMP_TAC[GROUP_ZPOW_EQ_ID; GENERATOR_IN_GROUP_CARRIER_384;
           GROUP_ELEMENT_ORDER_G384] THEN
  STRIP_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  MP_TAC HMB_N384_GT THEN ASM_INT_ARITH_TAC);;
(* The whole computation, from the final accumulator to s * G. *)

let HMB_FINAL_GROUP = prove
 (`!s. (if hmb_fold s
        then group_inv p384_group
              (if hmb_even s
               then group_mul p384_group
                     (group_zpow p384_group G_384 (hmb_acc (hmb_u s) 0 0))
                     (group_zpow p384_group G_384 (-- &1))
               else group_zpow p384_group G_384 (hmb_acc (hmb_u s) 0 0))
        else if hmb_even s
        then group_mul p384_group
              (group_zpow p384_group G_384 (hmb_acc (hmb_u s) 0 0))
              (group_zpow p384_group G_384 (-- &1))
        else group_zpow p384_group G_384 (hmb_acc (hmb_u s) 0 0)) =
       group_pow p384_group G_384 s`,
  REWRITE_TAC[HMB_FIXUP_GROUP; HMB_FOLD_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Affine points of P-384: curve, negation, chord and tangent.               *)
(* ------------------------------------------------------------------------- *)

let HMB_P384_NZ = prove
 (`~(&p_384:int = &0) /\ ~(p_384 = 0) /\ ODD p_384`,
  REWRITE_TAC[INT_OF_NUM_EQ; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let HMB_REM_EQ_NUM = prove
 (`!a:int z p. z < p ==> (a rem &p = &z <=> (a == &z) (mod &p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&z:int = &z rem &p`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
    ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT];
    REWRITE_TAC[INT_REM_EQ]]);;

(* Membership of an affine point in the group. *)

let HMB_P384_CURVE = prove
 (`!x y. SOME(x,y) IN group_carrier p384_group <=>
         &0 <= x /\ x < &p_384 /\ &0 <= y /\ y < &p_384 /\
         (y pow 2 == x pow 3 - &3 * x + &b_384) (mod &p_384)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P384_GROUP] THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN
  REWRITE_TAC[weierstrass_curve; IN_INTEGER_MOD_RING_CARRIER;
              INTEGER_MOD_RING_CLAUSES; HMB_P384_NZ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[INT_ARITH `x pow 3 + -- &3 * x + b:int = x pow 3 - &3 * x + b`;
              GSYM CONJ_ASSOC]);;

let HMB_P384_Y_NONZERO = prove
 (`!x y. SOME(x,y) IN group_carrier p384_group ==> ~(y = &0)`,
  REWRITE_TAC[HMB_P384_CURVE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  MP_TAC(SPEC `x:int` NO_ROOTS_P384) THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> p ==> F`) THEN
  CONV_TAC INTEGER_RULE);;

let HMB_P384_2Y_NONZERO = prove
 (`!x y. SOME(x,y) IN group_carrier p384_group
         ==> ~((&2 * y) rem &p_384 = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HMB_P384_Y_NONZERO) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[HMB_P384_CURVE]) THEN
  REWRITE_TAC[INT_REM_EQ_0] THEN STRIP_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (INTEGER_RULE
     `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`)) THEN
  REWRITE_TAC[GSYM num_coprime; COPRIME_2; HMB_P384_NZ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN ASM_INT_ARITH_TAC);;

let HMB_WEIERSTRASS_CHORD = prove
 (`!f a (b:A) x1 y1 x2 y2 l.
        field f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        l IN ring_carrier f /\ ~(x1 = x2) /\
        ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1
        ==> weierstrass_add (f,a,b) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(ring_sub f (ring_pow f l 2) (ring_add f x1 x2),
                 ring_sub f (ring_mul f l (ring_sub f x1
                   (ring_sub f (ring_pow f l 2) (ring_add f x1 x2)))) y1)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[weierstrass_add] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1):A = l`
   (fun th -> REWRITE_TAC[th]) THEN
  FIELD_TAC);;

let HMB_WEIERSTRASS_TANGENT = prove
 (`!f a (b:A) x1 y1 l.
        field f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ a IN ring_carrier f /\
        l IN ring_carrier f /\ ~(y1 = ring_0 f) /\
        ~(ring_mul f (ring_of_num f 2) y1 = ring_0 f) /\
        ring_mul f l (ring_mul f (ring_of_num f 2) y1) =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)) a
        ==> weierstrass_add (f,a,b) (SOME(x1,y1)) (SOME(x1,y1)) =
            SOME(ring_sub f (ring_pow f l 2) (ring_mul f (ring_of_num f 2) x1),
                 ring_sub f (ring_mul f l (ring_sub f x1
                   (ring_sub f (ring_pow f l 2)
                      (ring_mul f (ring_of_num f 2) x1)))) y1)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[weierstrass_add] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `ring_div f
     (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)) a)
     (ring_mul f (ring_of_num f 2) y1):A = l`
   (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  SUBGOAL_THEN `ring_mul f (ring_of_num f 2) (y1:A) IN ring_carrier f`
  MP_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
  UNDISCH_TAC `~(ring_mul f (ring_of_num f 2) (y1:A) = ring_0 f)` THEN
  SPEC_TAC(`ring_mul f (ring_of_num f 2) (y1:A)`,`d:A`) THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID]);;

(* Chord and tangent steps on affine multiples of G. *)

let HMB_P384_CHORD = prove
 (`!a b x1 y1 x2 y2 x3 y3 (l:int).
        group_zpow p384_group G_384 a = SOME(&x1,&y1) /\
        group_zpow p384_group G_384 b = SOME(&x2,&y2) /\
        x3 < p_384 /\ y3 < p_384 /\ ~(x1 = x2) /\
        (l * (&x2 - &x1) == &y2 - &y1) (mod &p_384) /\
        (&x3 == l pow 2 - &x1 - &x2) (mod &p_384) /\
        (&y3 == l * (&x1 - &x3) - &y1) (mod &p_384)
        ==> group_zpow p384_group G_384 (a + b) = SOME(&x3,&y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM HMB_ZPOW_ADD] THEN
  SUBGOAL_THEN
   `SOME(&x1:int,&y1:int) IN group_carrier p384_group /\
    SOME(&x2:int,&y2:int) IN group_carrier p384_group`
  MP_TAC THENL
   [ASM_MESON_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_384]; ALL_TAC] THEN
  REWRITE_TAC[HMB_P384_CURVE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[P384_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_384`; `ring_neg (integer_mod_ring p_384) (&3)`;
    `&b_384:int`; `&x1:int`; `&y1:int`; `&x2:int`; `&y2:int`;
    `l rem &p_384`] HMB_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
              IN_INTEGER_MOD_RING_CARRIER; HMB_P384_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[HMB_P384_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[HMB_REM_EQ_NUM] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&y3 == (l:int) * (&x1 - &x3) - &y1) (mod &p_384)`;
    `(&x3 == (l:int) pow 2 - &x1 - &x2) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let HMB_P384_TANGENT = prove
 (`!a x1 y1 x3 y3 (l:int).
        group_zpow p384_group G_384 a = SOME(&x1,&y1) /\
        x3 < p_384 /\ y3 < p_384 /\
        (l * (&2 * &y1) == &3 * &x1 pow 2 - &3) (mod &p_384) /\
        (&x3 == l pow 2 - &2 * &x1) (mod &p_384) /\
        (&y3 == l * (&x1 - &x3) - &y1) (mod &p_384)
        ==> group_zpow p384_group G_384 (&2 * a) = SOME(&x3,&y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM HMB_ZPOW_DOUBLE] THEN
  SUBGOAL_THEN `SOME(&x1:int,&y1:int) IN group_carrier p384_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_384]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HMB_P384_Y_NONZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HMB_P384_2Y_NONZERO) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HMB_P384_CURVE]) THEN
  ASM_REWRITE_TAC[P384_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_384`; `ring_neg (integer_mod_ring p_384) (&3)`;
    `&b_384:int`; `&x1:int`; `&y1:int`; `l rem &p_384`]
   HMB_WEIERSTRASS_TANGENT) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
              IN_INTEGER_MOD_RING_CARRIER; HMB_P384_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_REM_EQ] THEN
  REWRITE_TAC[HMB_P384_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `((l:int) * (&2 * &y1) == &3 * &x1 pow 2 - &3) (mod &p_384)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[HMB_REM_EQ_NUM] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&y3 == (l:int) * (&x1 - &x3) - &y1) (mod &p_384)`;
    `(&x3 == (l:int) pow 2 - &2 * &x1) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

(* Negation of an affine multiple of G. *)

let HMB_P384_NEG = prove
 (`!a x y. group_zpow p384_group G_384 a = SOME(&x,&y)
           ==> group_zpow p384_group G_384 (--a) = SOME(&x,&(p_384 - y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HMB_ZPOW_NEG] THEN
  SUBGOAL_THEN `SOME(&x:int,&y:int) IN group_carrier p384_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_384]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HMB_P384_Y_NONZERO) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HMB_P384_CURVE]) THEN
  ASM_REWRITE_TAC[P384_GROUP; weierstrass_neg; option_INJ; PAIR_EQ;
                  INTEGER_MOD_RING_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT; INT_OF_NUM_EQ]) THEN
  SUBGOAL_THEN `p_384 - y < p_384 /\ y <= p_384` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[HMB_REM_EQ_NUM] THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  CONV_TAC INTEGER_RULE);;

(* The signed selection on affine coordinates. *)

let HMB_COMB_AFFINE = prove
 (`!u m i x y.
        group_zpow p384_group G_384 (hmb_entry m (hmb_idx u m i)) =
        SOME(&x,&y)
        ==> group_zpow p384_group G_384 (hmb_comb u m i) =
            SOME(&x,&(if hmb_neg u m i then p_384 - y else y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HMB_COMB_ENTRY] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[HMB_P384_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Proving the coordinates of the table entries.                             *)
(* ------------------------------------------------------------------------- *)

let hmb_p = dest_numeral(rand(concl p_384));;

let hmb_mod a =
  let r = mod_num a hmb_p in if r </ num 0 then r +/ hmb_p else r;;

let hmb_inv a =
  let rec egcd a b =
    if b =/ num 0 then (a,num 1,num 0) else
    let q = quo_num a b in
    let (g,s,t) = egcd b (a -/ q */ b) in (g,t,s -/ q */ t) in
  let (g,s,_) = egcd (hmb_mod a) hmb_p in
  if g =/ num 1 then hmb_mod s else failwith "hmb_inv";;

let hmb_int_tm n =
  if n </ num 0
  then mk_comb(`(--):int->int`,mk_comb(`(&):num->int`,mk_numeral(minus_num n)))
  else mk_comb(`(&):num->int`,mk_numeral n);;

let hmb_isub = mk_binop `(-):int->int->int`
and hmb_imul = mk_binop `( * ):int->int->int`
and hmb_ipow2 t = mk_binop `(pow):int->num->int` t `2`;;

let rec hmb_eval tm =
  match tm with
    Comb(Const("int_of_num",_),n) -> dest_numeral n
  | Comb(Const("int_neg",_),x) -> minus_num(hmb_eval x)
  | Comb(Comb(Const("int_add",_),x),y) -> hmb_eval x +/ hmb_eval y
  | Comb(Comb(Const("int_sub",_),x),y) -> hmb_eval x -/ hmb_eval y
  | Comb(Comb(Const("int_mul",_),x),y) -> hmb_eval x */ hmb_eval y
  | Comb(Comb(Const("int_pow",_),x),n) ->
        power_num (hmb_eval x) (dest_numeral n)
  | _ -> failwith "hmb_eval";;

let HMB_CONG_WITNESS = prove
 (vsubst [mk_numeral hmb_p,`P:num`]
   `!a b d:int. a - b = &P * d ==> (a == b) (mod &p_384)`,
  REWRITE_TAC[int_congruent; p_384] THEN MESON_TAC[]);;

let hmb_cong_prove a b =
  let df = hmb_eval a -/ hmb_eval b in
  let d = quo_num df hmb_p in
  if not (df =/ d */ hmb_p) then failwith "hmb_cong_prove" else
  let tm = mk_eq(hmb_isub a b,
                 hmb_imul (mk_comb(`(&):num->int`,mk_numeral hmb_p))
                          (hmb_int_tm d)) in
  MATCH_MP HMB_CONG_WITNESS (EQT_ELIM(INT_REDUCE_CONV tm));;

let hmb_lt_p n =
  EQT_ELIM((REWRITE_CONV[p_384] THENC NUM_REDUCE_CONV)
           (mk_binop `(<):num->num->bool` (mk_numeral n) `p_384`));;

let hmb_dest_pt th =
  let l,r = dest_eq(concl th) in
  let x,y = dest_pair(rand r) in
  (rand l,dest_numeral(rand x),dest_numeral(rand y));;

let hmb_mk_num n = mk_comb(`(&):num->int`,mk_numeral n);;

let HMB_CHORD_RULE th1 th2 =
  let _,x1,y1 = hmb_dest_pt th1 and _,x2,y2 = hmb_dest_pt th2 in
  if x1 =/ x2 then failwith "HMB_CHORD_RULE: equal x coordinates" else
  let l = hmb_mod ((y2 -/ y1) */ hmb_inv (x2 -/ x1)) in
  let x3 = hmb_mod (l */ l -/ x1 -/ x2) in
  let y3 = hmb_mod (l */ (x1 -/ x3) -/ y1) in
  let tl = hmb_int_tm l
  and tx1 = hmb_mk_num x1 and ty1 = hmb_mk_num y1
  and tx2 = hmb_mk_num x2 and ty2 = hmb_mk_num y2
  and tx3 = hmb_mk_num x3 and ty3 = hmb_mk_num y3 in
  let c1 = hmb_cong_prove (hmb_imul tl (hmb_isub tx2 tx1)) (hmb_isub ty2 ty1)
  and c2 = hmb_cong_prove tx3 (hmb_isub (hmb_isub (hmb_ipow2 tl) tx1) tx2)
  and c3 = hmb_cong_prove ty3
             (hmb_isub (hmb_imul tl (hmb_isub tx1 tx3)) ty1)
  and ne = EQF_ELIM(NUM_EQ_CONV(mk_eq(mk_numeral x1,mk_numeral x2))) in
  let th = MATCH_MP HMB_P384_CHORD
    (end_itlist CONJ [th1;th2;hmb_lt_p x3;hmb_lt_p y3;ne;c1;c2;c3]) in
  CONV_RULE(LAND_CONV(RAND_CONV INT_ADD_CONV)) th;;

let HMB_TANGENT_RULE th1 =
  let _,x1,y1 = hmb_dest_pt th1 in
  let l = hmb_mod ((num 3 */ x1 */ x1 -/ num 3) */ hmb_inv (num 2 */ y1)) in
  let x3 = hmb_mod (l */ l -/ num 2 */ x1) in
  let y3 = hmb_mod (l */ (x1 -/ x3) -/ y1) in
  let tl = hmb_int_tm l and tx1 = hmb_mk_num x1 and ty1 = hmb_mk_num y1
  and tx3 = hmb_mk_num x3 and ty3 = hmb_mk_num y3
  and two = hmb_mk_num (num 2) and three = hmb_mk_num (num 3) in
  let c1 = hmb_cong_prove (hmb_imul tl (hmb_imul two ty1))
             (hmb_isub (hmb_imul three (hmb_ipow2 tx1)) three)
  and c2 = hmb_cong_prove tx3 (hmb_isub (hmb_ipow2 tl) (hmb_imul two tx1))
  and c3 = hmb_cong_prove ty3
             (hmb_isub (hmb_imul tl (hmb_isub tx1 tx3)) ty1) in
  let th = MATCH_MP HMB_P384_TANGENT
    (end_itlist CONJ [th1;hmb_lt_p x3;hmb_lt_p y3;c1;c2;c3]) in
  CONV_RULE(LAND_CONV(RAND_CONV INT_MUL_CONV)) th;;

let HMB_NEG_RULE th =
  CONV_RULE(LAND_CONV(RAND_CONV INT_REDUCE_CONV) THENC
            RAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV
             (LAND_CONV(REWR_CONV p_384) THENC NUM_SUB_CONV)))))
           (MATCH_MP HMB_P384_NEG th);;

let HMB_G_THM = prove
 (mk_eq(`group_zpow p384_group G_384 (&1)`,rand(concl G_384)),
  SIMP_TAC[GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_384] THEN
  REWRITE_TAC[G_384]);;

let HMB_NEG_G_THM = HMB_NEG_RULE HMB_G_THM;;

let hmb_pow2 =
  let arr = Array.make 379 HMB_G_THM and n = ref 1 in
  fun k ->
    if k < 0 || k > 378 then failwith "hmb_pow2: out of range" else
    (while !n <= k do
       arr.(!n) <- HMB_TANGENT_RULE arr.(!n - 1); n := !n + 1
     done;
     arr.(k));;

let hmb_teeth_ml m = if m = 7 then 6 else 7;;

let rec hmb_lowbit i = if i land 1 = 1 then 0 else 1 + hmb_lowbit (i lsr 1);;

let hmb_row =
  let cache = Array.make 8 [||] in
  fun m ->
    if m < 0 || m > 7 then failwith "hmb_row: out of range" else
    if Array.length cache.(m) > 0 then cache.(m) else
    let tt = hmb_teeth_ml m and b = 49 * m in
    let e0 = itlist
     (fun t th -> HMB_CHORD_RULE th (HMB_NEG_RULE (hmb_pow2 (b + 7 * t))))
     (rev(0--(tt-2))) (hmb_pow2 (b + 7 * (tt - 1))) in
    let n = 1 lsl (tt - 1) in
    let arr = Array.make n e0 in
    for idx = 1 to n - 1 do
      let t0 = hmb_lowbit idx in
      arr.(idx) <- HMB_CHORD_RULE arr.(idx - 1 lsl t0)
                                  (hmb_pow2 (b + 7 * t0 + 1))
    done;
    cache.(m) <- arr; arr;;

let HMB_ENTRY_EVAL_CONV =
  REWRITE_CONV[hmb_entry; hmb_teeth] THENC
  DEPTH_CONV NUM_RED_CONV THENC REWRITE_CONV[] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC INT_REDUCE_CONV;;

let HMB_ENTRY_THM =
  let cache = Hashtbl.create 500 in
  fun m idx ->
    try Hashtbl.find cache (m,idx) with Not_found ->
    if m < 0 || m > 7 || idx < 0 || idx >= 1 lsl (hmb_teeth_ml m - 1)
    then failwith "HMB_ENTRY_THM: out of range" else
    let th = (hmb_row m).(idx) in
    let eth = HMB_ENTRY_EVAL_CONV
     (list_mk_comb(`hmb_entry`,[mk_small_numeral m; mk_small_numeral idx])) in
    let th' = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) th in
    Hashtbl.add cache (m,idx) th'; th';;

(* Conversion for group_zpow p384_group G_384 (hmb_entry m idx) with m and  *)
(* idx numerals, the coordinates as numbers, and a check of given data.     *)

let HMB_ENTRY_CONV tm =
  match tm with
    Comb(Comb(Comb(Const("group_zpow",_),g),p),
         Comb(Comb(Const("hmb_entry",_),m),idx))
    when g = `p384_group` && p = `G_384` ->
      HMB_ENTRY_THM (dest_small_numeral m) (dest_small_numeral idx)
  | _ -> failwith "HMB_ENTRY_CONV";;

let hmb_entry_xy m idx =
  let _,x,y = hmb_dest_pt (HMB_ENTRY_THM m idx) in (x,y);;

let HMB_ENTRY_CHECK m idx (x,y) =
  let th = HMB_ENTRY_THM m idx in
  let _,x',y' = hmb_dest_pt th in
  if x' =/ x && y' =/ y then th else
  failwith ("HMB_ENTRY_CHECK: wrong coordinates for entry (" ^
            string_of_int m ^ "," ^ string_of_int idx ^ ")");;

let HMB_ALL_ENTRY_THMS () =
  flat(map (fun m -> map (HMB_ENTRY_THM m)
                         (0--(1 lsl (hmb_teeth_ml m - 1) - 1)))
           (0--7));;
