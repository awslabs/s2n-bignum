(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared tools for the ARM ML-KEM compress/decompress/frombytes proofs,   *)
(* from mlkem_utils.ml and mlkem_decompress_common.ml in mlkem-native's      *)
(* proofs/hol_light/aarch64/proofs.                                          *)
(* ========================================================================= *)

needs "common/mlkem_mldsa.ml";;

(* ------------------------------------------------------------------------- *)
(* Tools for per-coefficient routines such as compression.                   *)
(* ------------------------------------------------------------------------- *)

(* Replace the assumption tm, which must have the form
 *
 *   read (memory :> bytes (a,512)) s = num_of_wordlist (l:int16 list)
 *
 * by 32 assumptions
 *
 *   read (memory :> bytes128 (word_add a (word (16 * k)))) s =
 *     word_join (... (EL (8 * k + 1) l) (EL (8 * k) l))
 *
 * one for each 128-bit load. Requires `LENGTH l = 256` in the assumptions. *)
let POLY_BYTES128_TAC tm =
  UNDISCH_TAC tm THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
   [GSYM LIST_OF_SEQ_EQ_SELF] THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(RAND_CONV(RAND_CONV LIST_OF_SEQ_CONV))) THEN
  REWRITE_TAC[] THEN
  REPLICATE_TAC 3
   (GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
     [GSYM NUM_OF_PAIR_WORDLIST]) THEN
  REWRITE_TAC[pair_wordlist] THEN
  CONV_TAC(LAND_CONV BYTES_EQ_NUM_OF_WORDLIST_EXPAND_CONV) THEN
  REWRITE_TAC[GSYM BYTES128_WBYTES] THEN STRIP_TAC;;

(* Prove a statement `!x:N word. val x < n ==> P x` about a single
 * coefficient by evaluating P (word k) for each k < n after unfolding
 * the definitions defs. Used to show that the word-level formula computed
 * by a SIMD lane agrees with a FIPS 203 operation such as compress_d4. *)
let PROVE_BY_COEFF_ENUMERATION defs tm =
  let x,bod = dest_forall tm in
  let ant,con = dest_imp bod in
  let k = mk_var("k",`:num`) in
  let wk = mk_comb(mk_mconst("word",mk_fun_ty `:num` (type_of x)),k) in
  let core = mk_forall(k,mk_imp(mk_binop `(<):num->num->bool` k (rand ant),
                                vsubst [wk,x] con)) in
  let core_th = prove(core,
    BRUTE_FORCE_WITH
     (CONV_TAC(REWRITE_CONV defs THENC DEPTH_CONV WORD_NUM_RED_CONV))) in
  prove(tm,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC (lhand ant) core_th) THEN ASM_REWRITE_TAC[WORD_VAL]);;

(* Rewrite all assumptions with a conditional theorem th of the form
 *
 *   !x. P x ==> s x = t x
 *
 * discharging each side condition P (EL k l), for a numeral k, using the
 * assumption bnd_tm of the form `!i. i < n ==> P (EL i l)`. *)
let REWRITE_ASSUMS_WITH_EL_BOUND_TAC bnd_tm th =
  let derive_instance bth tm =
    let bth' = PART_MATCH rand bth tm in
    MP bth' (EQT_ELIM(NUM_REDUCE_CONV (lhand(concl bth')))) in
  UNDISCH_THEN bnd_tm (fun bth ->
    RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV
      (COND_REWRITE_CONV (derive_instance bth) th))) THEN
    ASSUME_TAC bth);;

(* ------------------------------------------------------------------------- *)
(* Decompress_d via a rounding doubling multiply-high (SQRDMULH).            *)
(*                                                                           *)
(* For a d-bit value x and a + b = 15 - d with b <= 3, we have               *)
(*                                                                           *)
(*   sqrdmulh(x << a, 3329 << b) = (2 * (x << a) * (3329 << b) + 2^15) >> 16 *)
(*                               = ((x * 3329 + 2^(d-1)) << (16-d)) >> 16    *)
(*                               = (x * 3329 + 2^(d-1)) >> d,                *)
(*                                                                           *)
(* which is Decompress_d(x). The conditions ensure that both operands are    *)
(* non-negative and below 2^15, so the multiplication does not saturate.     *)
(* How the shift 15 - d is split between the operands is up to the caller,   *)
(* so the lemma covers d = 4, 5, 10, 11 and any valid choice of a and b.     *)
(* ------------------------------------------------------------------------- *)

let WORD_2SMULH_ROUND_DECOMPRESS = prove
 (`!(x:N word) a b.
        dimindex(:N) + a + b = 15 /\ b <= 3
        ==> word_2smulh_round (word_shl (word_zx x) a : int16)
                              (word (3329 * 2 EXP b)) =
            word((val x * 3329 + 2 EXP (dimindex(:N) - 1)) DIV
                 2 EXP dimindex(:N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN

  (*** The first operand is x * 2^a, and below 2^15 ***)

  SUBGOAL_THEN `val(x:N word) * 2 EXP a < 2 EXP 15` ASSUME_TAC THENL
   [TRANS_TAC LTE_TRANS `2 EXP dimindex(:N) * 2 EXP a` THEN
    REWRITE_TAC[LT_MULT_RCANCEL; EXP_EQ_0; ARITH_EQ; VAL_BOUND] THEN
    REWRITE_TAC[GSYM EXP_ADD; LE_EXP] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_shl (word_zx (x:N word)) a : int16) = val x * 2 EXP a`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_ZX_GEN; DIMINDEX_16] THEN
    SUBGOAL_THEN `val(x:N word) <= val x * 2 EXP a` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m = m * 1`] THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN
      REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(x:N word) MOD 2 EXP 16 = val x` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT;
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
      MATCH_MP_TAC MOD_LT] THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN

  (*** The second operand is 3329 * 2^b, and below 2^15 ***)

  SUBGOAL_THEN `3329 * 2 EXP b < 2 EXP 15` ASSUME_TAC THENL
   [TRANS_TAC LET_TRANS `3329 * 2 EXP 3` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL; LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  (*** So both signed values agree with the unsigned values ***)

  SUBGOAL_THEN
   `ival(word_shl (word_zx (x:N word)) a : int16) = &(val x * 2 EXP a) /\
    ival(word (3329 * 2 EXP b) : int16) = &(3329 * 2 EXP b)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(3329 * 2 EXP b) MOD 2 EXP 16 = 3329 * 2 EXP b`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) IVAL_EQ_VAL o lhand o snd) THEN
    ASM_REWRITE_TAC[DIMINDEX_16; VAL_WORD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The core identity: cancel the common factor 2^(16-d) = 2^(1+a+b) ***)

  SUBGOAL_THEN
   `(2 * (val(x:N word) * 2 EXP a) * (3329 * 2 EXP b) + 2 EXP 15) DIV
    2 EXP 16 =
    (val x * 3329 + 2 EXP (dimindex(:N) - 1)) DIV 2 EXP dimindex(:N)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `(:N)` DIMINDEX_GE_1) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `2 EXP 16 = 2 EXP (1 + a + b) * 2 EXP dimindex(:N) /\
      2 EXP 15 = 2 EXP (1 + a + b) * 2 EXP (dimindex(:N) - 1)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN CONJ_TAC THEN AP_TERM_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `2 * (val(x:N word) * 2 EXP a) * (3329 * 2 EXP b) =
      2 EXP (1 + a + b) * (val x * 3329)`
    SUBST1_TAC THENL [REWRITE_TAC[EXP_ADD; EXP_1] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM LEFT_ADD_DISTRIB] THEN MATCH_MP_TAC DIV_MULT2 THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN

  (*** The result is at most 3329, so there is no saturation ***)

  SUBGOAL_THEN
   `(val(x:N word) * 3329 + 2 EXP (dimindex(:N) - 1)) DIV 2 EXP dimindex(:N)
    < 3330`
  ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    MP_TAC(ISPEC `x:N word` VAL_BOUND) THEN
    MP_TAC(ISPEC `(:N)` DIMINDEX_GE_1) THEN
    SPEC_TAC(`dimindex(:N)`,`d:num`) THEN
    SPEC_TAC(`val(x:N word)`,`v:num`) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `2 EXP d = 2 * 2 EXP (d - 1)` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN

  REWRITE_TAC[word_2smulh_round; DIMINDEX_16] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_DIV;
              ARITH_RULE `16 - 1 = 15`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[iword_saturate; word_INT_MIN; word_INT_MAX; DIMINDEX_16] THEN
  ABBREV_TAC
   `m = (val(x:N word) * 3329 + 2 EXP (dimindex(:N) - 1)) DIV
        2 EXP dimindex(:N)` THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  ASM_SIMP_TAC[INT_ARITH `~(&m:int < -- &32768)`; INT_GT; INT_OF_NUM_LT;
               ARITH_RULE `m < 3330 ==> ~(32767 < m)`; GSYM WORD_IWORD]);;

(* ------------------------------------------------------------------------- *)
(* Bounds for decompression (definitions in common/mlkem_mldsa.ml): every    *)
(* decompressed coefficient is in [0, 3329).                                 *)
(* ------------------------------------------------------------------------- *)

let IVAL_DECOMPRESS_D4_BOUND = prove
 (`!x:4 word. &0 <= ival(decompress_d4 x) /\ ival(decompress_d4 x) < &3329`,
  GEN_TAC THEN
  SUBGOAL_THEN `val(decompress_d4 (x:4 word)) < 3329` ASSUME_TAC THENL
   [REWRITE_TAC[decompress_d4; VAL_WORD; DIMINDEX_16] THEN
    MP_TAC(ISPEC `x:4 word` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_4] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `decompress_d4 (x:4 word)` IVAL_EQ_VAL) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LE; INT_OF_NUM_LT; LE_0] THEN ASM_ARITH_TAC);;

let IVAL_DECOMPRESS_D5_BOUND = prove
 (`!x:5 word. &0 <= ival(decompress_d5 x) /\ ival(decompress_d5 x) < &3329`,
  GEN_TAC THEN
  SUBGOAL_THEN `val(decompress_d5 (x:5 word)) < 3329` ASSUME_TAC THENL
   [REWRITE_TAC[decompress_d5; VAL_WORD; DIMINDEX_16] THEN
    MP_TAC(ISPEC `x:5 word` VAL_BOUND) THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `decompress_d5 (x:5 word)` IVAL_EQ_VAL) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LE; INT_OF_NUM_LT; LE_0] THEN ASM_ARITH_TAC);;

let IVAL_DECOMPRESS_D10_BOUND = prove
 (`!x:10 word. &0 <= ival(decompress_d10 x) /\ ival(decompress_d10 x) < &3329`,
  GEN_TAC THEN
  SUBGOAL_THEN `val(decompress_d10 (x:10 word)) < 3329` ASSUME_TAC THENL
   [REWRITE_TAC[decompress_d10; VAL_WORD; DIMINDEX_16] THEN
    MP_TAC(ISPEC `x:10 word` VAL_BOUND) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `decompress_d10 (x:10 word)` IVAL_EQ_VAL) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LE; INT_OF_NUM_LT; LE_0] THEN ASM_ARITH_TAC);;

let IVAL_DECOMPRESS_D11_BOUND = prove
 (`!x:11 word. &0 <= ival(decompress_d11 x) /\ ival(decompress_d11 x) < &3329`,
  GEN_TAC THEN
  SUBGOAL_THEN `val(decompress_d11 (x:11 word)) < 3329` ASSUME_TAC THENL
   [REWRITE_TAC[decompress_d11; VAL_WORD; DIMINDEX_16] THEN
    MP_TAC(ISPEC `x:11 word` VAL_BOUND) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `decompress_d11 (x:11 word)` IVAL_EQ_VAL) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LE; INT_OF_NUM_LT; LE_0] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Matching the stores of a decode kernel to its input coefficients.         *)
(*                                                                           *)
(* The decode kernels store each vector of 8 output coefficients with one    *)
(* 16-byte store to r + off. After simulation, the stored value of a kernel  *)
(* that ends with `decompress` is a word_join tree of eight 16-bit lanes,    *)
(* the lowest lane holding output coefficient off / 2.                       *)
(*                                                                           *)
(* DECODE_JOIN_CONV lane_conv c applies lane_conv c, lane_conv (c + 1), ...  *)
(* to the lanes of such a tree, from the lowest one up. DECODE_STORE_RULE    *)
(* lane_conv n applies it to an assumption                                   *)
(*                                                                           *)
(*   read (memory :> bytes128 (word_add r (word off))) s = ...               *)
(*                                                                           *)
(* for a kernel whose loop iterations write n coefficients each, so that     *)
(* lane_conv receives the index of the coefficient within its iteration.     *)
(* Other assumptions are left unchanged.                                     *)
(* ------------------------------------------------------------------------- *)

let rec DECODE_JOIN_CONV lane_conv c tm =
  match tm with
    Comb(Comb(Const("word_join",_),h),l) ->
      let n = Num.int_of_num(dest_finty(hd(snd(dest_type(type_of l))))) / 16 in
      COMB2_CONV (RAND_CONV (DECODE_JOIN_CONV lane_conv (c + n)))
                 (DECODE_JOIN_CONV lane_conv c) tm
  | _ -> lane_conv c tm;;

let decode_store_address tm =
  let l,_ = dest_eq tm in
  let _,tmin,_ =
    term_match [] `read (memory :> bytes128 (addr:int64)) (s:armstate)` l in
  rev_assoc `addr:int64` tmin;;

let is_decode_output_store tm =
  try free_in `r:int64` (decode_store_address tm) with Failure _ -> false;;

let decode_store_offset tm =
  let addr = decode_store_address tm in
  if addr = `r:int64` then 0 else dest_small_numeral(rand(rand addr));;

let DECODE_STORE_RULE lane_conv n th =
  if not (is_decode_output_store (concl th)) then th else
  let c = (decode_store_offset (concl th) / 2) mod n in
  CONV_RULE (RAND_CONV (DECODE_JOIN_CONV lane_conv c)) th;;
