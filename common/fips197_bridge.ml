(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Theorems about the FIPS 197 definitions of common/fips197.ml:             *)
(*                                                                           *)
(*  - the FFmul tables of common/aes.ml are the FIPS 197 xtime products;    *)
(*                                                                           *)
(*  - the rounds of the cipher and of the inverse cipher in lane order, the  *)
(*    byte-reversed view of a 128-bit block that a 128-bit load gives and    *)
(*    in which the hardware-oriented step functions of common/aes.ml (and    *)
(*    the house AES specs of arm/proofs/utils/aes_{en,de}crypt_spec.ml) are  *)
(*    stated.  The two views differ by word_reversefields 8.                 *)
(*                                                                           *)
(* That the inverse cipher inverts the cipher is in                          *)
(* common/fips197_inverse.ml, which the proofs do not load.  The first six   *)
(* lane-order lemmas are those of the AES-GCM proofs                         *)
(* (arm/proofs/utils/aes_gcm_common.ml), stated and proved in the same way.  *)
(* ========================================================================= *)

needs "common/fips197.ml";;

(* ========================================================================= *)
(* The inverse steps are inverses of the cipher steps.  The finite-field     *)
(* multiplications of (Inv)MixColumns are table lookups in common/aes.ml;    *)
(* each table is first shown, on all 256 bytes, to be the product computed   *)
(* with xtime (FIPS 197 Sec 4.2.1), after which both compositions of         *)
(* MixColumns and InvMixColumns are XOR identities between iterated xtimes.  *)
(* ========================================================================= *)

(* Reduces !b:byte. P b to the 256 cases P (word 0), ..., P (word 255). *)
let BYTE_CASES_TAC =
  GEN_TAC THEN SUBST1_TAC(SYM(ISPEC `b:byte` WORD_VAL)) THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN
  SPEC_TAC(`val(b:byte)`,`n:num`) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC EXPAND_CASES_CONV;;

(* A byte of a 2048-bit table (common/aes.ml) is a byte of one of its 128-bit
   sixteenths.  Looking up all 256 bytes then takes 16 reductions of the
   2048-bit table numeral rather than 256.                                   *)
let WORD_SUBWORD_2048_BYTE = prove
 (`!x:2048 word b:byte.
     word_subword x (val b * 8,8):byte =
     word_subword (word_subword x (128 * (val b DIV 16),128):int128)
                  (8 * (val b MOD 16),8)`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`val(b:byte)`,`k:num`) THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `8 * k MOD 16 + i < 128 /\
                128 * k DIV 16 + 8 * k MOD 16 + i = k * 8 + i`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:num`; `16`] DIVISION) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 8 ==> i < 128`] THEN ASM_ARITH_TAC);;

(* The sixteen 128-bit pieces of the 2048-bit table joined, whose
   definition clause (JOINED_..._CLAUSE of common/aes.ml) is clause.         *)
let TABLE_CHUNKS joined clause =
  map (fun j -> (REWRITE_CONV[clause] THENC DEPTH_CONV WORD_RED_CONV)
         (mk_comb(mk_comb(`word_subword:2048 word->num#num->int128`, joined),
                  mk_pair(mk_small_numeral (128 * j), `128`))))
      (0--15);;

(* Reduces fips197_xtime (word n) for a numeral n, each n once. *)
let FIPS197_XTIME_NUM_CONV =
  let cache = Hashtbl.create 256 in
  let conv = REWR_CONV fips197_xtime THENC DEPTH_CONV WORD_RED_CONV in
  fun tm ->
    match tm with
      Comb(Const("fips197_xtime",_),Comb(Const("word",_),n)) when is_numeral n ->
        let key = string_of_num(dest_numeral n) in
        (try Hashtbl.find cache key with Not_found ->
           let th = conv tm in Hashtbl.add cache key th; th)
    | _ -> failwith "FIPS197_XTIME_NUM_CONV";;

let FFMUL_XTIME =
  let tac def joined clause =
    BYTE_CASES_TAC THEN REWRITE_TAC[def; FFmul; WORD_SUBWORD_2048_BYTE] THEN
    CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
    REWRITE_TAC(TABLE_CHUNKS joined clause) THEN
    CONV_TAC(DEPTH_CONV(FIPS197_XTIME_NUM_CONV ORELSEC
                        WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
    REWRITE_TAC[] in
  end_itlist CONJ (map (fun (tm,def,joined,clause) -> prove(tm,tac def joined clause))
  [`!b. FFmul02 b = fips197_xtime b`,
    FFmul02, `joined_FFmul_02`, JOINED_FFMUL_02_CLAUSE;
   `!b. FFmul03 b = word_xor (fips197_xtime b) b`,
    FFmul03, `joined_FFmul_03`, JOINED_FFMUL_03_CLAUSE;
   `!b. FFmul09 b = word_xor (fips197_xtime(fips197_xtime(fips197_xtime b))) b`,
    FFmul09, `joined_FFmul_09`, JOINED_FFMUL_09_CLAUSE;
   `!b. FFmul0B b =
        word_xor (fips197_xtime(fips197_xtime(fips197_xtime b)))
                 (word_xor (fips197_xtime b) b)`,
    FFmul0B, `joined_FFmul_0B`, JOINED_FFMUL_0B_CLAUSE;
   `!b. FFmul0D b =
        word_xor (fips197_xtime(fips197_xtime(fips197_xtime b)))
                 (word_xor (fips197_xtime(fips197_xtime b)) b)`,
    FFmul0D, `joined_FFmul_0D`, JOINED_FFMUL_0D_CLAUSE;
   `!b. FFmul0E b =
        word_xor (fips197_xtime(fips197_xtime(fips197_xtime b)))
                 (word_xor (fips197_xtime(fips197_xtime b)) (fips197_xtime b))`,
    FFmul0E, `joined_FFmul_0E`, JOINED_FFMUL_0E_CLAUSE]);;

let FIPS197_XTIME_XOR = prove
 (`!a b. fips197_xtime (word_xor a b) =
         word_xor (fips197_xtime a) (fips197_xtime b)`,
  REWRITE_TAC[fips197_xtime] THEN CONV_TAC BITBLAST_RULE);;

(* word_join_list_16_8 of a literal list, as a tree of joins: rewriting with
   it rather than with the definition does not copy the list once per EL.    *)
let WORD_JOIN_LIST_16_8_EXPAND =
  let l = map (fun i -> mk_var("a"^string_of_int i,`:byte`)) (0--15) in
  GENL l ((REWRITE_CONV[word_join_list_16_8] THENC DEPTH_CONV EL_CONV)
            (mk_comb(`word_join_list_16_8`, mk_list(l,`:byte`))));;

(* Unfolds (Inv)MixColumns on a goal, rewrites the field multiplications to  *)
(* xtime, distributes xtime over XOR, and then proves the goal by            *)
(* bit-blasting with each iterated xtime of a byte replaced by a variable:   *)
(* the products are polynomials in xtime of degree at most 4 that cancel     *)
(* without reduction, and blasting xtime itself is what makes the direct     *)
(* BITBLAST_RULE slow.                                                       *)
let MIX_COLUMNS_XTIME_TAC =
  let XTIME_ATOMS_BITBLAST_TAC (asl,w) =
    let rec size t =
      match t with Comb(a,b) -> size a + size b | Abs(_,b) -> 1 + size b | _ -> 1 in
    let ts = setify (find_terms (fun t -> match t with
               Comb(Const("fips197_xtime",_),_) -> true | _ -> false) w) in
    let ts = sort (fun a b -> size a > size b) ts in
    (MAP_EVERY (fun (t,i) -> SPEC_TAC(t,mk_var("xt"^string_of_int i,`:byte`)))
       (zip ts (1--length ts)) THEN
     REPEAT GEN_TAC THEN CONV_TAC BITBLAST_RULE) (asl,w) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[aes_inv_mix_columns; aes_mix_columns;
              fips197_inv_mix_columns; fips197_mix_columns;
              aes_mix_word; aes_inv_mix_word] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[WORD_JOIN_LIST_16_8_EXPAND; WORD_SUBWORD_XOR] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[FFMUL_XTIME; FIPS197_XTIME_XOR; WORD_SUBWORD_XOR] THEN
  XTIME_ATOMS_BITBLAST_TAC;;

(* What the inverse cipher rounds in lane order need: InvMixColumns of a
   state XOR MixColumns of a round key. *)
let FIPS197_INV_MIX_COLUMNS_XOR_MIX_COLUMNS = prove
 (`!x k:128 word.
        fips197_inv_mix_columns (word_xor x (fips197_mix_columns k)) =
        word_xor (fips197_inv_mix_columns x) k`,
  MIX_COLUMNS_XTIME_TAC);;

(* ========================================================================= *)
(* The rounds in lane order.                                                 *)
(* ========================================================================= *)

let WORD_SUBWORD_REVERSEFIELDS = prove
 (`word_subword (word_reversefields 8 x) (0,8):byte = word_subword x (120,8) /\
   word_subword (word_reversefields 8 x) (8,8):byte = word_subword x (112,8) /\
   word_subword (word_reversefields 8 x) (16,8):byte = word_subword x (104,8) /\
   word_subword (word_reversefields 8 x) (24,8):byte = word_subword x (96,8) /\
   word_subword (word_reversefields 8 x) (32,8):byte = word_subword x (88,8) /\
   word_subword (word_reversefields 8 x) (40,8):byte = word_subword x (80,8) /\
   word_subword (word_reversefields 8 x) (48,8):byte = word_subword x (72,8) /\
   word_subword (word_reversefields 8 x) (56,8):byte = word_subword x (64,8) /\
   word_subword (word_reversefields 8 x) (64,8):byte = word_subword x (56,8) /\
   word_subword (word_reversefields 8 x) (72,8):byte = word_subword x (48,8) /\
   word_subword (word_reversefields 8 x) (80,8):byte = word_subword x (40,8) /\
   word_subword (word_reversefields 8 x) (88,8):byte = word_subword x (32,8) /\
   word_subword (word_reversefields 8 x) (96,8):byte = word_subword x (24,8) /\
   word_subword (word_reversefields 8 x) (104,8):byte = word_subword x (16,8) /\
   word_subword (word_reversefields 8 x) (112,8):byte = word_subword x (8,8) /\
   word_subword (word_reversefields 8 x:int128) (120,8):byte =
   word_subword x (0,8)`,
  CONV_TAC BITBLAST_RULE);;

let AES_SUB_BYTES_SHIFT_ROWS = prove
 (`!x:int128. aes_sub_bytes joined_GF2 (aes_shift_rows x) =
              aes_shift_rows (aes_sub_bytes joined_GF2 x)`,
  REWRITE_TAC[aes_sub_bytes; aes_shift_rows; word_join_list_16_8] THEN
  CONV_TAC(TOP_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[aes_sub_bytes_select; LET_DEF; LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[]);;

let WORD_XOR_REVERSEFIELDS = prove
 (`!x y:int128.
        word_xor (word_reversefields 8 x) (word_reversefields 8 y) =
        word_reversefields 8 (word_xor x y)`,
  CONV_TAC BITBLAST_RULE);;

let AES_SUB_BYTES_REVERSEFIELDS = prove
 (`!x:int128. aes_sub_bytes joined_GF2 (word_reversefields 8 x) =
              word_reversefields 8 (aes_sub_bytes joined_GF2 x)`,
  REWRITE_TAC[aes_sub_bytes; aes_sub_bytes_select; word_join_list_16_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[WORD_SUBWORD_REVERSEFIELDS] THEN
  CONV_TAC BITBLAST_RULE);;

let FIPS197_EQ_SHIFT_ROWS = prove
 (`!x:int128.
        fips197_shift_rows x =
        word_reversefields 8 (aes_shift_rows (word_reversefields 8 x))`,
  REWRITE_TAC[fips197_shift_rows; aes_shift_rows; word_join_list_16_8] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[WORD_SUBWORD_REVERSEFIELDS] THEN CONV_TAC BITBLAST_RULE);;

let FIPS197_EQ_MIX_COLUMNS = prove
 (`!x:int128.
        fips197_mix_columns x =
        word_reversefields 8 (aes_mix_columns  (word_reversefields 8 x))`,
  REWRITE_TAC[aes_mix_columns; fips197_mix_columns;
              word_join_list_16_8; aes_mix_word] THEN
  GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[WORD_SUBWORD_REVERSEFIELDS] THEN CONV_TAC BITBLAST_RULE);;

(* The same for the inverse steps. *)

let AES_INV_SUB_BYTES_REVERSEFIELDS = prove
 (`!x:int128. aes_sub_bytes joined_GF2_inv (word_reversefields 8 x) =
              word_reversefields 8 (aes_sub_bytes joined_GF2_inv x)`,
  REWRITE_TAC[aes_sub_bytes; aes_sub_bytes_select; word_join_list_16_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[WORD_SUBWORD_REVERSEFIELDS] THEN
  CONV_TAC BITBLAST_RULE);;

let FIPS197_EQ_INV_SHIFT_ROWS = prove
 (`!x:int128.
        fips197_inv_shift_rows x =
        word_reversefields 8 (aes_inv_shift_rows (word_reversefields 8 x))`,
  REWRITE_TAC[fips197_inv_shift_rows; aes_inv_shift_rows;
              word_join_list_16_8] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[WORD_SUBWORD_REVERSEFIELDS] THEN CONV_TAC BITBLAST_RULE);;

let FIPS197_EQ_INV_MIX_COLUMNS = prove
 (`!x:int128.
        fips197_inv_mix_columns x =
        word_reversefields 8 (aes_inv_mix_columns (word_reversefields 8 x))`,
  REWRITE_TAC[aes_inv_mix_columns; fips197_inv_mix_columns;
              word_join_list_16_8; aes_inv_mix_word] THEN
  GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[WORD_SUBWORD_REVERSEFIELDS] THEN CONV_TAC BITBLAST_RULE);;

(* A cipher round on lane-order state s and round key k: aes_shift_rows,     *)
(* then aes_sub_bytes, then aes_mix_columns, then the round key, the order   *)
(* of the aese/aesmc instructions (common/aes.ml).                           *)

let FIPS197_ROUND_LANES = prove
 (`!s k:int128.
        fips197_round (word_reversefields 8 s) (word_reversefields 8 k) =
        word_reversefields 8
         (word_xor (aes_mix_columns (aes_sub_bytes joined_GF2 (aes_shift_rows s)))
                   k)`,
  REWRITE_TAC[fips197_round; fips197_sub_bytes; FIPS197_EQ_SHIFT_ROWS;
              FIPS197_EQ_MIX_COLUMNS; AES_SUB_BYTES_REVERSEFIELDS;
              WORD_REVERSEFIELDS_REVERSEFIELDS; WORD_XOR_REVERSEFIELDS;
              AES_SUB_BYTES_SHIFT_ROWS]);;

let FIPS197_FINAL_ROUND_LANES = prove
 (`!s k:int128.
        fips197_final_round (word_reversefields 8 s) (word_reversefields 8 k) =
        word_reversefields 8
         (word_xor (aes_sub_bytes joined_GF2 (aes_shift_rows s)) k)`,
  REWRITE_TAC[fips197_final_round; fips197_sub_bytes; FIPS197_EQ_SHIFT_ROWS;
              AES_SUB_BYTES_REVERSEFIELDS; WORD_REVERSEFIELDS_REVERSEFIELDS;
              WORD_XOR_REVERSEFIELDS; AES_SUB_BYTES_SHIFT_ROWS]);;

(* An inverse cipher round in lane order is a round of the equivalent        *)
(* inverse cipher (FIPS 197 Sec 5.3.5): aes_inv_shift_rows, aes_sub_bytes    *)
(* with the inverse S-box, aes_inv_mix_columns, then a round key k, which is *)
(* InvMixColumns of the cipher's round key.  So the inverse cipher round is  *)
(* given the round key MixColumns k.                                         *)

let FIPS197_INV_ROUND_LANES = prove
 (`!s k:int128.
        fips197_inv_round (word_reversefields 8 s)
                          (fips197_mix_columns (word_reversefields 8 k)) =
        word_reversefields 8
         (word_xor (aes_inv_mix_columns
                     (aes_sub_bytes joined_GF2_inv (aes_inv_shift_rows s)))
                   k)`,
  REWRITE_TAC[fips197_inv_round; FIPS197_INV_MIX_COLUMNS_XOR_MIX_COLUMNS] THEN
  REWRITE_TAC[fips197_inv_sub_bytes; FIPS197_EQ_INV_SHIFT_ROWS;
              FIPS197_EQ_INV_MIX_COLUMNS; AES_INV_SUB_BYTES_REVERSEFIELDS;
              WORD_REVERSEFIELDS_REVERSEFIELDS; WORD_XOR_REVERSEFIELDS]);;

let FIPS197_INV_FINAL_ROUND_LANES = prove
 (`!s k:int128.
        fips197_inv_final_round (word_reversefields 8 s)
                                (word_reversefields 8 k) =
        word_reversefields 8
         (word_xor (aes_sub_bytes joined_GF2_inv (aes_inv_shift_rows s)) k)`,
  REWRITE_TAC[fips197_inv_final_round; fips197_inv_sub_bytes;
              FIPS197_EQ_INV_SHIFT_ROWS; AES_INV_SUB_BYTES_REVERSEFIELDS;
              WORD_REVERSEFIELDS_REVERSEFIELDS; WORD_XOR_REVERSEFIELDS]);;
