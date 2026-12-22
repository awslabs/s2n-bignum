(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The FIPS 197 inverse cipher of common/fips197.ml inverts the cipher, and  *)
(* the cipher the inverse cipher, for every key schedule                     *)
(* (AES256_INV_CIPHER_CIPHER and AES256_CIPHER_INV_CIPHER), and the          *)
(* equivalent inverse cipher with the KeyExpansionEIC schedule is the        *)
(* inverse cipher, for any number of rounds (FIPS197_EQ_INV_CIPHER). No      *)
(* proof depends on them, so they are checked once, by                       *)
(* arm/proofs/aes_xts_spec_checks.ml, and not at every load of the AES-XTS   *)
(* specifications.                                                           *)
(* ========================================================================= *)

needs "common/fips197_bridge.ml";;

let FIPS197_INV_MIX_COLUMNS_MIX_COLUMNS = prove
 (`!x:128 word. fips197_inv_mix_columns (fips197_mix_columns x) = x`,
  MIX_COLUMNS_XTIME_TAC);;

let FIPS197_MIX_COLUMNS_INV_MIX_COLUMNS = prove
 (`!x:128 word. fips197_mix_columns (fips197_inv_mix_columns x) = x`,
  MIX_COLUMNS_XTIME_TAC);;

(* The two S-boxes of common/aes.ml are inverse permutations of the bytes. *)
let AES_SUB_BYTE_INV = prove
 (`(!b. aes_sub_byte joined_GF2_inv (aes_sub_byte joined_GF2 b) = b) /\
   (!b. aes_sub_byte joined_GF2 (aes_sub_byte joined_GF2_inv b) = b)`,
  let CHUNKS_CONV =
    FIRST_CONV (map REWR_CONV (TABLE_CHUNKS `joined_GF2` JOINED_GF2_CLAUSE @
                               TABLE_CHUNKS `joined_GF2_inv` JOINED_GF2_INV_CLAUSE)) in
  CONJ_TAC THEN BYTE_CASES_TAC THEN
  REWRITE_TAC[aes_sub_byte; WORD_SUBWORD_2048_BYTE] THEN
  CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV ORELSEC CHUNKS_CONV)) THEN
  REWRITE_TAC[]);;

let SUB_BYTES_INV_TAC =
  REWRITE_TAC[fips197_sub_bytes; fips197_inv_sub_bytes;
              aes_sub_bytes; aes_sub_bytes_select; word_join_list_16_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN GEN_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[AES_SUB_BYTE_INV] THEN CONV_TAC BITBLAST_RULE;;

let FIPS197_INV_SUB_BYTES_SUB_BYTES = prove
 (`!x:128 word. fips197_inv_sub_bytes (fips197_sub_bytes x) = x`,
  SUB_BYTES_INV_TAC);;

let FIPS197_SUB_BYTES_INV_SUB_BYTES = prove
 (`!x:128 word. fips197_sub_bytes (fips197_inv_sub_bytes x) = x`,
  SUB_BYTES_INV_TAC);;

let FIPS197_INV_SHIFT_ROWS_SHIFT_ROWS = prove
 (`(!x:128 word. fips197_inv_shift_rows (fips197_shift_rows x) = x) /\
   (!x:128 word. fips197_shift_rows (fips197_inv_shift_rows x) = x)`,
  REWRITE_TAC[fips197_inv_shift_rows; fips197_shift_rows;
              word_join_list_16_8] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC BITBLAST_RULE);;

(* InvCipher inverts the cipher, for every key schedule. *)
let AES256_INV_CIPHER_CIPHER = prove
 (`!x ks. aes256_inv_cipher (aes256_cipher x ks) ks = x`,
  let XOR_CANCEL = WORD_BITWISE_RULE
   `!x y:128 word. word_xor (word_xor x y) y = x` in
  REWRITE_TAC[aes256_inv_cipher; aes256_cipher; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[fips197_inv_round; fips197_inv_final_round;
              fips197_round; fips197_final_round] THEN
  REWRITE_TAC[XOR_CANCEL; FIPS197_INV_SHIFT_ROWS_SHIFT_ROWS;
              FIPS197_INV_SUB_BYTES_SUB_BYTES;
              FIPS197_INV_MIX_COLUMNS_MIX_COLUMNS]);;

(* And the cipher inverts InvCipher: both are permutations of the blocks. *)
let AES256_CIPHER_INV_CIPHER = prove
 (`!y ks. aes256_cipher (aes256_inv_cipher y ks) ks = y`,
  let XOR_CANCEL = WORD_BITWISE_RULE
   `!x y:128 word. word_xor (word_xor x y) y = x` in
  REWRITE_TAC[aes256_inv_cipher; aes256_cipher; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[fips197_inv_round; fips197_inv_final_round;
              fips197_round; fips197_final_round] THEN
  REWRITE_TAC[XOR_CANCEL; FIPS197_INV_SHIFT_ROWS_SHIFT_ROWS;
              FIPS197_SUB_BYTES_INV_SUB_BYTES;
              FIPS197_MIX_COLUMNS_INV_MIX_COLUMNS]);;


(* ========================================================================= *)
(* The Equivalent Inverse Cipher (FIPS 197 Algorithm 4) with the             *)
(* KeyExpansionEIC schedule (Algorithm 5) is the Inverse Cipher (Algorithm   *)
(* 3), for any number of rounds Nr and key schedule w of Nr + 1 round keys.  *)
(* It rests on InvSubBytes and InvShiftRows commuting and InvMixColumns      *)
(* being linear (FIPS 197 Sec 5.3.5).                                        *)
(* ========================================================================= *)

let FIPS197_INV_MIX_COLUMNS_XOR = prove
 (`!x y:128 word.
        fips197_inv_mix_columns (word_xor x y) =
        word_xor (fips197_inv_mix_columns x) (fips197_inv_mix_columns y)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
   [GSYM FIPS197_MIX_COLUMNS_INV_MIX_COLUMNS] THEN
  REWRITE_TAC[FIPS197_INV_MIX_COLUMNS_XOR_MIX_COLUMNS]);;

let FIPS197_INV_SHIFT_ROWS_INV_SUB_BYTES = prove
 (`!x:128 word.
        fips197_inv_shift_rows (fips197_inv_sub_bytes x) =
        fips197_inv_sub_bytes (fips197_inv_shift_rows x)`,
  REWRITE_TAC[fips197_inv_sub_bytes; aes_sub_bytes; fips197_inv_shift_rows;
              word_join_list_16_8] THEN
  CONV_TAC(TOP_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[aes_sub_bytes_select; LET_DEF; LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[]);;

(* Round by round: the rounds r, ..., 1 agree when the round keys 1 .. r of
   dw are those of w under InvMixColumns. *)
let FIPS197_EQ_INV_ROUNDS = prove
 (`!r (w:(128 word) list) dw s.
        (!k. 1 <= k /\ k <= r
             ==> EL k dw = fips197_inv_mix_columns (EL k w))
        ==> fips197_eq_inv_rounds r dw s = fips197_inv_rounds r w s`,
  INDUCT_TAC THEN REWRITE_TAC[fips197_eq_inv_rounds; fips197_inv_rounds] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `EL (SUC r) dw = fips197_inv_mix_columns (EL (SUC r) (w:(128 word) list))`
  SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[FIPS197_INV_MIX_COLUMNS_XOR;
              FIPS197_INV_SHIFT_ROWS_INV_SUB_BYTES] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let FIPS197_EQ_INV_CIPHER = prove
 (`!nr x (w:(128 word) list).
        LENGTH w = nr + 1
        ==> fips197_eq_inv_cipher nr x (fips197_eic_schedule w) =
            fips197_inv_cipher nr x w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i <= nr
        ==> EL i (fips197_eic_schedule w) =
            if i = 0 \/ i = nr then EL i w
            else fips197_inv_mix_columns (EL i (w:(128 word) list))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[fips197_eic_schedule] THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ; ARITH_RULE `i <= nr ==> i < nr + 1`;
                 ADD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[fips197_eq_inv_cipher; fips197_inv_cipher] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[LE_REFL] (SPEC `nr:num` th);
                                    REWRITE_RULE[LE_0] (SPEC `0` th)]) THEN
  REWRITE_TAC[FIPS197_INV_SHIFT_ROWS_INV_SUB_BYTES] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC FIPS197_EQ_INV_ROUNDS THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC);;
