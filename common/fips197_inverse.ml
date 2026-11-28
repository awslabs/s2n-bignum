(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The FIPS 197 inverse cipher of common/fips197.ml inverts the cipher, and  *)
(* the cipher the inverse cipher, for every key schedule                     *)
(* (AES256_INV_CIPHER_CIPHER and AES256_CIPHER_INV_CIPHER).  No proof        *)
(* depends on them, so they are checked once, by                            *)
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
