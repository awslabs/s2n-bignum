(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Known-answer tests of the generic inverse cipher and equivalent inverse   *)
(* cipher of common/fips197.ml (FIPS 197 Algorithms 3 and 4), the latter     *)
(* with the KeyExpansionEIC schedule (Algorithm 5).  They are checked once,  *)
(* by arm/proofs/aes_xts_spec_checks.ml, and kept out of                     *)
(* common/fips197_kats.ml so that the AES-GCM checks, which load that file,  *)
(* do not run them.                                                          *)
(* ========================================================================= *)

needs "common/fips197.ml";;

(* Evaluates one inverse step on a numeral. *)
let FIPS197_INV_STEP_REDUCE_CONV tm =
  match tm with
    Comb(Const(f,_),Comb(Const("word",_),n)) when is_numeral n ->
      (if f = "fips197_inv_shift_rows" then FIPS197_INV_SHIFT_ROWS_CONV
       else if f = "fips197_inv_sub_bytes" then FIPS197_INV_SUB_BYTES_CONV
       else if f = "fips197_inv_mix_columns" then FIPS197_INV_MIX_COLUMNS_CONV
       else failwith "FIPS197_INV_STEP_REDUCE_CONV") tm
  | _ -> failwith "FIPS197_INV_STEP_REDUCE_CONV";;

(* Evaluates the unfolded fips197_inv_cipher or fips197_eq_inv_cipher, for a *)
(* numeral number of rounds and input and a literal list of numerals as the  *)
(* key schedule; rounds_def is fips197_inv_rounds or fips197_eq_inv_rounds.  *)
(* The steps reduce innermost first.                                         *)
let FIPS197_INV_CIPHER_EVAL_CONV rounds_def =
  NUM_REDUCE_CONV THENC
  ONCE_DEPTH_CONV(FIPS197_NUMSUC_EXPAND_CONV rounds_def) THENC
  DEPTH_CONV(NUM_RED_CONV ORELSEC EL_CONV) THENC
  DEPTH_CONV(WORD_RED_CONV ORELSEC FIPS197_INV_STEP_REDUCE_CONV);;

(* Evaluates fips197_eic_schedule on a literal list of numerals. *)
let FIPS197_EIC_SCHEDULE_CONV =
  REWRITE_CONV[fips197_eic_schedule; LENGTH] THENC NUM_REDUCE_CONV THENC
  ONCE_DEPTH_CONV LIST_OF_SEQ_CONV THENC DEPTH_CONV BETA_CONV THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV[] THENC
  DEPTH_CONV(NUM_RED_CONV ORELSEC EL_CONV) THENC
  DEPTH_CONV(WORD_RED_CONV ORELSEC FIPS197_INV_STEP_REDUCE_CONV);;

(* FIPS 197 Appendix C.1, AES-128, inverted.                                 *)
(* Key:        000102030405060708090a0b0c0d0e0f                              *)
(* Ciphertext: 69c4e0d86a7b0430d8cdb78070b4c55a                              *)
(* Plaintext:  00112233445566778899aabbccddeeff                              *)

prove(`aes128_inv_cipher (word 0x69c4e0d86a7b0430d8cdb78070b4c55a)
        (aes128_key_expansion (word 0x000102030405060708090a0b0c0d0e0f)) =
       word 0x00112233445566778899aabbccddeeff`,
  CONV_TAC(LAND_CONV(RAND_CONV AES128_KEY_EXPANSION_CONV THENC
                     REWRITE_CONV[aes128_inv_cipher; fips197_inv_cipher] THENC
                     FIPS197_INV_CIPHER_EVAL_CONV fips197_inv_rounds)) THEN
  REFL_TAC);;

(* FIPS 197 Appendix C.3, AES-256, through the equivalent inverse cipher     *)
(* ("EQUIVALENT INVERSE CIPHER (DECRYPT)"), whose round keys are the         *)
(* KeyExpansionEIC schedule.                                                 *)

prove(`fips197_eq_inv_cipher 14 (word 0x8ea2b7ca516745bfeafc49904b496089)
        (fips197_eic_schedule
          (aes256_key_expansion (word 0x000102030405060708090a0b0c0d0e0f)
                                (word 0x101112131415161718191a1b1c1d1e1f))) =
       word 0x00112233445566778899aabbccddeeff`,
  CONV_TAC(LAND_CONV(RAND_CONV(RAND_CONV AES256_KEY_EXPANSION_CONV THENC
                               FIPS197_EIC_SCHEDULE_CONV) THENC
                     REWRITE_CONV[fips197_eq_inv_cipher] THENC
                     FIPS197_INV_CIPHER_EVAL_CONV fips197_eq_inv_rounds)) THEN
  REFL_TAC);;
