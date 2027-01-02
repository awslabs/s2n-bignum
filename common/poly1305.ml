(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The Poly1305 one-time authenticator of RFC 8439, Section 2.5.             *)
(*                                                                           *)
(* Messages and keys are byte lists, read as little-endian numbers by        *)
(* num_of_wordlist. The accumulator is a number modulo p = 2^130 - 5. Full   *)
(* 16-byte blocks, which is all that the kernels process, also have a form   *)
(* over 128-bit words, poly1305_blocks.                                      *)
(*                                                                           *)
(* Known-answer tests from the RFC are in common/poly1305_kats.ml.           *)
(* ========================================================================= *)

let poly1305_p = new_definition
 `poly1305_p = 2 EXP 130 - 5`;;

(*** Clamping r: Section 2.5 ***)

let poly1305_clamp = new_definition
 `poly1305_clamp (r:int128) =
    word_and r (word 0x0ffffffc0ffffffc0ffffffc0fffffff):int128`;;

(* ------------------------------------------------------------------------- *)
(* The accumulator update for whole 16-byte blocks given as 128-bit words:   *)
(* Acc := ((Acc + block + 2^128) * r) mod p for each block in turn.          *)
(* ------------------------------------------------------------------------- *)

let poly1305_blocks = define
 `poly1305_blocks r h [] = h /\
  poly1305_blocks r h (CONS (m:int128) ms) =
    poly1305_blocks r (((h + val m + 2 EXP 128) * r) MOD poly1305_p) ms`;;

(* ------------------------------------------------------------------------- *)
(* The accumulator over the first n chunks of a byte string, where a chunk   *)
(* is 16 bytes except possibly the last, and a chunk of k bytes counts as    *)
(* its value plus 2^(8k).                                                    *)
(* ------------------------------------------------------------------------- *)

let poly1305_acc = define
 `poly1305_acc r h 0 (msg:byte list) = h /\
  poly1305_acc r h (SUC n) msg =
    let c = SUB_LIST(0,16) msg in
    poly1305_acc r
      (((h + num_of_wordlist c + 2 EXP (8 * LENGTH c)) * r) MOD poly1305_p)
      n (SUB_LIST(16,LENGTH msg - 16) msg)`;;

(* ------------------------------------------------------------------------- *)
(* The tag for a 32-byte one-time key (r, then s) and a message of any       *)
(* length: the accumulator plus s, modulo 2^128, as 16 little-endian bytes.  *)
(* ------------------------------------------------------------------------- *)

let poly1305_mac = new_definition
 `poly1305_mac (key:byte list) (msg:byte list):byte list =
    let r = val(poly1305_clamp(word(num_of_wordlist(SUB_LIST(0,16) key))))
    and s = num_of_wordlist(SUB_LIST(16,16) key) in
    wordlist_of_num 16
     ((poly1305_acc r 0 ((LENGTH msg + 15) DIV 16) msg + s) MOD 2 EXP 128)`;;

(* ------------------------------------------------------------------------- *)
(* Basic lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let POLY1305_P_CLAUSES = prove
 (`poly1305_p = 1361129467683753853853498429727072845819 /\ ~(poly1305_p = 0)`,
  REWRITE_TAC[poly1305_p] THEN CONV_TAC NUM_REDUCE_CONV);;

let POLY1305_BLOCKS_APPEND = prove
 (`!r h l1 l2. poly1305_blocks r h (APPEND l1 l2) =
               poly1305_blocks r (poly1305_blocks r h l1) l2`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; poly1305_blocks]);;

let POLY1305_BLOCKS_MOD = prove
 (`!r h l. ~(l = []) ==>
           poly1305_blocks r (h MOD poly1305_p) l = poly1305_blocks r h l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL; poly1305_blocks] THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN CONV_TAC MOD_DOWN_CONV THEN REFL_TAC);;

let POLY1305_BLOCKS_LT = prove
 (`!r h l. h < poly1305_p ==> poly1305_blocks r h l < poly1305_p`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[poly1305_blocks] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[MOD_LT_EQ; POLY1305_P_CLAUSES]);;
