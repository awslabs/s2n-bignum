(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The ChaCha20 block function and cipher of RFC 8439, Section 2.            *)
(*                                                                           *)
(* The state is a list of sixteen 32-bit words. Byte strings (keys, nonces,  *)
(* the keystream, plaintext and ciphertext) are byte lists. The RFC reads    *)
(* and writes the state words in little-endian order, which is exactly the   *)
(* order of num_of_wordlist and wordlist_of_num, so the same functions give  *)
(* the byte form of the words and the word form of the bytes.                *)
(*                                                                           *)
(* Known-answer tests from the RFC are in common/chacha20_kats.ml.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Section 2.1: the quarter round.                                           *)
(* ------------------------------------------------------------------------- *)

let chacha20_quarterround = new_definition
 `chacha20_quarterround(a:int32,b:int32,c:int32,d:int32) =
    let a = word_add a b in let d = word_rol (word_xor d a) 16 in
    let c = word_add c d in let b = word_rol (word_xor b c) 12 in
    let a = word_add a b in let d = word_rol (word_xor d a) 8 in
    let c = word_add c d in let b = word_rol (word_xor b c) 7 in
    a,b,c,d`;;

(* ------------------------------------------------------------------------- *)
(* Section 2.3: a column round then a diagonal round, as the "inner_block"   *)
(* of Section 2.3.1, and the block function: ten double rounds, then the    *)
(* input state added word by word.                                           *)
(* ------------------------------------------------------------------------- *)

let chacha20_doubleround = new_definition
 `chacha20_doubleround(x:int32 list) =
    let x0,x4,x8,x12 =
      chacha20_quarterround(EL 0 x,EL 4 x,EL 8 x,EL 12 x) in
    let x1,x5,x9,x13 =
      chacha20_quarterround(EL 1 x,EL 5 x,EL 9 x,EL 13 x) in
    let x2,x6,x10,x14 =
      chacha20_quarterround(EL 2 x,EL 6 x,EL 10 x,EL 14 x) in
    let x3,x7,x11,x15 =
      chacha20_quarterround(EL 3 x,EL 7 x,EL 11 x,EL 15 x) in
    let x0,x5,x10,x15 = chacha20_quarterround(x0,x5,x10,x15) in
    let x1,x6,x11,x12 = chacha20_quarterround(x1,x6,x11,x12) in
    let x2,x7,x8,x13 = chacha20_quarterround(x2,x7,x8,x13) in
    let x3,x4,x9,x14 = chacha20_quarterround(x3,x4,x9,x14) in
    [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11;x12;x13;x14;x15]`;;

let chacha20_doublerounds = define
 `chacha20_doublerounds 0 x = x /\
  chacha20_doublerounds (SUC n) x =
    chacha20_doubleround(chacha20_doublerounds n x)`;;

(*** The constants are "expand 32-byte k" read as little-endian words ***)

let chacha20_constants = new_definition
 `chacha20_constants:int32 list =
    [word 0x61707865; word 0x3320646e; word 0x79622d32; word 0x6b206574]`;;

(*** key: 8 words, counter: 1 word, nonce: 3 words ***)

let chacha20_init = new_definition
 `chacha20_init (key:int32 list) (counter:int32) (nonce:int32 list) =
    APPEND chacha20_constants (APPEND key (CONS counter nonce))`;;

let chacha20_block = new_definition
 `chacha20_block key counter nonce =
    MAP2 word_add (chacha20_doublerounds 10 (chacha20_init key counter nonce))
                  (chacha20_init key counter nonce)`;;

(* ------------------------------------------------------------------------- *)
(* Sections 2.3 and 2.4: the keystream of n blocks with counters counter,    *)
(* counter + 1, ..., counter + (n - 1) modulo 2^32, as 32-bit words. The     *)
(* counter is 32 bits wide, so past 2^32 blocks it wraps to 0 and the nonce  *)
(* is left alone, as in the kernels. The RFC limits a message to 2^32 blocks *)
(* (256 GiB), so this only matters to a caller that goes beyond that limit.  *)
(* ------------------------------------------------------------------------- *)

let chacha20_keystream = define
 `chacha20_keystream key counter nonce 0 = [] /\
  chacha20_keystream key counter nonce (SUC n) =
    APPEND (chacha20_keystream key counter nonce n)
           (chacha20_block key (word_add counter (word n)) nonce)`;;

(* ------------------------------------------------------------------------- *)
(* Little-endian conversions between 32-bit words and bytes.                 *)
(* ------------------------------------------------------------------------- *)

let chacha20_bytes_of_words = new_definition
 `chacha20_bytes_of_words (l:int32 list):byte list =
    wordlist_of_num (4 * LENGTH l) (num_of_wordlist l)`;;

let chacha20_words_of_bytes = new_definition
 `chacha20_words_of_bytes (l:byte list):int32 list =
    wordlist_of_num (LENGTH l DIV 4) (num_of_wordlist l)`;;

(* ------------------------------------------------------------------------- *)
(* Section 2.4: encryption (and decryption) of a byte string of any length.  *)
(* The key and nonce are byte strings, as in the RFC, and must be 32 and 12  *)
(* bytes long; with other lengths the result is not meaningful. The initial  *)
(* block counter is a 32-bit word, matching the kernels' interface.          *)
(* ------------------------------------------------------------------------- *)

let chacha20_encrypt = new_definition
 `chacha20_encrypt (key:byte list) (counter:int32) (nonce:byte list)
                   (pt:byte list) =
    MAP2 word_xor pt
     (SUB_LIST(0,LENGTH pt)
       (chacha20_bytes_of_words
         (chacha20_keystream (chacha20_words_of_bytes key) counter
                             (chacha20_words_of_bytes nonce)
                             ((LENGTH pt + 63) DIV 64))))`;;

(* ------------------------------------------------------------------------- *)
(* Basic lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let LENGTH_CHACHA20_DOUBLEROUND = prove
 (`!x. LENGTH(chacha20_doubleround x) = 16`,
  GEN_TAC THEN REWRITE_TAC[chacha20_doubleround; chacha20_quarterround] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let LENGTH_CHACHA20_INIT = prove
 (`!key counter nonce.
        LENGTH key = 8 /\ LENGTH nonce = 3
        ==> LENGTH(chacha20_init key counter nonce) = 16`,
  SIMP_TAC[chacha20_init; chacha20_constants; LENGTH_APPEND; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let LENGTH_CHACHA20_DOUBLEROUNDS = prove
 (`!n x. LENGTH x = 16 ==> LENGTH(chacha20_doublerounds n x) = 16`,
  INDUCT_TAC THEN
  ASM_SIMP_TAC[chacha20_doublerounds; LENGTH_CHACHA20_DOUBLEROUND]);;

let LENGTH_CHACHA20_BLOCK = prove
 (`!key counter nonce.
        LENGTH key = 8 /\ LENGTH nonce = 3
        ==> LENGTH(chacha20_block key counter nonce) = 16`,
  SIMP_TAC[chacha20_block; LENGTH_MAP2; LENGTH_CHACHA20_INIT;
           LENGTH_CHACHA20_DOUBLEROUNDS] THEN
  ARITH_TAC);;

let LENGTH_CHACHA20_KEYSTREAM = prove
 (`!key counter nonce n.
        LENGTH key = 8 /\ LENGTH nonce = 3
        ==> LENGTH(chacha20_keystream key counter nonce n) = 16 * n`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[chacha20_keystream; LENGTH; LENGTH_APPEND;
               LENGTH_CHACHA20_BLOCK] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Evaluating the block function on explicit words: CHACHA20_BLOCK_CONV     *)
(* reduces chacha20_block applied to concrete lists of word literals.        *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_DOUBLEROUNDS_CONV =
  let base = CONJUNCT1 chacha20_doublerounds
  and step = CONJUNCT2 chacha20_doublerounds in
  let DOUBLEROUND_CONV =
    REWR_CONV chacha20_doubleround THENC
    ONCE_DEPTH_CONV EL_CONV THENC
    TOP_DEPTH_CONV
     (let_CONV ORELSEC REWR_CONV chacha20_quarterround ORELSEC
      WORD_RED_CONV) in
  let rec conv tm =
    (REWR_CONV base ORELSEC
     (LAND_CONV num_CONV THENC REWR_CONV step THENC
      RAND_CONV conv THENC DOUBLEROUND_CONV)) tm in
  conv;;

let CHACHA20_BLOCK_CONV =
  REWR_CONV chacha20_block THENC
  REWRITE_CONV[chacha20_init; chacha20_constants; APPEND] THENC
  ONCE_DEPTH_CONV CHACHA20_DOUBLEROUNDS_CONV THENC
  REWRITE_CONV[MAP2] THENC DEPTH_CONV WORD_RED_CONV;;
