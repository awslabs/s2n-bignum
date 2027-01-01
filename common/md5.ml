(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The MD5 message digest of RFC 1321.                                       *)
(*                                                                           *)
(* The state is a list [A; B; C; D] of 32-bit words. A 64-byte block is a    *)
(* 512-bit word read little-endian, so that its 32-bit subword j is X[j] in  *)
(* the RFC (Section 3.4). Messages and digests are byte lists.               *)
(*                                                                           *)
(* Known-answer tests from the RFC are in common/md5_kats.ml.                *)
(* ========================================================================= *)

(*** The auxiliary functions of Section 3.4 ***)

let md5_F = new_definition
 `md5_F (x:int32) y z = word_or (word_and x y) (word_and (word_not x) z)`;;

let md5_G = new_definition
 `md5_G (x:int32) y z = word_or (word_and x z) (word_and y (word_not z))`;;

let md5_H = new_definition
 `md5_H (x:int32) y z = word_xor x (word_xor y z)`;;

let md5_I = new_definition
 `md5_I (x:int32) y z = word_xor y (word_or x (word_not z))`;;

(*** T[i] = floor(2^32 * abs(sin(i))) for i = 1..64, listed from T[1] ***)

let md5_T = new_definition
 `md5_T:int32 list =
  [word 0xd76aa478; word 0xe8c7b756; word 0x242070db; word 0xc1bdceee;
   word 0xf57c0faf; word 0x4787c62a; word 0xa8304613; word 0xfd469501;
   word 0x698098d8; word 0x8b44f7af; word 0xffff5bb1; word 0x895cd7be;
   word 0x6b901122; word 0xfd987193; word 0xa679438e; word 0x49b40821;
   word 0xf61e2562; word 0xc040b340; word 0x265e5a51; word 0xe9b6c7aa;
   word 0xd62f105d; word 0x02441453; word 0xd8a1e681; word 0xe7d3fbc8;
   word 0x21e1cde6; word 0xc33707d6; word 0xf4d50d87; word 0x455a14ed;
   word 0xa9e3e905; word 0xfcefa3f8; word 0x676f02d9; word 0x8d2a4c8a;
   word 0xfffa3942; word 0x8771f681; word 0x6d9d6122; word 0xfde5380c;
   word 0xa4beea44; word 0x4bdecfa9; word 0xf6bb4b60; word 0xbebfbc70;
   word 0x289b7ec6; word 0xeaa127fa; word 0xd4ef3085; word 0x04881d05;
   word 0xd9d4d039; word 0xe6db99e5; word 0x1fa27cf8; word 0xc4ac5665;
   word 0xf4292244; word 0x432aff97; word 0xab9423a7; word 0xfc93a039;
   word 0x655b59c3; word 0x8f0ccc92; word 0xffeff47d; word 0x85845dd1;
   word 0x6fa87e4f; word 0xfe2ce6e0; word 0xa3014314; word 0x4e0811a1;
   word 0xf7537e82; word 0xbd3af235; word 0x2ad7d2bb; word 0xeb86d391]`;;

(* ------------------------------------------------------------------------- *)
(* Step i (0-63) of the compression function, the RFC's [abcd k s i] with    *)
(* i counted from 0: its auxiliary function, message word k and shift s.     *)
(* The RFC renames the state between steps; here the step instead returns    *)
(* the state rotated, so each step updates the first word: [A; B; C; D]      *)
(* becomes [D; A'; B; C] with A' = B + ((A + f(B,C,D) + X[k] + T[i]) <<< s). *)
(* ------------------------------------------------------------------------- *)

let md5_fun = new_definition
 `md5_fun i =
    if i < 16 then md5_F else if i < 32 then md5_G
    else if i < 48 then md5_H else md5_I`;;

let md5_index = new_definition
 `md5_index i =
    if i < 16 then i else if i < 32 then (5 * i + 1) MOD 16
    else if i < 48 then (3 * i + 5) MOD 16 else (7 * i) MOD 16`;;

let md5_shift = new_definition
 `md5_shift i =
    EL (4 * (i DIV 16) + i MOD 4)
       [7; 12; 17; 22; 5; 9; 14; 20; 4; 11; 16; 23; 6; 10; 15; 21]`;;

let md5_word = new_definition
 `md5_word (x:512 word) k:int32 = word_subword x (32 * k,32)`;;

let md5_step = new_definition
 `md5_step i (x:512 word) (h:int32 list) =
    let a = EL 0 h and b = EL 1 h and c = EL 2 h and d = EL 3 h in
    [d;
     word_add b
      (word_rol (word_add (word_add (word_add a (md5_fun i b c d))
                                    (md5_word x (md5_index i)))
                          (EL i md5_T))
                (md5_shift i));
     b; c]`;;

let md5_steps = define
 `md5_steps 0 x h = h /\
  md5_steps (SUC n) x h = md5_step n x (md5_steps n x h)`;;

(*** Processing one block and a list of blocks ***)

let md5_compress = new_definition
 `md5_compress (h:int32 list) (x:512 word) =
    MAP2 word_add (md5_steps 64 x h) h`;;

let md5_blocks = define
 `md5_blocks h [] = h /\
  md5_blocks h (CONS (x:512 word) xs) = md5_blocks (md5_compress h x) xs`;;

(* ------------------------------------------------------------------------- *)
(* The digest of a byte string (Sections 3.1 to 3.5): pad with 0x80 and      *)
(* zeros to 56 bytes modulo 64, append the length in bits modulo 2^64 as 8   *)
(* little-endian bytes, process the blocks from the initial state, and       *)
(* output the state as 16 little-endian bytes.                               *)
(* ------------------------------------------------------------------------- *)

let md5_init = new_definition
 `md5_init:int32 list =
  [word 0x67452301; word 0xefcdab89; word 0x98badcfe; word 0x10325476]`;;

let md5_pad = new_definition
 `md5_pad (msg:byte list) =
    APPEND msg
     (APPEND [word 0x80]
       (APPEND (REPLICATE ((119 - LENGTH msg MOD 64) MOD 64) (word 0))
               (wordlist_of_num 8 ((8 * LENGTH msg) MOD 2 EXP 64))))`;;

let md5 = new_definition
 `md5 (msg:byte list):byte list =
    let p = md5_pad msg in
    wordlist_of_num 16
     (num_of_wordlist
       (md5_blocks md5_init
         (list_of_seq (\i. word(num_of_wordlist(SUB_LIST(64 * i,64) p)))
                      (LENGTH p DIV 64))))`;;

(* ------------------------------------------------------------------------- *)
(* Basic lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let LENGTH_MD5_STEP = prove
 (`!i x h. LENGTH(md5_step i x h) = 4`,
  REWRITE_TAC[md5_step] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let MD5_BLOCKS_APPEND = prove
 (`!h l1 l2. md5_blocks h (APPEND l1 l2) = md5_blocks (md5_blocks h l1) l2`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; md5_blocks]);;
