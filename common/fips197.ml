(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* AES definitions per FIPS 197.                                             *)
(*                                                                           *)
(* This file defines AES key expansion, cipher and inverse cipher following  *)
(* the NIST spec exactly (SubBytes before ShiftRows). It is independent from *)
(* the hardware-oriented definitions in common/aes.ml and arm/x86 proofs.    *)
(* Theorems relating the two are in common/fips197_lane_order.ml and         *)
(* common/fips197_bridge.ml. That the inverse cipher and the cipher invert   *)
(* each other, and that the equivalent inverse cipher with the               *)
(* KeyExpansionEIC schedule is the inverse cipher, is proved in              *)
(* common/fips197_inverse.ml.                                                *)
(* For the ARM aese/aesmc rounds the equivalence is proved by                *)
(* AES128_CIPHER_RECONSTRUCT and AES256_CIPHER_RECONSTRUCT in                *)
(* arm/proofs/utils/aes_gcm_common.ml.                                       *)
(*                                                                           *)
(* Key expansion reuses aes_subword from common/aes.ml (SubWord is the       *)
(* same in both NIST and hardware models).                                   *)
(* ========================================================================= *)

needs "common/aes.ml";;

(* ========================================================================= *)
(* AES Key Expansion (FIPS 197 Sec 5.2)                                      *)
(* ========================================================================= *)

(* Key expansion core step (FIPS 197 Sec 5.2):
   w[i] = w[i-Nk] XOR SubWord(RotWord(w[i-1])) XOR Rcon[i/Nk] *)
let aes_kexp_core = new_definition
  `aes_kexp_core (rcon:32 word) (prev:32 word) (back:32 word) : 32 word =
    word_xor back (word_xor (aes_subword (word_rol prev 8)) rcon)`;;

(* SubWord-only step (FIPS 197 Sec 5.2: when Nk>6 and i mod Nk = 4) *)
let aes_kexp_sub = new_definition
  `aes_kexp_sub (prev:32 word) (back:32 word) : 32 word =
    word_xor back (aes_subword prev)`;;

(* Combined conversion for both key expansion steps. *)
let AES_KEXP_CONV =
  REWRITE_CONV [aes_kexp_core; aes_kexp_sub] THENC
  AES_SUBWORD_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

(* Round constants (FIPS 197 Table 5) *)
let aes_rcon = new_definition
  `aes_rcon : (32 word) list =
    [ word 0x01000000; word 0x02000000; word 0x04000000; word 0x08000000;
      word 0x10000000; word 0x20000000; word 0x40000000; word 0x80000000;
      word 0x1b000000; word 0x36000000 ]`;;

(* Pre-computed EL reductions for 10-element 32-bit word lists. *)
let EL_10_32_CLAUSES =
  let pat = `EL n [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9]:32 word` in
  map (fun n -> EL_CONV(subst [mk_small_numeral n,`n:num`] pat)) (0--9);;

(* AES-128 key expansion round (FIPS 197 Sec 5.2, Nk=4). *)
let aes128_kexp_round = new_definition
  `aes128_kexp_round (i:num)
    (w0:32 word, w1:32 word, w2:32 word, w3:32 word)
    : 32 word # 32 word # 32 word # 32 word =
    let w4 = aes_kexp_core (EL i aes_rcon) w3 w0 in
    let w5 = word_xor w1 w4 in
    let w6 = word_xor w2 w5 in
    let w7 = word_xor w3 w6 in
    (w4, w5, w6, w7)`;;

(* Conversion for aes128_kexp_round. *)
let AES128_KEXP_ROUND_CONV =
  REWRITE_CONV [aes128_kexp_round; aes_rcon] THENC
  REWRITE_CONV EL_10_32_CLAUSES THENC
  TOP_DEPTH_CONV let_CONV THENC
  AES_KEXP_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

(* AES-256 key expansion round (FIPS 197 Sec 5.2, Nk=8 case).
   Input/output is a pair of 4-tuples: (hi_half, lo_half).
   Note: HOL Light prints the second component without outer parens due to
   right-associativity of #, but FST/SND correctly project each half. *)
let aes256_kexp_round = new_definition
  `aes256_kexp_round (i:num)
    (hi:32 word # 32 word # 32 word # 32 word,
     lo:32 word # 32 word # 32 word # 32 word)
    : (32 word # 32 word # 32 word # 32 word) #
      (32 word # 32 word # 32 word # 32 word) =
    let (w0,w1,w2,w3) = hi in
    let (w4,w5,w6,w7) = lo in
    let w8  = aes_kexp_core (EL i aes_rcon) w7 w0 in
    let w9  = word_xor w1 w8 in
    let w10 = word_xor w2 w9 in
    let w11 = word_xor w3 w10 in
    let w12 = aes_kexp_sub w11 w4 in
    let w13 = word_xor w5 w12 in
    let w14 = word_xor w6 w13 in
    let w15 = word_xor w7 w14 in
    ((w8, w9, w10, w11), (w12, w13, w14, w15))`;;

let AES256_KEXP_ROUND_CONV =
  REWRITE_CONV [aes256_kexp_round] THENC
  TOP_DEPTH_CONV let_CONV THENC
  REWRITE_CONV [aes_rcon] THENC
  REWRITE_CONV EL_10_32_CLAUSES THENC
  AES_KEXP_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

(* AES-256 last half-round: only 4 words (core step, no SubWord step). *)
let aes256_kexp_last = new_definition
  `aes256_kexp_last (i:num)
    (hi:32 word # 32 word # 32 word # 32 word,
     lo:32 word # 32 word # 32 word # 32 word)
    : 32 word # 32 word # 32 word # 32 word =
    let (w0,w1,w2,w3) = hi in
    let (w4,w5,w6,w7) = lo in
    let w8  = aes_kexp_core (EL i aes_rcon) w7 w0 in
    let w9  = word_xor w1 w8 in
    let w10 = word_xor w2 w9 in
    let w11 = word_xor w3 w10 in
    (w8, w9, w10, w11)`;;

let AES256_KEXP_LAST_CONV =
  REWRITE_CONV [aes256_kexp_last] THENC
  TOP_DEPTH_CONV let_CONV THENC
  REWRITE_CONV [aes_rcon] THENC
  REWRITE_CONV EL_10_32_CLAUSES THENC
  AES_KEXP_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

(* ========================================================================= *)
(* Full key expansion functions                                              *)
(* ========================================================================= *)

(* Helper: join four 32-bit words into a 128-bit word (big-endian). *)
let word_join4_32_128 = new_definition
  `word_join4_32_128 (w0:32 word, w1:32 word, w2:32 word, w3:32 word)
    : 128 word =
    (word_join:32 word->96 word->128 word) w0
      ((word_join:32 word->64 word->96 word) w1
        ((word_join:32 word->32 word->64 word) w2 w3))`;;

(* Split 128-bit word into four 32-bit words (big-endian). *)
let word_split128_4x32 = new_definition
  `word_split128_4x32 (k:128 word)
    : 32 word # 32 word # 32 word # 32 word =
    ((word_subword:128 word->(num#num)->32 word) k (96,32),
     (word_subword:128 word->(num#num)->32 word) k (64,32),
     (word_subword:128 word->(num#num)->32 word) k (32,32),
     (word_subword:128 word->(num#num)->32 word) k (0,32))`;;

(* AES-128 key expansion: key -> 11-element round key schedule. *)
let aes128_key_expansion = new_definition
  `aes128_key_expansion (key:128 word) : (128 word) list =
    let k0 = word_split128_4x32 key in
    let k1 = aes128_kexp_round 0 k0 in
    let k2 = aes128_kexp_round 1 k1 in
    let k3 = aes128_kexp_round 2 k2 in
    let k4 = aes128_kexp_round 3 k3 in
    let k5 = aes128_kexp_round 4 k4 in
    let k6 = aes128_kexp_round 5 k5 in
    let k7 = aes128_kexp_round 6 k6 in
    let k8 = aes128_kexp_round 7 k7 in
    let k9 = aes128_kexp_round 8 k8 in
    let k10 = aes128_kexp_round 9 k9 in
    MAP word_join4_32_128 [k0; k1; k2; k3; k4; k5;
                           k6; k7; k8; k9; k10]`;;

(* AES-256 key expansion: (key_hi, key_lo) -> 15-element round key schedule.
   key_hi is the first 128 bits of the 256-bit key, key_lo the second. *)
let aes256_key_expansion = new_definition
  `aes256_key_expansion (key_hi:128 word) (key_lo:128 word)
    : (128 word) list =
    let h0 = word_split128_4x32 key_hi in
    let l0 = word_split128_4x32 key_lo in
    let r1 = aes256_kexp_round 0 (h0, l0) in
    let r2 = aes256_kexp_round 1 r1 in
    let r3 = aes256_kexp_round 2 r2 in
    let r4 = aes256_kexp_round 3 r3 in
    let r5 = aes256_kexp_round 4 r4 in
    let r6 = aes256_kexp_round 5 r5 in
    let r7 = aes256_kexp_last 6 r6 in
    [ key_hi; key_lo;
      word_join4_32_128 (FST r1); word_join4_32_128 (SND r1);
      word_join4_32_128 (FST r2); word_join4_32_128 (SND r2);
      word_join4_32_128 (FST r3); word_join4_32_128 (SND r3);
      word_join4_32_128 (FST r4); word_join4_32_128 (SND r4);
      word_join4_32_128 (FST r5); word_join4_32_128 (SND r5);
      word_join4_32_128 (FST r6); word_join4_32_128 (SND r6);
      word_join4_32_128 r7 ]`;;

(* Conversions for key expansion evaluation. *)
let WORD_JOIN4_32_128_CONV =
  REWRITE_CONV [word_join4_32_128] THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let WORD_SPLIT128_4x32_CONV =
  REWRITE_CONV [word_split128_4x32] THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let AES128_KEY_EXPANSION_CONV =
  REWRITE_CONV [aes128_key_expansion] THENC
  TOP_DEPTH_CONV let_CONV THENC
  WORD_SPLIT128_4x32_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV) THENC
  itlist (fun _ c -> c THENC AES128_KEXP_ROUND_CONV) (1--10) ALL_CONV THENC
  REWRITE_CONV [MAP] THENC
  WORD_JOIN4_32_128_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let AES256_KEY_EXPANSION_CONV =
  REWRITE_CONV [aes256_key_expansion] THENC
  TOP_DEPTH_CONV let_CONV THENC
  WORD_SPLIT128_4x32_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV) THENC
  itlist (fun _ c -> c THENC AES256_KEXP_ROUND_CONV) (1--6) ALL_CONV THENC
  AES256_KEXP_LAST_CONV THENC
  REWRITE_CONV [FST; SND] THENC
  WORD_JOIN4_32_128_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

(* ========================================================================= *)
(* AES Cipher steps (FIPS 197 Sec 5.1)                                       *)
(* NIST byte ordering: byte 0 = MSB of 128-bit word.                         *)
(* NIST round order: SubBytes -> ShiftRows -> MixColumns -> AddRoundKey.     *)
(* ========================================================================= *)

(* SubBytes: apply S-box to each byte. *)
let fips197_sub_bytes = new_definition
  `fips197_sub_bytes (s:128 word) : 128 word =
    aes_sub_bytes joined_GF2 s`;;

(* ShiftRows (FIPS 197 Sec 5.1.2): s'[r,c] = s[r, (c+r) mod 4]. *)
let fips197_shift_rows = new_definition
  `fips197_shift_rows (op:128 word) : 128 word =
    word_join_list_16_8
    [ (word_subword op (120, 8));
      (word_subword op (80, 8));
      (word_subword op (40, 8));
      (word_subword op (0, 8));
      (word_subword op (88, 8));
      (word_subword op (48, 8));
      (word_subword op (8, 8));
      (word_subword op (96, 8));
      (word_subword op (56, 8));
      (word_subword op (16, 8));
      (word_subword op (104, 8));
      (word_subword op (64, 8));
      (word_subword op (24, 8));
      (word_subword op (112, 8));
      (word_subword op (72, 8));
      (word_subword op (32, 8)) ]`;;

let FIPS197_SUB_BYTES_CONV =
  REWRITE_CONV [fips197_sub_bytes] THENC AES_SUB_BYTES_CONV;;

let FIPS197_SHIFT_ROWS_CONV =
  REWRITE_CONV [fips197_shift_rows] THENC
  WORD_JOIN_LIST_16_8_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

(* MixColumns (FIPS 197 Sec 5.1.3). *)
let fips197_mix_columns = new_definition
  `fips197_mix_columns (op:128 word) : 128 word =
    let d00 = aes_mix_word op 120 112 104 96 in
    let d10 = aes_mix_word op 112 104 96 120 in
    let d20 = aes_mix_word op 104 96 120 112 in
    let d30 = aes_mix_word op 96 120 112 104 in
    let d01 = aes_mix_word op 88 80 72 64 in
    let d11 = aes_mix_word op 80 72 64 88 in
    let d21 = aes_mix_word op 72 64 88 80 in
    let d31 = aes_mix_word op 64 88 80 72 in
    let d02 = aes_mix_word op 56 48 40 32 in
    let d12 = aes_mix_word op 48 40 32 56 in
    let d22 = aes_mix_word op 40 32 56 48 in
    let d32 = aes_mix_word op 32 56 48 40 in
    let d03 = aes_mix_word op 24 16 8 0 in
    let d13 = aes_mix_word op 16 8 0 24 in
    let d23 = aes_mix_word op 8 0 24 16 in
    let d33 = aes_mix_word op 0 24 16 8 in
    word_join_list_16_8
    [d00; d10; d20; d30; d01; d11; d21; d31;
     d02; d12; d22; d32; d03; d13; d23; d33]`;;

let FIPS197_MIX_COLUMNS_CONV =
  REWRITE_CONV [fips197_mix_columns] THENC
  AES_MIX_WORD_CONV THENC
  WORD_JOIN_LIST_16_8_CONV THENC
  TOP_DEPTH_CONV let_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

(* ========================================================================= *)
(* AES Cipher (FIPS 197 Algorithm 1) -- unrolled                             *)
(* ========================================================================= *)

let fips197_round = new_definition
  `fips197_round (state:128 word) (round_key:128 word) : 128 word =
    word_xor
      (fips197_mix_columns (fips197_shift_rows (fips197_sub_bytes state)))
      round_key`;;

let fips197_final_round = new_definition
  `fips197_final_round (state:128 word) (round_key:128 word) : 128 word =
    word_xor
      (fips197_shift_rows (fips197_sub_bytes state))
      round_key`;;

(* AES-128: 10 rounds (1 initial AddRoundKey + 9 middle + 1 final) *)
let aes128_cipher = new_definition
  `aes128_cipher (plaintext:128 word) (ks:(128 word) list) : 128 word =
    let s0  = word_xor plaintext (EL 0 ks) in
    let s1  = fips197_round s0  (EL 1 ks) in
    let s2  = fips197_round s1  (EL 2 ks) in
    let s3  = fips197_round s2  (EL 3 ks) in
    let s4  = fips197_round s3  (EL 4 ks) in
    let s5  = fips197_round s4  (EL 5 ks) in
    let s6  = fips197_round s5  (EL 6 ks) in
    let s7  = fips197_round s6  (EL 7 ks) in
    let s8  = fips197_round s7  (EL 8 ks) in
    let s9  = fips197_round s8  (EL 9 ks) in
    fips197_final_round s9 (EL 10 ks)`;;

(* AES-256: 14 rounds (1 initial AddRoundKey + 13 middle + 1 final) *)
let aes256_cipher = new_definition
  `aes256_cipher (plaintext:128 word) (ks:(128 word) list) : 128 word =
    let s0  = word_xor plaintext (EL 0 ks) in
    let s1  = fips197_round s0  (EL 1 ks) in
    let s2  = fips197_round s1  (EL 2 ks) in
    let s3  = fips197_round s2  (EL 3 ks) in
    let s4  = fips197_round s3  (EL 4 ks) in
    let s5  = fips197_round s4  (EL 5 ks) in
    let s6  = fips197_round s5  (EL 6 ks) in
    let s7  = fips197_round s6  (EL 7 ks) in
    let s8  = fips197_round s7  (EL 8 ks) in
    let s9  = fips197_round s8  (EL 9 ks) in
    let s10 = fips197_round s9  (EL 10 ks) in
    let s11 = fips197_round s10 (EL 11 ks) in
    let s12 = fips197_round s11 (EL 12 ks) in
    let s13 = fips197_round s12 (EL 13 ks) in
    fips197_final_round s13 (EL 14 ks)`;;

(* ========================================================================= *)
(* Conversions for evaluating the cipher on concrete inputs                  *)
(* ========================================================================= *)

let FIPS197_ROUND_CONV =
  REWRITE_CONV [fips197_round] THENC
  FIPS197_SUB_BYTES_CONV THENC
  FIPS197_SHIFT_ROWS_CONV THENC
  FIPS197_MIX_COLUMNS_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let FIPS197_ROUND_REDUCE_CONV tm =
  match tm with
    Comb(Comb(Const("fips197_round",_),
         Comb(Const("word",_),s)),
         Comb(Const("word",_),k))
    when is_numeral s && is_numeral k -> FIPS197_ROUND_CONV tm
    | _ -> failwith "FIPS197_ROUND_REDUCE_CONV";;

let FIPS197_FINAL_ROUND_CONV =
  REWRITE_CONV [fips197_final_round] THENC
  FIPS197_SUB_BYTES_CONV THENC
  FIPS197_SHIFT_ROWS_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let FIPS197_FINAL_ROUND_REDUCE_CONV tm =
  match tm with
    Comb(Comb(Const("fips197_final_round",_),
         Comb(Const("word",_),s)),
         Comb(Const("word",_),k))
    when is_numeral s && is_numeral k -> FIPS197_FINAL_ROUND_CONV tm
    | _ -> failwith "FIPS197_FINAL_ROUND_REDUCE_CONV";;

let FIPS197_ENCRYPT_CONV cipher_def ks_def =
  REWRITE_CONV [ks_def] THENC
  REWRITE_CONV [cipher_def] THENC
  TOP_DEPTH_CONV let_CONV THENC
  DEPTH_CONV (EL_CONV ORELSEC WORD_RED_CONV ORELSEC NUM_RED_CONV) THENC
  DEPTH_CONV FIPS197_ROUND_REDUCE_CONV THENC
  FIPS197_FINAL_ROUND_REDUCE_CONV;;

(* ========================================================================= *)
(* Fast AES conversions via precomputed lookup tables.                       *)
(*                                                                           *)
(* The bottleneck in AES evaluation is word_subword on 2048-bit constants    *)
(* (joined_GF2 for S-box, joined_FFmul_02/03 for MixColumns).                *)
(* Precomputing all 256 entries for each table eliminates this bottleneck.   *)
(* The tables are built on first use, so that loading this file costs        *)
(* nothing for proofs that never evaluate AES on concrete data.              *)
(* ========================================================================= *)

let aes_sbox_table = lazy (Array.init 256 (fun n ->
  AES_SUB_BYTE_CONV
    (vsubst [mk_small_numeral n, `n:num`]
       `aes_sub_byte joined_GF2 ((word:num->8 word) n)`)));;

let ffmul02_table = lazy (Array.init 256 (fun n ->
  FFMUL02_CONV
    (vsubst [mk_small_numeral n, `n:num`]
       `FFmul02 ((word:num->8 word) n)`)));;

let ffmul03_table = lazy (Array.init 256 (fun n ->
  FFMUL03_CONV
    (vsubst [mk_small_numeral n, `n:num`]
       `FFmul03 ((word:num->8 word) n)`)));;

let FIPS197_SUB_BYTES_FAST_CONV =
  let conv = lazy
   (REWRITE_CONV [fips197_sub_bytes; aes_sub_bytes; aes_sub_bytes_select] THENC
    TOP_DEPTH_CONV let_CONV THENC
    DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV) THENC
    GEN_REWRITE_CONV ONCE_DEPTH_CONV
      (Array.to_list (Lazy.force aes_sbox_table)) THENC
    WORD_JOIN_LIST_16_8_CONV THENC
    DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV)) in
  fun tm -> Lazy.force conv tm;;

let AES_MIX_WORD_FAST_CONV =
  let conv = lazy
   (REWRITE_CONV [aes_mix_word] THENC
    DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV) THENC
    GEN_REWRITE_CONV ONCE_DEPTH_CONV
      (Array.to_list (Lazy.force ffmul02_table)) THENC
    GEN_REWRITE_CONV ONCE_DEPTH_CONV
      (Array.to_list (Lazy.force ffmul03_table)) THENC
    DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV)) in
  fun tm -> Lazy.force conv tm;;

let FIPS197_MIX_COLUMNS_FAST_CONV =
  REWRITE_CONV [fips197_mix_columns] THENC
  AES_MIX_WORD_FAST_CONV THENC
  WORD_JOIN_LIST_16_8_CONV THENC
  TOP_DEPTH_CONV let_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let FIPS197_ROUND_FAST_CONV =
  REWRITE_CONV [fips197_round] THENC
  FIPS197_SUB_BYTES_FAST_CONV THENC
  FIPS197_SHIFT_ROWS_CONV THENC
  FIPS197_MIX_COLUMNS_FAST_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let FIPS197_ROUND_REDUCE_FAST_CONV tm =
  match tm with
    Comb(Comb(Const("fips197_round",_),Comb(Const("word",_),s)),
         Comb(Const("word",_),k))
    when is_numeral s && is_numeral k -> FIPS197_ROUND_FAST_CONV tm
    | _ -> failwith "FIPS197_ROUND_REDUCE_FAST_CONV";;

let FIPS197_FINAL_ROUND_FAST_CONV =
  REWRITE_CONV [fips197_final_round] THENC
  FIPS197_SUB_BYTES_FAST_CONV THENC
  FIPS197_SHIFT_ROWS_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let FIPS197_FINAL_ROUND_REDUCE_FAST_CONV tm =
  match tm with
    Comb(Comb(Const("fips197_final_round",_),Comb(Const("word",_),s)),
         Comb(Const("word",_),k))
    when is_numeral s && is_numeral k -> FIPS197_FINAL_ROUND_FAST_CONV tm
    | _ -> failwith "FIPS197_FINAL_ROUND_REDUCE_FAST_CONV";;

let FIPS197_ENCRYPT_FAST_CONV cipher_def ks_def =
  REWRITE_CONV [ks_def] THENC
  REWRITE_CONV [cipher_def] THENC
  TOP_DEPTH_CONV let_CONV THENC
  DEPTH_CONV (EL_CONV ORELSEC WORD_RED_CONV ORELSEC NUM_RED_CONV) THENC
  DEPTH_CONV FIPS197_ROUND_REDUCE_FAST_CONV THENC
  FIPS197_FINAL_ROUND_REDUCE_FAST_CONV;;

(* ========================================================================= *)
(* AES Inverse Cipher steps (FIPS 197 Sec 5.3)                               *)
(* NIST byte ordering, as for the cipher above.                              *)
(* NIST InvCipher round order (Algorithm 3):                                 *)
(* InvShiftRows -> InvSubBytes -> AddRoundKey -> InvMixColumns.              *)
(* ========================================================================= *)

(* InvShiftRows (FIPS 197 Sec 5.3.1): s'[r, (c+r) mod 4] = s[r,c]. *)
let fips197_inv_shift_rows = new_definition
  `fips197_inv_shift_rows (op:128 word) : 128 word =
    word_join_list_16_8
    [ (word_subword op (120, 8));
      (word_subword op (16, 8));
      (word_subword op (40, 8));
      (word_subword op (64, 8));
      (word_subword op (88, 8));
      (word_subword op (112, 8));
      (word_subword op (8, 8));
      (word_subword op (32, 8));
      (word_subword op (56, 8));
      (word_subword op (80, 8));
      (word_subword op (104, 8));
      (word_subword op (0, 8));
      (word_subword op (24, 8));
      (word_subword op (48, 8));
      (word_subword op (72, 8));
      (word_subword op (96, 8)) ]`;;

(* InvSubBytes (FIPS 197 Sec 5.3.2): apply the inverse S-box to each byte. *)
let fips197_inv_sub_bytes = new_definition
  `fips197_inv_sub_bytes (s:128 word) : 128 word =
    aes_sub_bytes joined_GF2_inv s`;;

(* InvMixColumns (FIPS 197 Sec 5.3.3): each column is multiplied by the      *)
(* matrix with rows {0e,0b,0d,09}, {09,0e,0b,0d}, {0d,09,0e,0b},             *)
(* {0b,0d,09,0e}.                                                            *)
let fips197_inv_mix_columns = new_definition
  `fips197_inv_mix_columns (op:128 word) : 128 word =
    let d00 = aes_inv_mix_word op 120 112 104 96 in
    let d10 = aes_inv_mix_word op 112 104 96 120 in
    let d20 = aes_inv_mix_word op 104 96 120 112 in
    let d30 = aes_inv_mix_word op 96 120 112 104 in
    let d01 = aes_inv_mix_word op 88 80 72 64 in
    let d11 = aes_inv_mix_word op 80 72 64 88 in
    let d21 = aes_inv_mix_word op 72 64 88 80 in
    let d31 = aes_inv_mix_word op 64 88 80 72 in
    let d02 = aes_inv_mix_word op 56 48 40 32 in
    let d12 = aes_inv_mix_word op 48 40 32 56 in
    let d22 = aes_inv_mix_word op 40 32 56 48 in
    let d32 = aes_inv_mix_word op 32 56 48 40 in
    let d03 = aes_inv_mix_word op 24 16 8 0 in
    let d13 = aes_inv_mix_word op 16 8 0 24 in
    let d23 = aes_inv_mix_word op 8 0 24 16 in
    let d33 = aes_inv_mix_word op 0 24 16 8 in
    word_join_list_16_8
    [d00; d10; d20; d30; d01; d11; d21; d31;
     d02; d12; d22; d32; d03; d13; d23; d33]`;;

let FIPS197_INV_SUB_BYTES_CONV =
  REWRITE_CONV [fips197_inv_sub_bytes] THENC AES_SUB_BYTES_CONV;;

let FIPS197_INV_SHIFT_ROWS_CONV =
  REWRITE_CONV [fips197_inv_shift_rows] THENC
  WORD_JOIN_LIST_16_8_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let FIPS197_INV_MIX_COLUMNS_CONV =
  REWRITE_CONV [fips197_inv_mix_columns] THENC
  AES_INV_MIX_WORD_CONV THENC
  WORD_JOIN_LIST_16_8_CONV THENC
  TOP_DEPTH_CONV let_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

(* ========================================================================= *)
(* AES Inverse Cipher (FIPS 197 Algorithm 3) -- unrolled                     *)
(* ========================================================================= *)

let fips197_inv_round = new_definition
  `fips197_inv_round (state:128 word) (round_key:128 word) : 128 word =
    fips197_inv_mix_columns
      (word_xor (fips197_inv_sub_bytes (fips197_inv_shift_rows state))
                round_key)`;;

let fips197_inv_final_round = new_definition
  `fips197_inv_final_round (state:128 word) (round_key:128 word) : 128 word =
    word_xor (fips197_inv_sub_bytes (fips197_inv_shift_rows state)) round_key`;;

(* AES-256 InvCipher: the round keys are those of the cipher, ks being the   *)
(* key schedule aes256_key_expansion computes, used in reverse order.        *)
let aes256_inv_cipher = new_definition
  `aes256_inv_cipher (ciphertext:128 word) (ks:(128 word) list) : 128 word =
    let s0  = word_xor ciphertext (EL 14 ks) in
    let s1  = fips197_inv_round s0  (EL 13 ks) in
    let s2  = fips197_inv_round s1  (EL 12 ks) in
    let s3  = fips197_inv_round s2  (EL 11 ks) in
    let s4  = fips197_inv_round s3  (EL 10 ks) in
    let s5  = fips197_inv_round s4  (EL 9 ks) in
    let s6  = fips197_inv_round s5  (EL 8 ks) in
    let s7  = fips197_inv_round s6  (EL 7 ks) in
    let s8  = fips197_inv_round s7  (EL 6 ks) in
    let s9  = fips197_inv_round s8  (EL 5 ks) in
    let s10 = fips197_inv_round s9  (EL 4 ks) in
    let s11 = fips197_inv_round s10 (EL 3 ks) in
    let s12 = fips197_inv_round s11 (EL 2 ks) in
    let s13 = fips197_inv_round s12 (EL 1 ks) in
    fips197_inv_final_round s13 (EL 0 ks)`;;

(* The round keys of the Equivalent Inverse Cipher (FIPS 197 Sec 5.3.5,      *)
(* KeyExpansionEIC): InvMixColumns applied to round keys 1 .. Nr-1, in FIPS  *)
(* 197 byte order and in the order of the key schedule. An implementation of *)
(* the equivalent inverse cipher such as AWS-LC's aes_hw_set_decrypt_key     *)
(* stores them last first and in lane order, word_reversefields 8 of each    *)
(* (see aes_dec_key_schedule).                                               *)
let aes256_eic_key_schedule = new_definition
  `aes256_eic_key_schedule (ks:(128 word) list) : (128 word) list =
    [ EL 0 ks;
      fips197_inv_mix_columns (EL 1 ks);
      fips197_inv_mix_columns (EL 2 ks);
      fips197_inv_mix_columns (EL 3 ks);
      fips197_inv_mix_columns (EL 4 ks);
      fips197_inv_mix_columns (EL 5 ks);
      fips197_inv_mix_columns (EL 6 ks);
      fips197_inv_mix_columns (EL 7 ks);
      fips197_inv_mix_columns (EL 8 ks);
      fips197_inv_mix_columns (EL 9 ks);
      fips197_inv_mix_columns (EL 10 ks);
      fips197_inv_mix_columns (EL 11 ks);
      fips197_inv_mix_columns (EL 12 ks);
      fips197_inv_mix_columns (EL 13 ks);
      EL 14 ks ]`;;

(* ========================================================================= *)
(* The Inverse Cipher and the Equivalent Inverse Cipher for any number of    *)
(* rounds Nr (FIPS 197 Algorithms 3, 4 and 5).  w is the key schedule, of    *)
(* Nr + 1 round keys, round key i being EL i w (w[4i..4i+3]).  The           *)
(* definitions above are the instances for AES-256 (Nr = 14):                *)
(* AES256_INV_CIPHER_GENERIC and AES256_EIC_KEY_SCHEDULE_GENERIC below.      *)
(* ========================================================================= *)

(* fips197_inv_rounds r w state applies the rounds r, r - 1, ..., 1 of       *)
(* InvCipher (Algorithm 3, lines 4-9).                                       *)
let fips197_inv_rounds = define
  `(fips197_inv_rounds 0 (w:(128 word) list) (state:128 word) = state) /\
   (fips197_inv_rounds (SUC r) w state =
      fips197_inv_rounds r w
        (fips197_inv_mix_columns
          (word_xor (fips197_inv_sub_bytes (fips197_inv_shift_rows state))
                    (EL (SUC r) w))))`;;

(* InvCipher (Algorithm 3). *)
let fips197_inv_cipher = new_definition
  `fips197_inv_cipher (nr:num) (input:128 word) (w:(128 word) list)
     : 128 word =
    word_xor
     (fips197_inv_sub_bytes
       (fips197_inv_shift_rows
         (fips197_inv_rounds (nr - 1) w (word_xor input (EL nr w)))))
     (EL 0 w)`;;

(* AES-128 InvCipher (Nr = 10), with the arguments in the order of           *)
(* aes128_cipher: the round keys are those of aes128_key_expansion.          *)
let aes128_inv_cipher = new_definition
  `aes128_inv_cipher (ciphertext:128 word) (ks:(128 word) list) : 128 word =
    fips197_inv_cipher 10 ciphertext ks`;;

(* The rounds of EqInvCipher (Algorithm 4, lines 4-9): InvSubBytes,          *)
(* InvShiftRows, InvMixColumns, then the round key of the EIC schedule.      *)
let fips197_eq_inv_rounds = define
  `(fips197_eq_inv_rounds 0 (dw:(128 word) list) (state:128 word) = state) /\
   (fips197_eq_inv_rounds (SUC r) dw state =
      fips197_eq_inv_rounds r dw
        (word_xor
          (fips197_inv_mix_columns
            (fips197_inv_shift_rows (fips197_inv_sub_bytes state)))
          (EL (SUC r) dw)))`;;

(* EqInvCipher (Algorithm 4). *)
let fips197_eq_inv_cipher = new_definition
  `fips197_eq_inv_cipher (nr:num) (input:128 word) (dw:(128 word) list)
     : 128 word =
    word_xor
     (fips197_inv_shift_rows
       (fips197_inv_sub_bytes
         (fips197_eq_inv_rounds (nr - 1) dw (word_xor input (EL nr dw)))))
     (EL 0 dw)`;;

(* KeyExpansionEIC (Algorithm 5): KeyExpansion with InvMixColumns applied    *)
(* to the round keys 1 .. Nr - 1 (lines 19-22), as a function of the key     *)
(* schedule w.                                                               *)
let fips197_eic_schedule = new_definition
  `fips197_eic_schedule (w:(128 word) list) : (128 word) list =
    list_of_seq
     (\i. if i = 0 \/ i = LENGTH w - 1 then EL i w
          else fips197_inv_mix_columns (EL i w))
     (LENGTH w)`;;

(* The EIC round keys in the order the rounds use them, round key Nr first,  *)
(* as in the decryption key schedule of AWS-LC's AES_KEY (for example        *)
(* aes_hw_set_decrypt_key). The words are in FIPS 197 byte order, whereas    *)
(* AES_KEY holds each in lane order: its memory contents are                 *)
(* MAP (word_reversefields 8) (aes_dec_key_schedule w), as                   *)
(* arm/proofs/aes_xts_spec_checks.ml checks for the FIPS 197 C.3 key.        *)
let aes_dec_key_schedule = new_definition
  `aes_dec_key_schedule (w:(128 word) list) = REVERSE (fips197_eic_schedule w)`;;

(* Expansion of fips197_inv_rounds and fips197_eq_inv_rounds on a numeral    *)
(* number of rounds: FIPS197_NUMSUC_EXPAND_CONV th, th one of their          *)
(* definitions.                                                              *)
let FIPS197_NUMSUC_EXPAND_CONV =
  let zero = `0` in
  fun th ->
    let th0,th1 = CONJ_PAIR th in
    let rec conv tm =
      let n = rand(rator(rator tm)) in
      if n = zero then REWR_CONV th0 tm else
      (RATOR_CONV(RATOR_CONV(RAND_CONV num_CONV)) THENC REWR_CONV th1 THENC
       ONCE_DEPTH_CONV conv) tm in
    conv;;

let AES256_INV_CIPHER_GENERIC = prove
 (`!ciphertext ks.
        aes256_inv_cipher ciphertext ks = fips197_inv_cipher 14 ciphertext ks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aes256_inv_cipher; fips197_inv_cipher] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIPS197_NUMSUC_EXPAND_CONV fips197_inv_rounds)) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[fips197_inv_round; fips197_inv_final_round]);;

let AES256_EIC_KEY_SCHEDULE_GENERIC = prove
 (`!ks:(128 word) list.
        LENGTH ks = 15
        ==> aes256_eic_key_schedule ks = fips197_eic_schedule ks`,
  SIMP_TAC[aes256_eic_key_schedule; fips197_eic_schedule] THEN
  GEN_TAC THEN DISCH_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV LIST_OF_SEQ_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ========================================================================= *)
(* Conversions for evaluating the inverse cipher on concrete inputs          *)
(* ========================================================================= *)

let FIPS197_INV_ROUND_CONV =
  REWRITE_CONV [fips197_inv_round] THENC
  FIPS197_INV_SHIFT_ROWS_CONV THENC
  FIPS197_INV_SUB_BYTES_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV) THENC
  FIPS197_INV_MIX_COLUMNS_CONV;;

let FIPS197_INV_ROUND_REDUCE_CONV tm =
  match tm with
    Comb(Comb(Const("fips197_inv_round",_),Comb(Const("word",_),s)),
         Comb(Const("word",_),k))
    when is_numeral s && is_numeral k -> FIPS197_INV_ROUND_CONV tm
    | _ -> failwith "FIPS197_INV_ROUND_REDUCE_CONV";;

let FIPS197_INV_FINAL_ROUND_CONV =
  REWRITE_CONV [fips197_inv_final_round] THENC
  FIPS197_INV_SHIFT_ROWS_CONV THENC
  FIPS197_INV_SUB_BYTES_CONV THENC
  DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let FIPS197_INV_FINAL_ROUND_REDUCE_CONV tm =
  match tm with
    Comb(Comb(Const("fips197_inv_final_round",_),Comb(Const("word",_),s)),
         Comb(Const("word",_),k))
    when is_numeral s && is_numeral k -> FIPS197_INV_FINAL_ROUND_CONV tm
    | _ -> failwith "FIPS197_INV_FINAL_ROUND_REDUCE_CONV";;

(* Evaluates aes256_inv_cipher c ks for a numeral c and a key schedule ks    *)
(* given as a literal list of numerals.  The rounds run innermost first, as  *)
(* ONCE_DEPTH_CONV on the unfolded nest reaches the innermost round with     *)
(* numeral arguments.                                                        *)
let FIPS197_DECRYPT_CONV =
  REWRITE_CONV [aes256_inv_cipher] THENC
  TOP_DEPTH_CONV let_CONV THENC
  DEPTH_CONV (EL_CONV ORELSEC WORD_RED_CONV ORELSEC NUM_RED_CONV) THENC
  REPEATC (CHANGED_CONV (ONCE_DEPTH_CONV FIPS197_INV_ROUND_REDUCE_CONV)) THENC
  FIPS197_INV_FINAL_ROUND_REDUCE_CONV;;

(* xtime (FIPS 197 Sec 4.2.1): multiplication by {02} in GF(2^8). *)
let fips197_xtime = new_definition
  `fips197_xtime (b:byte) : byte =
    word_xor (word_shl b 1) (word_and (word_neg (word_ushr b 7)) (word 0x1b))`;;


(* ========================================================================= *)
(* Expanded key schedules (round key lists) of some test keys.  They are     *)
(* used by the known-answer tests in common/fips197_kats.ml and              *)
(* common/gcm_kats.ml, which also check the key expansion of two of them,    *)
(* and by the AES-GCM proofs' checks at particular keys.                     *)
(* ========================================================================= *)

(* The FIPS 197 Appendices A.1 and B AES-128 key *)
let AES128_APPENDIX_B_KEY_SCHEDULE = new_definition
  `AES128_APPENDIX_B_KEY_SCHEDULE:(128 word) list =
    [ word 0x2b7e151628aed2a6abf7158809cf4f3c
    ; word 0xa0fafe1788542cb123a339392a6c7605
    ; word 0xf2c295f27a96b9435935807a7359f67f
    ; word 0x3d80477d4716fe3e1e237e446d7a883b
    ; word 0xef44a541a8525b7fb671253bdb0bad00
    ; word 0xd4d1c6f87c839d87caf2b8bc11f915bc
    ; word 0x6d88a37a110b3efddbf98641ca0093fd
    ; word 0x4e54f70e5f5fc9f384a64fb24ea6dc4f
    ; word 0xead27321b58dbad2312bf5607f8d292f
    ; word 0xac7766f319fadc2128d12941575c006e
    ; word 0xd014f9a8c9ee2589e13f0cc8b6630ca6
    ]`;;

(* The all-zero AES-128 key (AESAVS, Appendix B) *)
let AESAVS_ZERO_KEY_128_SCHEDULE = new_definition
  `AESAVS_ZERO_KEY_128_SCHEDULE:(128 word) list =
    [ word 0x00000000000000000000000000000000
    ; word 0x62636363626363636263636362636363
    ; word 0x9B9898C9F9FBFBAA9B9898C9F9FBFBAA
    ; word 0x90973450696CCFFAF2F457330B0FAC99
    ; word 0xEE06DA7B876A1581759E42B27E91EE2B
    ; word 0x7F2E2B88F8443E098DDA7CBBF34B9290
    ; word 0xEC614B851425758C99FF09376AB49BA7
    ; word 0x217517873550620BACAF6B3CC61BF09B
    ; word 0x0EF903333BA9613897060A04511DFA9F
    ; word 0xB1D4D8E28A7DB9DA1D7BB3DE4C664941
    ; word 0xB4EF5BCB3E92E21123E951CF6F8F188E
    ]`;;

(* The all-zero AES-256 key *)
let AESAVS_ZERO_KEY_256_SCHEDULE = new_definition
  `AESAVS_ZERO_KEY_256_SCHEDULE:(128 word) list =
    [ word 0x00000000000000000000000000000000
    ; word 0x00000000000000000000000000000000
    ; word 0x62636363626363636263636362636363
    ; word 0xAAFBFBFBAAFBFBFBAAFBFBFBAAFBFBFB
    ; word 0x6F6C6CCF0D0F0FAC6F6C6CCF0D0F0FAC
    ; word 0x7D8D8D6AD77676917D8D8D6AD7767691
    ; word 0x5354EDC15E5BE26D31378EA23C38810E
    ; word 0x968A81C141FCF7503C717A3AEB070CAB
    ; word 0x9EAA8F28C0F16D45F1C6E3E7CDFE62E9
    ; word 0x2B312BDF6ACDDC8F56BCA6B5BDBBAA1E
    ; word 0x6406FD52A4F79017553173F098CF1119
    ; word 0x6DBBA90B0776758451CAD331EC71792F
    ; word 0xE7B0E89C4347788B16760B7B8EB91A62
    ; word 0x74ED0BA1739B7E252251AD14CE20D43B
    ; word 0x10F80A1753BF729C45C979E7CB706385
    ]`;;

(* The AES-256 key of McGrew-Viega GCM Test Case 15: the AES-128 GCM test key
   0xFEFFE992...67308308 repeated to 32 bytes *)
let NIST_TC15_KEY_SCHEDULE = new_definition
  `NIST_TC15_KEY_SCHEDULE:(128 word) list =
    [ word 0xFEFFE9928665731C6D6A8F9467308308
    ; word 0xFEFFE9928665731C6D6A8F9467308308
    ; word 0xFB13D9177D76AA0B101C259F772CA697
    ; word 0x0B8ECD1A8DEBBE06E081319287B1B29A
    ; word 0x312461004C52CB0B5C4EEE942B624803
    ; word 0xFA249F6177CF2167974E10F510FFA26F
    ; word 0x231EC9CA6F4C02C13302EC551860A456
    ; word 0x57F4D6D0203BF7B7B775E742A78A452D
    ; word 0x557011963A3C1357093EFF02115E5B54
    ; word 0xD5ACEFF0F597184742E2FF05E568BA28
    ; word 0x0084254F3AB836183386C91A22D8924E
    ; word 0x46CDA0DFB35AB898F1B8479D14D0FDB5
    ; word 0x50D0F0B56A68C6AD59EE0FB77B369DF9
    ; word 0x67C8FE46D49246DE252A014331FAFCF6
    ; word 0x3D60B272570874DF0EE67B6875D0E691
    ]`;;
