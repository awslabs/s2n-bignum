(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Known-answer tests of the RFC 1321 definitions in common/md5.ml: the test *)
(* suite of Appendix A.5. No proof depends on them, so they are checked      *)
(* once, by x86/proofs/md5_spec_checks.ml.                                   *)
(* ========================================================================= *)

needs "common/md5.ml";;

(* ------------------------------------------------------------------------- *)
(* MD5_CONV evaluates md5 on an explicit list of byte literals.              *)
(* ------------------------------------------------------------------------- *)

let MD5_STEP_CONV =
  REWR_CONV md5_step THENC
  ONCE_DEPTH_CONV EL_CONV THENC TOP_DEPTH_CONV let_CONV THENC
  REWRITE_CONV[md5_fun; md5_index; md5_shift; md5_word; md5_T] THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV[] THENC
  DEPTH_CONV EL_CONV THENC
  REWRITE_CONV[md5_F; md5_G; md5_H; md5_I] THENC
  DEPTH_CONV WORD_RED_CONV;;

let MD5_STEPS_CONV =
  let base = CONJUNCT1 md5_steps and step = CONJUNCT2 md5_steps in
  let rec conv tm =
    (REWR_CONV base ORELSEC
     (RATOR_CONV(RATOR_CONV(RAND_CONV num_CONV)) THENC REWR_CONV step THENC
      RAND_CONV conv THENC
      RATOR_CONV(RATOR_CONV(RAND_CONV NUM_REDUCE_CONV)) THENC
      MD5_STEP_CONV)) tm in
  conv;;

let MD5_COMPRESS_CONV =
  REWR_CONV md5_compress THENC
  LAND_CONV MD5_STEPS_CONV THENC
  REWRITE_CONV[MAP2] THENC DEPTH_CONV WORD_RED_CONV;;

let MD5_BLOCKS_CONV =
  let base = CONJUNCT1 md5_blocks and step = CONJUNCT2 md5_blocks in
  let rec conv tm =
    (REWR_CONV base ORELSEC
     (REWR_CONV step THENC LAND_CONV MD5_COMPRESS_CONV THENC conv)) tm in
  conv;;

let MD5_WORDLIST_OF_NUM_CONV =
  let base = CONJUNCT1 wordlist_of_num and step = CONJUNCT2 wordlist_of_num in
  let rec conv tm =
    (REWR_CONV base ORELSEC
     (LAND_CONV num_CONV THENC REWR_CONV step THENC
      REWRITE_CONV[DIMINDEX_8; DIMINDEX_32] THENC
      LAND_CONV(RAND_CONV(RAND_CONV NUM_REDUCE_CONV)) THENC
      RAND_CONV(RAND_CONV NUM_REDUCE_CONV THENC conv))) tm in
  fun tm -> match tm with
    Comb(Comb(Const("wordlist_of_num",_),k),n)
      when is_numeral k && is_numeral n -> conv tm
  | _ -> failwith "MD5_WORDLIST_OF_NUM_CONV";;

let MD5_NUM_OF_WORDLIST_CONV tm =
  match tm with
    Comb(Const("num_of_wordlist",_),l)
      when is_list l &&
           forall (fun t -> match t with
                              Comb(Const("word",_),n) -> is_numeral n
                            | _ -> false) (dest_list l) ->
      (REWRITE_CONV[num_of_wordlist; DIMINDEX_8; DIMINDEX_32] THENC
       DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) tm
  | _ -> failwith "MD5_NUM_OF_WORDLIST_CONV";;

let MD5_REPLICATE_CONV =
  let base = CONJUNCT1 REPLICATE and step = CONJUNCT2 REPLICATE in
  let rec conv tm =
    (REWR_CONV base ORELSEC
     (LAND_CONV num_CONV THENC REWR_CONV step THENC RAND_CONV conv)) tm in
  fun tm -> match tm with
    Comb(Comb(Const("REPLICATE",_),n),_) when is_numeral n -> conv tm
  | _ -> failwith "MD5_REPLICATE_CONV";;

let MD5_LIST_OF_SEQ_CONV =
  let base = CONJUNCT1 list_of_seq and step = CONJUNCT2 list_of_seq in
  let rec conv tm =
    (REWR_CONV base ORELSEC
     (RAND_CONV num_CONV THENC REWR_CONV step THENC
      LAND_CONV conv THENC REWRITE_CONV[APPEND])) tm in
  fun tm -> match tm with
    Comb(Comb(Const("list_of_seq",_),_),n) when is_numeral n -> conv tm
  | _ -> failwith "MD5_LIST_OF_SEQ_CONV";;

let MD5_CONV =
  REWR_CONV md5 THENC REWRITE_CONV[md5_pad; md5_init] THENC
  REPEATC(CHANGED_CONV(DEPTH_CONV(FIRST_CONV
   [LENGTH_CONV; NUM_RED_CONV; MD5_REPLICATE_CONV; MD5_WORDLIST_OF_NUM_CONV;
    GEN_REWRITE_CONV I [APPEND]]))) THENC
  TOP_DEPTH_CONV let_CONV THENC
  REPEATC(CHANGED_CONV(DEPTH_CONV(FIRST_CONV
   [LENGTH_CONV; NUM_RED_CONV; MD5_LIST_OF_SEQ_CONV; BETA_CONV;
    SUB_LIST_CONV; MD5_NUM_OF_WORDLIST_CONV]))) THENC
  ONCE_DEPTH_CONV MD5_BLOCKS_CONV THENC
  REPEATC(CHANGED_CONV(DEPTH_CONV(FIRST_CONV
   [MD5_NUM_OF_WORDLIST_CONV; MD5_WORDLIST_OF_NUM_CONV]))) THENC
  NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* Appendix A.5. Messages and digests are the bytes of the strings shown.    *)
(* ------------------------------------------------------------------------- *)

(*** MD5 ("") = d41d8cd98f00b204e9800998ecf8427e ***)

let MD5_RFC1321_EMPTY_KAT = prove
 (`md5 [] =
   [word 0xd4; word 0x1d; word 0x8c; word 0xd9; word 0x8f; word 0x00;
    word 0xb2; word 0x04; word 0xe9; word 0x80; word 0x09; word 0x98;
    word 0xec; word 0xf8; word 0x42; word 0x7e]`,
  CONV_TAC(LAND_CONV MD5_CONV) THEN REFL_TAC);;

(*** MD5 ("a") = 0cc175b9c0f1b6a831c399e269772661 ***)

let MD5_RFC1321_A_KAT = prove
 (`md5 [word 0x61] =
   [word 0x0c; word 0xc1; word 0x75; word 0xb9; word 0xc0; word 0xf1;
    word 0xb6; word 0xa8; word 0x31; word 0xc3; word 0x99; word 0xe2;
    word 0x69; word 0x77; word 0x26; word 0x61]`,
  CONV_TAC(LAND_CONV MD5_CONV) THEN REFL_TAC);;

(*** MD5 ("abc") = 900150983cd24fb0d6963f7d28e17f72 ***)

let MD5_RFC1321_ABC_KAT = prove
 (`md5 [word 0x61; word 0x62; word 0x63] =
   [word 0x90; word 0x01; word 0x50; word 0x98; word 0x3c; word 0xd2;
    word 0x4f; word 0xb0; word 0xd6; word 0x96; word 0x3f; word 0x7d;
    word 0x28; word 0xe1; word 0x7f; word 0x72]`,
  CONV_TAC(LAND_CONV MD5_CONV) THEN REFL_TAC);;

(*** MD5 ("message digest") = f96b697d7cb7938d525a2f31aaf161d0 ***)

let MD5_RFC1321_MESSAGE_DIGEST_KAT = prove
 (`md5 [word 0x6d; word 0x65; word 0x73; word 0x73; word 0x61; word 0x67;
      word 0x65; word 0x20; word 0x64; word 0x69; word 0x67; word 0x65;
      word 0x73; word 0x74] =
   [word 0xf9; word 0x6b; word 0x69; word 0x7d; word 0x7c; word 0xb7;
    word 0x93; word 0x8d; word 0x52; word 0x5a; word 0x2f; word 0x31;
    word 0xaa; word 0xf1; word 0x61; word 0xd0]`,
  CONV_TAC(LAND_CONV MD5_CONV) THEN REFL_TAC);;

(*** MD5 ("abcdefghijklmnopqrstuvwxyz") = c3fcd3d76192e4007dfb496cca67e13b ***)

let MD5_RFC1321_ALPHABET_KAT = prove
 (`md5 [word 0x61; word 0x62; word 0x63; word 0x64; word 0x65; word 0x66;
      word 0x67; word 0x68; word 0x69; word 0x6a; word 0x6b; word 0x6c;
      word 0x6d; word 0x6e; word 0x6f; word 0x70; word 0x71; word 0x72;
      word 0x73; word 0x74; word 0x75; word 0x76; word 0x77; word 0x78;
      word 0x79; word 0x7a] =
   [word 0xc3; word 0xfc; word 0xd3; word 0xd7; word 0x61; word 0x92;
    word 0xe4; word 0x00; word 0x7d; word 0xfb; word 0x49; word 0x6c;
    word 0xca; word 0x67; word 0xe1; word 0x3b]`,
  CONV_TAC(LAND_CONV MD5_CONV) THEN REFL_TAC);;

(*** MD5 ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789") = d174ab98d277d9f5a5611c2c9f419d9f ***)

let MD5_RFC1321_ALPHANUMERIC_KAT = prove
 (`md5 [word 0x41; word 0x42; word 0x43; word 0x44; word 0x45; word 0x46;
      word 0x47; word 0x48; word 0x49; word 0x4a; word 0x4b; word 0x4c;
      word 0x4d; word 0x4e; word 0x4f; word 0x50; word 0x51; word 0x52;
      word 0x53; word 0x54; word 0x55; word 0x56; word 0x57; word 0x58;
      word 0x59; word 0x5a; word 0x61; word 0x62; word 0x63; word 0x64;
      word 0x65; word 0x66; word 0x67; word 0x68; word 0x69; word 0x6a;
      word 0x6b; word 0x6c; word 0x6d; word 0x6e; word 0x6f; word 0x70;
      word 0x71; word 0x72; word 0x73; word 0x74; word 0x75; word 0x76;
      word 0x77; word 0x78; word 0x79; word 0x7a; word 0x30; word 0x31;
      word 0x32; word 0x33; word 0x34; word 0x35; word 0x36; word 0x37;
      word 0x38; word 0x39] =
   [word 0xd1; word 0x74; word 0xab; word 0x98; word 0xd2; word 0x77;
    word 0xd9; word 0xf5; word 0xa5; word 0x61; word 0x1c; word 0x2c;
    word 0x9f; word 0x41; word 0x9d; word 0x9f]`,
  CONV_TAC(LAND_CONV MD5_CONV) THEN REFL_TAC);;

(*** MD5 ("12345678901234567890123456789012345678901234567890123456789012345678901234567890") = 57edf4a22be3c955ac49da2e2107b67a ***)

let MD5_RFC1321_DIGITS_KAT = prove
 (`md5 [word 0x31; word 0x32; word 0x33; word 0x34; word 0x35; word 0x36;
      word 0x37; word 0x38; word 0x39; word 0x30; word 0x31; word 0x32;
      word 0x33; word 0x34; word 0x35; word 0x36; word 0x37; word 0x38;
      word 0x39; word 0x30; word 0x31; word 0x32; word 0x33; word 0x34;
      word 0x35; word 0x36; word 0x37; word 0x38; word 0x39; word 0x30;
      word 0x31; word 0x32; word 0x33; word 0x34; word 0x35; word 0x36;
      word 0x37; word 0x38; word 0x39; word 0x30; word 0x31; word 0x32;
      word 0x33; word 0x34; word 0x35; word 0x36; word 0x37; word 0x38;
      word 0x39; word 0x30; word 0x31; word 0x32; word 0x33; word 0x34;
      word 0x35; word 0x36; word 0x37; word 0x38; word 0x39; word 0x30;
      word 0x31; word 0x32; word 0x33; word 0x34; word 0x35; word 0x36;
      word 0x37; word 0x38; word 0x39; word 0x30; word 0x31; word 0x32;
      word 0x33; word 0x34; word 0x35; word 0x36; word 0x37; word 0x38;
      word 0x39; word 0x30] =
   [word 0x57; word 0xed; word 0xf4; word 0xa2; word 0x2b; word 0xe3;
    word 0xc9; word 0x55; word 0xac; word 0x49; word 0xda; word 0x2e;
    word 0x21; word 0x07; word 0xb6; word 0x7a]`,
  CONV_TAC(LAND_CONV MD5_CONV) THEN REFL_TAC);;
