(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* ML-DSA Rejection uniform sampling (AVX2).                                 *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/mldsa_rej_uniform_table.ml";;

(*** print_literal_from_elf "x86/mldsa/mldsa_rej_uniform_VARIABLE_TIME.o";;
 ***)

let mldsa_rej_uniform_mc = define_assert_from_elf
  "mldsa_rej_uniform_mc" "x86/mldsa/mldsa_rej_uniform_VARIABLE_TIME.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x49; 0xba; 0x00; 0x01; 0x02; 0xff; 0x03; 0x04; 0x05; 0xff;
                           (* MOV (% r10) (Imm64 (word 18376098269764911360)) *)
  0xc4; 0xc1; 0xf9; 0x6e; 0xc2;
                           (* VMOVQ (%_% xmm0) (% r10) *)
  0x49; 0xba; 0x06; 0x07; 0x08; 0xff; 0x09; 0x0a; 0x0b; 0xff;
                           (* MOV (% r10) (Imm64 (word 18377793742465140486)) *)
  0xc4; 0xc3; 0xf9; 0x22; 0xc2; 0x01;
                           (* VPINSRQ (%_% xmm0) (%_% xmm0) (% r10) (Imm8 (word 1)) *)
  0x49; 0xba; 0x04; 0x05; 0x06; 0xff; 0x07; 0x08; 0x09; 0xff;
                           (* MOV (% r10) (Imm64 (word 18377228584898397444)) *)
  0xc4; 0xc1; 0xf9; 0x6e; 0xda;
                           (* VMOVQ (%_% xmm3) (% r10) *)
  0x49; 0xba; 0x0a; 0x0b; 0x0c; 0xff; 0x0d; 0x0e; 0x0f; 0xff;
                           (* MOV (% r10) (Imm64 (word 18378924057598626570)) *)
  0xc4; 0xc3; 0xe1; 0x22; 0xda; 0x01;
                           (* VPINSRQ (%_% xmm3) (%_% xmm3) (% r10) (Imm8 (word 1)) *)
  0xc4; 0xe3; 0x7d; 0x38; 0xc3; 0x01;
                           (* VINSERTI128 (%_% ymm0) (%_% ymm0) (%_% xmm3) (Imm8 (word 1)) *)
  0x41; 0xb8; 0xff; 0xff; 0x7f; 0x00;
                           (* MOV (% r8d) (Imm32 (word 8388607)) *)
  0xc4; 0xc1; 0x79; 0x6e; 0xc8;
                           (* VMOVD (%_% xmm1) (% r8d) *)
  0xc4; 0xe2; 0x7d; 0x58; 0xc9;
                           (* VPBROADCASTD (%_% ymm1) (%_% xmm1) *)
  0x41; 0xb8; 0x01; 0xe0; 0x7f; 0x00;
                           (* MOV (% r8d) (Imm32 (word 8380417)) *)
  0xc4; 0xc1; 0x79; 0x6e; 0xd0;
                           (* VMOVD (%_% xmm2) (% r8d) *)
  0xc4; 0xe2; 0x7d; 0x58; 0xd2;
                           (* VPBROADCASTD (%_% ymm2) (%_% xmm2) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x1c; 0x0e; 0x94;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%%% (rsi,0,rcx))) (Imm8 (word 148)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x64; 0x0e; 0x18; 0x94;
                           (* VPERMQ (%_% ymm4) (Memop Word256 (%%%% (rsi,0,rcx,&24))) (Imm8 (word 148)) *)
  0x83; 0xc1; 0x30;        (* ADD (% ecx) (Imm8 (word 48)) *)
  0xc4; 0xe2; 0x65; 0x00; 0xd8;
                           (* VPSHUFB (%_% ymm3) (%_% ymm3) (%_% ymm0) *)
  0xc4; 0xe2; 0x5d; 0x00; 0xe0;
                           (* VPSHUFB (%_% ymm4) (%_% ymm4) (%_% ymm0) *)
  0xc5; 0xe5; 0xdb; 0xd9;  (* VPAND (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xdd; 0xdb; 0xe1;  (* VPAND (%_% ymm4) (%_% ymm4) (%_% ymm1) *)
  0xc5; 0xe5; 0xfa; 0xea;  (* VPSUBD (%_% ymm5) (%_% ymm3) (%_% ymm2) *)
  0xc5; 0xdd; 0xfa; 0xf2;  (* VPSUBD (%_% ymm6) (%_% ymm4) (%_% ymm2) *)
  0xc5; 0xcd; 0xdb; 0xfd;  (* VPAND (%_% ymm7) (%_% ymm6) (%_% ymm5) *)
  0xc5; 0x7c; 0x50; 0xc7;  (* VMOVMSKPS (% r8d) (%_% ymm7) *)
  0x41; 0x81; 0xf8; 0xff; 0x00; 0x00; 0x00;
                           (* CMP (% r8d) (Imm32 (word 255)) *)
  0x75; 0x10;              (* JNE (Imm8 (word 16)) *)
  0xc5; 0xfe; 0x7f; 0x1c; 0x87;
                           (* VMOVDQU (Memop Word256 (%%% (rdi,2,rax))) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x64; 0x87; 0x20;
                           (* VMOVDQU (Memop Word256 (%%%% (rdi,2,rax,&32))) (%_% ymm4) *)
  0x83; 0xc0; 0x10;        (* ADD (% eax) (Imm8 (word 16)) *)
  0xeb; 0x42;              (* JMP (Imm8 (word 66)) *)
  0xc5; 0x7c; 0x50; 0xc5;  (* VMOVMSKPS (% r8d) (%_% ymm5) *)
  0xf3; 0x45; 0x0f; 0xb8; 0xc8;
                           (* POPCNT (% r9d) (% r8d) *)
  0xc4; 0xa1; 0x7a; 0x7e; 0x3c; 0xc2;
                           (* VMOVQ (%_% xmm7) (Memop Quadword (%%% (rdx,3,r8))) *)
  0xc4; 0xe2; 0x7d; 0x31; 0xff;
                           (* VPMOVZXBD (%_% ymm7) (%_% xmm7) *)
  0xc4; 0xe2; 0x45; 0x36; 0xdb;
                           (* VPERMD (%_% ymm3) (%_% ymm7) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0x1c; 0x87;
                           (* VMOVDQU (Memop Word256 (%%% (rdi,2,rax))) (%_% ymm3) *)
  0x44; 0x01; 0xc8;        (* ADD (% eax) (% r9d) *)
  0xc5; 0x7c; 0x50; 0xc6;  (* VMOVMSKPS (% r8d) (%_% ymm6) *)
  0xf3; 0x45; 0x0f; 0xb8; 0xc8;
                           (* POPCNT (% r9d) (% r8d) *)
  0xc4; 0xa1; 0x7a; 0x7e; 0x3c; 0xc2;
                           (* VMOVQ (%_% xmm7) (Memop Quadword (%%% (rdx,3,r8))) *)
  0xc4; 0xe2; 0x7d; 0x31; 0xff;
                           (* VPMOVZXBD (%_% ymm7) (%_% xmm7) *)
  0xc4; 0xe2; 0x45; 0x36; 0xe4;
                           (* VPERMD (%_% ymm4) (%_% ymm7) (%_% ymm4) *)
  0xc5; 0xfe; 0x7f; 0x24; 0x87;
                           (* VMOVDQU (Memop Word256 (%%% (rdi,2,rax))) (%_% ymm4) *)
  0x44; 0x01; 0xc8;        (* ADD (% eax) (% r9d) *)
  0x81; 0xf9; 0x00; 0x03; 0x00; 0x00;
                           (* CMP (% ecx) (Imm32 (word 768)) *)
  0x0f; 0x82; 0x65; 0xff; 0xff; 0xff;
                           (* JB (Imm32 (word 4294967141)) *)
  0x3d; 0x00; 0x01; 0x00; 0x00;
                           (* CMP (% eax) (Imm32 (word 256)) *)
  0x73; 0x36;              (* JAE (Imm8 (word 54)) *)
  0x81; 0xf9; 0x45; 0x03; 0x00; 0x00;
                           (* CMP (% ecx) (Imm32 (word 837)) *)
  0x77; 0x2e;              (* JA (Imm8 (word 46)) *)
  0x44; 0x0f; 0xb7; 0x04; 0x0e;
                           (* MOVZX (% r8d) (Memop Word (%%% (rsi,0,rcx))) *)
  0x44; 0x0f; 0xb6; 0x4c; 0x0e; 0x02;
                           (* MOVZX (% r9d) (Memop Byte (%%%% (rsi,0,rcx,&2))) *)
  0x41; 0xc1; 0xe1; 0x10;  (* SHL (% r9d) (Imm8 (word 16)) *)
  0x45; 0x09; 0xc8;        (* OR (% r8d) (% r9d) *)
  0x41; 0x81; 0xe0; 0xff; 0xff; 0x7f; 0x00;
                           (* AND (% r8d) (Imm32 (word 8388607)) *)
  0x83; 0xc1; 0x03;        (* ADD (% ecx) (Imm8 (word 3)) *)
  0x41; 0x81; 0xf8; 0x01; 0xe0; 0x7f; 0x00;
                           (* CMP (% r8d) (Imm32 (word 8380417)) *)
  0x73; 0xcc;              (* JAE (Imm8 (word 204)) *)
  0x44; 0x89; 0x04; 0x87;  (* MOV (Memop Doubleword (%%% (rdi,2,rax))) (% r8d) *)
  0x83; 0xc0; 0x01;        (* ADD (% eax) (Imm8 (word 1)) *)
  0xeb; 0xc3;              (* JMP (Imm8 (word 195)) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0xc3                     (* RET *)
];;

let mldsa_rej_uniform_tmc =
  define_trimmed "mldsa_rej_uniform_tmc" mldsa_rej_uniform_mc;;

let MLDSA_REJ_UNIFORM_EXEC = X86_MK_CORE_EXEC_RULE mldsa_rej_uniform_tmc;;

(* ========================================================================= *)
(* Rejection sampling specification. Each input element is a 24-bit packed  *)
(* coefficient, mapped to an int32 by taking the low 23 bits, then accepted  *)
(* if the result is < q = 8380417.                                           *)
(* ========================================================================= *)

let REJ_SAMPLE = define
 `REJ_SAMPLE l = FILTER (\x:int32. val x < 8380417)
    (MAP (\x:24 word. word(val x MOD 2 EXP 23):int32) l)`;;

let REJ_SAMPLE_EMPTY = prove
 (`REJ_SAMPLE [] = []`,
  REWRITE_TAC[REJ_SAMPLE; FILTER; MAP]);;

let REJ_SAMPLE_APPEND = prove
 (`forall l1 l2. REJ_SAMPLE(APPEND l1 l2) =
           APPEND (REJ_SAMPLE l1) (REJ_SAMPLE l2)`,
  REWRITE_TAC[REJ_SAMPLE; MAP_APPEND; FILTER_APPEND]);;

(* ========================================================================= *)
(* Pre-helper lemmas (VPSUBD_SIGN_BIT_BOUNDED, SIGN_BIT_BITVAL).             *)
(* ========================================================================= *)

(* === Lemmas that helpers file depends on === *)

let VPSUBD_SIGN_BIT_BOUNDED = prove
 (`forall x:int32. val x < 8388608
     ==> (bit 31 (word_sub x (word 8380417)) <=> val x < 8380417)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[BIT_VAL; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VAL_WORD_SUB; DIMINDEX_32; VAL_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_CASES_TAC `val(x:int32) < 8380417` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `(val(x:int32) + 4286586879) MOD 4294967296 = val x + 4286586879`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[ODD; ARITH_RULE `ODD 1`] `n = 1 ==> ODD n`) THEN
    MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(x:int32) + 2139103231` THEN ASM_ARITH_TAC;
    REWRITE_TAC[NOT_ODD] THEN
    SUBGOAL_THEN
     `(val(x:int32) + 4286586879) MOD 4294967296 = val x - 8380417`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `val(x:int32) + 4286586879 = (val x - 8380417) + 1 * 4294967296`
      SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[DIV_LT; EVEN] THEN ASM_ARITH_TAC]);;

let SIGN_BIT_BITVAL = prove
 (`forall x0:int32. val x0 < 8388608
   ==> bitval(bit 31 (word_sub x0 (word 8380417):int32)) = bitval(val x0 < 8380417)`,
  GEN_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[BIT_VAL; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VAL_WORD_SUB; DIMINDEX_32; VAL_WORD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_CASES_TAC `val(x0:int32) < 8380417` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `(val(x0:int32) + 4286586879) MOD 4294967296 = val x0 + 4286586879` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[ODD; ARITH_RULE `ODD 1`] `n = 1 ==> ODD n`) THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `val(x0:int32) + 2139103231` THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `(val(x0:int32) + 4286586879) MOD 4294967296 = val x0 - 8380417` SUBST1_TAC THENL
     [SUBGOAL_THEN `val(x0:int32) + 4286586879 = (val x0 - 8380417) + 1 * 4294967296` SUBST1_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
      REWRITE_TAC[NOT_ODD] THEN SIMP_TAC[DIV_LT; EVEN] THEN ASM_ARITH_TAC]]);;

(* ========================================================================= *)
(* Helper lemmas.                                                            *)
(* ========================================================================= *)

(* Helper lemmas for mldsa_rej_uniform proof - VMOVMSKPS+POPCNT chain *)

(* word_popcount is preserved through word_zx *)
let WORD_POPCOUNT_WORD_ZX = prove
 (`forall (w:N word). dimindex(:N) <= dimindex(:M) ==> word_popcount(word_zx w:M word) = word_popcount w`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[word_popcount] THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; bits_of_word; BIT_WORD_ZX] THEN
  X_GEN_TAC `j:num` THEN EQ_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[BIT_TRIVIAL; NOT_LT; LTE_TRANS]);;

(* word_popcount is preserved through word_zx *)
(* val(word n : 24 word) MOD 2^23 = n MOD 2^23 — avoids MOD_MOD_EXP_MIN loop *)
let VAL_WORD_24_MOD_23 = prove
 (`forall n. val(word n : 24 word) MOD 2 EXP 23 = n MOD 2 EXP 23`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* MAP of REJ_SAMPLE coefficient extraction = concrete list *)
let MAP_REJ_COEFFS = prove
 (`forall l:(24 word)list. LENGTH l = 8 ==>
   MAP (\x:24 word. word(val x MOD 2 EXP 23):int32) l =
   [word(num_of_wordlist l MOD 2 EXP 23);
    word(num_of_wordlist l DIV 2 EXP 24 MOD 2 EXP 23);
    word(num_of_wordlist l DIV 2 EXP 48 MOD 2 EXP 23);
    word(num_of_wordlist l DIV 2 EXP 72 MOD 2 EXP 23);
    word(num_of_wordlist l DIV 2 EXP 96 MOD 2 EXP 23);
    word(num_of_wordlist l DIV 2 EXP 120 MOD 2 EXP 23);
    word(num_of_wordlist l DIV 2 EXP 144 MOD 2 EXP 23);
    word(num_of_wordlist l DIV 2 EXP 168 MOD 2 EXP 23)]`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LIST_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  REWRITE_TAC[LENGTH_MAP] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[EL_MAP; EL_NUM_OF_WORDLIST;
    ARITH_RULE `LENGTH l = 8 ==> (n < 8 ==> n < LENGTH l)`] THEN
  REWRITE_TAC[VAL_WORD_24_MOD_23] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[DIV_1]);;

(* NOTE: REJ_SAMPLE_COEFFS was moved to the main proof file because
   it depends on REJ_SAMPLE which is defined there, not in the helpers. *)

(* TABLE_ENTRY_FROM_MEMORY: connect bytes64 memory read at table+8k to
   (table_num DIV 2^(64k)) MOD 2^64 via bigdigit/bignum_from_memory *)
let TABLE_ENTRY_FROM_MEMORY = prove(
  `forall table (s:x86state) k.
   read(memory :> bytes(table:int64, 2048)) s =
     num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
   k < 256
   ==> val(read(memory :> bytes64(word_add table (word(8 * k)))) s :int64) =
       (num_of_wordlist mldsa_rej_uniform_table DIV 2 EXP (64 * k)) MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`256`; `table:int64`; `s:x86state`; `k:num`]
    BIGDIGIT_BIGNUM_FROM_MEMORY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bigdigit] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[]);;

(* TABLE_NUM_THM: expand mldsa_rej_uniform_table to a numeral for table lookup *)
let TABLE_NUM_THM =
  (REWRITE_CONV[mldsa_rej_uniform_table; num_of_wordlist; DIMINDEX_8] THENC
   DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)
  `num_of_wordlist mldsa_rej_uniform_table`;;

(* VAL_WORD_GALOIS_64: derive x = word n from val x = n *)
let VAL_WORD_GALOIS_64 = prove(
  `forall x:int64 n. val x = n /\ n < 18446744073709551616 ==> x = word n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x:int64 = word(val x)` SUBST1_TAC THENL
  [REWRITE_TAC[WORD_VAL]; ASM_REWRITE_TAC[]]);;

(* VAL_WORD_JOIN8: flatten nested val(word_join^8) to sum of 2^(32*k) * val(ck) *)
let VAL_WORD_JOIN8 = prove(
  `forall (c0:int32)(c1:int32)(c2:int32)(c3:int32)(c4:int32)(c5:int32)(c6:int32)(c7:int32).
   val(word_join
     (word_join (word_join c7 c6:(64)word) (word_join c5 c4:(64)word):(128)word)
     (word_join (word_join c3 c2:(64)word) (word_join c1 c0:(64)word):(128)word)
     :int256) =
   val c0 + 2 EXP 32 * val c1 + 2 EXP 64 * val c2 + 2 EXP 96 * val c3 +
   2 EXP 128 * val c4 + 2 EXP 160 * val c5 + 2 EXP 192 * val c6 + 2 EXP 224 * val c7`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_32; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun c -> MP_TAC(ISPEC c VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV) [`c0:int32`;`c1:int32`;`c2:int32`;`c3:int32`;
    `c4:int32`;`c5:int32`;`c6:int32`;`c7:int32`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `4294967296 * val(c1:int32) + val(c0:int32) < 18446744073709551616`
    (fun th -> REWRITE_TAC[MATCH_MP MOD_LT th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `4294967296 * val(c3:int32) + val(c2:int32) < 18446744073709551616`
    (fun th -> REWRITE_TAC[MATCH_MP MOD_LT th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `4294967296 * val(c5:int32) + val(c4:int32) < 18446744073709551616`
    (fun th -> REWRITE_TAC[MATCH_MP MOD_LT th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `4294967296 * val(c7:int32) + val(c6:int32) < 18446744073709551616`
    (fun th -> REWRITE_TAC[MATCH_MP MOD_LT th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `18446744073709551616 * (4294967296 * val(c3:int32) + val(c2:int32)) +
    (4294967296 * val(c1:int32) + val(c0:int32)) <
    340282366920938463463374607431768211456`
    (fun th -> REWRITE_TAC[MATCH_MP MOD_LT th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `18446744073709551616 * (4294967296 * val(c7:int32) + val(c6:int32)) +
    (4294967296 * val(c5:int32) + val(c4:int32)) <
    340282366920938463463374607431768211456`
    (fun th -> REWRITE_TAC[MATCH_MP MOD_LT th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `340282366920938463463374607431768211456 *
    (18446744073709551616 * (4294967296 * val(c7:int32) + val(c6:int32)) +
     (4294967296 * val(c5:int32) + val(c4:int32))) +
    (18446744073709551616 * (4294967296 * val(c3:int32) + val(c2:int32)) +
     (4294967296 * val(c1:int32) + val(c0:int32))) <
    115792089237316195423570985008687907853269984665640564039457584007913129639936`
    (fun th -> REWRITE_TAC[MATCH_MP MOD_LT th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARITH_TAC);;

(* MOD_BASE_REWRITES: convert numeral MOD bases to symbolic 2 EXP k *)
let MOD_BASE_REWRITES = [
  GSYM(NUM_REDUCE_CONV `2 EXP 32`);
  GSYM(NUM_REDUCE_CONV `2 EXP 64`);
  GSYM(NUM_REDUCE_CONV `2 EXP 96`);
  GSYM(NUM_REDUCE_CONV `2 EXP 128`);
  GSYM(NUM_REDUCE_CONV `2 EXP 160`);
  GSYM(NUM_REDUCE_CONV `2 EXP 192`);
  GSYM(NUM_REDUCE_CONV `2 EXP 224`);
  GSYM(NUM_REDUCE_CONV `2 EXP 256`)];;

(* VAL_BOUND_256: val(x:int256) < 2 EXP 256 *)
let VAL_BOUND_256 = prove(
  `forall x:int256. val x < 2 EXP 256`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int256` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_256]);;

(* Factor rules for MOD stripping: rewrite 2^k * x to (2^(k-m) * x) * 2^m *)
let vpermd_factor_for m = List.filter_map (fun k ->
  if k >= m && k <= 224 then
    let two_exp j = mk_comb(mk_comb(`EXP`,`2`),mk_numeral(Num.num_of_int j)) in
    let mul_tm = `( * )` in
    let mk_mul a b = mk_comb(mk_comb(mul_tm,a),b) in
    Some(ARITH_RULE(mk_eq(
      mk_mul (two_exp k) `x:num`,
      mk_mul (mk_mul (two_exp (k-m)) `x:num`) (two_exp m))))
  else None)
  [32;64;96;128;160;192;224];;

let VPERMD_FACTOR_RULES = List.map (fun m -> (m, vpermd_factor_for m))
  [32;64;96;128;160;192;224];;

(* VPERMD_FACTOR_STRIP_TAC: detect MOD base, apply factor rules, strip, MOD_LT *)
let VPERMD_FACTOR_STRIP_TAC : tactic = fun (asl, w) ->
  let base = try
    let mod_term = rand(lhand w) in
    Num.int_of_num(dest_numeral(rand mod_term))
  with _ -> 0 in
  let gk = try List.assoc base VPERMD_FACTOR_RULES with Not_found -> [] in
  (if gk = [] then ALL_TAC
   else
     REWRITE_TAC gk THEN
     TRY(ONCE_REWRITE_TAC[ARITH_RULE `a+b+c+d+e+f+g+h = (a+b+c+d+e+f+g)+h`] THEN REWRITE_TAC[MOD_MULT_ADD]) THEN
     TRY(ONCE_REWRITE_TAC[ARITH_RULE `a+b+c+d+e+f+g = (a+b+c+d+e+f)+g`] THEN REWRITE_TAC[MOD_MULT_ADD]) THEN
     TRY(ONCE_REWRITE_TAC[ARITH_RULE `a+b+c+d+e+f = (a+b+c+d+e)+f`] THEN REWRITE_TAC[MOD_MULT_ADD]) THEN
     TRY(ONCE_REWRITE_TAC[ARITH_RULE `a+b+c+d+e = (a+b+c+d)+e`] THEN REWRITE_TAC[MOD_MULT_ADD]) THEN
     TRY(ONCE_REWRITE_TAC[ARITH_RULE `a+b+c+d = (a+b+c)+d`] THEN REWRITE_TAC[MOD_MULT_ADD]) THEN
     TRY(ONCE_REWRITE_TAC[ARITH_RULE `a+b+c = (a+b)+c`] THEN REWRITE_TAC[MOD_MULT_ADD]) THEN
     TRY(REWRITE_TAC[MOD_MULT_ADD]) THEN
     TRY(MATCH_MP_TAC MOD_LT THEN
         REWRITE_TAC[MULT_CLAUSES] THEN
         RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_32]) THEN ASM_ARITH_TAC))
  (asl, w);;

(* VPERMD_TABLE_CORRECT: 256-case brute force proof that VPERMD with the mldsa
   table correctly compacts coefficients matching FILTER.
   Preconditions: 8 coefficients bounded < 2^23, table entry for the mask.
   Conclusion: val(VPERMD result) MOD 2^(32*popcount) = num_of_wordlist(FILTER ...) *)
let VPERMD_TABLE_CORRECT = time prove(
  `forall (c0:int32) (c1:int32) (c2:int32) (c3:int32) (c4:int32) (c5:int32) (c6:int32) (c7:int32) (te:int64).
   val c0 < 8388608 /\ val c1 < 8388608 /\ val c2 < 8388608 /\ val c3 < 8388608 /\
   val c4 < 8388608 /\ val c5 < 8388608 /\ val c6 < 8388608 /\ val c7 < 8388608 /\
   val te = (num_of_wordlist mldsa_rej_uniform_table DIV
     2 EXP (64 * (bitval(val c0 < 8380417) + 2 * bitval(val c1 < 8380417) +
     4 * bitval(val c2 < 8380417) + 8 * bitval(val c3 < 8380417) +
     16 * bitval(val c4 < 8380417) + 32 * bitval(val c5 < 8380417) +
     64 * bitval(val c6 < 8380417) + 128 * bitval(val c7 < 8380417))))
     MOD 2 EXP 64
   ==>
   let coeffs = word_join
     (word_join (word_join c7 c6 :(64)word) (word_join c5 c4 :(64)word) :(128)word)
     (word_join (word_join c3 c2 :(64)word) (word_join c1 c0 :(64)word) :(128)word) :int256 in
   let ix = word_join
     (word_join (word_join (word_zx(word_subword te (56,8):byte):int32)
                           (word_zx(word_subword te (48,8):byte):int32) :(64)word)
               (word_join (word_zx(word_subword te (40,8):byte):int32)
                          (word_zx(word_subword te (32,8):byte):int32) :(64)word) :(128)word)
     (word_join (word_join (word_zx(word_subword te (24,8):byte):int32)
                           (word_zx(word_subword te (16,8):byte):int32) :(64)word)
               (word_join (word_zx(word_subword te (8,8):byte):int32)
                          (word_zx(word_subword te (0,8):byte):int32) :(64)word) :(128)word) :int256 in
   let res = word_join
     (word_join (word_join (word_subword coeffs (32 * val(word_subword ix (224,3):(3)word), 32) :int32)
                           (word_subword coeffs (32 * val(word_subword ix (192,3):(3)word), 32) :int32) :(64)word)
               (word_join (word_subword coeffs (32 * val(word_subword ix (160,3):(3)word), 32) :int32)
                          (word_subword coeffs (32 * val(word_subword ix (128,3):(3)word), 32) :int32) :(64)word) :(128)word)
     (word_join (word_join (word_subword coeffs (32 * val(word_subword ix (96,3):(3)word), 32) :int32)
                           (word_subword coeffs (32 * val(word_subword ix (64,3):(3)word), 32) :int32) :(64)word)
               (word_join (word_subword coeffs (32 * val(word_subword ix (32,3):(3)word), 32) :int32)
                          (word_subword coeffs (32 * val(word_subword ix (0,3):(3)word), 32) :int32) :(64)word) :(128)word) :int256 in
   val res MOD 2 EXP (32 * (bitval(val c0 < 8380417) + bitval(val c1 < 8380417) +
     bitval(val c2 < 8380417) + bitval(val c3 < 8380417) +
     bitval(val c4 < 8380417) + bitval(val c5 < 8380417) +
     bitval(val c6 < 8380417) + bitval(val c7 < 8380417))) =
   num_of_wordlist(FILTER (\c:int32. val c < 8380417) [c0;c1;c2;c3;c4;c5;c6;c7])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_X_ASSUM MP_TAC THEN
  MAP_EVERY ASM_CASES_TAC
    [`val(c0:int32) < 8380417`; `val(c1:int32) < 8380417`;
     `val(c2:int32) < 8380417`; `val(c3:int32) < 8380417`;
     `val(c4:int32) < 8380417`; `val(c5:int32) < 8380417`;
     `val(c6:int32) < 8380417`; `val(c7:int32) < 8380417`] THEN
  ASM_REWRITE_TAC[bitval] THEN
  CONV_TAC(LAND_CONV(RAND_CONV(REWRITE_CONV[TABLE_NUM_THM] THENC NUM_REDUCE_CONV))) THEN
  DISCH_THEN(fun th ->
    let n = rhs(concl th) in
    SUBST_ALL_TAC(MATCH_MP VAL_WORD_GALOIS_64
      (CONJ th (EQT_ELIM(NUM_REDUCE_CONV(mk_comb(mk_comb(`(<)`,n), `18446744073709551616`))))))) THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC WORD_SIMPLE_SUBWORD_CONV)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[FILTER] THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  TRY(REWRITE_TAC[MOD_1; num_of_wordlist] THEN REFL_TAC) THEN
  REWRITE_TAC MOD_BASE_REWRITES THEN
  TRY(SIMP_TAC[MOD_LT; VAL_BOUND_256]) THEN
  REWRITE_TAC[VAL_WORD_JOIN8] THEN
  CONV_TAC(RAND_CONV(REWRITE_CONV[num_of_wordlist; ADD_0; DIMINDEX_32;
    LEFT_ADD_DISTRIB; MULT_CLAUSES; MULT_ASSOC; GSYM(SPEC `2` EXP_ADD)] THENC
    DEPTH_CONV NUM_ADD_CONV)) THEN
  TRY REFL_TAC THEN
  VPERMD_FACTOR_STRIP_TAC);;

(* VPERMD_MEMORY_BRIDGE: connect a sub-read of the 32-byte VMOVDQU write
   region to the VPERMD MOD result, closing the memory store goal. *)
let VPERMD_MEMORY_BRIDGE = prove
 (`forall a (s:x86state) vr n l.
    read(memory :> bytes(a:int64, 32)) s = vr /\
    vr MOD 2 EXP (32 * n) = num_of_wordlist(l:int32 list) /\
    n <= 8
    ==> read(memory :> bytes(a, 4 * n)) s = num_of_wordlist l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `read(memory :> bytes(a:int64, 4 * n)) s =
     read(memory :> bytes(a, 32)) s MOD 2 EXP (8 * (4 * n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM READ_BYTES_MOD] THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
      [GSYM(NUM_REDUCE_CONV `8 * 32`)] THEN
    REWRITE_TAC[READ_BYTES_MOD] THEN
    SUBGOAL_THEN `MIN 32 (4 * n) = 4 * n` SUBST1_TAC THENL
     [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC;
      REFL_TAC];
    ASM_REWRITE_TAC[ARITH_RULE `8 * 4 * n = 32 * n`]]);;

(* VAL_READ_BYTES256: val(read(bytes256 addr) s) = read(bytes(addr,32)) s
   Converts a 256-bit word read to a numeric bytes read. *)
let VAL_READ_BYTES256 = prove(
  `forall addr (s:(int64->byte)).
    val(read(bytes256 addr) s :int256) = read(bytes(addr,32)) s`,
  REWRITE_TAC[BYTES256_WBYTES; VAL_READ_WBYTES; DIMINDEX_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ========================================================================= *)
(* Post-helper lemmas.                                                       *)
(* ========================================================================= *)

(* Remaining helper lemmas from the proof file *)

let DIMINDEX_23 = DIMINDEX_CONV `dimindex(:23)`;;
let DIMINDEX_24 = DIMINDEX_CONV `dimindex(:24)`;;

let VAL_MOD_23_EQ_AND = prove
 (`forall w:24 word. (word(val w MOD 2 EXP 23):int32) =
               word_and (word_zx w:int32) (word 8388607)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

(* REJ_SAMPLE, REJ_SAMPLE_EMPTY, REJ_SAMPLE_APPEND are defined in
   proofs/hol_light/common/mldsa_specs.ml (shared with the aarch64 proof
   to match the shape used in s2n-bignum #378). The x86-specific
   REJ_SAMPLE_SPLIT / REJ_SAMPLE_PREFIX_256 / REJ_SAMPLE_STEP_LE lemmas
   below are currently only used by the AVX2 scalar-tail analysis. *)

let VAL_WORD_ZX_23 = prove
 (`forall w:23 word. val(word_zx w:int32) < 8388608`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_23; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `w:23 word` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_23] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(w:23 word) MOD 4294967296 = val w` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ========================================================================= *)
(* REJ_SAMPLE algebra.                                                       *)
(* ========================================================================= *)

(* Lemmas that defs.ml / step*.ml need but which weren't in the checkpoint loader.
   Extracted verbatim from mldsa_rej_uniform.ml. Load before defs.ml. *)

(* POPCNT of VMOVMSKPS sign-bit mask = LENGTH(FILTER) — 256-case brute force *)
let POPCNT_EQ_LENGTH_FILTER = prove
 (`forall x0 x1 x2 x3 x4 x5 x6 x7:int32.
   val x0 < 8388608 /\ val x1 < 8388608 /\ val x2 < 8388608 /\ val x3 < 8388608 /\
   val x4 < 8388608 /\ val x5 < 8388608 /\ val x6 < 8388608 /\ val x7 < 8388608
   ==> word_popcount(word(
         bitval(bit 31 (word_sub x0 (word 8380417):int32)) +
         2 * bitval(bit 31 (word_sub x1 (word 8380417):int32)) +
         4 * bitval(bit 31 (word_sub x2 (word 8380417):int32)) +
         8 * bitval(bit 31 (word_sub x3 (word 8380417):int32)) +
         16 * bitval(bit 31 (word_sub x4 (word 8380417):int32)) +
         32 * bitval(bit 31 (word_sub x5 (word 8380417):int32)) +
         64 * bitval(bit 31 (word_sub x6 (word 8380417):int32)) +
         128 * bitval(bit 31 (word_sub x7 (word 8380417):int32))):byte) =
       LENGTH(FILTER (\x:int32. val x < 8380417) [x0;x1;x2;x3;x4;x5;x6;x7])`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    try let th' = MATCH_MP SIGN_BIT_BITVAL th in REWRITE_TAC[th'] with _ -> ASSUME_TAC th)) THEN
  MAP_EVERY ASM_CASES_TAC
   [`val(x0:int32) < 8380417`; `val(x1:int32) < 8380417`;
    `val(x2:int32) < 8380417`; `val(x3:int32) < 8380417`;
    `val(x4:int32) < 8380417`; `val(x5:int32) < 8380417`;
    `val(x6:int32) < 8380417`; `val(x7:int32) < 8380417`] THEN
  ASM_REWRITE_TAC[FILTER; bitval; LENGTH] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV));;

(* LENGTH(FILTER) = sum of bitvals — the 256-case brute force *)
let FILTER_LENGTH_8 = prove
 (`forall x0 x1 x2 x3 x4 x5 x6 x7:int32.
   val x0 < 8388608 /\ val x1 < 8388608 /\ val x2 < 8388608 /\ val x3 < 8388608 /\
   val x4 < 8388608 /\ val x5 < 8388608 /\ val x6 < 8388608 /\ val x7 < 8388608
   ==> LENGTH(FILTER (\x. val x < 8380417) [x0;x1;x2;x3;x4;x5;x6;x7]) =
       bitval(val x0 < 8380417) + bitval(val x1 < 8380417) +
       bitval(val x2 < 8380417) + bitval(val x3 < 8380417) +
       bitval(val x4 < 8380417) + bitval(val x5 < 8380417) +
       bitval(val x6 < 8380417) + bitval(val x7 < 8380417)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY ASM_CASES_TAC
   [`val(x0:int32) < 8380417`; `val(x1:int32) < 8380417`;
    `val(x2:int32) < 8380417`; `val(x3:int32) < 8380417`;
    `val(x4:int32) < 8380417`; `val(x5:int32) < 8380417`;
    `val(x6:int32) < 8380417`; `val(x7:int32) < 8380417`] THEN
  ASM_REWRITE_TAC[FILTER; LENGTH; bitval] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* word_join of 8 consecutive 32-bit subwords reconstructs the original 256-bit word.
   Used by the VPERMD bridge to fold the VPERMD expression back to coeffs_ymm3. *)
let WORD_JOIN_SUBWORDS_256 = prove
 (`forall q:int256.
    word_join
     (word_join (word_join ((word_subword q (224,32)):int32) ((word_subword q (192,32)):int32):int64)
                (word_join ((word_subword q (160,32)):int32) ((word_subword q (128,32)):int32):int64):int128)
     (word_join (word_join ((word_subword q (96,32)):int32) ((word_subword q (64,32)):int32):int64)
                (word_join ((word_subword q (32,32)):int32) ((word_subword q (0,32)):int32):int64):int128):int256 = q`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

(* Standalone VPERMD bridge: given 8 bounds on subwords of q and the table lookup
   value of te, the VPERMD expansion of (q, te) mod 2^(32*popcount) equals
   num_of_wordlist(FILTER (val<Q) [subwords]).
   Packages VPERMD_TABLE_CORRECT + WORD_JOIN_SUBWORDS_256 into one MP_TAC-able form
   that eliminates the 256-case brute force (255 CHEATs) in the main proof. *)
let MLDSA_VPERMD_BRIDGE = prove
 (`forall (q:int256) (te:int64).
     val(word_subword q (0,32):int32) < 8388608 /\
     val(word_subword q (32,32):int32) < 8388608 /\
     val(word_subword q (64,32):int32) < 8388608 /\
     val(word_subword q (96,32):int32) < 8388608 /\
     val(word_subword q (128,32):int32) < 8388608 /\
     val(word_subword q (160,32):int32) < 8388608 /\
     val(word_subword q (192,32):int32) < 8388608 /\
     val(word_subword q (224,32):int32) < 8388608 /\
     val te = (num_of_wordlist mldsa_rej_uniform_table DIV
       2 EXP (64 * (bitval(val(word_subword q (0,32):int32) < 8380417) +
                    2 * bitval(val(word_subword q (32,32):int32) < 8380417) +
                    4 * bitval(val(word_subword q (64,32):int32) < 8380417) +
                    8 * bitval(val(word_subword q (96,32):int32) < 8380417) +
                    16 * bitval(val(word_subword q (128,32):int32) < 8380417) +
                    32 * bitval(val(word_subword q (160,32):int32) < 8380417) +
                    64 * bitval(val(word_subword q (192,32):int32) < 8380417) +
                    128 * bitval(val(word_subword q (224,32):int32) < 8380417))))
       MOD 2 EXP 64
     ==>
     val(word_join
           (word_join
             (word_join ((word_subword q (32 * val(word_subword te (56,3):3 word), 32)):int32)
                        ((word_subword q (32 * val(word_subword te (48,3):3 word), 32)):int32):int64)
             (word_join ((word_subword q (32 * val(word_subword te (40,3):3 word), 32)):int32)
                        ((word_subword q (32 * val(word_subword te (32,3):3 word), 32)):int32):int64):int128)
           (word_join
             (word_join ((word_subword q (32 * val(word_subword te (24,3):3 word), 32)):int32)
                        ((word_subword q (32 * val(word_subword te (16,3):3 word), 32)):int32):int64)
             (word_join ((word_subword q (32 * val(word_subword te (8,3):3 word), 32)):int32)
                        ((word_subword q (32 * val(word_subword te (0,3):3 word), 32)):int32):int64):int128):int256) MOD
     2 EXP (32 * (bitval(val(word_subword q (0,32):int32) < 8380417) +
                  bitval(val(word_subword q (32,32):int32) < 8380417) +
                  bitval(val(word_subword q (64,32):int32) < 8380417) +
                  bitval(val(word_subword q (96,32):int32) < 8380417) +
                  bitval(val(word_subword q (128,32):int32) < 8380417) +
                  bitval(val(word_subword q (160,32):int32) < 8380417) +
                  bitval(val(word_subword q (192,32):int32) < 8380417) +
                  bitval(val(word_subword q (224,32):int32) < 8380417))) =
     num_of_wordlist(FILTER (\c:int32. val c < 8380417)
       [word_subword q (0,32); word_subword q (32,32);
        word_subword q (64,32); word_subword q (96,32);
        word_subword q (128,32); word_subword q (160,32);
        word_subword q (192,32); word_subword q (224,32)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [
    `word_subword (q:int256) (0,32):int32`;
    `word_subword (q:int256) (32,32):int32`;
    `word_subword (q:int256) (64,32):int32`;
    `word_subword (q:int256) (96,32):int32`;
    `word_subword (q:int256) (128,32):int32`;
    `word_subword (q:int256) (160,32):int32`;
    `word_subword (q:int256) (192,32):int32`;
    `word_subword (q:int256) (224,32):int32`;
    `te:int64`
  ] VPERMD_TABLE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[WORD_JOIN_SUBWORDS_256] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* REJ_SAMPLE list decomposition helpers for the post-loop proof.            *)
(* ------------------------------------------------------------------------- *)

(* REJ_SAMPLE of a list is APPEND of REJ_SAMPLE of a prefix and a suffix. *)
let REJ_SAMPLE_SPLIT = prove
 (`forall (l:(24 word)list) n.
    REJ_SAMPLE l = APPEND (REJ_SAMPLE (SUB_LIST (0,n) l))
                          (REJ_SAMPLE (SUB_LIST (n, LENGTH l - n) l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REJ_SAMPLE_APPEND] THEN
  MESON_TAC[SUB_LIST_TOPSPLIT]);;

(* If a prefix's REJ_SAMPLE has length 256, then the first 256 of REJ_SAMPLE
   of the full list equals REJ_SAMPLE of that prefix. Used in the post-loop
   JAE-exit case to conclude outlist = SUB_LIST (0,256) (REJ_SAMPLE inlist). *)
let REJ_SAMPLE_PREFIX_256 = prove
 (`forall (inlist:(24 word)list) k.
    LENGTH (REJ_SAMPLE (SUB_LIST (0,k) inlist)) = 256
    ==> SUB_LIST (0,256) (REJ_SAMPLE inlist) = REJ_SAMPLE (SUB_LIST (0,k) inlist)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`inlist:(24 word)list`; `k:num`] REJ_SAMPLE_SPLIT) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  MP_TAC(ISPECL
   [`REJ_SAMPLE (SUB_LIST (0,k) (inlist:(24 word)list))`;
    `REJ_SAMPLE (SUB_LIST (k, LENGTH inlist - k) (inlist:(24 word)list))`;
    `256`] SUB_LIST_APPEND_LEFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUB_LIST_REFL THEN
  ASM_REWRITE_TAC[LE_REFL]);;

(* Monotonicity: one more input element adds at most 1 to REJ_SAMPLE length. *)
let REJ_SAMPLE_STEP_LE = prove
 (`forall (l:(24 word)list) k.
    LENGTH (REJ_SAMPLE (SUB_LIST (0, k + 1) l)) <=
    LENGTH (REJ_SAMPLE (SUB_LIST (0, k) l)) + 1`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `k + 1 <= LENGTH (l:(24 word)list)` THENL
   [MP_TAC(ISPECL [`l:(24 word)list`; `k:num`; `1:num`; `0:num`] SUB_LIST_SPLIT) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REJ_SAMPLE_APPEND; LENGTH_APPEND; LE_ADD_LCANCEL] THEN
    REWRITE_TAC[REJ_SAMPLE] THEN
    W(MP_TAC o PART_MATCH lhand LENGTH_FILTER o lhand o snd) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] LE_TRANS) THEN
    REWRITE_TAC[LENGTH_MAP; LENGTH_SUB_LIST] THEN ARITH_TAC;
    SUBGOAL_THEN `SUB_LIST (0, k + 1) (l:(24 word)list) = l /\
                  LENGTH (l:(24 word)list) <= k`
      (fun th -> SUBST1_TAC(CONJUNCT1 th) THEN
                 ASM_SIMP_TAC[SUB_LIST_REFL; CONJUNCT2 th] THEN ARITH_TAC) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUB_LIST_REFL THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]]);;

(* ========================================================================= *)
(* PIVOT_VAL_EQ lemma.                                                       *)
(* ========================================================================= *)
(* SCALAR_BODY_LEMMA preamble (byte bridges + ACCEPT_REJ_SAMPLE_SINGLETON).   *)
(* ========================================================================= *)

let READ_3BYTES_EL = prove
 (`forall (inlist:(24 word)list) (buf:int64) mem j n.
     LENGTH inlist = n /\ j < n /\ 3 * j + 3 <= 3 * n /\
     read(memory :> bytes(buf, 3 * n)) mem = num_of_wordlist inlist
     ==> read(memory :> bytes(word_add buf (word(3 * j)), 3)) mem =
         val(EL j inlist)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`inlist:(24 word)list`; `j:num`] NUM_OF_WORDLIST_EL) THEN
  ASM_REWRITE_TAC[DIMINDEX_24] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  POP_ASSUM MP_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN
    `read (bytes (buf,3 * n)) (read memory mem) DIV 2 EXP (24 * j) =
     read (bytes (word_add buf (word (3*j)), 3 * n - 3*j)) (read memory mem)`
    SUBST1_TAC THENL
   [REWRITE_TAC[READ_BYTES_DIV; ARITH_RULE `24 * j = 8 * (3 * j)`] THEN
    REFL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `24 = 8 * 3`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (3 * n - 3 * j) 3 = 3` SUBST1_TAC THENL
   [UNDISCH_TAC `3 * j + 3 <= 3 * n` THEN REWRITE_TAC[MIN] THEN ARITH_TAC;
    REFL_TAC]);;

(* Byte-to-coefficient bridge: 3 bytes of memory, mixed via bytes16 + bytes8
   + word_or (as the AVX2 scalar path does), equal val(EL j inlist). This is
   the semantic heart of the filter-rejection reasoning in the scalar body. *)
let BYTE_BRIDGE_3BYTES = prove
 (`forall (inlist:(24 word)list) (buf:int64) s j n.
     LENGTH inlist = n /\ j < n /\ 3 * j + 3 <= 3 * n /\
     read(memory :> bytes(buf, 3 * n)) s = num_of_wordlist inlist
     ==>
     val(word_or
          (word_zx(read(memory :> bytes16 (word_add buf (word (3*j)))) s):(32)word)
          (word_shl
            (word_zx(read(memory :> bytes8 (word_add buf (word(3*j + 2)))) s):(32)word)
            16):(32)word):num
     = val(EL j inlist)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`inlist:(24 word)list`; `buf:int64`; `s:x86state`; `j:num`; `n:num`]
    READ_3BYTES_EL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(3:num) = 2 + 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[bytes16; bytes8; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  ABBREV_TAC
    `a = read (bytes (word_add buf (word ((2 + 1) * j)),2)) (read memory s)` THEN
  ABBREV_TAC
    `b = read (bytes (word_add buf (word ((2 + 1) * j + 2)),1)) (read memory s)` THEN
  SUBGOAL_THEN
    `word_add (word_add buf (word((2+1)*j))) (word 2):int64 =
     word_add buf (word ((2+1)*j + 2))` SUBST_ALL_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPECL [`word_add buf (word ((2 + 1) * j)):int64`; `2`;
                 `read memory s:int64->(8)word`] READ_BYTES_BOUND) THEN
  MP_TAC(ISPECL [`word_add buf (word ((2 + 1) * j + 2)):int64`; `1`;
                 `read memory s:int64->(8)word`] READ_BYTES_BOUND) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`word_zx(word a:(16)word):(32)word`;
                 `word_shl(word_zx(word b:(8)word):(32)word) 16`]
          VAL_WORD_OR_DISJOINT) THEN
  ANTS_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_ZX_GEN; VAL_WORD;
              DIMINDEX_32; DIMINDEX_16; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `a MOD 65536 = a` SUBST1_TAC THENL
   [ASM_SIMP_TAC[MOD_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `b MOD 256 = b` SUBST1_TAC THENL
   [ASM_SIMP_TAC[MOD_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `a MOD 4294967296 = a` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `a < 65536` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `b MOD 4294967296 = b` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `b < 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(65536 * b) MOD 4294967296 = 65536 * b` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `b < 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* Two-state variant: the bytes16 and bytes8 reads can come from different
   states as long as both states have the same num_of_wordlist read at buf. *)
let BYTE_BRIDGE_3BYTES_2STATE = prove
 (`forall (inlist:(24 word)list) (buf:int64) (s1:x86state) (s2:x86state) j n.
     LENGTH inlist = n /\ j < n /\ 3 * j + 3 <= 3 * n /\
     read(memory :> bytes(buf, 3 * n)) s1 = num_of_wordlist inlist /\
     read(memory :> bytes(buf, 3 * n)) s2 = num_of_wordlist inlist
     ==>
     val(word_or
          (word_zx(read(memory :> bytes16 (word_add buf (word (3*j)))) s1):(32)word)
          (word_shl
            (word_zx(read(memory :> bytes8 (word_add buf (word(3*j + 2)))) s2):(32)word)
            16):(32)word):num
     = val(EL j inlist)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `read(memory :> bytes8 (word_add buf (word (3*j + 2)):int64)) s2 =
     read(memory :> bytes8 (word_add buf (word (3*j + 2)):int64)) s1`
    SUBST1_TAC THENL
   [REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read] THEN
    AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    SUBGOAL_THEN
      `forall (s:x86state).
         read (memory :> bytes (word_add buf (word (3 * j + 2)),1)) s =
         (read(memory :> bytes(buf, 3 * n)) s DIV 2 EXP (8 * (3 * j + 2))) MOD
         2 EXP (8 * 1)`
      (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
      REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
      SUBGOAL_THEN `MIN (3 * n - (3 * j + 2)) 1 = 1` SUBST1_TAC THENL
       [UNDISCH_TAC `3 * j + 3 <= 3 * n` THEN REWRITE_TAC[MIN] THEN ARITH_TAC;
        REFL_TAC];
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC BYTE_BRIDGE_3BYTES THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]]);;

(* Bridge from a bytes32 word-read equation to a bytes(_,4) num-read
   equation at the same state. Used in the ACCEPT branch to convert the
   MOV store's bytes32 equation at s48 into a bytes(_,4) equation that
   VSTEPS can then propagate unchanged through s49 (ADD) and s50 (JMP). *)

let BYTES32_TO_BYTES = prove
 (`forall (mem:(x86state,int64->byte)component) (s:x86state) (a:int64) (w:(32)word).
      read(mem :> bytes32 a) s = w
      ==> read(mem :> bytes(a,4)) s = val w`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  ABBREV_TAC
    `b = read (bytes (a,4))
            (read (mem:(x86state,int64->byte)component) s)` THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPECL [`a:int64`; `4`;
                 `(read (mem:(x86state,int64->byte)component) s):int64->(8)word`]
          READ_BYTES_BOUND) THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * 4 = 32`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP MOD_LT th]));;

(* ACCEPT-branch singleton bridge: given the memory equations and the exact
   form of r8val (as it appears after X86_VSTEPS through state s46) with
   val r8val < 8380417, derive both:
   - the pivot: val r8val = val(EL (8*N+i) inlist) MOD 2^23
   - the filter conclusion: REJ_SAMPLE(SUB_LIST(8*N+i, 1) inlist) = [word(val r8val):int32]

   This packages the pivot + filter into one implication so it can be applied
   via MP_TAC without adding the intermediate pivot to the main goal's asl
   (which would pollute downstream ASM_REWRITE_TAC rewrites). *)

let ACCEPT_REJ_SAMPLE_SINGLETON = prove
 (`forall (inlist:(24 word)list) (buf:int64) (s1:x86state) (s2:x86state)
    (r8val:int64) (N:num) (i:num).
     LENGTH inlist = 280 /\
     8 * N + i < 280 /\
     3 * (8 * N + i) + 3 <= 3 * 280 /\
     read(memory :> bytes(buf, 3 * 280)) s1 = num_of_wordlist inlist /\
     read(memory :> bytes(buf, 3 * 280)) s2 = num_of_wordlist inlist /\
     val(r8val:int64) < 8380417 /\
     r8val = word_zx(word_and
            (word_zx (word_zx
             (word_or
              (word_zx (word_zx (word_zx
                (read(memory :> bytes16 (word_add buf (word (3*(8*N+i))))) s1)
                :(32)word):(64)word):(32)word)
              (word_zx (word_zx
               (word_shl
                (word_zx (word_zx (word_zx
                  (read(memory :> bytes8 (word_add buf (word (3*(8*N+i) + 2)))) s2)
                  :(32)word):(64)word):(32)word) 16)
               :(64)word):(32)word)
             :(32)word):(64)word):(32)word)
            (word 8388607:(32)word):(32)word):int64
     ==>
     val r8val = val(EL (8*N+i) inlist) MOD 2 EXP 23 /\
     REJ_SAMPLE(SUB_LIST(8*N + i, 1) inlist) = [word(val r8val):int32]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(r8val:int64) = val(EL (8*N+i) (inlist:(24 word)list)) MOD 2 EXP 23`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN
      `forall (x:(32)word).
          word_and (word_zx (word_zx x:(64)word):(32)word)
                   (word 8388607:(32)word) =
          word_and x (word 8388607:(32)word)`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONV_TAC WORD_BLAST; ALL_TAC] THEN
    SUBGOAL_THEN
      `forall (x:(16)word).
          word_zx(word_zx(word_zx x:(32)word):(64)word):(32)word = word_zx x`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONV_TAC WORD_BLAST; ALL_TAC] THEN
    SUBGOAL_THEN
      `forall (x:(8)word).
          word_zx(word_zx(word_shl(word_zx(word_zx(word_zx x:(32)word):(64)word):(32)word) 16):(64)word):(32)word =
          word_shl(word_zx x:(32)word) 16`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONV_TAC WORD_BLAST; ALL_TAC] THEN
    SUBGOAL_THEN
      `forall (w:(32)word). word 8388607:(32)word = word(2 EXP 23 - 1)`
      (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
    SUBGOAL_THEN
      `forall (w:(32)word). val w MOD 2 EXP 23 MOD 18446744073709551616 = val w MOD 2 EXP 23`
      (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ARITH_RULE `forall x. x MOD 2 EXP 23 < 8388608`) THEN
      DISCH_THEN(MP_TAC o SPEC `val(w:(32)word)`) THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`inlist:(24 word)list`; `buf:int64`; `s1:x86state`;
                  `s2:x86state`; `8*N+i:num`; `280`] BYTE_BRIDGE_3BYTES_2STATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_1] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REJ_SAMPLE; MAP; FILTER] THEN
  SUBGOAL_THEN `val(word (val (EL (8*N+i) (inlist:(24 word)list)) MOD 2 EXP 23):int32) =
                val(r8val:int64)`
    SUBST1_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `val (EL (8*N+i) (inlist:(24 word)list)) MOD 2 EXP 23 MOD 2 EXP 32 =
                  val (EL (8*N+i) inlist) MOD 2 EXP 23`
      SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ARITH_RULE `forall x. x MOD 2 EXP 23 < 8388608`) THEN
      DISCH_THEN(MP_TAC o SPEC `val(EL (8*N+i) (inlist:(24 word)list))`) THEN
      ARITH_TAC;
      FIRST_X_ASSUM(fun th -> REWRITE_TAC[SYM th])];
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)

(* PIVOT_VAL_EQ: key pivot lemma for the REJECT branch of SCALAR_BODY_LEMMA.

   Derived from ACCEPT_REJ_SAMPLE_SINGLETON by dropping the `val r8val < 8380417`
   premise and returning only the first conjunct. Proving it as a top-level
   lemma (rather than deriving it inline) keeps SCALAR_BODY_LEMMA fast, since
   the inline derivation rewrites the full x86-state assumption set via
   VAL_WORD_ZX_GEN + NUM_REDUCE_CONV. *)

let stmt =
  let accept_concl = concl ACCEPT_REJ_SAMPLE_SINGLETON in
  let vars, body = strip_forall accept_concl in
  let prems, cncl = dest_imp body in
  let prem_list = conjuncts prems in
  (* Remove 'val r8val < 8380417' premise (index 5) *)
  let new_prems = list_mk_conj (List.filteri (fun n _ -> n <> 5) prem_list) in
  let new_concl = fst(dest_conj cncl) in
  list_mk_forall (vars, mk_imp(new_prems, new_concl));;

let PIVOT_VAL_EQ = prove(stmt,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN
    `forall (x:(32)word).
        word_and (word_zx (word_zx x:(64)word):(32)word)
                 (word 8388607:(32)word) =
        word_and x (word 8388607:(32)word)`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN
    `forall (x:(16)word).
        word_zx(word_zx(word_zx x:(32)word):(64)word):(32)word = word_zx x`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN
    `forall (x:(8)word).
        word_zx(word_zx(word_shl(word_zx(word_zx(word_zx x:(32)word):(64)word):(32)word) 16):(64)word):(32)word =
        word_shl(word_zx x:(32)word) 16`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN
    `forall (w:(32)word). word 8388607:(32)word = word(2 EXP 23 - 1)`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
  SUBGOAL_THEN
    `forall (w:(32)word). val w MOD 2 EXP 23 MOD 18446744073709551616 = val w MOD 2 EXP 23`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ARITH_RULE `forall x. x MOD 2 EXP 23 < 8388608`) THEN
    DISCH_THEN(MP_TAC o SPEC `val(w:(32)word)`) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`inlist:(24 word)list`; `buf:int64`; `s1:x86state`;
                `s2:x86state`; `8*N+i:num`; `280`] BYTE_BRIDGE_3BYTES_2STATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONV_TAC NUM_REDUCE_CONV);;

(* ========================================================================= *)
(* MEMORY_CONJUNCT_CLOSURE lemma.                                            *)
(* ========================================================================= *)

(* MEMORY_CONJUNCT_CLOSURE — standalone lemma for closing the memory conjunct
   in Case B (ACCEPT i+1=K, curlen+1<256).

   After X86_STEPS to s54 + ENSURES_FINAL_STATE_TAC + ASM_REWRITE, the memory
   subgoal reduces to:
     read (memory :> bytes (res, 4*(curlen+1))) s = num_of_wordlist (APPEND curlist [wa])
   with asms:
     - curlen < 256
     - LENGTH curlist = curlen
     - read (memory :> bytes (res, 4*curlen)) s = num_of_wordlist curlist
     - read (memory :> bytes (word_add res (word (4*curlen)), 4)) s = val wa

   This lemma is specialized to wa:int32 so it matches the list type directly.
   Using it inline: MATCH_MP_TAC MEMORY_CONJUNCT_CLOSURE THEN ASM_REWRITE_TAC[] *)

let MEMORY_CONJUNCT_CLOSURE = prove
 (`forall (res:int64) (s:x86state) (curlist:int32 list) (curlen:num) (wa:int32).
      curlen < 256 /\
      LENGTH curlist = curlen /\
      read (memory :> bytes (res, 4 * curlen)) s = num_of_wordlist curlist /\
      read (memory :> bytes (word_add res (word (4 * curlen)), 4)) s = val wa
      ==> read (memory :> bytes (res, 4 * (curlen + 1))) s =
          num_of_wordlist (APPEND curlist [wa])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `4 * (curlen + 1) = 4 * curlen + 4` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BYTES_EQ_NUM_OF_WORDLIST_APPEND o snd) THEN
  ASM_REWRITE_TAC[DIMINDEX_32; ARITH_RULE `8 * 4 * l = 32 * l`] THEN
  REWRITE_TAC[num_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[ADD_0]);;

(* ========================================================================= *)
(* Case B closure helpers (VAL_RCX_ADD3).                                    *)
(* ========================================================================= *)

(* Helper lemmas for Case B. *)

let VAL_RCX_ADD3 = prove
 (`forall N i:num. 24 * N + 3 * i <= 837
             ==> val(word_add (word_zx (word (24*N+3*i):int64):(32)word) (word 3:(32)word))
                 = 24 * N + 3 * i + 3`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `forall m. m <= 837 ==> m MOD 18446744073709551616 = m /\
                                 m MOD 4294967296 = m /\
                                 (m + 3) MOD 4294967296 = m + 3 /\
                                 (m + 3) MOD 18446744073709551616 = m + 3`
    MP_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `m <= 837` THEN ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `24 * N + 3 * i:num`)] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let VAL_RCX_ADD3_ZX = prove
 (`forall N i:num. 24 * N + 3 * i <= 837
             ==> val(word_zx(word_zx(word_add (word_zx (word (24*N+3*i):int64):(32)word) (word 3:(32)word)):(64)word):(32)word)
                 = 24 * N + 3 * i + 3`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[VAL_RCX_ADD3] THEN
  SUBGOAL_THEN `(24 * N + 3 * i + 3) MOD 18446744073709551616 = 24 * N + 3 * i + 3 /\
                (24 * N + 3 * i + 3) MOD 4294967296 = 24 * N + 3 * i + 3`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `24 * N + 3 * i <= 837` THEN ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* Track memory accesses in the same execution proof as the sampled values.
   The public input may determine which coefficients the routine accepts. *)
needs "x86/proofs/consttime.ml";;

(* Helper: discharge the memsafe postcondition
     exists e2. read events s = APPEND e2 e /\ memaccess_inbounds e2 R W
   after symbolic simulation, using accumulated events from the invariant.
   This is DISCHARGE_SAFETY_PROPERTY_TAC minus the f_events unification. *)
let DISCHARGE_MEMSAFE_TAC:tactic =
  SAFE_META_EXISTS_TAC allowed_vars_e THEN
  CONJ_TAC THENL [ EXISTS_E2_TAC allowed_vars_e; ALL_TAC ] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC;;

(* ========================================================================= *)
(* Main loop: up to 16 coefficients per iteration.                           *)
(* ========================================================================= *)

(* The eight 32-bit lanes of a vector *)
let LANES = new_definition
 `lanes (d:int256) : int32 list =
   [word_subword d (0,32); word_subword d (32,32);
    word_subword d (64,32); word_subword d (96,32);
    word_subword d (128,32); word_subword d (160,32);
    word_subword d (192,32); word_subword d (224,32)]`;;

let LENGTH_LANES = prove
 (`forall d. LENGTH(lanes d) = 8`,
  REWRITE_TAC[LANES; LENGTH; ARITH]);;

let NUM_OF_WORDLIST_LANES = prove
 (`forall d. num_of_wordlist(lanes d) = val d`,
  GEN_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM WORD_JOIN_SUBWORDS_256] THEN
  REWRITE_TAC[LANES; VAL_WORD_JOIN8; num_of_wordlist; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let LENGTH_FILTER_LANES = prove
 (`forall P d. LENGTH(FILTER P (lanes d)) <= 8`,
  MESON_TAC[LENGTH_FILTER; LENGTH_LANES]);;

let FILTER_ALL = prove
 (`forall P (l:A list). ALL P l ==> FILTER P l = l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL; FILTER]);;

(* The candidates in a 32-byte load. Only its lower 24 bytes are used. *)
let CANDIDATES_OF_LOAD =
  (CONV_RULE(DEPTH_CONV NUM_MULT_CONV) o REWRITE_RULE[MAP]) (prove
 (`forall (inlist:(24 word)list) buf (s:x86state) j q.
     LENGTH inlist = 280 /\ j <= 33 /\
     read (memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
     read (memory :> bytes256(word_add buf (word(24 * j)))) s = q
     ==> MAP (\x. word(val x MOD 2 EXP 23)) (SUB_LIST(8 * j,8) inlist) =
         MAP (\k. word_zx(word_subword q (24 * k,23):23 word):int32)
             [0;1;2;3;4;5;6;7]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(8 * j,8) (inlist:(24 word)list)) = 8`
  (fun th -> REWRITE_TAC[MATCH_MP MAP_REJ_COEFFS th]) THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `num_of_wordlist(SUB_LIST(8 * j,8) (inlist:(24 word)list)) =
    val(q:int256) MOD 2 EXP 192`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
    ASM_REWRITE_TAC[NUM_OF_WORDLIST_SUB_LIST; DIMINDEX_24;
                    READ_COMPONENT_COMPOSE; VAL_READ_BYTES256] THEN
    REWRITE_TAC[ARITH_RULE `24 * 8 * j = 8 * 24 * j`;
                ARITH_RULE `24 * 8 = 8 * 24`; ARITH_RULE `192 = 8 * 24`] THEN
    REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[MAP; CONS_11; GSYM VAL_EQ; VAL_WORD_ZX_GEN;
                VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_23; DIMINDEX_32] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MIN_CONV) THEN
    REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1]]));;

(* A 32-bit lane after VPERMQ, VPSHUFB and VPAND is a candidate of the load. *)
let CANDIDATE_OF_BYTES = prove
 ((rand o concl o (EXPAND_CASES_CONV THENC NUM_REDUCE_CONV))
  `forall j. j < 8 ==>
    forall q:int256.
     word_and
      (word_join
        (word_join (word 0:byte) (word_subword q (24*j+16,8):byte):int16)
        (word_join (word_subword q (24*j+8,8):byte)
                   (word_subword q (24*j,8):byte):int16):int32)
      (word 8388607) =
     word_zx(word_subword q (24*j,23):23 word)`,
  CONV_TAC WORD_BLAST);;

(* Turn an equation between d and the decoded form of a load q into equations
   between the lanes of d and the candidates of q. *)
let DECODED_LANES_RULE =
  CONV_RULE(TOP_DEPTH_CONV(REWR_CONV WORD_SUBWORD_AND ORELSEC
                           WORD_SIMPLE_SUBWORD_CONV) THENC
            DEPTH_CONV WORD_NUM_RED_CONV THENC
            REWRITE_CONV[CANDIDATE_OF_BYTES]) o
  REWRITE_RULE[LANES; CONS_11] o AP_TERM `lanes`;;

(* The result of VMOVMSKPS: the sign bits of the lanes. *)
let MOVEMASK = new_definition
 `movemask (c:int256) : byte =
   word(bitval(bit 31 (word_subword c (0,32):int32)) +
        2 * bitval(bit 31 (word_subword c (32,32):int32)) +
        4 * bitval(bit 31 (word_subword c (64,32):int32)) +
        8 * bitval(bit 31 (word_subword c (96,32):int32)) +
        16 * bitval(bit 31 (word_subword c (128,32):int32)) +
        32 * bitval(bit 31 (word_subword c (160,32):int32)) +
        64 * bitval(bit 31 (word_subword c (192,32):int32)) +
        128 * bitval(bit 31 (word_subword c (224,32):int32)))`;;

(* The result of VMOVMSKPS is 255 if and only if all sign bits are set. *)
let MOVEMASK_ALL = prove
 (`forall b0 b1 b2 b3 b4 b5 b6 b7.
     word(bitval b0 + 2 * bitval b1 + 4 * bitval b2 + 8 * bitval b3 +
          16 * bitval b4 + 32 * bitval b5 + 64 * bitval b6 +
          128 * bitval b7):byte = word 255 <=>
     b0 /\ b1 /\ b2 /\ b3 /\ b4 /\ b5 /\ b6 /\ b7`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC
   [`b0:bool`; `b1:bool`; `b2:bool`; `b3:bool`;
    `b4:bool`; `b5:bool`; `b6:bool`; `b7:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV));;

(* The zero flag after CMP r8d, 255. *)
let MOVEMASK_COMPARE = prove
 (`forall m:byte.
     val(word_sub (word_zx(word_zx(word_zx m:int32):int64):int32)
                  (word 255)) = 0 <=>
     m = word 255`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  CONV_TAC WORD_BLAST);;

(* The joint test of the 16 candidates in d0 and d1 *)
let MOVEMASK_JOINT = prove
 (`forall c0 c1 d0 d1.
     MAP (bit 31) (lanes c0) = MAP (\c. val c < 8380417) (lanes d0) /\
     MAP (bit 31) (lanes c1) = MAP (\c. val c < 8380417) (lanes d1)
     ==> (movemask(word_and c1 c0) = word 255 <=>
          ALL (\c. val c < 8380417) (lanes d0) /\
          ALL (\c. val c < 8380417) (lanes d1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LANES; MAP; CONS_11; ALL; MOVEMASK; MOVEMASK_ALL;
              WORD_SUBWORD_AND; BIT_WORD_AND; DIMINDEX_32; ARITH] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

let VAL_WORD_BITVALS = prove
 (`forall b0 b1 b2 b3 b4 b5 b6 b7.
     val(word(bitval b0 + 2 * bitval b1 + 4 * bitval b2 + 8 * bitval b3 +
              16 * bitval b4 + 32 * bitval b5 + 64 * bitval b6 +
              128 * bitval b7):byte) =
     bitval b0 + 2 * bitval b1 + 4 * bitval b2 + 8 * bitval b3 +
     16 * bitval b4 + 32 * bitval b5 + 64 * bitval b6 + 128 * bitval b7`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[bitval] THEN ARITH_TAC);;

(* The compaction of the valid ones among the candidates in d. The sign bits
   of c tell which are valid, and te is the table entry for them. *)
let COMPACT_LANES = prove
 (`forall (c:int256) (d:int256) (te:int64).
     MAP (bit 31) (lanes c) = MAP (\c. val c < 8380417) (lanes d) /\
     ALL (\c. val c < 8388608) (lanes d) /\
     val te = (num_of_wordlist mldsa_rej_uniform_table DIV
               2 EXP (64 * val(movemask c))) MOD 2 EXP 64
     ==> word_popcount(movemask c) =
         LENGTH(FILTER (\c. val c < 8380417) (lanes d)) /\
         val(word_join
              (word_join
                (word_join (word_subword d (32 * val(word_subword te (56,3):3 word),32):int32)
                           (word_subword d (32 * val(word_subword te (48,3):3 word),32):int32):int64)
                (word_join (word_subword d (32 * val(word_subword te (40,3):3 word),32):int32)
                           (word_subword d (32 * val(word_subword te (32,3):3 word),32):int32):int64):int128)
              (word_join
                (word_join (word_subword d (32 * val(word_subword te (24,3):3 word),32):int32)
                           (word_subword d (32 * val(word_subword te (16,3):3 word),32):int32):int64)
                (word_join (word_subword d (32 * val(word_subword te (8,3):3 word),32):int32)
                           (word_subword d (32 * val(word_subword te (0,3):3 word),32):int32):int64):int128):int256)
         MOD 2 EXP (32 * LENGTH(FILTER (\c. val c < 8380417) (lanes d))) =
         num_of_wordlist(FILTER (\c. val c < 8380417) (lanes d))`,
  let lanes_of_d =
   [`word_subword (d:int256) (0,32):int32`;
    `word_subword (d:int256) (32,32):int32`;
    `word_subword (d:int256) (64,32):int32`;
    `word_subword (d:int256) (96,32):int32`;
    `word_subword (d:int256) (128,32):int32`;
    `word_subword (d:int256) (160,32):int32`;
    `word_subword (d:int256) (192,32):int32`;
    `word_subword (d:int256) (224,32):int32`] in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LANES; MAP; CONS_11; ALL; MOVEMASK] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[VAL_WORD_BITVALS] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL lanes_of_d POPCNT_EQ_LENGTH_FILTER) THEN
    ASM_SIMP_TAC[VPSUBD_SIGN_BIT_BOUNDED];
    MP_TAC(ISPECL lanes_of_d FILTER_LENGTH_8) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MLDSA_VPERMD_BRIDGE THEN ASM_REWRITE_TAC[]]);;

(* A 32-byte store appends the list l2 to the output if l2 is stored in the
   lower lanes of the vector. *)
let BYTES_EQ_APPEND_VECTOR = prove
 (`forall (s:x86state) a l1 l2 (d:int256).
     read (memory :> bytes(a,4 * LENGTH l1)) s =
     num_of_wordlist(l1:int32 list) /\
     read (memory :> bytes256(word_add a (word(4 * LENGTH l1)))) s = d /\
     val d MOD 2 EXP (32 * LENGTH l2) = num_of_wordlist(l2:int32 list) /\
     LENGTH l2 <= 8
     ==> read (memory :> bytes(a,4 * LENGTH(APPEND l1 l2))) s =
         num_of_wordlist(APPEND l1 l2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LENGTH_APPEND; LEFT_ADD_DISTRIB] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    BYTES_EQ_NUM_OF_WORDLIST_APPEND o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VPERMD_MEMORY_BRIDGE THEN EXISTS_TAC `val(d:int256)` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "d" THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; VAL_READ_BYTES256]);;

(* A 32-byte store of candidates that are all valid *)
let BYTES_EQ_APPEND_LANES = prove
 (`forall (s:x86state) a l (d:int256).
     read (memory :> bytes(a,4 * LENGTH l)) s =
     num_of_wordlist(l:int32 list) /\
     read (memory :> bytes256(word_add a (word(4 * LENGTH l)))) s = d
     ==> read (memory :> bytes(a,4 * LENGTH(APPEND l (lanes d)))) s =
         num_of_wordlist(APPEND l (lanes d))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BYTES_EQ_APPEND_VECTOR THEN
  EXISTS_TAC `d:int256` THEN
  ASM_REWRITE_TAC[LENGTH_LANES; NUM_OF_WORDLIST_LANES; LE_REFL] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `d:int256` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let LENGTH_REJ_SAMPLE_LE = prove
 (`forall l. LENGTH(REJ_SAMPLE l) <= LENGTH l`,
  GEN_TAC THEN REWRITE_TAC[REJ_SAMPLE] THEN
  W(MP_TAC o PART_MATCH lhand LENGTH_FILTER o lhand o snd) THEN
  REWRITE_TAC[LENGTH_MAP]);;

(* 32-bit addition of the counters *)
let WORD_ADD_COUNTERS = prove
 (`forall a b. a + b < 2 EXP 32
         ==> word_zx(word_add (word_zx(word a:int64):int32)
                              (word_zx(word b:int64):int32)):int64 =
             word(a + b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD;
              DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `a < 2 EXP 32 /\ b < 2 EXP 32 /\ a < 2 EXP 64 /\
                b < 2 EXP 64 /\ a + b < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ASM_SIMP_TAC[MOD_LT]]);;

(* The counter pos and the loop condition at the end of iteration i *)
let LOOP_COUNTERS = prove
 (`forall i. i < 16
       ==> word_zx(word_add (word_zx(word(48 * i):int64):int32)
                            (word 48)):int64 = word(48 * (i + 1)) /\
           (&(val(word_zx(word(48 * (i + 1)):int64):int32)):int - &768 =
            &(val(word_sub (word_zx(word(48 * (i + 1)):int64):int32)
                           (word 768))) <=>
            ~(i + 1 < 16))`,
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC INT_RED_CONV)) THEN
  REWRITE_TAC[]);;

let WORD_ZX_BYTE_64 = prove
 (`forall m:byte. word_zx(word_zx m:int32):int64 = word(val m)`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [word_zx] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; ARITH]);;

let VAL_BYTE_BOUND = prove
 (`forall m:byte. val m < 256`,
  GEN_TAC THEN MP_TAC(ISPEC `m:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8; ARITH]);;

let VAL_WORD_BYTE_64 = prove
 (`forall m:byte. val(word(val m):int64) = val m`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN
  MP_TAC(ISPEC `m:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_64] THEN ARITH_TAC);;

(* The result of POPCNT for the mask m *)
let WORD_POPCOUNT_BYTE_64 = prove
 (`forall m:byte. word_zx(word(word_popcount(word_zx(word(val m):int64):int32))
                    :int32):int64 =
            word(word_popcount m)`,
  GEN_TAC THEN
  SUBGOAL_THEN `word_zx(word(val(m:byte)):int64):int32 = word_zx m`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM word_zx] THEN CONV_TAC WORD_BLAST;
    SIMP_TAC[WORD_POPCOUNT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]] THEN
  GEN_REWRITE_TAC LAND_CONV [word_zx] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VAL_WORD_EQ THEN
  MP_TAC(ISPEC `m:byte` WORD_POPCOUNT_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

(* One use of the macro append_valid, starting with step n: append the valid
   ones among the candidates in d to the output l, and call the result l'. *)
let APPEND_VALID_TAC (ymm,c,d) (l,len) (l',len') n =
  let state k = mk_var("s"^string_of_int k,`:x86state`) in
  let inst k = vsubst
   [c,`c:int256`; d,`d:int256`; l,`l:int32 list`; len,`len:num`;
    l',`l':int32 list`; len',`len':num`; state k,`s:x86state`;
    ymm,`ymm:(x86state,int256)component`] in
  let STEP_TAC ks = X86_STEPS_TAC MLDSA_REJ_UNIFORM_EXEC ks in
  (* The mask, its population count and its table entry te *)
  STEP_TAC [n] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM MOVEMASK; WORD_ZX_BYTE_64]) THEN
  MAP_EVERY (ASSUME_TAC o ISPEC (inst n `movemask c`))
   [VAL_WORD_BYTE_64; VAL_BYTE_BOUND] THEN
  ABBREV_TAC
   (inst n `te = read (memory :> bytes64
                        (word_add table (word(8 * val(movemask c))))) s`) THEN
  MP_TAC(ISPECL [c; d; `te:int64`] COMPACT_LANES) THEN
  MP_TAC(ISPECL [`table:int64`; state n; inst n `val(movemask c)`]
    TABLE_ENTRY_FROM_MEMORY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> STEP_TAC [n+1] THEN
              RULE_ASSUM_TAC(REWRITE_RULE[WORD_POPCOUNT_BYTE_64; th]))
   ASSUME_TAC) THEN
  (* The permuted vector r and the store *)
  STEP_TAC ((n+2)--(n+4)) THEN
  ABBREV_TAC (inst (n+4) `r:int256 = read ymm (s:x86state)`) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    CONV_RULE(RAND_CONV(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `r:int256`)) THEN
  STEP_TAC [n+5] THEN
  MP_TAC(ISPECL [state(n+5); `res:int64`; l;
                 inst n `FILTER (\c. val c < 8380417) (lanes d)`; `r:int256`]
    BYTES_EQ_APPEND_VECTOR) THEN
  ASM_REWRITE_TAC[LENGTH_FILTER_LANES] THEN
  ABBREV_TAC
   (inst n `l' = APPEND l (FILTER (\c. val c < 8380417) (lanes d))`) THEN
  SUBGOAL_THEN
   (inst n `len + LENGTH(FILTER (\c. val c < 8380417) (lanes d)) =
            LENGTH(l':int32 list) /\
            LENGTH(l':int32 list) <= len + 8`)
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC (fst(dest_var l')) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LE_ADD_LCANCEL; LENGTH_FILTER_LANES];
    ALL_TAC] THEN
  ABBREV_TAC (inst n `len' = LENGTH(l':int32 list)`) THEN
  DISCH_TAC THEN VAL_INT64_TAC len' THEN
  (* The addition to the counter *)
  MP_TAC(SPECL [len; inst n `LENGTH(FILTER (\c. val c < 8380417) (lanes d))`]
    WORD_ADD_COUNTERS) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [SIMPLE_ARITH_TAC; DISCH_TAC] THEN
  STEP_TAC [n+6] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    intersect (frees(concl th)) [`te:int64`; `r:int256`] <> [] ||
    is_eq(concl th) &&
    rand(concl th) = inst n `num_of_wordlist(l:int32 list)`)));;

(* The end of the loop body, starting with step n *)
let LOOP_END_TAC n =
  X86_STEPS_TAC MLDSA_REJ_UNIFORM_EXEC (n--(n+1)) THEN
  MP_TAC(SPEC `i:num` LOOP_COUNTERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[]; DISCHARGE_MEMSAFE_ASM_TAC];;

(* One iteration of the main loop *)
let LOOP_BODY_LEMMA_MEMSAFE = prove
 (`forall res buf table (inlist:(24 word)list) (e:(uarch_event)list) pc
   stackpointer i.
   LENGTH inlist = 280 /\
   nonoverlapping (word pc, 324) (res, 1024) /\
   nonoverlapping (res, 1024) (buf, 840) /\
   nonoverlapping (res, 1024) (table, 2048) /\
   i < 16
   ==> ensures x86
        (\s. bytes_loaded s (word pc) (BUTLAST mldsa_rej_uniform_tmc) /\
             read RIP s = word(pc + 104) /\
             read RSP s = stackpointer /\
             read (memory :> bytes (buf,840)) s = num_of_wordlist inlist /\
             read (memory :> bytes (table,2048)) s =
               num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
             read RDI s = res /\ read RSI s = buf /\ read RDX s = table /\
             read YMM0 s =
               word 115366376096492355175489748997433888275274855593258845241081954797768348401920 /\
             read YMM1 s =
               word 226156397384342666605459106258636701594091082888230722833791023177481060351 /\
             read YMM2 s =
               word 225935595421087293402315996791205668696012104344015382954355885915737415681 /\
             (let outlist = REJ_SAMPLE(SUB_LIST(0,16 * i) inlist) in
              let outlen = LENGTH outlist in
              read RAX s = word outlen /\
              read RCX s = word(48 * i) /\
              read (memory :> bytes(res,4 * outlen)) s =
                num_of_wordlist outlist) /\
             (exists e_acc.
                read events s = APPEND e_acc e /\
                memaccess_inbounds e_acc
                  [buf,840; table,2048] [res,1024]))
        (\s. bytes_loaded s (word pc) (BUTLAST mldsa_rej_uniform_tmc) /\
             read RIP s = word(if i + 1 < 16 then pc + 104 else pc + 259) /\
             read RSP s = stackpointer /\
             read (memory :> bytes (buf,840)) s = num_of_wordlist inlist /\
             read (memory :> bytes (table,2048)) s =
               num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
             read RDI s = res /\ read RSI s = buf /\ read RDX s = table /\
             read YMM0 s =
               word 115366376096492355175489748997433888275274855593258845241081954797768348401920 /\
             read YMM1 s =
               word 226156397384342666605459106258636701594091082888230722833791023177481060351 /\
             read YMM2 s =
               word 225935595421087293402315996791205668696012104344015382954355885915737415681 /\
             (let outlist = REJ_SAMPLE(SUB_LIST(0,16 * (i + 1)) inlist) in
              let outlen = LENGTH outlist in
              read RAX s = word outlen /\
              read RCX s = word(48 * (i + 1)) /\
              read (memory :> bytes(res,4 * outlen)) s =
                num_of_wordlist outlist) /\
             (exists e_acc.
                read events s = APPEND e_acc e /\
                memaccess_inbounds e_acc
                  [buf,840; table,2048] [res,1024]))
        (MAYCHANGE [RIP; RAX; RCX; R8; R9; R10] ,,
         MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4;
                    ZMM5; ZMM6; ZMM7; ZMM8; ZMM9; ZMM10; ZMM11;
                    ZMM12; ZMM13; ZMM14; ZMM15] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(res,1024)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN
  ABBREV_TAC `curlist = REJ_SAMPLE(SUB_LIST(0,16 * i) inlist)` THEN
  ABBREV_TAC `curlen = LENGTH(curlist:int32 list)` THEN
  SUBGOAL_THEN `curlen <= 16 * i` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["curlen"; "curlist"] THEN
    W(MP_TAC o PART_MATCH lhand LENGTH_REJ_SAMPLE_LE o lhand o snd) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(RATOR_CONV(LAND_CONV(TOP_DEPTH_CONV let_CONV))) THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  MAP_EVERY VAL_INT64_TAC [`48 * i`; `curlen:num`] THEN

  (* Load and decode 16 candidates into d0 and d1 *)
  MAP_EVERY ABBREV_TAC
   [`q0 = read (memory :> bytes256(word_add buf (word(1 * 48 * i)))) s0`;
    `q1 = read (memory :> bytes256(word_add buf (word(1 * 48 * i + 24)))) s0`]
  THEN
  MP_TAC(ISPECL [`inlist:(24 word)list`; `buf:int64`; `s0:x86state`;
                 `2 * i`; `q0:int256`] CANDIDATES_OF_LOAD) THEN
  MP_TAC(ISPECL [`inlist:(24 word)list`; `buf:int64`; `s0:x86state`;
                 `2 * i + 1`; `q1:int256`] CANDIDATES_OF_LOAD) THEN
  ASM_REWRITE_TAC[ARITH_RULE `24 * (2 * i + 1) = 1 * 48 * i + 24`;
                  ARITH_RULE `24 * 2 * i = 1 * 48 * i`;
                  ARITH_RULE `8 * (2 * i + 1) = 16 * i + 8`;
                  ARITH_RULE `8 * 2 * i = 16 * i`] THEN
  REPEAT(ANTS_TAC THENL [SIMPLE_ARITH_TAC; DISCH_TAC]) THEN
  X86_STEPS_TAC MLDSA_REJ_UNIFORM_EXEC (1--7) THEN
  MAP_EVERY ABBREV_TAC
   [`d0:int256 = read YMM3 s7`; `d1:int256 = read YMM4 s7`] THEN
  MAP_EVERY (fun d ->
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o DECODED_LANES_RULE o
      check (fun th -> is_eq(concl th) && lhs(concl th) = d)))
   [`d0:int256`; `d1:int256`] THEN
  SUBGOAL_THEN
   `REJ_SAMPLE(SUB_LIST(0,16 * (i + 1)) inlist) =
    APPEND (APPEND curlist (FILTER (\c. val c < 8380417) (lanes d0)))
           (FILTER (\c. val c < 8380417) (lanes d1)) /\
    ALL (\c. val c < 8388608) (lanes d0) /\
    ALL (\c. val c < 8388608) (lanes d1)`
  (CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) STRIP_ASSUME_TAC) THENL
   [REWRITE_TAC[ARITH_RULE `16 * (i + 1) = (16 * i + 8) + 8`;
                SUB_LIST_SPLIT; REJ_SAMPLE_APPEND; ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[REJ_SAMPLE; LANES; ALL; VAL_WORD_ZX_23];
    DISCARD_MATCHING_ASSUMPTIONS
     [`word_subword (d:int256) (k,32):int32 = x`;
      `MAP f l = (m:int32 list)`]] THEN

  (* Compare them with Q: the sign bits of c0 and c1 tell which are valid *)
  X86_STEPS_TAC MLDSA_REJ_UNIFORM_EXEC (8--9) THEN
  SUBGOAL_THEN
   `MAP (bit 31) (lanes (read YMM5 s9)) =
    MAP (\c. val c < 8380417) (lanes d0) /\
    MAP (bit 31) (lanes (read YMM6 s9)) =
    MAP (\c. val c < 8380417) (lanes d1)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LANES; ALL]) THEN
    ASM_REWRITE_TAC[LANES; MAP; CONS_11] THEN
    CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
    ASM_SIMP_TAC[VPSUBD_SIGN_BIT_BOUNDED];
    MAP_EVERY ABBREV_TAC
     [`c0:int256 = read YMM5 s9`; `c1:int256 = read YMM6 s9`] THEN
    DISCARD_MATCHING_ASSUMPTIONS
     [`(c:int256) = word_join (x:int128) (y:int128)`]] THEN

  (* The joint test *)
  X86_STEPS_TAC MLDSA_REJ_UNIFORM_EXEC (10--11) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM MOVEMASK]) THEN
  X86_STEPS_TAC MLDSA_REJ_UNIFORM_EXEC (12--13) THEN
  FIRST_X_ASSUM(MP_TAC o check (can
   (term_match [] `read RIP s = (if b then x else y)`) o concl)) THEN
  REWRITE_TAC[MOVEMASK_COMPARE] THEN
  MP_TAC(ISPECL [`c0:int256`; `c1:int256`; `d0:int256`; `d1:int256`]
    MOVEMASK_JOINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `ALL (\c. val c < 8380417) (lanes d0) /\
                 ALL (\c. val c < 8380417) (lanes d1)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL

   [(* Fast path: all candidates are valid *)
    FIRST_X_ASSUM(CONJUNCTS_THEN
     (fun th -> REWRITE_TAC[MATCH_MP FILTER_ALL th]) o
      check (is_conj o concl)) THEN
    ABBREV_TAC `l2 = APPEND (APPEND curlist (lanes d0)) (lanes d1)` THEN
    SUBGOAL_THEN `LENGTH(l2:int32 list) = curlen + 16` ASSUME_TAC THENL
     [EXPAND_TAC "l2" THEN ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_LANES] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    X86_STEPS_TAC MLDSA_REJ_UNIFORM_EXEC (14--17) THEN
    MP_TAC(ISPECL [`s17:x86state`; `res:int64`; `curlist:int32 list`;
                   `d0:int256`] BYTES_EQ_APPEND_LANES) THEN
    MP_TAC(ISPECL [`s17:x86state`; `res:int64`; `APPEND curlist (lanes d0)`;
                   `d1:int256`] BYTES_EQ_APPEND_LANES) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_LANES] THEN
    ASM_REWRITE_TAC[ARITH_RULE `4 * (n + 8) = 4 * n + 32`] THEN
    DISCH_THEN(fun th -> DISCH_THEN(ASSUME_TAC o
      REWRITE_RULE[ARITH_RULE `(4 * n + 32) + 32 = 4 * (n + 16)`] o
      MATCH_MP th)) THEN
    MP_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
            (SPECL [`curlen:num`; `16`] WORD_ADD_COUNTERS)) THEN
    ANTS_TAC THENL [SIMPLE_ARITH_TAC; DISCH_TAC] THEN
    LOOP_END_TAC 18;

    (* Some candidate is not valid: compact both groups *)
    APPEND_VALID_TAC (`YMM3`,`c0:int256`,`d0:int256`)
      (`curlist:int32 list`,`curlen:num`) (`l1:int32 list`,`len1:num`) 14 THEN
    APPEND_VALID_TAC (`YMM4`,`c1:int256`,`d1:int256`)
      (`l1:int32 list`,`len1:num`) (`l2:int32 list`,`len2:num`) 21 THEN
    LOOP_END_TAC 28]);;

(* ========================================================================= *)
(* Scalar loop.                                                              *)
(* ========================================================================= *)

let SCALAR_BODY_LEMMA_MEMSAFE = prove
 (`forall res buf table (inlist:(24 word)list) e pc stackpointer N K i.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, 324) (res, 1024) /\
    nonoverlapping (word pc, 324) (buf, 840) /\
    nonoverlapping (word pc, 324) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048) /\
    24 * N <= 832 /\
    LENGTH(REJ_SAMPLE(SUB_LIST(0, 8 * N) inlist)) <= 256 /\
    i < K /\ ~(i = K) /\ 0 < K /\
    (forall j. j < K
         ==> LENGTH(REJ_SAMPLE(SUB_LIST(0, 8*N + j) inlist)) < 256 /\
             24 * N + 3 * j <= 837) /\
    (256 <= LENGTH(REJ_SAMPLE(SUB_LIST(0, 8*N + K) inlist)) \/
     837 < 24 * N + 3 * K)
    ==>
    ensures x86
     (\s. bytes_loaded s (word pc) (BUTLAST mldsa_rej_uniform_tmc) /\
          read RIP s = word(pc + 259) /\
          read RSP s = stackpointer /\
          read (memory :> bytes (buf,840)) s = num_of_wordlist inlist /\
          read (memory :> bytes (table,2048)) s =
            num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
          read RDI s = res /\ read RSI s = buf /\ read RDX s = table /\
          read YMM0 s =
            word 115366376096492355175489748997433888275274855593258845241081954797768348401920 /\
          read YMM1 s =
            word 226156397384342666605459106258636701594091082888230722833791023177481060351 /\
          read YMM2 s =
            word 225935595421087293402315996791205668696012104344015382954355885915737415681 /\
          (let outlist_i = REJ_SAMPLE(SUB_LIST(0, 8 * N + i) (inlist:(24 word)list)) in
           let outlen_i = LENGTH outlist_i in
           read RAX s = word outlen_i /\
           read RCX s = word(24 * N + 3 * i) /\
           read(memory :> bytes(res, 4 * outlen_i)) s = num_of_wordlist outlist_i) /\
          (exists e_acc. read events s = APPEND e_acc e /\
                         memaccess_inbounds e_acc
                           [buf,840; table,2048]
                           [res,1024]))
     (\s. bytes_loaded s (word pc) (BUTLAST mldsa_rej_uniform_tmc) /\
          read RIP s = word (if i + 1 < K then pc + 259 else pc + 320) /\
          read RSP s = stackpointer /\
          read (memory :> bytes (buf,840)) s = num_of_wordlist inlist /\
          read (memory :> bytes (table,2048)) s =
            num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
          read RDI s = res /\ read RSI s = buf /\ read RDX s = table /\
          read YMM0 s =
            word 115366376096492355175489748997433888275274855593258845241081954797768348401920 /\
          read YMM1 s =
            word 226156397384342666605459106258636701594091082888230722833791023177481060351 /\
          read YMM2 s =
            word 225935595421087293402315996791205668696012104344015382954355885915737415681 /\
          (let outlist_j = REJ_SAMPLE(SUB_LIST(0, 8 * N + (i+1)) (inlist:(24 word)list)) in
           let outlen_j = LENGTH outlist_j in
           read RAX s = word outlen_j /\
           read RCX s = word(24 * N + 3 * (i+1)) /\
           read(memory :> bytes(res, 4 * outlen_j)) s = num_of_wordlist outlist_j) /\
          (exists e_acc. read events s = APPEND e_acc e /\
                         memaccess_inbounds e_acc
                           [buf,840; table,2048]
                           [res,1024]))
     (MAYCHANGE [RIP; RAX; RCX; R8; R9; R10] ,,
      MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4;
                 ZMM5; ZMM6; ZMM7; ZMM8; ZMM9; ZMM10; ZMM11;
                 ZMM12; ZMM13; ZMM14; ZMM15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(res,1024)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  (* Split the precondition conjunction: strip all conjuncts EXCEPT the final
     disjunction (which we keep as a single assumption for late use). *)
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))))))) THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i:num < K`) o
    check (is_forall o concl)) THEN STRIP_TAC THEN
  ABBREV_TAC `curlist = REJ_SAMPLE(SUB_LIST(0, 8 * N + i) (inlist:(24 word)list))` THEN
  ABBREV_TAC `curlen = LENGTH(curlist:int32 list)` THEN
  SUBGOAL_THEN `curlen < 256` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["curlen"; "curlist"] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC(RATOR_CONV(LAND_CONV(TOP_DEPTH_CONV let_CONV))) THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [36;37] THEN
  SUBGOAL_THEN `read RIP s37 = word(pc + 266):int64`
    (fun th -> TRY(FIRST_X_ASSUM(K ALL_TAC o check (fun th' ->
       let c = concl th' in is_eq c && can (find_term is_cond) c &&
       can (find_term ((=) `s37:x86state`)) c &&
       can (find_term ((=) `RIP`)) c))) THEN ASSUME_TAC th) THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      can (find_term ((=) `RIP`)) (concl th) && is_eq(concl th) &&
      can (find_term is_cond) (concl th))) THEN
    MATCH_MP_TAC(TAUT `~p ==> (if p then (a:int64) else b) = b`) THEN
    REWRITE_TAC[NOT_CLAUSES; DE_MORGAN_THM;
                VAL_WORD_ZX_GEN; VAL_WORD_SUB_CASES; VAL_WORD;
                DIMINDEX_32; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_EQ_SUB_RADD; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
    UNDISCH_TAC `curlen < 256` THEN ARITH_TAC; ALL_TAC] THEN
  X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [38;39] THEN
  SUBGOAL_THEN `read RIP s39 = word(pc + 274):int64`
    (fun th -> TRY(FIRST_X_ASSUM(K ALL_TAC o check (fun th' ->
       let c = concl th' in is_eq c && can (find_term is_cond) c &&
       can (find_term ((=) `s39:x86state`)) c &&
       can (find_term ((=) `RIP`)) c))) THEN ASSUME_TAC th) THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      can (find_term ((=) `RIP`)) (concl th) && is_eq(concl th) &&
      can (find_term is_cond) (concl th))) THEN
    MATCH_MP_TAC(TAUT `~p ==> (if p then (a:int64) else b) = b`) THEN
    REWRITE_TAC[NOT_CLAUSES; DE_MORGAN_THM;
                VAL_WORD_ZX_GEN; VAL_WORD_SUB_CASES; VAL_WORD;
                DIMINDEX_32; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_EQ_SUB_RADD; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
    UNDISCH_TAC `24 * N + 3 * i <= 837` THEN ARITH_TAC; ALL_TAC] THEN
  X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC (40--46) THEN
  ABBREV_TAC `r8val:int64 = read R8 s46` THEN
  ASM_CASES_TAC `val(r8val:int64) < 8380417` THENL
   [(* ACCEPT branch: val(r8val) < 8380417, so JAE not taken; store + ADD + JMP *)
    X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [47] THEN
    SUBGOAL_THEN `read RIP s47 = word(pc + 311):int64` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && can (find_term ((=) `read RIP s47`)) (concl th) &&
        can (find_term is_cond) (concl th))) THEN
      MATCH_MP_TAC(MESON[] `~p ==> (q = (if p then (a:int64) else b) ==> q = b)`) THEN
      (fun (asl, g) ->
         let t32 = `:(32)word` in
         let rec find_wa t =
           if is_comb t then
             let f, a = dest_comb t in
             if is_comb f && is_const (fst(dest_comb f)) &&
                fst(dest_const(fst(dest_comb f))) = "word_and" &&
                type_of t = t32 && is_comb a && is_const(fst(dest_comb a)) &&
                fst(dest_const(fst(dest_comb a))) = "word" &&
                (try dest_small_numeral(snd(dest_comb a)) = 8388607 with _ -> false)
             then Some t
             else match find_wa f with Some r -> Some r | None -> find_wa a
           else None in
         match find_wa g with
         | Some t ->
           ABBREV_TAC (mk_eq(mk_var("zval", t32), t)) (asl, g)
         | None -> failwith "zval abbrev: no match") THEN
      REWRITE_TAC[INT_VAL_WORD_SUB_CASES; VAL_WORD_ZX_GEN; VAL_WORD;
                  DIMINDEX_32; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `val(zval:(32)word) < 4294967296` ASSUME_TAC THENL
       [MP_TAC(ISPEC `zval:(32)word` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `val(zval:(32)word) MOD 18446744073709551616 MOD 4294967296 = val zval`
        SUBST1_TAC THENL
       [ASM_SIMP_TAC[MOD_LT;
          ARITH_RULE `x < 4294967296 ==> x < 18446744073709551616`]; ALL_TAC] THEN
      SUBGOAL_THEN `r8val:int64 = word_zx(zval:(32)word)` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          let c = concl th in
          is_eq c && fst(dest_eq c) = `r8val:int64`)) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          let c = concl th in
          is_eq c && snd(dest_eq c) = `zval:(32)word`)) THEN
        DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `val(r8val:int64) = val(zval:(32)word)` ASSUME_TAC THENL
       [UNDISCH_TAC `r8val:int64 = word_zx(zval:(32)word)` THEN
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
        REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC; ALL_TAC] THEN
      COND_CASES_TAC THENL
       [UNDISCH_TAC `&8380417:int <= &(val(zval:(32)word))` THEN
        UNDISCH_TAC `val(r8val:int64) = val(zval:(32)word)` THEN
        UNDISCH_TAC `val(r8val:int64) < 8380417` THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_LT;
                    GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
        INT_ARITH_TAC]; ALL_TAC] THEN
    DISCARD_MATCHING_ASSUMPTIONS [`read RIP s47 = (if p then (a:int64) else b)`] THEN
    (* MEMSAFE: keep events for DISCHARGE_MEMSAFE *) ALL_TAC THEN
    X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [48] THEN
    (* Convert the MOV store's bytes32 equation at s48 into a bytes(_,4)
       equation, which VSTEPS can propagate through s49 (ADD) and s50 (JMP). *)
    SUBGOAL_THEN
      `read(memory :> bytes(word_add res (word(4 * val(word curlen:int64))),4))
             s48 = val(r8val:int64)`
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP BYTES32_TO_BYTES o check (fun th ->
        let c = concl th in is_eq c &&
        can (find_term ((=) `bytes32`)) c &&
        can (find_term ((=) `s48:x86state`)) c)) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        let c = concl th in is_eq c &&
        can (find_term ((=) `r8val:int64`)) c &&
        fst(dest_eq c) = `r8val:int64`)) THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[th; VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64]) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      W(fun (_, g) ->
         let t32 = `:(32)word` in
         let rec find_wa t =
           if is_comb t then
             let f, a = dest_comb t in
             if is_comb f && is_const (fst(dest_comb f)) &&
                fst(dest_const(fst(dest_comb f))) = "word_and" &&
                type_of t = t32 && is_comb a && is_const(fst(dest_comb a)) &&
                fst(dest_const(fst(dest_comb a))) = "word" &&
                (try dest_small_numeral(snd(dest_comb a)) = 8388607
                 with _ -> false)
             then Some t
             else match find_wa f with Some r -> Some r | None -> find_wa a
           else None in
         match find_wa g with
         | Some t ->
           MP_TAC(ISPEC t VAL_BOUND) THEN
           REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV
         | None -> failwith "VAL_BOUND search") THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[MOD_LT;
        ARITH_RULE `x < 4294967296 ==> x < 18446744073709551616`];
      ALL_TAC] THEN
    X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [49;50] THEN
    SUBGOAL_THEN
      `REJ_SAMPLE(SUB_LIST(0, 8*N + i + 1) (inlist:(24 word)list)) =
       APPEND curlist (REJ_SAMPLE(SUB_LIST(8*N + i, 1) inlist))`
      ASSUME_TAC THENL
     [SUBGOAL_THEN `8 * N + i + 1 = (8 * N + i) + 1` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`inlist:(24 word)list`; `8 * N + i`; `1:num`; `0:num`]
        SUB_LIST_SPLIT) THEN
      REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[REJ_SAMPLE_APPEND] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `8 * N + i < 280` ASSUME_TAC THENL
     [UNDISCH_TAC `24 * N + 3 * i <= 837` THEN ARITH_TAC; ALL_TAC] THEN
    (* ACCEPT byte-bridge: apply ACCEPT_REJ_SAMPLE_SINGLETON with the precise
       hypotheses, gathered via narrow FIRST_X_ASSUM picks, to avoid the slow
       ASM_REWRITE_TAC across the 280+ assumption list. *)
    SUBGOAL_THEN
      `REJ_SAMPLE(SUB_LIST(8*N + i, 1) (inlist:(24 word)list)) =
       [word(val(r8val:int64)):int32]`
      ASSUME_TAC THENL
     [(* Normalize `1 * val(word(24*N+3*i))` → `3*(8*N+i)` so the r8val shape matches. *)
      SUBGOAL_THEN `1 * val(word (24 * N + 3 * i):int64) = 3 * (8 * N + i) /\
                    1 * val(word (24 * N + 3 * i):int64) + 2 = 3 * (8 * N + i) + 2`
        STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[MULT_CLAUSES; VAL_WORD; DIMINDEX_64] THEN
        SUBGOAL_THEN `(24 * N + 3 * i) MOD 2 EXP 64 = 24 * N + 3 * i`
          SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `24 * N + 3 * i <= 837` THEN
          ARITH_TAC;
          ARITH_TAC];
        ALL_TAC] THEN
      (* Fetch the 7 hypotheses for ACCEPT_REJ_SAMPLE_SINGLETON and feed them
         directly, without ASM_REWRITE. *)
      MP_TAC(SPECL [`inlist:(24 word)list`; `buf:int64`; `s39:x86state`;
                    `s40:x86state`; `r8val:int64`; `N:num`; `i:num`]
              ACCEPT_REJ_SAMPLE_SINGLETON) THEN
      ANTS_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV THEN
        REPEAT CONJ_TAC THENL
         [(* 1: LENGTH inlist = 280 *) FIRST_ASSUM ACCEPT_TAC;
          (* 2: 8*N+i < 280 *)
          UNDISCH_TAC `24 * N + 3 * i <= 837` THEN ARITH_TAC;
          (* 3: 3*(8*N+i)+3 <= 840 *)
          UNDISCH_TAC `24 * N + 3 * i <= 837` THEN ARITH_TAC;
          (* 4: mem read s39 *) FIRST_ASSUM ACCEPT_TAC;
          (* 5: mem read s40 *) FIRST_ASSUM ACCEPT_TAC;
          (* 6: val r8val < 8380417 *) FIRST_ASSUM ACCEPT_TAC;
          (* 7: r8val = word_zx(...(word 3*(8*N+i))...) — discharge via MP_TAC
             on the r8val equation from asl (which uses `1*val(word(24*N+3*i))`)
             and then ASM_REWRITE_TAC[] using the arith normalization. *)
          FIRST_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in is_eq c && fst(dest_eq c) = `r8val:int64`)) THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `REJ_SAMPLE(SUB_LIST(0, 8*N + i + 1) (inlist:(24 word)list)) =
       APPEND curlist [word(val(r8val:int64)):int32]`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `i + 1 < K` THENL
     [      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REPEAT CONJ_TAC THENL
       [(* RAX: word_zx(word_add(word_zx(word curlen))(word 1)) = word(curlen+1) *)
        REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
        REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
                    DIMINDEX_32; DIMINDEX_64] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        IMP_REWRITE_TAC[MOD_LT] THEN
        UNDISCH_TAC `curlen < 256` THEN ARITH_TAC;
        (* RCX: word_zx(word_add(word_zx(word(24*N+3*i)))(word 3)) = word(24*N+3*(i+1)) *)
        ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
        REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
                    DIMINDEX_32; DIMINDEX_64] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        IMP_REWRITE_TAC[MOD_LT] THEN
        UNDISCH_TAC `24 * N + 3 * i <= 837` THEN ARITH_TAC;
        (* Memory: bytes(res, 4*(curlen+1)) = num_of_wordlist (APPEND curlist [...]) *)
        SUBGOAL_THEN `4 * (curlen + 1) = 4 * curlen + 4` SUBST1_TAC THENL
         [ARITH_TAC; ALL_TAC] THEN
        (* Fold the RHS's big expanded word back to r8val *)
        FIRST_ASSUM(fun th -> let c = concl th in
          if is_eq c && fst(dest_eq c) = `r8val:int64`
          then GEN_REWRITE_TAC (RAND_CONV o DEPTH_CONV) [SYM th]
          else failwith "r8val fold") THEN
        MP_TAC(ISPECL [`memory:(x86state,int64->byte)component`; `res:int64`;
                       `s50:x86state`; `curlist:int32 list`;
                       `[word(val(r8val:int64)):int32]`; `4 * curlen`; `4`]
          BYTES_EQ_NUM_OF_WORDLIST_APPEND) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          (* Single-element write: num_of_wordlist [word(val r8val):int32] =
             val(word(val r8val)) = val r8val (since < 2^32), and the bytes(_,4)
             equation is propagated from s48 through VSTEPS 49-50. *)
          REWRITE_TAC[num_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
          SUBGOAL_THEN `val(word(val(r8val:int64)):int32) = val r8val`
            SUBST1_TAC THENL
           [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
            UNDISCH_TAC `val(r8val:int64) < 8380417` THEN ARITH_TAC;
            ALL_TAC] THEN
          SUBGOAL_THEN `val(word curlen:int64) = curlen`
            (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
           [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
            UNDISCH_TAC `curlen < 256` THEN ARITH_TAC;
            ALL_TAC] THEN
          ASM_REWRITE_TAC[]];
        (* MAYCHANGE closure *)
        DISCHARGE_MEMSAFE_ASM_TAC;
          REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC];
      (* ACCEPT i+1=K branch: step through CMP EAX,256; JAE (pc+320) to reach
         pc+320, using the strengthened lemma's WOP disjunct *)
      SUBGOAL_THEN `i + 1 = K` ASSUME_TAC THENL
       [UNDISCH_TAC `~(i + 1 < K)` THEN UNDISCH_TAC `i < K` THEN ARITH_TAC;
        ALL_TAC] THEN
      X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [51;52] THEN
      (* Split on WOP disjunct: count-exit vs offset-exit *)
      FIRST_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj (concl th))) THENL
       [(* count-exit: 256 <= LENGTH(REJ_SAMPLE ...), so curlen+1 = 256.
          The ACCEPT branch has REJ_SAMPLE(0, 8*N+i+1) = APPEND curlist [r8val],
          and with i+1=K we get length = curlen+1, so 256 <= curlen+1.
          Combined with curlen < 256: curlen+1 = 256. *)
        SUBGOAL_THEN `curlen + 1 = 256` ASSUME_TAC THENL
         [UNDISCH_TAC `256 <= LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N + K) (inlist:(24 word)list)))` THEN
          UNDISCH_TAC `i + 1 = K` THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
          UNDISCH_TAC `REJ_SAMPLE (SUB_LIST (0,8 * N + i + 1) (inlist:(24 word)list)) =
                       APPEND curlist [word(val(r8val:int64)):int32]` THEN
          DISCH_THEN SUBST1_TAC THEN
          REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN
          UNDISCH_TAC `LENGTH (curlist:int32 list) = curlen` THEN
          UNDISCH_TAC `curlen < 256` THEN ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `read RIP s52 = word(pc + 320):int64` ASSUME_TAC THENL
         [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
            let c = concl th in
            is_eq c && can (find_term ((=) `read RIP s52`)) c &&
            can (find_term is_cond) c)) THEN
          MATCH_MP_TAC (TAUT `p ==> (if p then (a:int64) else b) = a`) THEN
          SUBGOAL_THEN `val(word_add (word_zx (word curlen:int64):(32)word) (word 1:(32)word)) = curlen + 1` ASSUME_TAC THENL
           [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
            CONV_TAC NUM_REDUCE_CONV THEN
            ASM_SIMP_TAC[MOD_LT; ARITH_RULE `curlen < 256 ==> curlen < 18446744073709551616`;
                         ARITH_RULE `curlen < 256 ==> curlen < 4294967296`;
                         ARITH_RULE `curlen < 256 ==> curlen + 1 < 4294967296`];
            ALL_TAC] THEN
          ASM_REWRITE_TAC[INT_VAL_WORD_SUB_CASES; VAL_WORD_ZX_GEN; VAL_WORD;
                          DIMINDEX_32; DIMINDEX_64] THEN
          CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV;
          ALL_TAC] THEN
        DISCARD_MATCHING_ASSUMPTIONS [`read RIP s52 = (if p then (a:int64) else b)`] THEN
        (* MEMSAFE: keep events for DISCHARGE_MEMSAFE *) ALL_TAC THEN
        ENSURES_FINAL_STATE_TAC THEN
        REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
        REPEAT CONJ_TAC THEN
        ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THENL
         [(* RAX *)
          REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
          CONV_TAC NUM_REDUCE_CONV THEN
          ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
          REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
                      DIMINDEX_32; DIMINDEX_64] THEN
          CONV_TAC NUM_REDUCE_CONV THEN
          IMP_REWRITE_TAC[MOD_LT] THEN
          UNDISCH_TAC `curlen < 256` THEN ARITH_TAC;
          (* RCX *)
          FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun th -> concl th = `i + 1 = K`)) THEN
          ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
          REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
                      DIMINDEX_32; DIMINDEX_64] THEN
          CONV_TAC NUM_REDUCE_CONV THEN
          IMP_REWRITE_TAC[MOD_LT] THEN
          UNDISCH_TAC `24 * N + 3 * i <= 837` THEN ARITH_TAC;
          (* Memory: bytes(res, 4*(curlen+1)) = num_of_wordlist (APPEND curlist [...]) *)
          SUBGOAL_THEN `curlen + SUC 0 = curlen + 1` SUBST1_TAC THENL
           [ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `4 * (curlen + 1) = 4 * curlen + 4` SUBST1_TAC THENL
           [ARITH_TAC; ALL_TAC] THEN
          FIRST_ASSUM(fun th -> let c = concl th in
            if is_eq c && fst(dest_eq c) = `r8val:int64`
            then GEN_REWRITE_TAC (RAND_CONV o DEPTH_CONV) [SYM th]
            else failwith "r8val fold") THEN
          MP_TAC(ISPECL [`memory:(x86state,int64->byte)component`; `res:int64`;
                         `s52:x86state`; `curlist:int32 list`;
                         `[word(val(r8val:int64)):int32]`; `4 * curlen`; `4`]
            BYTES_EQ_NUM_OF_WORDLIST_APPEND) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC; ALL_TAC] THEN
          DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
           [ASM_REWRITE_TAC[];
            REWRITE_TAC[num_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
            SUBGOAL_THEN `val(word(val(r8val:int64)):int32) = val r8val`
              SUBST1_TAC THENL
             [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
              UNDISCH_TAC `val(r8val:int64) < 8380417` THEN ARITH_TAC;
              ALL_TAC] THEN
            SUBGOAL_THEN `val(word curlen:int64) = curlen`
              (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
             [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
              UNDISCH_TAC `curlen < 256` THEN ARITH_TAC;
              ALL_TAC] THEN
            ASM_REWRITE_TAC[]];
          (* MAYCHANGE closure *)
          DISCHARGE_MEMSAFE_ASM_TAC;
          REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC];
        (* offset-exit: 837 < 24*N+3*K, sub-split on 256 <= curlen+1 *)
        ASM_CASES_TAC `256 <= curlen + 1` THENL
         [(* Case A: curlen+1 = 256 (same output as count-exit). *)
          SUBGOAL_THEN `curlen + 1 = 256` ASSUME_TAC THENL
           [UNDISCH_TAC `256 <= curlen + 1` THEN
            UNDISCH_TAC `curlen < 256` THEN ARITH_TAC;
            ALL_TAC] THEN
          SUBGOAL_THEN `read RIP s52 = word(pc + 320):int64` ASSUME_TAC THENL
           [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
              let c = concl th in
              is_eq c && can (find_term ((=) `read RIP s52`)) c &&
              can (find_term is_cond) c)) THEN
            MATCH_MP_TAC (TAUT `p ==> (if p then (a:int64) else b) = a`) THEN
            SUBGOAL_THEN `val(word_add (word_zx (word curlen:int64):(32)word) (word 1:(32)word)) = curlen + 1` ASSUME_TAC THENL
             [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
              CONV_TAC NUM_REDUCE_CONV THEN
              ASM_SIMP_TAC[MOD_LT; ARITH_RULE `curlen < 256 ==> curlen < 18446744073709551616`;
                           ARITH_RULE `curlen < 256 ==> curlen < 4294967296`;
                           ARITH_RULE `curlen < 256 ==> curlen + 1 < 4294967296`];
              ALL_TAC] THEN
            ASM_REWRITE_TAC[INT_VAL_WORD_SUB_CASES; VAL_WORD_ZX_GEN; VAL_WORD;
                            DIMINDEX_32; DIMINDEX_64] THEN
            CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV;
            ALL_TAC] THEN
          DISCARD_MATCHING_ASSUMPTIONS [`read RIP s52 = (if p then (a:int64) else b)`] THEN
          (* MEMSAFE: keep events for DISCHARGE_MEMSAFE *) ALL_TAC THEN
          ENSURES_FINAL_STATE_TAC THEN
          REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
          REPEAT CONJ_TAC THEN
          ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THENL
           [(* RAX *)
            REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
            CONV_TAC NUM_REDUCE_CONV THEN
            ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
            REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
                        DIMINDEX_32; DIMINDEX_64] THEN
            CONV_TAC NUM_REDUCE_CONV THEN
            IMP_REWRITE_TAC[MOD_LT] THEN
            UNDISCH_TAC `curlen < 256` THEN ARITH_TAC;
            (* RCX *)
            FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun th -> concl th = `i + 1 = K`)) THEN
            ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
            REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
                        DIMINDEX_32; DIMINDEX_64] THEN
            CONV_TAC NUM_REDUCE_CONV THEN
            IMP_REWRITE_TAC[MOD_LT] THEN
            UNDISCH_TAC `24 * N + 3 * i <= 837` THEN ARITH_TAC;
            (* Memory *)
            SUBGOAL_THEN `curlen + SUC 0 = curlen + 1` SUBST1_TAC THENL
             [ARITH_TAC; ALL_TAC] THEN
            SUBGOAL_THEN `4 * (curlen + 1) = 4 * curlen + 4` SUBST1_TAC THENL
             [ARITH_TAC; ALL_TAC] THEN
            FIRST_ASSUM(fun th -> let c = concl th in
              if is_eq c && fst(dest_eq c) = `r8val:int64`
              then GEN_REWRITE_TAC (RAND_CONV o DEPTH_CONV) [SYM th]
              else failwith "r8val fold") THEN
            MP_TAC(ISPECL [`memory:(x86state,int64->byte)component`; `res:int64`;
                           `s52:x86state`; `curlist:int32 list`;
                           `[word(val(r8val:int64)):int32]`; `4 * curlen`; `4`]
              BYTES_EQ_NUM_OF_WORDLIST_APPEND) THEN
            ANTS_TAC THENL
             [ASM_REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC; ALL_TAC] THEN
            DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
             [ASM_REWRITE_TAC[];
              REWRITE_TAC[num_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
              SUBGOAL_THEN `val(word(val(r8val:int64)):int32) = val r8val`
                SUBST1_TAC THENL
               [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
                UNDISCH_TAC `val(r8val:int64) < 8380417` THEN ARITH_TAC;
                ALL_TAC] THEN
              SUBGOAL_THEN `val(word curlen:int64) = curlen`
                (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
               [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
                UNDISCH_TAC `curlen < 256` THEN ARITH_TAC;
                ALL_TAC] THEN
              ASM_REWRITE_TAC[]];
            (* MAYCHANGE *)
            DISCHARGE_MEMSAFE_ASM_TAC;
          REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC];
          (* Case B: curlen+1 < 256 *)
          (* Case B: curlen+1 < 256. Step through CMP ECX,837; JA at s52,
             then X86_STEPS [53;54] after `wa` abbreviation, then close. *)
          SUBGOAL_THEN `read RIP s52 = word(pc + 266):int64` ASSUME_TAC THENL
           [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
             let c = concl th in
             is_eq c && can (find_term ((=) `read RIP s52`)) c &&
             can (find_term is_cond) c)) THEN
            MATCH_MP_TAC (TAUT `~p ==> (if p then (a:int64) else b) = b`) THEN
            SUBGOAL_THEN `val(word_add (word_zx (word curlen:int64):(32)word) (word 1:(32)word)) = curlen + 1` ASSUME_TAC THENL
             [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
              CONV_TAC NUM_REDUCE_CONV THEN
              ASM_SIMP_TAC[MOD_LT; ARITH_RULE `curlen < 256 ==> curlen < 18446744073709551616`;
                           ARITH_RULE `curlen < 256 ==> curlen < 4294967296`;
                           ARITH_RULE `curlen < 256 ==> curlen + 1 < 4294967296`];
              ALL_TAC] THEN
            ASM_REWRITE_TAC[INT_VAL_WORD_SUB_CASES; VAL_WORD_ZX_GEN; VAL_WORD;
                            DIMINDEX_32; DIMINDEX_64] THEN
            CONV_TAC NUM_REDUCE_CONV THEN
            ASM_SIMP_TAC[MOD_LT;
              ARITH_RULE `curlen < 256 ==> curlen + 1 < 18446744073709551616`;
              ARITH_RULE `curlen < 256 ==> curlen + 1 < 4294967296`;
              ARITH_RULE `256 < 4294967296`] THEN
            UNDISCH_TAC `~(256 <= curlen + 1)` THEN
            REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
            ALL_TAC] THEN
          DISCARD_MATCHING_ASSUMPTIONS [`read RIP s52 = (if p then (a:int64) else b)`] THEN
          (* MEMSAFE: keep events for DISCHARGE_MEMSAFE *) ALL_TAC THEN
          (* Abbreviate word_and sub-expression as `wa` to preserve r8val def *)
          (fun (asl,g) ->
            let rec findit = function
              | [] -> failwith "no r8val def"
              | (_, th) :: rest ->
                 let c = concl th in
                 if is_eq c && (try fst(dest_var(fst(dest_eq c))) = "r8val" with _ -> false) then
                   let rhs = snd(dest_eq c) in
                   (try let _, inner = dest_comb rhs in
                        ABBREV_TAC (mk_eq(mk_var("wa", type_of inner), inner)) (asl,g)
                    with _ -> findit rest)
                 else findit rest
            in findit asl) THEN
          SUBGOAL_THEN `val(r8val:int64) = val(wa:(32)word)` ASSUME_TAC THENL
           [FIRST_X_ASSUM(MP_TAC o check (fun th ->
              let c = concl th in
              is_eq c && (try fst(dest_var(fst(dest_eq c))) = "r8val" with _ -> false))) THEN
            DISCH_THEN SUBST1_TAC THEN
            MATCH_MP_TAC VAL_WORD_ZX THEN
            REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC;
            ALL_TAC] THEN
          SUBGOAL_THEN `word(val(r8val:int64)):(32)word = wa` ASSUME_TAC THENL
           [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
            ALL_TAC] THEN
          X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [53;54] THEN
          SUBGOAL_THEN `read RIP s54 = word(pc + 320):int64` ASSUME_TAC THENL
           [MP_TAC(SPECL [`N:num`; `i:num`] VAL_RCX_ADD3_ZX) THEN
            ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
            DISCH_TAC THEN
            FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
              let c = concl th in
              is_eq c && can (find_term ((=) `read RIP s54`)) c &&
              can (find_term is_cond) c)) THEN
            MATCH_MP_TAC (TAUT `p ==> (if p then (a:int64) else b) = a`) THEN
            REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
            CONV_TAC NUM_REDUCE_CONV THEN
            ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `837 <= 24 * N + 3 * i + 3` (fun th -> REWRITE_TAC[th]) THENL
             [UNDISCH_TAC `837 < 24 * N + 3 * K` THEN
              UNDISCH_TAC `i + 1 = K` THEN ARITH_TAC;
              ALL_TAC] THEN
            SUBGOAL_THEN `~((24 * N + 3 * i + 3) - 837 = 0)`
              (fun th -> REWRITE_TAC[th]) THENL
             [UNDISCH_TAC `837 < 24 * N + 3 * K` THEN
              UNDISCH_TAC `i + 1 = K` THEN ARITH_TAC;
              ALL_TAC] THEN
            REWRITE_TAC[DE_MORGAN_THM; NOT_CLAUSES] THEN
            MP_TAC(SPECL [`837:num`; `24 * N + 3 * i + 3`] INT_OF_NUM_SUB) THEN
            ANTS_TAC THENL
             [UNDISCH_TAC `837 < 24 * N + 3 * K` THEN
              UNDISCH_TAC `i + 1 = K` THEN ARITH_TAC;
              ALL_TAC] THEN
            DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN INT_ARITH_TAC;
            ALL_TAC] THEN
          DISCARD_MATCHING_ASSUMPTIONS
            [`read RIP s54 = (if p then (a:int64) else b)`] THEN
          (* MEMSAFE: keep events for DISCHARGE_MEMSAFE *) ALL_TAC THEN
          (* Pre-establish augmented memory invariant via MEMORY_CONJUNCT_CLOSURE *)
          SUBGOAL_THEN `val(word curlen:int64) = curlen`
            (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
           [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
            UNDISCH_TAC `curlen < 256` THEN ARITH_TAC;
            ALL_TAC] THEN
          SUBGOAL_THEN
            `read (memory :> bytes (res, 4 * (curlen + 1))) s54 =
             num_of_wordlist (APPEND curlist [word(val(r8val:int64)):int32])`
            ASSUME_TAC THENL
           [SUBGOAL_THEN `val(word(val(r8val:int64)):int32) = val r8val`
              ASSUME_TAC THENL
             [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
              UNDISCH_TAC `val(r8val:int64) < 8380417` THEN ARITH_TAC;
              ALL_TAC] THEN
            MATCH_MP_TAC MEMORY_CONJUNCT_CLOSURE THEN
            REPEAT CONJ_TAC THENL
             [FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC;
              ONCE_REWRITE_TAC[ASSUME `val(word(val(r8val:int64)):int32) = val r8val`] THEN
              FIRST_ASSUM ACCEPT_TAC];
            ALL_TAC] THEN
          UNDISCH_THEN `r8val:int64 = word_zx(wa:(32)word)`
            (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
          ENSURES_FINAL_STATE_TAC THEN
          REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
          REPEAT CONJ_TAC THEN
          ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH;
            ARITH_RULE `curlen + SUC 0 = curlen + 1`] THENL
           [(* RAX *)
            ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
            REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
                        DIMINDEX_32; DIMINDEX_64] THEN
            CONV_TAC NUM_REDUCE_CONV THEN
            IMP_REWRITE_TAC[MOD_LT] THEN
            UNDISCH_TAC `curlen < 256` THEN ARITH_TAC;
            (* RCX *)
            ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
            REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD;
                        DIMINDEX_32; DIMINDEX_64] THEN
            CONV_TAC NUM_REDUCE_CONV THEN
            IMP_REWRITE_TAC[MOD_LT] THEN
            UNDISCH_TAC `24 * N + 3 * i <= 837` THEN
            UNDISCH_TAC `i + 1 = K` THEN ARITH_TAC;
            (* MAYCHANGE *)
            DISCHARGE_MEMSAFE_ASM_TAC;
          REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC]]]];
    (* REJECT branch: val(r8val) >= 8380417, JAE taken to pc+259 *)
    X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [47] THEN
    SUBGOAL_THEN `read RIP s47 = word(pc + 259):int64` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && can (find_term ((=) `read RIP s47`)) (concl th) &&
        can (find_term is_cond) (concl th))) THEN
      MATCH_MP_TAC(MESON[] `p ==> (q = (if p then (a:int64) else b) ==> q = a)`) THEN
      SUBGOAL_THEN `8380417 <= val(r8val:int64)` ASSUME_TAC THENL
       [UNDISCH_TAC `~(val(r8val:int64) < 8380417)` THEN ARITH_TAC; ALL_TAC] THEN
      (fun (asl, g) ->
         let t32 = `:(32)word` in
         let rec find_wa t =
           if is_comb t then
             let f, a = dest_comb t in
             if is_comb f && is_const (fst(dest_comb f)) &&
                fst(dest_const(fst(dest_comb f))) = "word_and" &&
                type_of t = t32 && is_comb a && is_const(fst(dest_comb a)) &&
                fst(dest_const(fst(dest_comb a))) = "word" &&
                (try dest_small_numeral(snd(dest_comb a)) = 8388607 with _ -> false)
             then Some t
             else match find_wa f with Some r -> Some r | None -> find_wa a
           else None in
         match find_wa g with
         | Some t ->
           ABBREV_TAC (mk_eq(mk_var("zval", t32), t)) (asl, g)
         | None -> failwith "zval abbrev: no match") THEN
      REWRITE_TAC[INT_VAL_WORD_SUB_CASES; VAL_WORD_ZX_GEN; VAL_WORD;
                  DIMINDEX_32; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `val(zval:(32)word) < 4294967296` ASSUME_TAC THENL
       [MP_TAC(ISPEC `zval:(32)word` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `val(zval:(32)word) MOD 18446744073709551616 MOD 4294967296 = val zval`
        SUBST1_TAC THENL
       [ASM_SIMP_TAC[MOD_LT;
          ARITH_RULE `x < 4294967296 ==> x < 18446744073709551616`]; ALL_TAC] THEN
      SUBGOAL_THEN `r8val:int64 = word_zx(zval:(32)word)` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          let c = concl th in
          is_eq c && fst(dest_eq c) = `r8val:int64`)) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          let c = concl th in
          is_eq c && snd(dest_eq c) = `zval:(32)word`)) THEN
        DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `val(r8val:int64) = val(zval:(32)word)` ASSUME_TAC THENL
       [UNDISCH_TAC `r8val:int64 = word_zx(zval:(32)word)` THEN
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
        REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC; ALL_TAC] THEN
      COND_CASES_TAC THENL
       [REFL_TAC;
        UNDISCH_TAC `~(&8380417:int <= &(val(zval:(32)word)))` THEN
        UNDISCH_TAC `val(r8val:int64) = val(zval:(32)word)` THEN
        UNDISCH_TAC `8380417 <= val(r8val:int64)` THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_EQ] THEN
        INT_ARITH_TAC]; ALL_TAC] THEN
    DISCARD_MATCHING_ASSUMPTIONS [`read RIP s47 = (if p then (a:int64) else b)`] THEN
    (* MEMSAFE: keep events for DISCHARGE_MEMSAFE *) ALL_TAC THEN
    SUBGOAL_THEN
      `REJ_SAMPLE(SUB_LIST(0, 8*N + i + 1) (inlist:(24 word)list)) =
       APPEND curlist (REJ_SAMPLE(SUB_LIST(8*N + i, 1) inlist))`
      ASSUME_TAC THENL
     [SUBGOAL_THEN `8 * N + i + 1 = (8 * N + i) + 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`inlist:(24 word)list`; `8 * N + i`; `1:num`; `0:num`] SUB_LIST_SPLIT) THEN
      REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[REJ_SAMPLE_APPEND] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `8 * N + i < 280` ASSUME_TAC THENL
     [UNDISCH_TAC `24 * N + 3 * i <= 837` THEN ARITH_TAC; ALL_TAC] THEN
    (* Pivot lemma: val r8val equals the 23 low bits of the list element.
       Use the extracted PIVOT_VAL_EQ top-level lemma for fast application. *)
    SUBGOAL_THEN `1 * val(word (24 * N + 3 * i):int64) = 3 * (8 * N + i) /\
                  1 * val(word (24 * N + 3 * i):int64) + 2 = 3 * (8 * N + i) + 2`
      STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES; VAL_WORD; DIMINDEX_64] THEN
      SUBGOAL_THEN `(24 * N + 3 * i) MOD 2 EXP 64 = 24 * N + 3 * i`
        SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `24 * N + 3 * i <= 837` THEN
        ARITH_TAC;
        ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `val(r8val:int64) = val(EL (8*N+i) (inlist:(24 word)list)) MOD 2 EXP 23`
      ASSUME_TAC THENL
     [MP_TAC(SPECL [`inlist:(24 word)list`; `buf:int64`; `s39:x86state`;
                    `s40:x86state`; `r8val:int64`; `N:num`; `i:num`]
               PIVOT_VAL_EQ) THEN
      ASM_REWRITE_TAC[ARITH_RULE `3 * 280 = 840`] THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `24 * N + 3 * i <= 837` THEN ARITH_TAC;
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `REJ_SAMPLE(SUB_LIST(8 * N + i, 1) (inlist:(24 word)list)) = []`
      ASSUME_TAC THENL
     [REWRITE_TAC[SUB_LIST_1] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REJ_SAMPLE; MAP; FILTER] THEN
      REWRITE_TAC[VAL_MOD_23_EQ_AND] THEN
      COND_CASES_TAC THENL
       [SUBGOAL_THEN
          `val (word_and (word_zx (EL (8 * N + i) (inlist:(24 word)list)):int32)
                        (word 8388607):int32) =
           val(EL (8 * N + i) (inlist:(24 word)list)) MOD 2 EXP 23`
          SUBST_ALL_TAC THENL
         [REWRITE_TAC[GSYM VAL_MOD_23_EQ_AND; VAL_WORD; DIMINDEX_32] THEN
          MATCH_MP_TAC MOD_LT THEN
          MP_TAC(ISPEC `EL (8 * N + i) (inlist:(24 word)list)` VAL_BOUND) THEN
          REWRITE_TAC[DIMINDEX_24] THEN ARITH_TAC;
          ALL_TAC] THEN
        UNDISCH_TAC `~(val(r8val:int64) < 8380417)` THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        REFL_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN
      `REJ_SAMPLE(SUB_LIST(0, 8 * N + i + 1) (inlist:(24 word)list)) = curlist`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[APPEND_NIL]; ALL_TAC] THEN
    ASM_CASES_TAC `i + 1 < K` THENL
     [      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[APPEND_NIL] THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [(* RCX: word_zx(word_add(word_zx(word(24*N+3*i)))(word 3)) = word(24*N+3*(i+1)) *)
        ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
        REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
                    DIMINDEX_32; DIMINDEX_64] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        IMP_REWRITE_TAC[MOD_LT] THEN
        UNDISCH_TAC `24 * N + 3 * i <= 837` THEN ARITH_TAC;
        (* MAYCHANGE closure *)
        DISCHARGE_MEMSAFE_ASM_TAC;
          REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC];
      (* i + 1 = K branch of REJECT — fully closed via WOP offset-exit.
         Mirrors Case B ACCEPT i+1=K: JA not taken on curlen<256, then
         CMP RCX,837 / JA taken to pc+320 using VAL_RCX_ADD3_ZX. *)
      X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [48] THEN
      X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [49] THEN
      SUBGOAL_THEN `read RIP s49 = word(pc + 266):int64` ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
         let c = concl th in
         is_eq c && can (find_term ((=) `read RIP s49`)) c &&
         can (find_term is_cond) c)) THEN
        MATCH_MP_TAC (TAUT `~p ==> (if p then (a:int64) else b) = b`) THEN
        REWRITE_TAC[INT_VAL_WORD_SUB_CASES; VAL_WORD_ZX_GEN; VAL_WORD;
                    DIMINDEX_32; DIMINDEX_64] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        SUBGOAL_THEN `curlen MOD 18446744073709551616 MOD 4294967296 = curlen`
          SUBST1_TAC THENL
         [ASM_SIMP_TAC[MOD_LT;
            ARITH_RULE `curlen < 256 ==> curlen < 18446744073709551616`;
            ARITH_RULE `curlen < 256 ==> curlen < 4294967296`];
          ALL_TAC] THEN
        SUBGOAL_THEN `~(&256:int <= &curlen)` ASSUME_TAC THENL
         [UNDISCH_TAC `curlen < 256` THEN
          REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `curlen < 256` THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
        INT_ARITH_TAC; ALL_TAC] THEN
      DISCARD_MATCHING_ASSUMPTIONS
        [`read RIP s49 = (if p then (a:int64) else b)`] THEN
      (* MEMSAFE: keep events for DISCHARGE_MEMSAFE *) ALL_TAC THEN
      X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [50] THEN
      X86_VSTEPS_TAC MLDSA_REJ_UNIFORM_EXEC [51] THEN
      FIRST_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj (concl th))) THENL
       [SUBGOAL_THEN `i + 1 = K` ASSUME_TAC THENL
         [UNDISCH_TAC `~(i + 1 < K)` THEN UNDISCH_TAC `i < K` THEN ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `F` MP_TAC THENL
         [UNDISCH_TAC
            `256 <= LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N + K) (inlist:(24 word)list)))` THEN
          UNDISCH_TAC `REJ_SAMPLE (SUB_LIST (0,8 * N + i + 1) inlist) = curlist` THEN
          UNDISCH_TAC `i + 1 = K` THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN
          DISCH_THEN SUBST1_TAC THEN
          UNDISCH_TAC `LENGTH (curlist:int32 list) = curlen` THEN
          UNDISCH_TAC `curlen < 256` THEN ARITH_TAC;
          MESON_TAC[]];
        SUBGOAL_THEN `i + 1 = K` ASSUME_TAC THENL
         [UNDISCH_TAC `~(i + 1 < K)` THEN UNDISCH_TAC `i < K` THEN ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `read RIP s51 = word(pc + 320):int64` ASSUME_TAC THENL
         [MP_TAC(SPECL [`N:num`; `i:num`] VAL_RCX_ADD3_ZX) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_TAC THEN
          FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
            let c = concl th in
            is_eq c && can (find_term ((=) `read RIP s51`)) c &&
            can (find_term is_cond) c)) THEN
          MATCH_MP_TAC (TAUT `p ==> (if p then (a:int64) else b) = a`) THEN
          REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
          CONV_TAC NUM_REDUCE_CONV THEN
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `837 <= 24 * N + 3 * i + 3` (fun th -> REWRITE_TAC[th]) THENL
           [UNDISCH_TAC `837 < 24 * N + 3 * K` THEN
            UNDISCH_TAC `i + 1 = K` THEN ARITH_TAC;
            ALL_TAC] THEN
          SUBGOAL_THEN `~((24 * N + 3 * i + 3) - 837 = 0)`
            (fun th -> REWRITE_TAC[th]) THENL
           [UNDISCH_TAC `837 < 24 * N + 3 * K` THEN
            UNDISCH_TAC `i + 1 = K` THEN ARITH_TAC;
            ALL_TAC] THEN
          REWRITE_TAC[DE_MORGAN_THM; NOT_CLAUSES] THEN
          MP_TAC(SPECL [`837:num`; `24 * N + 3 * i + 3`] INT_OF_NUM_SUB) THEN
          ANTS_TAC THENL
           [UNDISCH_TAC `837 < 24 * N + 3 * K` THEN
            UNDISCH_TAC `i + 1 = K` THEN ARITH_TAC;
            ALL_TAC] THEN
          DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN INT_ARITH_TAC;
          ALL_TAC] THEN
        DISCARD_MATCHING_ASSUMPTIONS
          [`read RIP s51 = (if p then (a:int64) else b)`] THEN
        (* MEMSAFE: keep events for DISCHARGE_MEMSAFE *) ALL_TAC THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
        REWRITE_TAC[APPEND_NIL] THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THENL
         [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
          REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
                      DIMINDEX_32; DIMINDEX_64] THEN
          CONV_TAC NUM_REDUCE_CONV THEN
          IMP_REWRITE_TAC[MOD_LT] THEN
          UNDISCH_TAC `24 * N + 3 * i <= 837` THEN
          UNDISCH_TAC `i + 1 = K` THEN ARITH_TAC;
          DISCHARGE_MEMSAFE_ASM_TAC;
          REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC]]]]);;

(* The scalar loop, starting after 8 * N candidates *)
let SCALAR_LOOP_LEMMA_MEMSAFE = prove
 (`forall res buf table (inlist:(24 word)list) e pc stackpointer N.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, 324) (res, 1024) /\
    nonoverlapping (word pc, 324) (buf, 840) /\
    nonoverlapping (word pc, 324) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048) /\
    24 * N <= 832 /\
    LENGTH(REJ_SAMPLE(SUB_LIST(0,8 * N) inlist)) <= 256
    ==> ensures x86
         (\s. bytes_loaded s (word pc) (BUTLAST mldsa_rej_uniform_tmc) /\
              read RIP s = word(pc + 259) /\
              read RSP s = stackpointer /\
              read (memory :> bytes (buf,840)) s = num_of_wordlist inlist /\
              read (memory :> bytes (table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
              read RDI s = res /\ read RSI s = buf /\ read RDX s = table /\
              read YMM0 s =
                word 115366376096492355175489748997433888275274855593258845241081954797768348401920 /\
              read YMM1 s =
                word 226156397384342666605459106258636701594091082888230722833791023177481060351 /\
              read YMM2 s =
                word 225935595421087293402315996791205668696012104344015382954355885915737415681 /\
              (let outlist = REJ_SAMPLE(SUB_LIST(0,8 * N) inlist) in
               let outlen = LENGTH outlist in
               read RAX s = word outlen /\
               read RCX s = word(24 * N) /\
               read(memory :> bytes(res,4 * outlen)) s =
                 num_of_wordlist outlist) /\
              (exists e_acc.
                 read events s = APPEND e_acc e /\
                 memaccess_inbounds e_acc
                   [buf,840; table,2048] [res,1024]))
         (\s. read RIP s = word(pc + 323) /\
              (let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
               let outlen = LENGTH outlist in
               read RAX s = word outlen /\
               read(memory :> bytes(res,4 * outlen)) s =
                 num_of_wordlist outlist) /\
              (exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [buf,840; table,2048]
                   [res,1024]))
         (MAYCHANGE [RIP; RAX; RCX; R8; R9; R10] ,,
          MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4;
                     ZMM5; ZMM6; ZMM7; ZMM8; ZMM9; ZMM10; ZMM11;
                     ZMM12; ZMM13; ZMM14; ZMM15] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(res,1024)])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    CONV_TAC(RATOR_CONV(LAND_CONV(TOP_DEPTH_CONV let_CONV))) THEN
    MAP_EVERY ABBREV_TAC
     [`outlist = REJ_SAMPLE (SUB_LIST (0,8 * N) inlist)`;
      `outlen = LENGTH(outlist:int32 list)`] THEN
    SUBGOAL_THEN
     `LENGTH(REJ_SAMPLE(SUB_LIST(0, 8 * N) (inlist:(24 word)list))) = outlen`
     ASSUME_TAC THENL
     [UNDISCH_TAC `REJ_SAMPLE (SUB_LIST (0,8 * N) (inlist:(24 word)list)) = outlist` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `LENGTH (outlist:int32 list) = outlen` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
      `?j. 256 <= LENGTH(REJ_SAMPLE(SUB_LIST(0, 8 * N + j) (inlist:(24 word)list))) \/
           837 < 24 * N + 3 * j`
      MP_TAC THENL
     [EXISTS_TAC `280:num` THEN DISJ2_TAC THEN
      UNDISCH_TAC `24 * N <= 832` THEN ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [num_WOP]] THEN
    DISCH_THEN(X_CHOOSE_THEN `K:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(REWRITE_RULE[DE_MORGAN_THM; NOT_LE; NOT_LT] th)) THEN
    ASM_CASES_TAC `K = 0` THENL
     [(* K = 0: no scalar iterations. JAE at pc+259 fires to pc+320. *)
      SUBGOAL_THEN `outlen = 256` ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `K = 0`; ADD_CLAUSES; MULT_CLAUSES]) THEN
        UNDISCH_TAC
          `256 <= LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N) (inlist:(24 word)list))) \/
           837 < 24 * N` THEN
        UNDISCH_TAC
          `LENGTH(REJ_SAMPLE(SUB_LIST(0, 8 * N) (inlist:(24 word)list))) = outlen` THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        UNDISCH_TAC `outlen <= 256` THEN
        UNDISCH_TAC `24 * N <= 832` THEN ARITH_TAC;
        ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      STRIP_EXISTS_ASSUM_TAC THEN
      X86_STEPS_TAC MLDSA_REJ_UNIFORM_EXEC [40;41] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `outlen = 256`]) THEN
      (* RIP s41 = pc+320 already resolved by VSTEPS (since outlen=256 makes
         JAE fire statically); no COND elimination needed. *)
      X86_STEPS_TAC MLDSA_REJ_UNIFORM_EXEC [42] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      SUBGOAL_THEN `SUB_LIST (0,256) (REJ_SAMPLE (inlist:(24 word)list)) =
                    REJ_SAMPLE (SUB_LIST (0, 8 * N) inlist)`
        ASSUME_TAC THENL
       [MATCH_MP_TAC REJ_SAMPLE_PREFIX_256 THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      TRY (REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC) THEN
      TRY (W(fun (asl,w) ->
        try
          let _, body = dest_exists w in
          if can (find_term (fun t ->
            try fst(dest_const t) = "memaccess_inbounds" with _ -> false)) body
          then
            try
              let _, ainbds_th = List.find (fun (_,th) ->
                let c = concl th in
                try fst(dest_const(rator(rator(rator c)))) = "memaccess_inbounds"
                with _ -> false) asl in
              let e_var = rand(rator(rator(concl ainbds_th))) in
              (DISCHARGE_MEMSAFE_ASM_TAC ORELSE
               (EXISTS_TAC e_var THEN ASM_REWRITE_TAC[]))
            with _ -> DISCHARGE_MEMSAFE_ASM_TAC
          else NO_TAC
        with _ -> NO_TAC));
      (* K > 0: scalar tail runs K iterations. Use ENSURES_WHILE_UP2_TAC with
         events-tracking invariant, body discharged via SCALAR_BODY_LEMMA_MEMSAFE. *)
      ENSURES_WHILE_UP2_TAC `K:num` `pc + 259` `pc + 320`
        `\i s. read RSP s = stackpointer /\
               read (memory :> bytes (buf,840)) s = num_of_wordlist inlist /\
               read (memory :> bytes (table,2048)) s =
                 num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
               read RDI s = res /\ read RSI s = buf /\ read RDX s = table /\
               read YMM0 s =
                 word 115366376096492355175489748997433888275274855593258845241081954797768348401920 /\
               read YMM1 s =
                 word 226156397384342666605459106258636701594091082888230722833791023177481060351 /\
               read YMM2 s =
                 word 225935595421087293402315996791205668696012104344015382954355885915737415681 /\
               (let outlist_i = REJ_SAMPLE(SUB_LIST(0, 8 * N + i) (inlist:(24 word)list)) in
                let outlen_i = LENGTH outlist_i in
                read RAX s = word outlen_i /\
                read RCX s = word(24 * N + 3 * i) /\
                read(memory :> bytes(res, 4 * outlen_i)) s = num_of_wordlist outlist_i) /\
               (exists e_acc. read events s = APPEND e_acc e /\
                              memaccess_inbounds e_acc
                                [buf,840; table,2048] [res,1024])` THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [(* Init: invariant @ 0 *)
        ENSURES_INIT_TAC "s0" THEN
        STRIP_EXISTS_ASSUM_TAC THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[] THEN
        CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
        REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        TRY (REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC) THEN
        TRY (W(fun (asl,w) ->
          try
            let _, body = dest_exists w in
            if can (find_term (fun t ->
              try fst(dest_const t) = "memaccess_inbounds" with _ -> false)) body
            then
              (DISCHARGE_MEMSAFE_ASM_TAC ORELSE
               (try
                  let _, ainbds_th = List.find (fun (_,th) ->
                    let c = concl th in
                    try fst(dest_const(rator(rator(rator c)))) = "memaccess_inbounds"
                    with _ -> false) asl in
                  let e_var = rand(rator(rator(concl ainbds_th))) in
                  EXISTS_TAC e_var THEN ASM_REWRITE_TAC[]
                with _ -> NO_TAC))
            else NO_TAC
          with _ -> NO_TAC));
        (* Body: invariant @ i -> invariant @ (i+1). Use SCALAR_BODY_LEMMA_MEMSAFE. *)
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM SOME_FLAGS] THEN
        MATCH_MP_TAC SCALAR_BODY_LEMMA_MEMSAFE THEN
        ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
        CONJ_TAC THENL
         [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl)) THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC;
          FIRST_X_ASSUM(MATCH_ACCEPT_TAC o check (fun th ->
            let c = concl th in is_disj c &&
            can (find_term ((=) `256 <= LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N + K) (inlist:(24 word)list)))`)) c))];
        (* Post: invariant @ K -> postcondition *)
        ENSURES_INIT_TAC "s0" THEN
        STRIP_EXISTS_ASSUM_TAC THEN
        RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)) THEN
        FIRST_X_ASSUM(fun th ->
          let c = concl th in
          if is_conj c && (try can (find_term ((=) `LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N + K) (inlist:(24 word)list)))`)) c with _ -> false)
          then STRIP_ASSUME_TAC th else failwith "not inv") THEN
        X86_STEPS_TAC MLDSA_REJ_UNIFORM_EXEC [1] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
        FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
         [(* count-exit: 256 <= outlen_K *)
          SUBGOAL_THEN
            `LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N + K) (inlist:(24 word)list))) = 256`
            ASSUME_TAC THENL
           [FIRST_X_ASSUM(MP_TAC o SPEC `K - 1`) THEN
            ANTS_TAC THENL [UNDISCH_TAC `~(K = 0)` THEN ARITH_TAC; ALL_TAC] THEN
            MP_TAC(ISPECL [`inlist:(24 word)list`; `8 * N + K - 1`] REJ_SAMPLE_STEP_LE) THEN
            SUBGOAL_THEN `(8 * N + K - 1) + 1 = 8 * N + K` SUBST1_TAC THENL
             [UNDISCH_TAC `~(K = 0)` THEN ARITH_TAC; ALL_TAC] THEN
            UNDISCH_TAC
              `256 <= LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N + K) (inlist:(24 word)list)))` THEN
            ARITH_TAC;
            ALL_TAC] THEN
          SUBGOAL_THEN `SUB_LIST (0,256) (REJ_SAMPLE (inlist:(24 word)list)) =
                        REJ_SAMPLE (SUB_LIST (0, 8 * N + K) inlist)`
            ASSUME_TAC THENL
           [MATCH_MP_TAC REJ_SAMPLE_PREFIX_256 THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
            `LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N + K) (inlist:(24 word)list))) = 256`]) THEN
          ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
          TRY (FIRST_ASSUM ACCEPT_TAC) THEN
          TRY (REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC) THEN
          TRY (W(fun (asl,w) ->
            try
              let _, body = dest_exists w in
              if can (find_term (fun t ->
                try fst(dest_const t) = "memaccess_inbounds" with _ -> false)) body
              then
                (DISCHARGE_MEMSAFE_ASM_TAC ORELSE
                 (try
                    let _, ainbds_th = List.find (fun (_,th) ->
                      let c = concl th in
                      try fst(dest_const(rator(rator(rator c)))) = "memaccess_inbounds"
                      with _ -> false) asl in
                    let e_var = rand(rator(rator(concl ainbds_th))) in
                    EXISTS_TAC e_var THEN ASM_REWRITE_TAC[]
                  with _ -> NO_TAC))
              else NO_TAC
            with _ -> NO_TAC));
          (* offset-exit *)
          ASM_CASES_TAC
            `256 <= LENGTH(REJ_SAMPLE(SUB_LIST(0, 8 * N + K) (inlist:(24 word)list)))`
          THENL
           [SUBGOAL_THEN
              `LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N + K) (inlist:(24 word)list))) = 256`
              ASSUME_TAC THENL
             [FIRST_X_ASSUM(MP_TAC o SPEC `K - 1`) THEN
              ANTS_TAC THENL [UNDISCH_TAC `~(K = 0)` THEN ARITH_TAC; ALL_TAC] THEN
              MP_TAC(ISPECL [`inlist:(24 word)list`; `8 * N + K - 1`] REJ_SAMPLE_STEP_LE) THEN
              SUBGOAL_THEN `(8 * N + K - 1) + 1 = 8 * N + K` SUBST1_TAC THENL
               [UNDISCH_TAC `~(K = 0)` THEN ARITH_TAC; ALL_TAC] THEN
              UNDISCH_TAC
                `256 <= LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N + K) (inlist:(24 word)list)))` THEN
              ARITH_TAC;
              ALL_TAC] THEN
            SUBGOAL_THEN `SUB_LIST (0,256) (REJ_SAMPLE (inlist:(24 word)list)) =
                          REJ_SAMPLE (SUB_LIST (0, 8 * N + K) inlist)`
              ASSUME_TAC THENL
             [MATCH_MP_TAC REJ_SAMPLE_PREFIX_256 THEN ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
              `LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N + K) (inlist:(24 word)list))) = 256`]) THEN
            ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
            TRY (FIRST_ASSUM ACCEPT_TAC) THEN
            TRY (REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC) THEN
            TRY (W(fun (asl,w) ->
              try
                let _, body = dest_exists w in
                if can (find_term (fun t ->
                  try fst(dest_const t) = "memaccess_inbounds" with _ -> false)) body
                then
                  (DISCHARGE_MEMSAFE_ASM_TAC ORELSE
                   (try
                      let _, ainbds_th = List.find (fun (_,th) ->
                        let c = concl th in
                        try fst(dest_const(rator(rator(rator c)))) = "memaccess_inbounds"
                        with _ -> false) asl in
                      let e_var = rand(rator(rator(concl ainbds_th))) in
                      EXISTS_TAC e_var THEN ASM_REWRITE_TAC[]
                    with _ -> NO_TAC))
                else NO_TAC
              with _ -> NO_TAC));
            SUBGOAL_THEN `SUB_LIST (0, 8 * N + K) (inlist:(24 word)list) = inlist`
              SUBST1_TAC THENL
             [MATCH_MP_TAC SUB_LIST_REFL THEN
              UNDISCH_TAC `LENGTH (inlist:(24 word)list) = 280` THEN
              UNDISCH_TAC `837 < 24 * N + 3 * K` THEN ARITH_TAC;
              ALL_TAC] THEN
            SUBGOAL_THEN `LENGTH (REJ_SAMPLE (inlist:(24 word)list)) <= 256`
              ASSUME_TAC THENL
             [UNDISCH_TAC
                `~(256 <= LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N + K) (inlist:(24 word)list))))` THEN
              SUBGOAL_THEN `SUB_LIST (0, 8 * N + K) (inlist:(24 word)list) = inlist`
                SUBST1_TAC THENL
               [MATCH_MP_TAC SUB_LIST_REFL THEN
                UNDISCH_TAC `LENGTH (inlist:(24 word)list) = 280` THEN
                UNDISCH_TAC `837 < 24 * N + 3 * K` THEN ARITH_TAC;
                ALL_TAC] THEN
              ARITH_TAC;
              ALL_TAC] THEN
            SUBGOAL_THEN `SUB_LIST (0,256) (REJ_SAMPLE (inlist:(24 word)list)) = REJ_SAMPLE inlist`
              SUBST1_TAC THENL
             [MATCH_MP_TAC SUB_LIST_REFL THEN ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            REWRITE_TAC[] THEN
            (fun (asl, w) ->
              try
                let has_const name t = try fst(dest_const t) = name with _ -> false in
                let has_var name t = try fst(dest_var t) = name with _ -> false in
                let mem_hyp = snd(List.find (fun (_, th) ->
                  let c = concl th in
                  is_eq c &&
                  can (find_term (has_const "REJ_SAMPLE")) c &&
                  can (find_term (has_const "bytes")) c &&
                  can (find_term (has_const "memory")) c &&
                  can (find_term (has_var "res")) c) asl) in
                let len280 = snd(List.find (fun (_, th) ->
                  concl th = `LENGTH (inlist:(24 word)list) = 280`) asl) in
                let off837 = snd(List.find (fun (_, th) ->
                  concl th = `837 < 24 * N + 3 * K`) asl) in
                let bound_th = MP (MP
                  (ARITH_RULE `LENGTH (inlist:(24 word)list) = 280
                               ==> 837 < 24 * N + 3 * K
                               ==> LENGTH inlist <= 8 * N + K`) len280) off837 in
                let sub_eq = MATCH_MP
                  (ISPECL [`inlist:(24 word)list`; `8 * N + K`] SUB_LIST_REFL)
                  bound_th in
                let mem_hyp' = REWRITE_RULE[sub_eq] mem_hyp in
                (REPEAT CONJ_TAC THEN
                 TRY (FIRST_ASSUM ACCEPT_TAC) THEN
                 TRY (ACCEPT_TAC mem_hyp') THEN
                 TRY (REWRITE_TAC[SOME_FLAGS] THEN MONOTONE_MAYCHANGE_TAC) THEN
                 TRY (W(fun (asl,w) ->
                   try
                     let _, body = dest_exists w in
                     if can (find_term (fun t ->
                       try fst(dest_const t) = "memaccess_inbounds" with _ -> false)) body
                     then
                       (DISCHARGE_MEMSAFE_ASM_TAC ORELSE
                        (try
                           let _, ainbds_th = List.find (fun (_,th) ->
                             let c = concl th in
                             try fst(dest_const(rator(rator(rator c)))) = "memaccess_inbounds"
                             with _ -> false) asl in
                           let e_var = rand(rator(rator(concl ainbds_th))) in
                           EXISTS_TAC e_var THEN ASM_REWRITE_TAC[]
                         with _ -> NO_TAC))
                     else NO_TAC
                   with _ -> NO_TAC))) (asl, w)
              with e -> failwith "memory finalize failed")]]]]);;

(* ========================================================================= *)
(* Correctness and memory safety.                                            *)
(* ========================================================================= *)

let MLDSA_REJ_UNIFORM_CORRECT_MEMSAFE = prove
 (`forall res buf table (inlist:(24 word)list) e pc.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, 324) (res, 1024) /\
    nonoverlapping (word pc, 324) (buf, 840) /\
    nonoverlapping (word pc, 324) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) (BUTLAST mldsa_rej_uniform_tmc) /\
              read RIP s = word pc /\
              C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
              read events s = e)
         (\s. read RIP s = word(pc + 323) /\
              (let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
               let outlen = LENGTH outlist in
               C_RETURN s = word outlen /\
               read(memory :> bytes(res,4 * outlen)) s =
                 num_of_wordlist outlist) /\
              (exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [buf,840; table,2048]
                   [res,1024]))
         (MAYCHANGE [RIP; RAX; RCX; R8; R9; R10] ,,
          MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4;
                     ZMM5; ZMM6; ZMM7; ZMM8; ZMM9; ZMM10; ZMM11;
                     ZMM12; ZMM13; ZMM14; ZMM15] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(res,1024)])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `buf:int64`; `table:int64`;
    `inlist:(24 word)list`; `e:(uarch_event)list`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN
  GHOST_INTRO_TAC `stackpointer:int64` `read RSP` THEN

  (* The main loop has 16 iterations with 16 candidates each *)
  ENSURES_WHILE_UP2_TAC `16` `pc + 104` `pc + 259`
   `\i s.
          read RSP s = stackpointer /\
          read (memory :> bytes (buf,840)) s = num_of_wordlist inlist /\
          read (memory :> bytes (table,2048)) s =
            num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
          read RDI s = res /\ read RSI s = buf /\ read RDX s = table /\
          read YMM0 s =
            word 115366376096492355175489748997433888275274855593258845241081954797768348401920 /\
          read YMM1 s =
            word 226156397384342666605459106258636701594091082888230722833791023177481060351 /\
          read YMM2 s =
            word 225935595421087293402315996791205668696012104344015382954355885915737415681 /\
          (let outlist = REJ_SAMPLE(SUB_LIST(0,16 * i) inlist) in
           let outlen = LENGTH outlist in
           read RAX s = word outlen /\
           read RCX s = word(48 * i) /\
           read(memory :> bytes(res,4 * outlen)) s = num_of_wordlist outlist) /\
          (exists e_acc.
             read events s = APPEND e_acc e /\
             memaccess_inbounds e_acc
               [buf,840; table,2048] [res,1024])` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (* Before the loop *)
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC MLDSA_REJ_UNIFORM_EXEC (1--17) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_LIST_CLAUSES; REJ_SAMPLE_EMPTY;
                LENGTH; num_of_wordlist] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_MEMORY_BYTES_TRIVIAL] THEN
    CONV_TAC WORD_REDUCE_CONV THEN
    EXISTS_TAC `[]:(uarch_event)list` THEN
    REWRITE_TAC[APPEND; memaccess_inbounds; ALL];

    (* Loop body *)
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SOME_FLAGS] THEN
    MATCH_MP_TAC LOOP_BODY_LEMMA_MEMSAFE THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES];

    (* Scalar loop *)
    REWRITE_TAC[ARITH_RULE `16 * 16 = 8 * 32`; ARITH_RULE `48 * 16 = 24 * 32`;
                GSYM SOME_FLAGS] THEN
    MATCH_MP_TAC SCALAR_LOOP_LEMMA_MEMSAFE THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN CONJ_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH lhand LENGTH_REJ_SAMPLE_LE o lhand o snd) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ARITH_TAC]);;

(* The combined theorem supplies both public views of the core. For the
   correctness view, choose the initial event log from the starting state. *)
let PROJECT_REJ_UNIFORM_CORE_TAC args initial_events =
  STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s0:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL (args @ [initial_events; `pc:num`])
    MLDSA_REJ_UNIFORM_CORRECT_MEMSAFE) THEN
  ASM_REWRITE_TAC[ensures] THEN
  DISCH_THEN(MP_TAC o SPEC `s0:x86state`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  SIMP_TAC[];;

let MLDSA_REJ_UNIFORM_CORRECT = prove
 (`forall res buf table (inlist:(24 word)list) pc.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, 324) (res, 1024) /\
    nonoverlapping (word pc, 324) (buf, 840) /\
    nonoverlapping (word pc, 324) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) (BUTLAST mldsa_rej_uniform_tmc) /\
              read RIP s = word pc /\
              C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list))
         (\s. read RIP s = word(pc + 323) /\
              let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
              let outlen = LENGTH outlist in
              C_RETURN s = word outlen /\
              read(memory :> bytes(res,4 * outlen)) s =
                num_of_wordlist outlist)
         (MAYCHANGE [RIP; RAX; RCX; R8; R9; R10] ,,
          MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4;
                     ZMM5; ZMM6; ZMM7; ZMM8; ZMM9; ZMM10; ZMM11;
                     ZMM12; ZMM13; ZMM14; ZMM15] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(res,1024)])`,

  let args = [`res:int64`; `buf:int64`; `table:int64`;
              `inlist:(24 word)list`] in
  MAP_EVERY X_GEN_TAC (args @ [`pc:num`]) THEN
  PROJECT_REJ_UNIFORM_CORE_TAC args `read events s0`);;

(* ========================================================================= *)
(* Coefficient bound on the abstract output list                             *)
(* SUB_LIST (0,256) (REJ_SAMPLE inlist). Every sampled coefficient is a      *)
(* valid ML-DSA element (val < q = 8380417). Proved directly from the        *)
(* FILTER shape of REJ_SAMPLE. Callers can specialize via EL / MEM_EL.       *)
(* ========================================================================= *)

let REJ_SAMPLE_COEFF_BOUND = prove
 (`forall (inlist:(24 word)list) c.
      MEM c (SUB_LIST(0,256) (REJ_SAMPLE inlist)) ==> val c < 8380417`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM (c:int32) (REJ_SAMPLE(inlist:(24 word)list))` MP_TAC THENL
   [MP_TAC(ISPECL [`REJ_SAMPLE(inlist:(24 word)list)`; `256`] SUB_LIST_TOPSPLIT) THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [SYM th]) THEN
    ASM_REWRITE_TAC[MEM_APPEND];
    REWRITE_TAC[REJ_SAMPLE; MEM_FILTER] THEN MESON_TAC[]]);;

(* Helper: val of a memory-resident 32-bit word = read of its 4 bytes.       *)
let VAL_READ_BYTES32 = prove
 (`forall (a:int64) (s:x86state).
      val(read (memory :> bytes32 a) s) = read(memory :> bytes(a,4)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC (ISPECL [`a:int64`;
                  `4:num`;
                  `(read (memory:(x86state,int64->byte)component) s):int64->byte`]
                 READ_BYTES_BOUND) THEN
  ARITH_TAC);;

(* x86 postcondition-strengthening lemma (analogue of aarch64/ENSURES_STRENGTHEN_POST) *)
let ENSURES_STRENGTHEN_POST_X86 = prove
 (`forall P (Q:x86state->bool) Q' R.
     ensures x86 P Q' R /\ (forall s. Q' s ==> Q s) ==> ensures x86 P Q R`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ensures] THEN MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `s0:x86state` THEN MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MP_TAC(BETA_RULE(ISPECL [`x86`;
    `\s':x86state. (Q':x86state->bool) s' /\ (R:x86state->x86state->bool) (s0:x86state) s'`;
    `\s':x86state. (Q:x86state->bool) s' /\ (R:x86state->x86state->bool) (s0:x86state) s'`]
    EVENTUALLY_MONO)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; MESON_TAC[]]);;

(* Bridge: when a contiguous memory region equals num_of_wordlist of an      *)
(* int32 list, the i-th 32-bit element read back equals the list's i-th     *)
(* element (as num).                                                        *)
let VAL_READ_BYTES32_FROM_WORDLIST = prove
 (`forall (outlist:int32 list) (a:int64) (s:x86state) i.
      i < LENGTH outlist /\
      read(memory :> bytes(a, 4 * LENGTH outlist)) s = num_of_wordlist outlist
      ==> val(read(memory :> bytes32(word_add a (word(4 * i)))) s) =
          val(EL i outlist)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_READ_BYTES32] THEN
  SUBGOAL_THEN
    `read(memory :> bytes(word_add a (word (4 * i)),4)) s =
     read(memory :> bytes(a:int64,4 * LENGTH(outlist:int32 list))) s
       DIV 2 EXP (8 * (4 * i)) MOD 2 EXP (8 * 4)`
  SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD; READ_BYTES_DIV] THEN
    SUBGOAL_THEN `MIN (4 * LENGTH(outlist:int32 list) - 4 * i) 4 = 4`
    SUBST1_TAC THENL
     [UNDISCH_TAC `i < LENGTH(outlist:int32 list)` THEN ARITH_TAC;
      REFL_TAC];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`outlist:int32 list`; `i:num`]
                  (INST_TYPE [`:32`,`:N`] EL_NUM_OF_WORDLIST)) THEN
    ASM_REWRITE_TAC[DIMINDEX_32] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32;
                ARITH_RULE `8 * 4 * i = 32 * i`;
                ARITH_RULE `8 * 4 = 32`]]);;

(* Strengthened core correctness: adds per-coefficient bound, matching the  *)
(* CBMC contract `ensures(array_bound(buf, 0, len, 0, 8380417))`.           *)
let MLDSA_REJ_UNIFORM_CORRECT_BOUND = prove
 (`forall res buf table (inlist:(24 word)list) pc.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, 324) (res, 1024) /\
    nonoverlapping (word pc, 324) (buf, 840) /\
    nonoverlapping (word pc, 324) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) (BUTLAST mldsa_rej_uniform_tmc) /\
              read RIP s = word pc /\
              C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list))
         (\s. read RIP s = word(pc + 323) /\
              let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
              let outlen = LENGTH outlist in
              C_RETURN s = word outlen /\
              read(memory :> bytes(res,4 * outlen)) s =
                num_of_wordlist outlist /\
              (forall i. i < outlen
                   ==> val(read(memory :> bytes32
                                 (word_add res (word(4 * i)))) s) < 8380417))
         (MAYCHANGE [RIP; RAX; RCX; R8; R9; R10] ,,
          MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4;
                     ZMM5; ZMM6; ZMM7; ZMM8; ZMM9; ZMM10; ZMM11;
                     ZMM12; ZMM13; ZMM14; ZMM15] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(res,1024)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_STRENGTHEN_POST_X86 THEN
  EXISTS_TAC
   `\s:x86state.
      read RIP s = word(pc + 323) /\
      (let outlist = SUB_LIST(0,256) (REJ_SAMPLE (inlist:(24 word)list)) in
       let outlen = LENGTH outlist in
       C_RETURN s = word outlen /\
       read(memory :> bytes(res:int64,4 * outlen)) s =
         num_of_wordlist outlist)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MLDSA_REJ_UNIFORM_CORRECT THEN ASM_REWRITE_TAC[];
    BETA_TAC THEN GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
      [`SUB_LIST(0,256) (REJ_SAMPLE (inlist:(24 word)list))`;
       `res:int64`; `s:x86state`; `i:num`]
      VAL_READ_BYTES32_FROM_WORDLIST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC REJ_SAMPLE_COEFF_BOUND THEN
    EXISTS_TAC `inlist:(24 word)list` THEN
    MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* SUBROUTINE_CORRECT variants (standard x86_64 ABI).                        *)
(*                                                                           *)
(* These specifications must be kept in sync with the CBMC contract in       *)
(* dev/x86_64/src/arith_native_x86_64.h / mldsa/src/native/x86_64/src/       *)
(* arith_native_x86_64.h for mld_rej_uniform_avx2_asm.                       *)
(* ========================================================================= *)

let MLDSA_REJ_UNIFORM_NOIBT_SUBROUTINE_CORRECT = prove
 (`forall res buf table (inlist:(24 word)list) pc stackpointer returnaddress.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_tmc) (res, 1024) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_tmc) (buf, 840) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_tmc) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048) /\
    nonoverlapping (stackpointer, 8) (res, 1024) /\
    nonoverlapping (stackpointer, 8) (buf, 840) /\
    nonoverlapping (stackpointer, 8) (table, 2048) /\
    nonoverlapping (stackpointer, 8) (word pc, LENGTH mldsa_rej_uniform_tmc)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mldsa_rej_uniform_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list))
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              (let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
               let outlen = LENGTH outlist in
               C_RETURN s = word outlen /\
               read(memory :> bytes(res,4 * outlen)) s =
                 num_of_wordlist outlist /\
               (forall i. i < outlen
                    ==> val(read(memory :> bytes32
                                  (word_add res (word(4 * i)))) s) < 8380417)))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,1024)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC mldsa_rej_uniform_tmc
    MLDSA_REJ_UNIFORM_CORRECT_BOUND);;

let MLDSA_REJ_UNIFORM_SUBROUTINE_CORRECT = prove
 (`forall res buf table (inlist:(24 word)list) pc stackpointer returnaddress.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_mc) (res, 1024) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_mc) (buf, 840) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_mc) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048) /\
    nonoverlapping (stackpointer, 8) (res, 1024) /\
    nonoverlapping (stackpointer, 8) (buf, 840) /\
    nonoverlapping (stackpointer, 8) (table, 2048) /\
    nonoverlapping (stackpointer, 8) (word pc, LENGTH mldsa_rej_uniform_mc)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mldsa_rej_uniform_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list))
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              (let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
               let outlen = LENGTH outlist in
               C_RETURN s = word outlen /\
               read(memory :> bytes(res,4 * outlen)) s =
                 num_of_wordlist outlist /\
               (forall i. i < outlen
                    ==> val(read(memory :> bytes32
                                  (word_add res (word(4 * i)))) s) < 8380417)))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,1024)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE MLDSA_REJ_UNIFORM_NOIBT_SUBROUTINE_CORRECT));;


let MLDSA_REJ_UNIFORM_MEMSAFE = prove
 (`forall res buf table (inlist:(24 word)list) e pc.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, 324) (res, 1024) /\
    nonoverlapping (word pc, 324) (buf, 840) /\
    nonoverlapping (word pc, 324) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) (BUTLAST mldsa_rej_uniform_tmc) /\
              read RIP s = word pc /\
              C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
              read events s = e)
         (\s. read RIP s = word(pc + 323) /\
              (exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [buf,840; table,2048]
                   [res,1024]))
         (MAYCHANGE [RIP; RAX; RCX; R8; R9; R10] ,,
          MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4;
                     ZMM5; ZMM6; ZMM7; ZMM8; ZMM9; ZMM10; ZMM11;
                     ZMM12; ZMM13; ZMM14; ZMM15] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(res,1024)])`,
  let args = [`res:int64`; `buf:int64`; `table:int64`;
              `inlist:(24 word)list`] in
  MAP_EVERY X_GEN_TAC (args @ [`e:(uarch_event)list`; `pc:num`]) THEN
  PROJECT_REJ_UNIFORM_CORE_TAC args `e:(uarch_event)list`);;

(* ------------------------------------------------------------------------- *)
(* Subroutine variants for memory safety.                                    *)
(* ------------------------------------------------------------------------- *)

let MLDSA_REJ_UNIFORM_NOIBT_SUBROUTINE_SAFE = time prove
 (`forall res buf table (inlist:(24 word)list) e pc stackpointer returnaddress.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_tmc) (res, 1024) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_tmc) (buf, 840) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_tmc) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048) /\
    nonoverlapping (stackpointer, 8) (res, 1024) /\
    nonoverlapping (stackpointer, 8) (buf, 840) /\
    nonoverlapping (stackpointer, 8) (table, 2048) /\
    nonoverlapping (stackpointer, 8) (word pc, LENGTH mldsa_rej_uniform_tmc)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mldsa_rej_uniform_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              (exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [buf,840; table,2048; stackpointer,8]
                   [res,1024]))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,1024)])`,
  X86_PROMOTE_RETURN_NOSTACK_TAC mldsa_rej_uniform_tmc
    MLDSA_REJ_UNIFORM_MEMSAFE THEN
  DISCHARGE_MEMSAFE_TAC);;

let MLDSA_REJ_UNIFORM_SUBROUTINE_SAFE = time prove
 (`forall res buf table (inlist:(24 word)list) e pc stackpointer returnaddress.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_mc) (res, 1024) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_mc) (buf, 840) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_mc) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048) /\
    nonoverlapping (stackpointer, 8) (res, 1024) /\
    nonoverlapping (stackpointer, 8) (buf, 840) /\
    nonoverlapping (stackpointer, 8) (table, 2048) /\
    nonoverlapping (stackpointer, 8) (word pc, LENGTH mldsa_rej_uniform_mc)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mldsa_rej_uniform_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              (exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [buf,840; table,2048; stackpointer,8]
                   [res,1024]))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,1024)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE MLDSA_REJ_UNIFORM_NOIBT_SUBROUTINE_SAFE));;

(* ========================================================================= *)
(* Windows ABI variants.                                                     *)
(* ========================================================================= *)

let mldsa_rej_uniform_windows_mc = define_from_elf "mldsa_rej_uniform_windows_mc"
      "x86/mldsa/mldsa_rej_uniform_VARIABLE_TIME.obj";;

let mldsa_rej_uniform_windows_tmc =
  define_trimmed "mldsa_rej_uniform_windows_tmc" mldsa_rej_uniform_windows_mc;;

let MLDSA_REJ_UNIFORM_WINDOWS_TMC_EXEC =
  X86_MK_EXEC_RULE mldsa_rej_uniform_windows_tmc;;

(* No-bound helper: identical postcondition to the SysV core lifted to the    *)
(* Windows ABI. The per-coefficient bound is added below via                  *)
(* ENSURES_STRENGTHEN_POST_X86, matching the MLDSA_REJ_UNIFORM_CORRECT_BOUND  *)
(* strengthening of MLDSA_REJ_UNIFORM_CORRECT.                                *)
let MLDSA_REJ_UNIFORM_NOIBT_WINDOWS_SUBROUTINE_CORRECT_NOBOUND = prove
 (`forall res buf table (inlist:(24 word)list) pc stackpointer returnaddress.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_tmc) (res, 1024) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_tmc) (buf, 840) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_tmc) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (res, 1024) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (buf, 840) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (table, 2048) /\
    nonoverlapping (word_sub stackpointer (word 176), 184)
                   (word pc, LENGTH mldsa_rej_uniform_windows_tmc)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mldsa_rej_uniform_windows_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list))
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              (let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
               let outlen = LENGTH outlist in
               WINDOWS_C_RETURN s = word outlen /\
               read(memory :> bytes(res,4 * outlen)) s =
                 num_of_wordlist outlist))
         (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,1024)] ,,
          MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176)])`,
  REPLICATE_TAC 5 GEN_TAC THEN
  WORD_FORALL_OFFSET_TAC 176 THEN REPEAT GEN_TAC THEN

  REWRITE_TAC[fst MLDSA_REJ_UNIFORM_WINDOWS_TMC_EXEC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WINDOWS_C_ARGUMENTS; WINDOWS_C_RETURN] THEN
  REWRITE_TAC[WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN

  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "init_xmm6" `ZMM6 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm7" `ZMM7 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm8" `ZMM8 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm9" `ZMM9 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm10" `ZMM10 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm11" `ZMM11 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm12" `ZMM12 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm13" `ZMM13 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm14" `ZMM14 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm15" `ZMM15 :> bottomhalf :> bottomhalf` THEN

  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM
    [YMM6;YMM7;YMM8;YMM9;YMM10;YMM11;YMM12;YMM13;YMM14;YMM15]) THEN

  GHOST_INTRO_TAC `init_ymm6:int256` `read YMM6` THEN
  GHOST_INTRO_TAC `init_ymm7:int256` `read YMM7` THEN
  GHOST_INTRO_TAC `init_ymm8:int256` `read YMM8` THEN
  GHOST_INTRO_TAC `init_ymm9:int256` `read YMM9` THEN
  GHOST_INTRO_TAC `init_ymm10:int256` `read YMM10` THEN
  GHOST_INTRO_TAC `init_ymm11:int256` `read YMM11` THEN
  GHOST_INTRO_TAC `init_ymm12:int256` `read YMM12` THEN
  GHOST_INTRO_TAC `init_ymm13:int256` `read YMM13` THEN
  GHOST_INTRO_TAC `init_ymm14:int256` `read YMM14` THEN
  GHOST_INTRO_TAC `init_ymm15:int256` `read YMM15` THEN

  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN

  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC MLDSA_REJ_UNIFORM_WINDOWS_TMC_EXEC (1--16) THEN

  MP_TAC(SPECL
    [`res:int64`; `buf:int64`; `table:int64`;
     `inlist:(24 word)list`; `pc + 95`]
    MLDSA_REJ_UNIFORM_CORRECT) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN

  X86_BIGSTEP_TAC MLDSA_REJ_UNIFORM_WINDOWS_TMC_EXEC "s17" THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
     (BYTES_LOADED_SUBPROGRAM_RULE mldsa_rej_uniform_windows_tmc
     (REWRITE_RULE[BUTLAST_CLAUSES]
      (AP_TERM `BUTLAST:byte list->byte list` mldsa_rej_uniform_tmc))
     95));
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV))] THEN

  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV let_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[C_RETURN]) THEN
  ABBREV_TAC
    `outlen = LENGTH (SUB_LIST (0,256) (REJ_SAMPLE (inlist:(24 word)list)))` THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN

  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s17`;
    `ymm7_epilog = read YMM7 s17`;
    `ymm8_epilog = read YMM8 s17`;
    `ymm9_epilog = read YMM9 s17`;
    `ymm10_epilog = read YMM10 s17`;
    `ymm11_epilog = read YMM11 s17`;
    `ymm12_epilog = read YMM12 s17`;
    `ymm13_epilog = read YMM13 s17`;
    `ymm14_epilog = read YMM14 s17`;
    `ymm15_epilog = read YMM15 s17`] THEN

  X86_STEPS_TAC MLDSA_REJ_UNIFORM_WINDOWS_TMC_EXEC (18--31) THEN

  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let MLDSA_REJ_UNIFORM_NOIBT_WINDOWS_SUBROUTINE_CORRECT = prove
 (`forall res buf table (inlist:(24 word)list) pc stackpointer returnaddress.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_tmc) (res, 1024) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_tmc) (buf, 840) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_tmc) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (res, 1024) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (buf, 840) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (table, 2048) /\
    nonoverlapping (word_sub stackpointer (word 176), 184)
                   (word pc, LENGTH mldsa_rej_uniform_windows_tmc)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mldsa_rej_uniform_windows_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list))
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              (let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
               let outlen = LENGTH outlist in
               WINDOWS_C_RETURN s = word outlen /\
               read(memory :> bytes(res,4 * outlen)) s =
                 num_of_wordlist outlist /\
               (forall i. i < outlen
                    ==> val(read(memory :> bytes32
                                  (word_add res (word(4 * i)))) s) < 8380417)))
         (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,1024)] ,,
          MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_STRENGTHEN_POST_X86 THEN
  EXISTS_TAC
   `\s:x86state.
      read RIP s = returnaddress /\
      read RSP s = word_add stackpointer (word 8) /\
      (let outlist = SUB_LIST(0,256) (REJ_SAMPLE (inlist:(24 word)list)) in
       let outlen = LENGTH outlist in
       WINDOWS_C_RETURN s = word outlen /\
       read(memory :> bytes(res:int64,4 * outlen)) s =
         num_of_wordlist outlist)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MLDSA_REJ_UNIFORM_NOIBT_WINDOWS_SUBROUTINE_CORRECT_NOBOUND THEN
    ASM_REWRITE_TAC[];
    BETA_TAC THEN GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
      [`SUB_LIST(0,256) (REJ_SAMPLE (inlist:(24 word)list))`;
       `res:int64`; `s:x86state`; `i:num`]
      VAL_READ_BYTES32_FROM_WORDLIST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC REJ_SAMPLE_COEFF_BOUND THEN
    EXISTS_TAC `inlist:(24 word)list` THEN
    MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[]]);;

let MLDSA_REJ_UNIFORM_WINDOWS_SUBROUTINE_CORRECT = prove
 (`forall res buf table (inlist:(24 word)list) pc stackpointer returnaddress.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_mc) (res, 1024) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_mc) (buf, 840) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_mc) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (res, 1024) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (buf, 840) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (table, 2048) /\
    nonoverlapping (word_sub stackpointer (word 176), 184)
                   (word pc, LENGTH mldsa_rej_uniform_windows_mc)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mldsa_rej_uniform_windows_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list))
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              (let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
               let outlen = LENGTH outlist in
               WINDOWS_C_RETURN s = word outlen /\
               read(memory :> bytes(res,4 * outlen)) s =
                 num_of_wordlist outlist /\
               (forall i. i < outlen
                    ==> val(read(memory :> bytes32
                                  (word_add res (word(4 * i)))) s) < 8380417)))
         (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,1024)] ,,
          MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE MLDSA_REJ_UNIFORM_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the Windows ABI version.                                 *)
(*                                                                           *)
(* The Windows wrapper is proved manually (rather than via                   *)
(* WINDOWS_X86_WRAP_STACK_TAC, whose non-safety path cannot carry an         *)
(* (exists e2. memaccess_inbounds e2 ...) postcondition): step the           *)
(* prologue, apply the SystemV-body MLDSA_REJ_UNIFORM_MEMSAFE to the         *)
(* current event trace, step the epilogue, then discharge the combined       *)
(* in-bounds obligation. The in-bounds regions add the 184-byte register     *)
(* spill area on the stack to the SystemV [buf; table] / [res] sets.         *)
(* ------------------------------------------------------------------------- *)

let MLDSA_REJ_UNIFORM_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`forall res buf table (inlist:(24 word)list) e pc stackpointer returnaddress.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_tmc) (res, 1024) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_tmc) (buf, 840) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_tmc) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (res, 1024) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (buf, 840) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (table, 2048) /\
    nonoverlapping (word_sub stackpointer (word 176), 184)
                   (word pc, LENGTH mldsa_rej_uniform_windows_tmc)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mldsa_rej_uniform_windows_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              (exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [buf,840; table,2048; word_sub stackpointer (word 176),184]
                   [res,1024; word_sub stackpointer (word 176),176]))
         (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,1024)] ,,
          MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176)])`,
  REPLICATE_TAC 6 GEN_TAC THEN
  WORD_FORALL_OFFSET_TAC 176 THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[fst MLDSA_REJ_UNIFORM_WINDOWS_TMC_EXEC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WINDOWS_C_ARGUMENTS; WINDOWS_C_RETURN] THEN
  REWRITE_TAC[WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN

  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "init_xmm6" `ZMM6 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm7" `ZMM7 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm8" `ZMM8 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm9" `ZMM9 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm10" `ZMM10 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm11" `ZMM11 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm12" `ZMM12 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm13" `ZMM13 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm14" `ZMM14 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm15" `ZMM15 :> bottomhalf :> bottomhalf` THEN

  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM
    [YMM6;YMM7;YMM8;YMM9;YMM10;YMM11;YMM12;YMM13;YMM14;YMM15]) THEN

  GHOST_INTRO_TAC `init_ymm6:int256` `read YMM6` THEN
  GHOST_INTRO_TAC `init_ymm7:int256` `read YMM7` THEN
  GHOST_INTRO_TAC `init_ymm8:int256` `read YMM8` THEN
  GHOST_INTRO_TAC `init_ymm9:int256` `read YMM9` THEN
  GHOST_INTRO_TAC `init_ymm10:int256` `read YMM10` THEN
  GHOST_INTRO_TAC `init_ymm11:int256` `read YMM11` THEN
  GHOST_INTRO_TAC `init_ymm12:int256` `read YMM12` THEN
  GHOST_INTRO_TAC `init_ymm13:int256` `read YMM13` THEN
  GHOST_INTRO_TAC `init_ymm14:int256` `read YMM14` THEN
  GHOST_INTRO_TAC `init_ymm15:int256` `read YMM15` THEN

  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN

  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC MLDSA_REJ_UNIFORM_WINDOWS_TMC_EXEC (1--16) THEN

  W(fun (asl,w) ->
    let current_events =
      List.filter_map (fun (_,ath) ->
        let t = concl ath in
        if is_eq t &&
           (try let f,a = strip_comb (lhs t) in
                fst(dest_const f)="read" && length a = 2 &&
                (try fst(dest_const(hd a))="events" with _ -> false)
            with _ -> false)
        then Some (rhs t) else None) asl in
    if length current_events <> 1 then failwith "expected one read events"
    else
      MP_TAC(SPECL
        [`res:int64`; `buf:int64`; `table:int64`;
         `inlist:(24 word)list`; hd current_events; `pc + 95`]
        MLDSA_REJ_UNIFORM_MEMSAFE)) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN

  X86_BIGSTEP_TAC MLDSA_REJ_UNIFORM_WINDOWS_TMC_EXEC "s17" THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
     (BYTES_LOADED_SUBPROGRAM_RULE mldsa_rej_uniform_windows_tmc
     (REWRITE_RULE[BUTLAST_CLAUSES]
      (AP_TERM `BUTLAST:byte list->byte list` mldsa_rej_uniform_tmc))
     95));
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV))] THEN

  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s17`;
    `ymm7_epilog = read YMM7 s17`;
    `ymm8_epilog = read YMM8 s17`;
    `ymm9_epilog = read YMM9 s17`;
    `ymm10_epilog = read YMM10 s17`;
    `ymm11_epilog = read YMM11 s17`;
    `ymm12_epilog = read YMM12 s17`;
    `ymm13_epilog = read YMM13 s17`;
    `ymm14_epilog = read YMM14 s17`;
    `ymm15_epilog = read YMM15 s17`] THEN

  X86_STEPS_TAC MLDSA_REJ_UNIFORM_WINDOWS_TMC_EXEC (18--31) THEN

  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  (* With the volatile-only body, the tightened MAYCHANGE frame is discharged
     automatically by ASM_REWRITE_TAC, so only the memsafe existential may
     remain; handle both the split and the already-reduced goal shapes. *)
  FIRST
   [CONJ_TAC THENL
     [DISCHARGE_MEMSAFE_TAC;
      REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST];
    DISCHARGE_MEMSAFE_TAC]);;

let MLDSA_REJ_UNIFORM_WINDOWS_SUBROUTINE_SAFE = time prove
 (`forall res buf table (inlist:(24 word)list) e pc stackpointer returnaddress.
    LENGTH inlist = 280 /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_mc) (res, 1024) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_mc) (buf, 840) /\
    nonoverlapping (word pc, LENGTH mldsa_rej_uniform_windows_mc) (table, 2048) /\
    nonoverlapping (res, 1024) (buf, 840) /\
    nonoverlapping (res, 1024) (table, 2048) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (res, 1024) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (buf, 840) /\
    nonoverlapping (word_sub stackpointer (word 176), 184) (table, 2048) /\
    nonoverlapping (word_sub stackpointer (word 176), 184)
                   (word pc, LENGTH mldsa_rej_uniform_windows_mc)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mldsa_rej_uniform_windows_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; buf; table] s /\
              read(memory :> bytes(buf,840)) s = num_of_wordlist inlist /\
              read(memory :> bytes(table,2048)) s =
                num_of_wordlist(mldsa_rej_uniform_table:byte list) /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              (exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [buf,840; table,2048; word_sub stackpointer (word 176),184]
                   [res,1024; word_sub stackpointer (word 176),176]))
         (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,1024)] ,,
          MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE MLDSA_REJ_UNIFORM_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
