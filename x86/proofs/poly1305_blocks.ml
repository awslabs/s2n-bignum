(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Poly1305 absorption of n full blocks with 64-bit limbs.                   *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/poly1305.ml";;

(**** print_literal_from_elf "x86/chacha/poly1305_blocks.o";;
 ****)

let poly1305_blocks_mc = define_assert_from_elf
  "poly1305_blocks_mc" "x86/chacha/poly1305_blocks.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x85; 0xc9;        (* TEST (% rcx) (% rcx) *)
  0x0f; 0x84; 0xa1; 0x00; 0x00; 0x00;
                           (* JE (Imm32 (word 161)) *)
  0x4c; 0x8b; 0x07;        (* MOV (% r8) (Memop Quadword (%% (rdi,0))) *)
  0x4c; 0x8b; 0x4f; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rdi,8))) *)
  0x4c; 0x8b; 0x57; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rdi,16))) *)
  0x4c; 0x8b; 0x5f; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rdi,24))) *)
  0x4c; 0x8b; 0x67; 0x20;  (* MOV (% r12) (Memop Quadword (%% (rdi,32))) *)
  0x4d; 0x89; 0xe5;        (* MOV (% r13) (% r12) *)
  0x49; 0xc1; 0xed; 0x02;  (* SHR (% r13) (Imm8 (word 2)) *)
  0x4d; 0x01; 0xe5;        (* ADD (% r13) (% r12) *)
  0x4c; 0x03; 0x06;        (* ADD (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x13; 0x4e; 0x08;  (* ADC (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x49; 0x83; 0xd2; 0x01;  (* ADC (% r10) (Imm8 (word 1)) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc6;        (* MOV (% r14) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd0;        (* MOV (% rax) (% r10) *)
  0x49; 0x0f; 0xaf; 0xc5;  (* IMUL (% rax) (% r13) *)
  0x4d; 0x0f; 0xaf; 0xd3;  (* IMUL (% r10) (% r11) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x49; 0x89; 0xe9;        (* MOV (% r9) (% rbp) *)
  0x4d; 0x01; 0xf1;        (* ADD (% r9) (% r14) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xda;        (* MOV (% r10) (% rbx) *)
  0x49; 0x83; 0xe2; 0x03;  (* AND (% r10) (Imm8 (word 3)) *)
  0x48; 0xc1; 0xeb; 0x02;  (* SHR (% rbx) (Imm8 (word 2)) *)
  0x48; 0x8d; 0x04; 0x9b;  (* LEA (% rax) (%%% (rbx,2,rbx)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x83; 0xc6; 0x10;  (* ADD (% rsi) (Imm8 (word 16)) *)
  0x48; 0xff; 0xc9;        (* DEC (% rcx) *)
  0x75; 0x87;              (* JNE (Imm8 (word 135)) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
];;

let poly1305_blocks_tmc = define_trimmed
  "poly1305_blocks_tmc" poly1305_blocks_mc;;

let POLY1305_BLOCKS_EXEC = X86_MK_CORE_EXEC_RULE poly1305_blocks_tmc;;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let POLY1305_READ_BLOCK = prove
 (`!m n (ms:int128 list) i s.
        read (memory :> bytes(m,16 * n)) s = num_of_wordlist ms /\
        LENGTH ms = n /\ i < n
        ==> read (memory :> bytes128(word_add m (word(16 * i)))) s =
            EL i ms`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:int64`; `n:num`; `16 * n`; `ms:int128 list`;
                 `s:x86state`] WORDLIST_FROM_MEMORY_EQ_ALT) THEN
  REWRITE_TAC[DIMINDEX_128] THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[EL_WORDLIST_FROM_MEMORY] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  REWRITE_TAC[BYTES128_WBYTES]);;

let POLY1305_CLAMPED_LIMBS = prove
 (`!(r0:int64) (r1:int64).
        val(poly1305_clamp(word(val r0 + 2 EXP 64 * val r1))) =
        val r0 + 2 EXP 64 * val r1
        ==> val r0 < 2 EXP 60 /\ val r1 < 2 EXP 60 /\ 4 divides val r1`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `val(r0:int64) + 2 EXP 64 * val(r1:int64) = val(word_join r1 r0:int128)`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC(MESON[MOD_LT] `x < n /\ y = x ==> y = x MOD n`) THEN
    MP_TAC(ISPEC `r0:int64` VAL_BOUND) THEN
    MP_TAC(ISPEC `r1:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[WORD_VAL; VAL_EQ; poly1305_clamp]] THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `word_subword:int128->num#num->int64` th)) THEN
  DISCH_THEN(fun th -> MP_TAC(AP_THM th `(0,64)`) THEN
                       MP_TAC(AP_THM th `(64,64)`)) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_BLAST) THEN
  REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ONCE_ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH lhand VAL_WORD_AND_LE o lhand o snd) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC;
    ONCE_ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH lhand VAL_WORD_AND_LE o lhand o snd) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC;
    REWRITE_TAC[DIVIDES_MOD] THEN ONCE_ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `4 = 2 EXP 2`; GSYM VAL_WORD_AND_MASK_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[VAL_EQ_0] THEN CONV_TAC WORD_BLAST]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the core loop.                                             *)
(* ------------------------------------------------------------------------- *)

let poly1305_is_acc th =
  can (term_match [] `&2 pow 64 * c + h:real = x`) (concl th);;

let POLY1305_ASSUM_BY t (asl,w) = snd(find (fun (_,th) -> concl th = t) asl);;

let POLY1305_IDENT_TAC =
  ASM_REWRITE_TAC[POLY1305_P_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[GSYM REAL_OF_NUM_CLAUSES] o
    check (fun th ->
    concl th =
    `val(sum_s27:int64) = val sum_s27 DIV 4 * 4 + val sum_s27 MOD 4`)) THEN
  W(fun (asl,w) -> MP_TAC(end_itlist CONJ
    (map (REWRITE_RULE[GSYM REAL_OF_NUM_CLAUSES])
     (filter (fun th -> poly1305_is_acc th ||
        can (term_match [] `&(bitval b) = &0`) (concl th))
      (map snd asl))))) THEN
  REAL_ARITH_TAC;;

let POLY1305_CONG_LEMMA = NUMBER_RULE
 `!g x s r v k b p:num.
    g + x = s /\ s * r = v + p * k /\ (g == b) (mod p)
    ==> (v == (b + x) * r) (mod p)`;;

let POLY1305_BLOCKS_CORRECT = prove
 (`!st m n h r ms pc.
        nonoverlapping (word pc,0xbe) (st,24) /\
        h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
        LENGTH ms = val n
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST poly1305_blocks_tmc) /\
                  read RIP s = word(pc + 0x8) /\
                  C_ARGUMENTS [st; m; n] s /\
                  bignum_from_memory(st,3) s = h /\
                  bignum_from_memory(word_add st (word 24),2) s = r /\
                  read (memory :> bytes(m,16 * val n)) s = num_of_wordlist ms)
             (\s. read RIP s = word(pc + 0xb5) /\
                  bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
                  bignum_from_memory(st,3) s MOD poly1305_p =
                  poly1305_blocks r h ms MOD poly1305_p)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI;
                         R8; R9; R10; R11; R12; R13; R14] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(st,24)])`,
  MAP_EVERY X_GEN_TAC [`st:int64`; `m:int64`; `n:int64`; `h:num`; `r:num`;
                      `ms:int128 list`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
  REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
  GHOST_INTRO_TAC `h0:int64` `read (memory :> bytes64 st)` THEN
  GHOST_INTRO_TAC `h1:int64`
   `read (memory :> bytes64 (word_add st (word 8)))` THEN
  GHOST_INTRO_TAC `h2:int64`
   `read (memory :> bytes64 (word_add st (word 16)))` THEN
  GHOST_INTRO_TAC `r0:int64`
   `read (memory :> bytes64 (word_add st (word 24)))` THEN
  GHOST_INTRO_TAC `r1:int64`
   `read (memory :> bytes64 (word_add st (word 32)))` THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  SUBGOAL_THEN `val(h2:int64) < 8` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_binary "<" o concl)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (CONV_RULE NUM_REDUCE_CONV POLY1305_CLAMPED_LIMBS)) THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(n:int64) = 0` THENL
   [SUBGOAL_THEN `ms:int128 list = []` SUBST1_TAC THENL
     [ASM_MESON_TAC[LENGTH_EQ_NIL]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC POLY1305_BLOCKS_EXEC (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[poly1305_blocks] THEN
    UNDISCH_TAC `val(h2:int64) < 8` THEN
    MP_TAC(ISPEC `h0:int64` VAL_BOUND_64) THEN
    MP_TAC(ISPEC `h1:int64` VAL_BOUND_64) THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `sr1:int64 = word_add (word_ushr r1 2) r1` THEN
  ENSURES_WHILE_PUP_TAC `val(n:int64)` `pc + 0x31` `pc + 0xa8`
   `\i s. (read RDI s = st /\
           read RSI s = word_add m (word(16 * i)) /\
           read RCX s = word(val(n:int64) - i) /\
           read R11 s = r0 /\ read R12 s = r1 /\
           read R13 s = sr1 /\
           read (memory :> bytes(m,16 * val n)) s = num_of_wordlist ms /\
           val(read R10 s) < 8 /\
           (val(read R8 s) + 2 EXP 64 * val(read R9 s) +
            2 EXP 128 * val(read R10 s)) MOD poly1305_p =
           poly1305_blocks (val r0 + 2 EXP 64 * val r1)
                           (val(h0:int64) + 2 EXP 64 * val(h1:int64) +
                            2 EXP 128 * val(h2:int64))
                           (list_of_seq (\j. EL j (ms:int128 list)) i)
           MOD poly1305_p) /\
          (read ZF s <=> i = val n)` THEN
  REPEAT CONJ_TAC THENL
 [ASM_REWRITE_TAC[];

  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC POLY1305_BLOCKS_EXEC (1--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; WORD_VAL; list_of_seq;
              poly1305_blocks] THEN
  CONV_TAC NUM_REDUCE_CONV;

  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `g0:int64` `read R8` THEN
  GHOST_INTRO_TAC `g1:int64` `read R9` THEN
  GHOST_INTRO_TAC `g2:int64` `read R10` THEN
  GHOST_INTRO_TAC `mp:int64` `read RSI` THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> lhs(concl th) = `mp:int64`)) THEN
  MP_TAC(SPECL [`m:int64`; `val(n:int64)`; `ms:int128 list`; `i:num`]
    POLY1305_READ_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th -> rhs(concl th) = `mp:int64`)) THEN
  DISCH_THEN(fun th ->
    ENSURES_INIT_TAC "s0" THEN MP_TAC(SPEC `s0:x86state` th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  ABBREV_TAC `blk:int128 = EL i ms` THEN
  ABBREV_TAC `mlo = read (memory :> bytes64 mp) s0` THEN
  ABBREV_TAC `mhi = read (memory :> bytes64 (word_add mp (word 8))) s0` THEN
  DISCH_TAC THEN
  X86_ACCSTEPS_TAC POLY1305_BLOCKS_EXEC
   [1;2;3;5;9;13;14;15;17;18;19;23;24;26;27;32;33;34] (1--36) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `word_sub (word (val(n:int64) - i)) (word 1):int64 =
    word (val n - (i + 1))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `val(n:int64) - i = (val n - (i + 1)) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `val(word (val(n:int64) - (i + 1)):int64) = val n - (i + 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `n:int64` VAL_BOUND_64) THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "mp" THEN
    REWRITE_TAC[ARITH_RULE `16 * (i + 1) = 16 * i + 16`; WORD_ADD] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `c /\ (a /\ b) ==> a /\ b /\ c`) THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (free_in `s36:x86state` o concl))) THEN
  SUBGOAL_THEN `~carry_s3 /\ val(sum_s3:int64) <= 9` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (free_in `carry_s3:bool` o concl)) THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    BOOL_CASES_TAC `carry_s3:bool` THEN BOOL_CASES_TAC `carry_s2:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:num` o REWRITE_RULE[divides] o
    check (can (term_match [] `4 divides n`) o concl)) THEN
  SUBGOAL_THEN `k < 2 EXP 58` ASSUME_TAC THENL
   [UNDISCH_TAC `val(r1:int64) < 1152921504606846976` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(sr1:int64) = 5 * k` ASSUME_TAC THENL
   [EXPAND_TAC "sr1" THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_USHR; DIMINDEX_64] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[ARITH_RULE `2 EXP 2 = 4`; DIV_MULT; ARITH_EQ] THEN
    MATCH_MP_TAC(MESON[MOD_LT] `x < n /\ y = x ==> y MOD n = x`) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_mul sum_s3 sr1:int64) = val sum_s3 * val sr1 /\
    val(word_mul sum_s3 r0:int64) = val sum_s3 * val r0`
  (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
   [REWRITE_TAC[VAL_WORD_MUL; DIMINDEX_64] THEN CONJ_TAC THEN
    MATCH_MP_TAC MOD_LT THENL
     [TRANS_TAC LET_TRANS `9 * val(sr1:int64)`;
      TRANS_TAC LET_TRANS `9 * val(r0:int64)`] THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  W(fun gl ->
   let r1th = POLY1305_ASSUM_BY `val(r1:int64) = 4 * k` gl
   and sr1th = POLY1305_ASSUM_BY `val(sr1:int64) = 5 * k` gl
   and c3th = POLY1305_ASSUM_BY `~carry_s3` gl in
   RULE_ASSUM_TAC(fun th -> if poly1305_is_acc th then
       REWRITE_RULE[r1th; sr1th; c3th; BITVAL_CLAUSES;
                    GSYM REAL_OF_NUM_MUL] th
       else th)) THEN
  SUBGOAL_THEN
   `&(val(g2:int64)) <= &7 /\ &k <= &(2 EXP 58 - 1) /\
    &(val(r0:int64)) <= &(2 EXP 60 - 1) /\ &(val(sum_s3:int64)) <= &9`
  MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun bth ->
    let boths = map (CONV_RULE NUM_REDUCE_CONV) (CONJUNCTS bth) in
    ACCUMULATOR_ASSUM_LIST(fun ths ->
      let dec = GEN_DECARRY_RULE boths ths in
      let eth = (PURE_REWRITE_CONV dec THENC REAL_POLY_CONV)
                `&(val(sum_s27:int64))` in
      let bth = BOUNDER_RULE boths (rhs(concl eth)) in
      MAP_EVERY ASSUME_TAC dec THEN MP_TAC(CONJ eth bth))) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `val(sum_s27:int64) <= 12 * 2 EXP 60` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC th THEN REAL_ARITH_TAC;
      ALL_TAC]) THEN
  MP_TAC(SPECL [`val(sum_s27:int64)`; `4`] DIVISION) THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(word_and sum_s27 (word 3):int64) = val sum_s27 MOD 4 /\
    val(word_add (word_ushr sum_s27 2)
                 (word (4 * val (word_ushr sum_s27 2))):int64) =
    5 * val sum_s27 DIV 4`
  (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 2 - 1`)] THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_USHR; VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `(4 * val(sum_s27:int64) DIV 4) MOD 18446744073709551616 =
                    4 * val sum_s27 DIV 4` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(MESON[MOD_LT] `x < n /\ y = x ==> y MOD n = x`) THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
     `&(val(sum_s34:int64)) =
      &(val(sum_s27:int64) MOD 4) + &(bitval carry_s33)`)) THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    MP_TAC(ISPEC `carry_s33:bool` BITVAL_BOUND) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(blk:int128) = val(mlo:int64) + 2 EXP 64 * val(mhi:int64)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
      `word_join (mhi:int64) (mlo:int64):int128 = blk`)) THEN
    REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
    MATCH_MP_TAC(MESON[MOD_LT] `x < n /\ y = x ==> y MOD n = x`) THEN
    MP_TAC(ISPEC `mlo:int64` VAL_BOUND_64) THEN
    MP_TAC(ISPEC `mhi:int64` VAL_BOUND_64) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(g0:int64) + 2 EXP 64 * val(g1:int64) + 2 EXP 128 * val(g2:int64)) +
    (val(blk:int128) + 2 EXP 128) =
    val(sum_s1:int64) + 2 EXP 64 * val(sum_s2:int64) +
    2 EXP 128 * val(sum_s3:int64)`
  ASSUME_TAC THENL
 [ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  W(fun (asl,w) -> MP_TAC(end_itlist CONJ (filter (fun th ->
      poly1305_is_acc th &&
      exists (fun v -> free_in v (concl th))
             [`g0:int64`; `g1:int64`; `g2:int64`]) (map snd asl)))) THEN
  REAL_ARITH_TAC;
  ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(sum_s1:int64) + 2 EXP 64 * val(sum_s2:int64) +
     2 EXP 128 * val(sum_s3:int64)) *
    (val(r0:int64) + 2 EXP 64 * val(r1:int64)) =
    (val(sum_s32:int64) + 2 EXP 64 * val(sum_s33:int64) +
     2 EXP 128 * val(sum_s34:int64)) +
    poly1305_p * (k * (val(sum_s2:int64) + 2 EXP 64 * val(sum_s3:int64)) +
                  val(sum_s27:int64) DIV 4)`
  MP_TAC THENL [POLY1305_IDENT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[GSYM ADD1; list_of_seq; POLY1305_BLOCKS_APPEND] THEN
  REWRITE_TAC[poly1305_blocks; MOD_MOD_REFL] THEN
  FIRST_ASSUM(REWRITE_TAC o (fun th -> [th]) o check (fun th ->
    concl th = `EL i (ms:int128 list) = blk`)) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM CONG] THEN
  MATCH_MP_TAC POLY1305_CONG_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`val(g0:int64) + 18446744073709551616 * val(g1:int64) +
     340282366920938463463374607431768211456 * val(g2:int64)`;
    `val(sum_s1:int64) + 18446744073709551616 * val(sum_s2:int64) +
     340282366920938463463374607431768211456 * val(sum_s3:int64)`;
    `k * (val(sum_s2:int64) + 18446744073709551616 * val(sum_s3:int64)) +
     val(sum_s27:int64) DIV 4`] THEN
  ASM_REWRITE_TAC[CONG];

  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC POLY1305_BLOCKS_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

  GHOST_INTRO_TAC `g0:int64` `read R8` THEN
  GHOST_INTRO_TAC `g1:int64` `read R9` THEN
  GHOST_INTRO_TAC `g2:int64` `read R10` THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC POLY1305_BLOCKS_EXEC (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH(ms:int128 list) = val(n:int64)`
    then RULE_ASSUM_TAC(REWRITE_RULE[SYM th]) else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LIST_OF_SEQ_EQ_SELF]) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `g0:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `g1:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the standard ABI version.                                  *)
(* ------------------------------------------------------------------------- *)

let POLY1305_BLOCKS_NOIBT_SUBROUTINE_CORRECT = prove
 (`!st m n h r ms pc stackpointer returnaddress.
        nonoverlapping (st,24) (word_sub stackpointer (word 40),48) /\
        ALL (nonoverlapping (word_sub stackpointer (word 40),40))
            [(word pc,LENGTH poly1305_blocks_tmc); (st,40); (m,16 * val n)] /\
        nonoverlapping (word pc,LENGTH poly1305_blocks_tmc) (st,24) /\
        h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
        LENGTH ms = val n
        ==> ensures x86
             (\s. bytes_loaded s (word pc) poly1305_blocks_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [st; m; n] s /\
                  bignum_from_memory(st,3) s = h /\
                  bignum_from_memory(word_add st (word 24),2) s = r /\
                  read (memory :> bytes(m,16 * val n)) s = num_of_wordlist ms)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
                  bignum_from_memory(st,3) s MOD poly1305_p =
                  poly1305_blocks r h ms MOD poly1305_p)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(st,24);
                         memory :> bytes(word_sub stackpointer (word 40),40)])`,
  X86_PROMOTE_RETURN_STACK_TAC poly1305_blocks_tmc POLY1305_BLOCKS_CORRECT
   `[RBX; RBP; R12; R13; R14]` 40);;

let POLY1305_BLOCKS_SUBROUTINE_CORRECT = prove
 (`!st m n h r ms pc stackpointer returnaddress.
        nonoverlapping (st,24) (word_sub stackpointer (word 40),48) /\
        ALL (nonoverlapping (word_sub stackpointer (word 40),40))
            [(word pc,LENGTH poly1305_blocks_mc); (st,40); (m,16 * val n)] /\
        nonoverlapping (word pc,LENGTH poly1305_blocks_mc) (st,24) /\
        h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
        LENGTH ms = val n
        ==> ensures x86
             (\s. bytes_loaded s (word pc) poly1305_blocks_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [st; m; n] s /\
                  bignum_from_memory(st,3) s = h /\
                  bignum_from_memory(word_add st (word 24),2) s = r /\
                  read (memory :> bytes(m,16 * val n)) s = num_of_wordlist ms)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
                  bignum_from_memory(st,3) s MOD poly1305_p =
                  poly1305_blocks r h ms MOD poly1305_p)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(st,24);
                         memory :> bytes(word_sub stackpointer (word 40),40)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE POLY1305_BLOCKS_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of the Windows ABI version.                                   *)
(* ------------------------------------------------------------------------- *)

let poly1305_blocks_windows_mc = define_from_elf
  "poly1305_blocks_windows_mc" "x86/chacha/poly1305_blocks.obj";;

let poly1305_blocks_windows_tmc = define_trimmed
  "poly1305_blocks_windows_tmc" poly1305_blocks_windows_mc;;

let POLY1305_BLOCKS_NOIBT_WINDOWS_SUBROUTINE_CORRECT = prove
 (`!st m n h r ms pc stackpointer returnaddress.
        nonoverlapping (st,24) (word_sub stackpointer (word 56),64) /\
        ALL (nonoverlapping (word_sub stackpointer (word 56),56))
            [(word pc,LENGTH poly1305_blocks_windows_tmc); (st,40);
             (m,16 * val n)] /\
        nonoverlapping (word pc,LENGTH poly1305_blocks_windows_tmc) (st,24) /\
        h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
        LENGTH ms = val n
        ==> ensures x86
             (\s. bytes_loaded s (word pc) poly1305_blocks_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [st; m; n] s /\
                  bignum_from_memory(st,3) s = h /\
                  bignum_from_memory(word_add st (word 24),2) s = r /\
                  read (memory :> bytes(m,16 * val n)) s = num_of_wordlist ms)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
                  bignum_from_memory(st,3) s MOD poly1305_p =
                  poly1305_blocks r h ms MOD poly1305_p)
             (MAYCHANGE [RSP] ,,
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(st,24);
                         memory :> bytes(word_sub stackpointer (word 56),56)])`,
  WINDOWS_X86_WRAP_STACK_TAC poly1305_blocks_windows_tmc poly1305_blocks_tmc
   POLY1305_BLOCKS_CORRECT `[RBX; RBP; R12; R13; R14]` 40);;

let POLY1305_BLOCKS_WINDOWS_SUBROUTINE_CORRECT = prove
 (`!st m n h r ms pc stackpointer returnaddress.
        nonoverlapping (st,24) (word_sub stackpointer (word 56),64) /\
        ALL (nonoverlapping (word_sub stackpointer (word 56),56))
            [(word pc,LENGTH poly1305_blocks_windows_mc); (st,40);
             (m,16 * val n)] /\
        nonoverlapping (word pc,LENGTH poly1305_blocks_windows_mc) (st,24) /\
        h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
        LENGTH ms = val n
        ==> ensures x86
             (\s. bytes_loaded s (word pc) poly1305_blocks_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [st; m; n] s /\
                  bignum_from_memory(st,3) s = h /\
                  bignum_from_memory(word_add st (word 24),2) s = r /\
                  read (memory :> bytes(m,16 * val n)) s = num_of_wordlist ms)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
                  bignum_from_memory(st,3) s MOD poly1305_p =
                  poly1305_blocks r h ms MOD poly1305_p)
             (MAYCHANGE [RSP] ,,
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(st,24);
                         memory :> bytes(word_sub stackpointer (word 56),56)])`,
  MATCH_ACCEPT_TAC
   (ADD_IBT_RULE POLY1305_BLOCKS_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

(* The loop reads m + 16 * i for i < n, and CONTAINED_TAC proves bounds by
   arithmetic without assumptions, so give it n = (i + 1) + d. *)

let POLY1305_SPLIT_N_TAC =
  SUBGOAL_THEN `?d. val(n:int64) = (i + 1) + d`
   (CHOOSE_THEN (fun th -> REWRITE_TAC[th] THEN
                           RULE_ASSUM_TAC(REWRITE_RULE[th])))
  THENL [EXISTS_TAC `val(n:int64) - (i + 1)` THEN ASM_ARITH_TAC;
         ALL_TAC];;

let POLY1305_BLOCKS_SAFE = time prove
 (`exists f_events.
       forall e st m n pc.
           nonoverlapping (word pc,0xbe) (st,24)
           ==> ensures x86
               (\s. bytes_loaded s (word pc) (BUTLAST poly1305_blocks_tmc) /\
                    read RIP s = word (pc + 0x8) /\
                    C_ARGUMENTS [st; m; n] s /\
                    read events s = e)
               (\s. read RIP s = word (pc + 0xb5) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events m st n pc /\
                         memaccess_inbounds e2
                          [st,40; m,16 * val n; st,24] [st,24]))
               (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI;
                           R8; R9; R10; R11; R12; R13; R14] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(st,24)])`,
  CONCRETIZE_F_EVENTS_TAC
   `\(m:int64) (st:int64) (n:int64) (pc:num).
      if val n = 0 then f_ev_0 m st n pc
      else APPEND (f_ev_post m st n pc)
            (APPEND (ENUMERATEL (val n) (f_ev_loop m st n pc))
                    (f_ev_pre m st n pc))
      :(uarch_event) list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `val(n:int64) = 0` THENL
   [ASM_REWRITE_TAC[] THEN X86_SIM_TAC POLY1305_BLOCKS_EXEC (1--3) THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `val(n:int64)` `pc + 0x31` `pc + 0xaa`
   `\i s. read RDI s = st /\
          read RSI s = word_add m (word(16 * i)) /\
          read RCX s = word(val(n:int64) - i)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X86_SIM_TAC POLY1305_BLOCKS_EXEC (1--11) THEN
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; WORD_VAL] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    REPEAT STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC POLY1305_BLOCKS_EXEC (1--37) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `word_sub (word (val(n:int64) - i)) (word 1):int64 =
      word (val n - (i + 1))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `val(n:int64) - i = (val n - (i + 1)) + 1` SUBST1_TAC
      THENL [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word (val(n:int64) - (i + 1)):int64) = val n - (i + 1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `n:int64` VAL_BOUND_64) THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(val(n:int64) - (i + 1) = 0) <=> i + 1 < val n`
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `16 * (i + 1) = 16 * i + 16`; WORD_ADD] THEN
      CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    GEN_DISCHARGE_SAFETY_PROPERTY_TAC POLY1305_SPLIT_N_TAC;

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC POLY1305_BLOCKS_EXEC (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

let POLY1305_BLOCKS_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e st m n pc stackpointer returnaddress.
           nonoverlapping (st,24) (word_sub stackpointer (word 40),48) /\
           ALL (nonoverlapping (word_sub stackpointer (word 40),40))
               [word pc,LENGTH poly1305_blocks_tmc; st,40; m,16 * val n] /\
           nonoverlapping (word pc,LENGTH poly1305_blocks_tmc) (st,24)
           ==> ensures x86
               (\s. bytes_loaded s (word pc) poly1305_blocks_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [st; m; n] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events m st n pc
                                (word_sub stackpointer (word 40))
                                returnaddress /\
                         memaccess_inbounds e2
                          [st,40; m,16 * val n; st,24;
                           word_sub stackpointer (word 40),48]
                          [st,24; word_sub stackpointer (word 40),40]))
               (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(st,24);
                           memory :> bytes(word_sub stackpointer (word 40),
                                           40)])`,
  X86_PROMOTE_RETURN_STACK_TAC poly1305_blocks_tmc POLY1305_BLOCKS_SAFE
    `[RBX; RBP; R12; R13; R14]` 40 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let POLY1305_BLOCKS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e st m n pc stackpointer returnaddress.
           nonoverlapping (st,24) (word_sub stackpointer (word 40),48) /\
           ALL (nonoverlapping (word_sub stackpointer (word 40),40))
               [word pc,LENGTH poly1305_blocks_mc; st,40; m,16 * val n] /\
           nonoverlapping (word pc,LENGTH poly1305_blocks_mc) (st,24)
           ==> ensures x86
               (\s. bytes_loaded s (word pc) poly1305_blocks_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [st; m; n] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events m st n pc
                                (word_sub stackpointer (word 40))
                                returnaddress /\
                         memaccess_inbounds e2
                          [st,40; m,16 * val n; st,24;
                           word_sub stackpointer (word 40),48]
                          [st,24; word_sub stackpointer (word 40),40]))
               (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(st,24);
                           memory :> bytes(word_sub stackpointer (word 40),
                                           40)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE POLY1305_BLOCKS_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of the Windows ABI version.         *)
(* ------------------------------------------------------------------------- *)

let POLY1305_BLOCKS_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e st m n pc stackpointer returnaddress.
           nonoverlapping (st,24) (word_sub stackpointer (word 56),64) /\
           ALL (nonoverlapping (word_sub stackpointer (word 56),56))
               [word pc,LENGTH poly1305_blocks_windows_tmc; st,40;
                m,16 * val n] /\
           nonoverlapping (word pc,LENGTH poly1305_blocks_windows_tmc) (st,24)
           ==> ensures x86
               (\s. bytes_loaded s (word pc) poly1305_blocks_windows_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [st; m; n] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events m st n pc
                                (word_sub stackpointer (word 56))
                                returnaddress /\
                         memaccess_inbounds e2
                          [st,40; m,16 * val n; st,24;
                           word_sub stackpointer (word 56),64]
                          [st,24; word_sub stackpointer (word 56),56]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(st,24);
                           memory :> bytes(word_sub stackpointer (word 56),
                                           56)])`,
  WINDOWS_X86_WRAP_STACK_TAC poly1305_blocks_windows_tmc poly1305_blocks_tmc
    POLY1305_BLOCKS_SAFE `[RBX; RBP; R12; R13; R14]` 40 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let POLY1305_BLOCKS_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e st m n pc stackpointer returnaddress.
           nonoverlapping (st,24) (word_sub stackpointer (word 56),64) /\
           ALL (nonoverlapping (word_sub stackpointer (word 56),56))
               [word pc,LENGTH poly1305_blocks_windows_mc; st,40;
                m,16 * val n] /\
           nonoverlapping (word pc,LENGTH poly1305_blocks_windows_mc) (st,24)
           ==> ensures x86
               (\s. bytes_loaded s (word pc) poly1305_blocks_windows_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [st; m; n] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events m st n pc
                                (word_sub stackpointer (word 56))
                                returnaddress /\
                         memaccess_inbounds e2
                          [st,40; m,16 * val n; st,24;
                           word_sub stackpointer (word 56),64]
                          [st,24; word_sub stackpointer (word 56),56]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(st,24);
                           memory :> bytes(word_sub stackpointer (word 56),
                                           56)])`,
  MATCH_ACCEPT_TAC
   (ADD_IBT_RULE POLY1305_BLOCKS_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
