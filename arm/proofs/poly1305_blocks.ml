(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Poly1305 absorption of n full blocks with 64-bit limbs.                   *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/poly1305.ml";;

(**** print_literal_from_elf "arm/chacha/poly1305_blocks.o";;
 ****)

let poly1305_blocks_mc = define_assert_from_elf
  "poly1305_blocks_mc" "arm/chacha/poly1305_blocks.o"
[
  0xb40004c2;       (* arm_CBZ X2 (word 152) *)
  0xa9401003;       (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&0))) *)
  0xf9400805;       (* arm_LDR X5 X0 (Immediate_Offset (word 16)) *)
  0xa9419c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&24))) *)
  0x8b4708e8;       (* arm_ADD X8 X7 (Shiftedreg X7 LSR 2) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0xa8c1382d;       (* arm_LDP X13 X14 X1 (Postimmediate_Offset (iword (&16))) *)
  0xab0d0063;       (* arm_ADDS X3 X3 X13 *)
  0xba0e0084;       (* arm_ADCS X4 X4 X14 *)
  0x9a0900a5;       (* arm_ADC X5 X5 X9 *)
  0x9b067c6a;       (* arm_MUL X10 X3 X6 *)
  0x9bc67c6b;       (* arm_UMULH X11 X3 X6 *)
  0x9b087c8d;       (* arm_MUL X13 X4 X8 *)
  0x9bc87c8e;       (* arm_UMULH X14 X4 X8 *)
  0xab0d014a;       (* arm_ADDS X10 X10 X13 *)
  0x9a0e016b;       (* arm_ADC X11 X11 X14 *)
  0x9b077c6d;       (* arm_MUL X13 X3 X7 *)
  0x9bc77c6c;       (* arm_UMULH X12 X3 X7 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0x9b067c8d;       (* arm_MUL X13 X4 X6 *)
  0x9bc67c8e;       (* arm_UMULH X14 X4 X6 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0x9a0e018c;       (* arm_ADC X12 X12 X14 *)
  0x9b087cad;       (* arm_MUL X13 X5 X8 *)
  0x9b067cae;       (* arm_MUL X14 X5 X6 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0x9a0e018c;       (* arm_ADC X12 X12 X14 *)
  0x92400585;       (* arm_AND X5 X12 (rvalue (word 3)) *)
  0xd342fd8d;       (* arm_LSR X13 X12 2 *)
  0x8b0d09ad;       (* arm_ADD X13 X13 (Shiftedreg X13 LSL 2) *)
  0xab0d0143;       (* arm_ADDS X3 X10 X13 *)
  0xba1f0164;       (* arm_ADCS X4 X11 XZR *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xf1000442;       (* arm_SUBS X2 X2 (rvalue (word 1)) *)
  0x54fffc61;       (* arm_BNE (word 2097036) *)
  0xa9001003;       (* arm_STP X3 X4 X0 (Immediate_Offset (iword (&0))) *)
  0xf9000805;       (* arm_STR X5 X0 (Immediate_Offset (word 16)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let POLY1305_BLOCKS_EXEC = ARM_MK_EXEC_RULE poly1305_blocks_mc;;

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
                 `s:armstate`] WORDLIST_FROM_MEMORY_EQ_ALT) THEN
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
    `val(sum_s22:int64) = val sum_s22 DIV 4 * 4 + val sum_s22 MOD 4`)) THEN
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
        nonoverlapping (word pc,0x9c) (st,24) /\
        h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
        LENGTH ms = val n
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) poly1305_blocks_mc /\
                  read PC s = word pc /\
                  C_ARGUMENTS [st; m; n] s /\
                  bignum_from_memory(st,3) s = h /\
                  bignum_from_memory(word_add st (word 24),2) s = r /\
                  read (memory :> bytes(m,16 * val n)) s = num_of_wordlist ms)
             (\s. read PC s = word(pc + 0x98) /\
                  bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
                  bignum_from_memory(st,3) s MOD poly1305_p =
                  poly1305_blocks r h ms MOD poly1305_p)
             (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                         X10; X11; X12; X13; X14] ,,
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
    ARM_STEPS_TAC POLY1305_BLOCKS_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[poly1305_blocks] THEN
    UNDISCH_TAC `val(h2:int64) < 8` THEN
    MP_TAC(ISPEC `h0:int64` VAL_BOUND_64) THEN
    MP_TAC(ISPEC `h1:int64` VAL_BOUND_64) THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `sr1:int64 = word_add r1 (word_ushr r1 2)` THEN
  ENSURES_WHILE_PUP_TAC `val(n:int64)` `pc + 0x18` `pc + 0x8c`
   `\i s. (read X0 s = st /\
           read X1 s = word_add m (word(16 * i)) /\
           read X2 s = word(val(n:int64) - i) /\
           read X6 s = r0 /\ read X7 s = r1 /\
           read X8 s = sr1 /\ read X9 s = word 1 /\
           read (memory :> bytes(m,16 * val n)) s = num_of_wordlist ms /\
           val(read X5 s) < 8 /\
           (val(read X3 s) + 2 EXP 64 * val(read X4 s) +
            2 EXP 128 * val(read X5 s)) MOD poly1305_p =
           poly1305_blocks (val r0 + 2 EXP 64 * val r1)
                           (val(h0:int64) + 2 EXP 64 * val(h1:int64) +
                            2 EXP 128 * val(h2:int64))
                           (list_of_seq (\j. EL j (ms:int128 list)) i)
           MOD poly1305_p) /\
          (read ZF s <=> i = val n)` THEN
  REPEAT CONJ_TAC THENL
 [ASM_REWRITE_TAC[];

  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC POLY1305_BLOCKS_EXEC (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; WORD_VAL; list_of_seq;
              poly1305_blocks] THEN
  CONV_TAC NUM_REDUCE_CONV;

  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `g0:int64` `read X3` THEN
  GHOST_INTRO_TAC `g1:int64` `read X4` THEN
  GHOST_INTRO_TAC `g2:int64` `read X5` THEN
  GHOST_INTRO_TAC `mp:int64` `read X1` THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> lhs(concl th) = `mp:int64`)) THEN
  MP_TAC(SPECL [`m:int64`; `val(n:int64)`; `ms:int128 list`; `i:num`]
    POLY1305_READ_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th -> rhs(concl th) = `mp:int64`)) THEN
  DISCH_THEN(fun th ->
    ENSURES_INIT_TAC "s0" THEN MP_TAC(SPEC `s0:armstate` th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  ABBREV_TAC `blk:int128 = EL i ms` THEN
  ABBREV_TAC `mlo = read (memory :> bytes64 mp) s0` THEN
  ABBREV_TAC `mhi = read (memory :> bytes64 (word_add mp (word 8))) s0` THEN
  DISCH_TAC THEN
  ARM_ACCSTEPS_TAC POLY1305_BLOCKS_EXEC
   [2;3;4;5;7;9;10;11;13;14;15;17;18;21;22;26;27;28] (1--29) THEN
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
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (free_in `s29:armstate` o concl))) THEN
  SUBGOAL_THEN `~carry_s4 /\ val(sum_s4:int64) <= 9` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (free_in `carry_s4:bool` o concl)) THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    BOOL_CASES_TAC `carry_s4:bool` THEN BOOL_CASES_TAC `carry_s3:bool` THEN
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
    UNDISCH_TAC `k < 2 EXP 58` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word (0 + val(sum_s4:int64) * val(sr1:int64)):int64) =
    val sum_s4 * val sr1 /\
    val(word (0 + val(sum_s4:int64) * val(r0:int64)):int64) =
    val sum_s4 * val r0`
  (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
   [REWRITE_TAC[ADD_CLAUSES; VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THEN
    MATCH_MP_TAC MOD_LT THENL
     [TRANS_TAC LET_TRANS `9 * val(sr1:int64)`;
      TRANS_TAC LET_TRANS `9 * val(r0:int64)`] THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  W(fun gl ->
   let r1th = POLY1305_ASSUM_BY `val(r1:int64) = 4 * k` gl
   and sr1th = POLY1305_ASSUM_BY `val(sr1:int64) = 5 * k` gl
   and c3th = POLY1305_ASSUM_BY `~carry_s4` gl in
   RULE_ASSUM_TAC(fun th -> if poly1305_is_acc th then
       REWRITE_RULE[r1th; sr1th; c3th; BITVAL_CLAUSES;
                    GSYM REAL_OF_NUM_MUL] th
       else th)) THEN
  SUBGOAL_THEN
   `&(val(g2:int64)) <= &7 /\ &k <= &(2 EXP 58 - 1) /\
    &(val(r0:int64)) <= &(2 EXP 60 - 1) /\ &(val(sum_s4:int64)) <= &9`
  MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun bth ->
    let boths = map (CONV_RULE NUM_REDUCE_CONV) (CONJUNCTS bth) in
    ACCUMULATOR_ASSUM_LIST(fun ths ->
      let dec = GEN_DECARRY_RULE boths ths in
      let eth = (PURE_REWRITE_CONV dec THENC REAL_POLY_CONV)
                `&(val(sum_s22:int64))` in
      let bth = BOUNDER_RULE boths (rhs(concl eth)) in
      MAP_EVERY ASSUME_TAC dec THEN MP_TAC(CONJ eth bth))) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `val(sum_s22:int64) <= 12 * 2 EXP 60` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC th THEN REAL_ARITH_TAC;
      ALL_TAC]) THEN
  MP_TAC(SPECL [`val(sum_s22:int64)`; `4`] DIVISION) THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(word_and sum_s22 (word 3):int64) = val sum_s22 MOD 4 /\
    val(word_add (word_ushr sum_s22 2)
                 (word_shl (word_ushr sum_s22 2) 2):int64) =
    5 * val sum_s22 DIV 4`
  (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 2 - 1`)] THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_USHR; VAL_WORD_SHL; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `(4 * val(sum_s22:int64) DIV 4) MOD 18446744073709551616 =
                    4 * val sum_s22 DIV 4` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(MESON[MOD_LT] `x < n /\ y = x ==> y MOD n = x`) THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
     `&(val(sum_s28:int64)) =
      &(val(sum_s22:int64) MOD 4) + &(bitval carry_s27)`)) THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    MP_TAC(ISPEC `carry_s27:bool` BITVAL_BOUND) THEN ASM_ARITH_TAC;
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
    val(sum_s2:int64) + 2 EXP 64 * val(sum_s3:int64) +
    2 EXP 128 * val(sum_s4:int64)`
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
   `(val(sum_s2:int64) + 2 EXP 64 * val(sum_s3:int64) +
     2 EXP 128 * val(sum_s4:int64)) *
    (val(r0:int64) + 2 EXP 64 * val(r1:int64)) =
    (val(sum_s26:int64) + 2 EXP 64 * val(sum_s27:int64) +
     2 EXP 128 * val(sum_s28:int64)) +
    poly1305_p * (k * (val(sum_s3:int64) + 2 EXP 64 * val(sum_s4:int64)) +
                  val(sum_s22:int64) DIV 4)`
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
    `val(sum_s2:int64) + 18446744073709551616 * val(sum_s3:int64) +
     340282366920938463463374607431768211456 * val(sum_s4:int64)`;
    `k * (val(sum_s3:int64) + 18446744073709551616 * val(sum_s4:int64)) +
     val(sum_s22:int64) DIV 4`] THEN
  ASM_REWRITE_TAC[CONG];

  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC POLY1305_BLOCKS_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

  GHOST_INTRO_TAC `g0:int64` `read X3` THEN
  GHOST_INTRO_TAC `g1:int64` `read X4` THEN
  GHOST_INTRO_TAC `g2:int64` `read X5` THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC POLY1305_BLOCKS_EXEC (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH(ms:int128 list) = val(n:int64)`
    then RULE_ASSUM_TAC(REWRITE_RULE[SYM th]) else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LIST_OF_SEQ_EQ_SELF]) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `g0:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `g1:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine.                                            *)
(* ------------------------------------------------------------------------- *)

let POLY1305_BLOCKS_SUBROUTINE_CORRECT = prove
 (`!st m n h r ms pc returnaddress.
        nonoverlapping (word pc,0x9c) (st,24) /\
        h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
        LENGTH ms = val n
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) poly1305_blocks_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [st; m; n] s /\
                  bignum_from_memory(st,3) s = h /\
                  bignum_from_memory(word_add st (word 24),2) s = r /\
                  read (memory :> bytes(m,16 * val n)) s = num_of_wordlist ms)
             (\s. read PC s = returnaddress /\
                  bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
                  bignum_from_memory(st,3) s MOD poly1305_p =
                  poly1305_blocks r h ms MOD poly1305_p)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(st,24)])`,
  ARM_ADD_RETURN_NOSTACK_TAC POLY1305_BLOCKS_EXEC POLY1305_BLOCKS_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "poly1305_blocks" subroutine_signatures)
    POLY1305_BLOCKS_SUBROUTINE_CORRECT
    POLY1305_BLOCKS_EXEC;;

let POLY1305_BLOCKS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e st m n h r ms pc returnaddress.
           nonoverlapping (word pc,156) (st,24) /\
           h < 8 * 2 EXP 128 /\
           val (poly1305_clamp (word r)) = r /\
           LENGTH (ms:int128 list) = val n
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) poly1305_blocks_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [st; m; n] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events m st n pc returnaddress /\
                         memaccess_inbounds e2
                         [st,40; m,(16 * val n) * 1; st,24]
                         [st,24]))
               (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  CONCRETIZE_F_EVENTS_TAC
   `\(m:int64) (st:int64) (n:int64) (pc:num) (returnaddress:int64).
      if val n = 0 then f_ev_n0 m st n pc returnaddress
      else APPEND (f_ev_epil m st n pc returnaddress)
             (APPEND (ENUMERATEL (val n)
                       (\i. f_ev_loop m st n pc returnaddress i))
                     (f_ev_prol m st n pc returnaddress)) :(uarch_event)list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`st:int64`; `m:int64`] THEN W64_GEN_TAC `n:num` THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; NONOVERLAPPING_CLAUSES; fst POLY1305_BLOCKS_EXEC] THEN
  REPEAT STRIP_TAC THEN

  (*** No blocks: straight to the return ***)

  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
      ~canonicalize_pc_diff:false POLY1305_BLOCKS_EXEC [1;2] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;
    ASM_REWRITE_TAC[]] THEN

  (*** One iteration per 16-byte block; the count n is public ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `n:num` `pc + 0x18` `pc + 0x90`
   `\i s. read X30 s = returnaddress /\ read X0 s = st /\
          read X1 s = word_add m (word (16 * i)) /\
          read X2 s = word (n - i)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];

    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
      ~canonicalize_pc_diff:false POLY1305_BLOCKS_EXEC (1--6) THEN
    REWRITE_TAC[MULT_CLAUSES; SUB_0; WORD_ADD_0] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    REPEAT STRIP_TAC THEN
    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
      ~canonicalize_pc_diff:false POLY1305_BLOCKS_EXEC (1--30) THEN
    SUBGOAL_THEN
     `val(word_sub (word (n - i)) (word 1):int64) = 0 <=> ~(i + 1 < n)`
    SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1] THEN
      SUBGOAL_THEN `val(word(n - i):int64) = n - i` SUBST1_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM COND_RAND] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[WORD_SUB; LT_IMP_LE; ARITH_RULE `i < n ==> i + 1 <= n`] THEN
      CONV_TAC WORD_RULE;
      DISCHARGE_SAFETY_PROPERTY_TAC];

    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
      ~canonicalize_pc_diff:false POLY1305_BLOCKS_EXEC (1--3) THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;
