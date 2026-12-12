(* Exact public MOVI immediate domain: arbitrary imm64, repeated for Q128,
   plus MVNI's source complement compared with MOVI of word_not imm64.
   This claims effects under successful-enabled-AdvSIMD, not the decoder's
   AdvSIMDExpandImm calculation or full enable-check/platform refinement. *)
needs "tools/sail/proofs/report.ml";;
loadt "tools/sail/_build/arm-vector-move.ml";;

let SAIL_HL_ARM_VECTOR_MOVE_TAC definition =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[definition; arm_MOVI; assign; LET_DEF; LET_END_DEF; FST; SND;
    NUM_OF_INT_OF_NUM; QREG'; DREG'; DIMINDEX_64; DIMINDEX_128;
    WORD_ZX_TRIVIAL; WORD_VAL] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_VAL; EQ_SYM_EQ] THEN PRINT_GOAL_TAC;;

let SAIL_HL_ARM_MOVI64_EQ = prove
 (`!d:5 word. !imm:64 word. !s t:armstate.
   sail_hl_arm_5fMOVI64 d imm s t <=> arm_MOVI (DREG' d) imm s t`,
  SAIL_HL_ARM_VECTOR_MOVE_TAC sail_hl_arm_5fMOVI64);;

let SAIL_HL_ARM_MOVI128_EQ = prove
 (`!d:5 word. !imm:64 word. !s t:armstate.
   sail_hl_arm_5fMOVI128 d imm s t <=> arm_MOVI (QREG' d) imm s t`,
  SAIL_HL_ARM_VECTOR_MOVE_TAC sail_hl_arm_5fMOVI128);;

let SAIL_HL_ARM_MOVI64_MVNI_EQ = prove
 (`!d:5 word. !imm:64 word. !s t:armstate.
   sail_hl_arm_5fMOVI64_5fMVNI d imm s t <=>
   arm_MOVI (DREG' d) (word_not imm) s t`,
  SAIL_HL_ARM_VECTOR_MOVE_TAC sail_hl_arm_5fMOVI64_5fMVNI);;

let SAIL_HL_ARM_MOVI128_MVNI_EQ = prove
 (`!d:5 word. !imm:64 word. !s t:armstate.
   sail_hl_arm_5fMOVI128_5fMVNI d imm s t <=>
   arm_MOVI (QREG' d) (word_not imm) s t`,
  SAIL_HL_ARM_VECTOR_MOVE_TAC sail_hl_arm_5fMOVI128_5fMVNI THEN
  SUBGOAL_THEN
   `word_join (word_not(imm:64 word)) (word_not imm):128 word =
    word_not(word_join imm imm)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_NOT; BIT_WORD_JOIN] THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    REFL_TAC]);;

List.iter sail_hl_report [
  "SAIL_HL_ARM_MOVI64_EQ", SAIL_HL_ARM_MOVI64_EQ;
  "SAIL_HL_ARM_MOVI128_EQ", SAIL_HL_ARM_MOVI128_EQ;
  "SAIL_HL_ARM_MOVI64_MVNI_EQ", SAIL_HL_ARM_MOVI64_MVNI_EQ;
  "SAIL_HL_ARM_MOVI128_MVNI_EQ", SAIL_HL_ARM_MOVI128_MVNI_EQ;
];;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_ARM_VECTOR_MOVE_PROOFS_OK";;
