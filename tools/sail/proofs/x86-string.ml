(* Plain MOVSQ/STOSQ in long mode, 64-bit addresses, both DF directions,
   including overlapping MOVSQ operands. The addresses must pass Sail's
   canonical-address test. Data accesses use the total little-endian
   memory interpretation. The comparison omits events. *)
needs "x86/proofs/base.ml";;
needs "tools/sail/proofs/report.ml";;
needs "tools/sail/proofs/without-events.ml";;
needs "tools/sail/proofs/x86-address-lemmas.ml";;
needs "tools/sail/proofs/x86-scalar-lemmas.ml";;
needs "tools/sail/proofs/fresh-model.ml";;

let sail_hl_string_standard_new_definition = new_definition;;
module Sail_hl_x86_string_model = struct
let new_definition = Sail_hl_fresh_model.new_definition;;
loadt "tools/sail/_build/x86-string.ml";;
end;;
open Sail_hl_x86_string_model;;
let new_definition = sail_hl_string_standard_new_definition;;

let SAIL_HL_X86_STRING_STEP = prove
 (`!df. iword((&1 - &2 * &(bitval df)) * &8):64 word =
   if df then word_neg(word 8) else word 8`,
  GEN_TAC THEN BOOL_CASES_TAC `df:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[IWORD_INT_NEG; GSYM WORD_IWORD]);;

let SAIL_HL_X86_MOVSQ_ONE = prove
 (`!df a b s. x86_movsq df a b 1 s = x86_movsq1 a b 0 s`,
  REWRITE_TAC[ONE; x86_movsq] THEN
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `df:bool` THEN
  REWRITE_TAC[o_THM; I_THM]);;

let SAIL_HL_X86_READ_BYTES64_MOD =
  CONV_RULE NUM_REDUCE_CONV
    (ISPECL [`a:64 word`; `8`] READ_BYTES_MOD_LEN);;

let SAIL_HL_X86_STRING_DECREMENT =
  WORD_RULE `word_add x (word_neg y):64 word = word_sub x y`;;

let SAIL_HL_X86_STRING_TAC definition =
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `read DF (s:x86state)` THEN
  ASM_REWRITE_TAC[sail_hl_without_events; SAIL_HL_X86_RIP_REL_READ;
    definition; x86_MOVSQ; x86_STOSQ; assign; seq;
    LET_DEF; LET_END_DEF; FST; SND; RAX; RSI; RDI; GPR64;
    READ_RVALUE; NUM_OF_INT_OF_NUM; GSYM WORD_IWORD; WORD_VAL;
    WORD_ZX_TRIVIAL; VAL_WORD_BITVAL] THEN
  SIMP_TAC[WORD_SUBWORD_TRIVIAL; DIMINDEX_64; LE_REFL] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC(SAIL_HL_X86_REDUCED_CANONICAL @ [WORD_SUBWORD_TRIVIAL; DIMINDEX_64; LE_REFL;
    COND_ID; SAIL_HL_X86_STRING_STEP; SAIL_HL_X86_BIT1; SAIL_HL_X86_COND_NN;
    sail_hl_result_case; distinctness "sum"]) THEN
  ASM_REWRITE_TAC[sail_hl_result_case; WORD_ADD_0; WORD_SUB_REFL; WORD_SUB_0;
    SEQ_ID; SAIL_HL_X86_MOVSQ_ONE; x86_movsq1;
    bytes64; READ_COMPONENT_COMPOSE; NUMSEG_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[NUMSEG_SING; NSUM_SING; WORD_ADD_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[sail_hl_result_case; SAIL_HL_X86_STRING_DECREMENT] THEN
  CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  ASM_REWRITE_TAC[sail_hl_result_case; UNWIND_THM1; COND_ID; x86_movsq1; o_THM; I_THM;
    WORD_ADD_0] THEN
  CONV_TAC(TOP_DEPTH_CONV SAIL_HL_X86_EVENTS_INWARD_CONV) THEN
  CONV_TAC(DEPTH_CONV COMPONENT_WRITE_OVER_WRITE_CONV) THEN
  CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  ASM_REWRITE_TAC[asword; through; WRITE_COMPONENT_COMPOSE;
    read; write; WORD_VAL; SAIL_HL_X86_STRING_DECREMENT] THEN
  CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[SAIL_HL_X86_READ_BYTES64_MOD;
    SAIL_HL_X86_STRING_DECREMENT; MULT_CLAUSES] THEN
  (REFL_TAC ORELSE PRINT_GOAL_TAC);;

let SAIL_HL_X86_MOVSQ64_EQ = prove
 (`!cr4 pos disp s t.
   x86_sail_canonical cr4 (read RSI s) s /\
   x86_sail_canonical cr4 (read RDI s) s
   ==> (sail_hl_without_events events
          (sail_hl_X86_5fMOVSQ64 cr4 pos disp sail_hl_x86_rip_rel_inactive)
          s t <=>
        sail_hl_without_events events
          (x86_MOVSQ F RDI RSI (rvalue(word 1:int64))) s t)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `bit 12 (read cr4 (s:x86state):64 word)` THEN
  ASM_REWRITE_TAC[x86_sail_canonical; RSI; RDI; GPR64; READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN SAIL_HL_X86_STRING_TAC sail_hl_X86_5fMOVSQ64);;

let SAIL_HL_X86_STOSQ64_EQ = prove
 (`!cr4 pos disp s t.
   x86_sail_canonical cr4 (read RDI s) s
   ==> (sail_hl_without_events events
          (sail_hl_X86_5fSTOSQ64 cr4 pos disp sail_hl_x86_rip_rel_inactive)
          s t <=>
        sail_hl_without_events events
          (x86_STOSQ F RDI RAX (rvalue(word 1:int64))) s t)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `bit 12 (read cr4 (s:x86state):64 word)` THEN
  ASM_REWRITE_TAC[x86_sail_canonical; RDI; GPR64; READ_COMPONENT_COMPOSE] THEN
  DISCH_TAC THEN SAIL_HL_X86_STRING_TAC sail_hl_X86_5fSTOSQ64);;

List.iter sail_hl_report [
  "SAIL_HL_X86_MOVSQ64_EQ", SAIL_HL_X86_MOVSQ64_EQ;
  "SAIL_HL_X86_STOSQ64_EQ", SAIL_HL_X86_STOSQ64_EQ;
];;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_X86_STRING_PROOFS_OK";;
