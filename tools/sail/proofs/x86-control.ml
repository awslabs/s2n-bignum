(* Near indirect JMP retains shina's write of Some(target) to next_rip.
   Bind this component to RIP through the Some constructor. The memory
   form uses a supplied DS address under Sail's canonical-address check.
   The comparison projects away s2n-bignum's event trace. *)
needs "x86/proofs/base.ml";;
needs "tools/sail/proofs/report.ml";;
needs "tools/sail/proofs/without-events.ml";;
needs "tools/sail/proofs/x86-address-lemmas.ml";;
needs "tools/sail/proofs/x86-scalar-lemmas.ml";;
needs "tools/sail/proofs/fresh-model.ml";;

let sail_hl_control_standard_new_definition = new_definition;;
module Sail_hl_x86_control_model = struct
let new_definition = Sail_hl_fresh_model.new_definition;;
loadt "tools/sail/_build/x86-control.ml";;
end;;
open Sail_hl_x86_control_model;;
let new_definition = sail_hl_control_standard_new_definition;;

let SAIL_HL_X86_PENDING_TARGET_WRITE = prove
 (`!target:64 word. !s:x86state.
    write (RIP :> through(INR,OUTR)) (INR target:1+64 word) s =
    write RIP target s`,
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; through; write; OUTR]);;

let SAIL_HL_X86_JMP_TAC ?(guards=ALL_TAC) definition =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[sail_hl_without_events; definition; x86_execute;
    SAIL_HL_X86_RIP_REL_READ;
    add_load_event; OPERAND64; register_size; regsize; GPR64;
    bytesize; bsid_semantics; assign; seq; LET_DEF; LET_END_DEF;
    FST; SND; OUTL; OUTR; GSYM WORD_IWORD; WORD_VAL; NUM_OF_INT_OF_NUM;
    WORD_ZX_TRIVIAL; SAIL_HL_X86_PENDING_TARGET_WRITE] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  guards THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES; WORD_VAL; bytes64;
    READ_COMPONENT_COMPOSE; UNWIND_THM1; sail_hl_result_case] THEN
  CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  REWRITE_TAC[UNWIND_THM1] THEN
  CONV_TAC(DEPTH_CONV SAIL_HL_X86_EVENTS_INWARD_CONV) THEN
  CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  CONV_TAC(DEPTH_CONV COMPONENT_WRITE_OVER_WRITE_CONV) THEN
  REWRITE_TAC[asword; through; read] THEN
  (REFL_TAC ORELSE MATCH_ACCEPT_TAC EQ_SYM_EQ ORELSE PRINT_GOAL_TAC);;

let SAIL_HL_X86_JMP64_R_EQ = prove
 (`!vendor m s t.
    sail_hl_without_events events
      (sail_hl_X86_5fJMP64_5fR (RIP :> through(INR,OUTR)) vendor m) s t <=>
    sail_hl_without_events events
      (x86_execute (JUMP_INDIRECT(Register(Gpr m Full_64)))) s t`,
  SAIL_HL_X86_JMP_TAC sail_hl_X86_5fJMP64_5fR);;

let SAIL_HL_X86_JMP64_MEM_EQ = prove
 (`!cr4 pos disp vendor address s t.
    x86_sail_canonical cr4 address s
    ==> (sail_hl_without_events events
           (sail_hl_X86_5fJMP64_5fMEM cr4 pos (RIP :> through(INR,OUTR))
              disp sail_hl_x86_rip_rel_inactive vendor address) s t <=>
         sail_hl_without_events events
           (x86_execute
             (JUMP_INDIRECT(Memop Quadword (Bsid NONE NONE (word 0) address))))
           s t)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `bit 12 (read cr4 (s:x86state):64 word)` THEN
  ASM_REWRITE_TAC[x86_sail_canonical] THEN DISCH_TAC THEN
  SAIL_HL_X86_JMP_TAC
    ~guards:(ASM_REWRITE_TAC(SAIL_HL_X86_REDUCED_CANONICAL @
      [SAIL_HL_X86_BIT1; SAIL_HL_X86_COND_NN; sail_hl_result_case;
       distinctness "sum"]))
    sail_hl_X86_5fJMP64_5fMEM);;

List.iter sail_hl_report [
  "SAIL_HL_X86_JMP64_R_EQ", SAIL_HL_X86_JMP64_R_EQ;
  "SAIL_HL_X86_JMP64_MEM_EQ", SAIL_HL_X86_JMP64_MEM_EQ;
];;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_X86_CONTROL_PROOFS_OK";;
