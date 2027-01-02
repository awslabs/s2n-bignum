(* Stack instructions in long mode with no operand-size override:
   LEAVE, PUSH r64/m64, POP r64, PUSH imm32, PUSH imm8, CALL rel32 and RET.

   Each statement compares a generated Sail relation with the s2n-bignum
   function of the same instruction, on the complete state except the
   event trace: registers, flags and memory. The generated relations keep
   Sail's original bodies, including its push and pop helpers.
   read_mem_data and read_mem_linear(n, a, PT_Read) are interpreted as a
   total little-endian load and write_mem_linear as a total store. Paging,
   permissions, faults and debug breakpoints are not compared.

   Forms.
   - LEAVE64 is compared with x86_LEAVE.
   - PUSH64_R0..R7 and POP64_R0..R7 take the REX.B bit b:1 word. Register
     number word_join b (word k:3 word) is compared with x86_PUSH or
     x86_POP on the 64-bit register of that number, for either value of
     b. POP RSP is covered: both sides write RSP first and the
     destination second.
   - PUSH64_I32 and PUSH64_I8 are compared with x86_PUSH of
     rvalue(word_sx imm), as Sail sign-extends the immediate to 64 bits.
   - CALL64_REL32 and RET64 are compared with x86_CALL and x86_RET.

   Next RIP. Sail's fetch loop executes an instruction and then sets
   RIP to the register next_rip if it holds a value, else to decode_pos,
   the address after the instruction. s2n-bignum has already set RIP to
   that address when an instruction runs. So the statements bind
   decode_pos to RIP, and bind next_rip to sail_hl_x86_next_rip. This
   component reads as None (INL one). Writing None leaves the state
   unchanged, as the loop would fall through to decode_pos. Writing
   Some x (INR x) sets RIP to x.

   Vendor. CALL and RET carry the component reg_vendor, which Sail reads
   only if a 0x66 prefix is present. These roots fix that prefix to
   absent, so the statements quantify over every vendor component and
   the proofs never use it.

   Events. s2n-bignum records an EventLoad for a pop, an EventStore for a
   push and an EventJump for CALL and RET. Sail records no events. So
   every statement compares both relations through
   sail_hl_without_events, which empties the event list of the final
   states. Every other state component is still compared.

   One tactic serves all forms. It unfolds the root and the s2n-bignum
   function, evaluates the decoder on the fixed prefix fields, turns
   Sail's bytes64 store into a bytes store, resolves reads over the
   writes before them, and sorts independent writes into one order
   (events, memory, registers, other). The two sides then agree. *)
needs "x86/proofs/base.ml";;
needs "tools/sail/proofs/without-events.ml";;
needs "tools/sail/proofs/report.ml";;
needs "tools/sail/proofs/x86-scalar-lemmas.ml";;
needs "tools/sail/proofs/x86-address-lemmas.ml";;
needs "tools/sail/proofs/fresh-model.ml";;

let sail_hl_stack_standard_new_definition = new_definition;;
module Sail_hl_x86_stack_model = struct
let new_definition = Sail_hl_fresh_model.new_definition;;
loadt "tools/sail/_build/x86-stack.ml";;
end;;
open Sail_hl_x86_stack_model;;
let new_definition = sail_hl_stack_standard_new_definition;;

(* next_rip as a component: the read gives None, a write of None leaves
   the state alone and a write of Some x sets RIP to x. *)
let sail_hl_x86_next_rip = new_definition
 `sail_hl_x86_next_rip:(x86state,1+64 word)component =
    component((\s. INL one),
              (\v s. if v = INL one then s else write RIP (OUTR v) s))`;;

let SAIL_HL_X86_NEXT_RIP_WRITE = prove
 (`!x:64 word. !s. write sail_hl_x86_next_rip (INR x) s = write RIP x s`,
  REWRITE_TAC[sail_hl_x86_next_rip; write; distinctness "sum"; OUTR]);;

let SAIL_HL_X86_SUBWORD_64 = prove
 (`!x:64 word. word_subword x (0,64) = x`,
  GEN_TAC THEN MATCH_MP_TAC WORD_SUBWORD_TRIVIAL THEN
  REWRITE_TAC[DIMINDEX_64; LE_REFL]);;

(* Sail stores a 64-bit word through bytes64; s2n-bignum stores its
   value through bytes. *)
let SAIL_HL_X86_WRITE_BYTES64 = prove
 (`!a:int64 x s. write (memory :> bytes64 a) x s =
                 write (memory :> bytes(a,8)) (val x) s`,
  REWRITE_TAC[bytes64; WRITE_COMPONENT_COMPOSE; asword; through; write]);;

(* Sort adjacent independent writes so that events come innermost, then
   memory, then registers, then the rest. A swap needs a kernel proof
   that the two components are orthogonal; two registers with symbolic
   numbers are left in place. *)
let SAIL_HL_X86_STACK_ORDER_WRITES_CONV =
  let register = `registers :> element (d:4 word)` in
  let rank component =
    if component = `events` then 0
    else if (try lhand component = `memory` with Failure _ -> false) then 1
    else if can (term_match [] register) component then 2
    else 3 in
  let rule = PART_MATCH (lhand o rand) SAIL_HL_X86_WRITE_COMMUTE in
  fun tm ->
    let _, args = strip_comb tm in
    let outer, inner = match args with
      | [c; _; body] ->
          (match strip_comb body with
           | Const("write",_), [d; _; _] -> c,d
           | _ -> failwith "x86 write ordering")
      | _ -> failwith "x86 write ordering" in
    if rank outer >= rank inner then failwith "x86 writes already ordered";
    let th = rule tm in
    MP th (ORTHOGONAL_COMPONENTS_CONV (lhand(concl th)));;

(* [roots] unfolds the generated relation. [extras] unfolds s2n-bignum's
   function and anything else that one form needs. *)
let SAIL_HL_X86_STACK_TAC ?(guards=ALL_TAC) roots extras =
  REPEAT GEN_TAC THEN
  REWRITE_TAC(sail_hl_without_events :: roots @ extras @
    [SAIL_HL_X86_NEXT_RIP_WRITE; SAIL_HL_X86_SUBWORD_64;
     SAIL_HL_X86_WRITE_BYTES64; assign; seq;
     LET_DEF; LET_END_DEF; RSP; RBP; GPR64; FST; SND; OUTL; OUTR;
     GSYM WORD_IWORD; WORD_VAL; NUM_OF_INT_OF_NUM; WORD_ZX_TRIVIAL]) THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  guards THEN
  REWRITE_TAC[UNWIND_THM1] THEN
  CONV_TAC(DEPTH_CONV NUM_DIV_CONV) THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV SAIL_HL_X86_STACK_ORDER_WRITES_CONV) THEN
  CONV_TAC(DEPTH_CONV COMPONENT_WRITE_OVER_WRITE_CONV) THEN
  (REFL_TAC ORELSE PRINT_GOAL_TAC);;

let SAIL_HL_X86_LEAVE64_EQ = prove
 (`!s t:x86state.
     sail_hl_without_events events sail_hl_X86_5fLEAVE64 s t <=>
     sail_hl_without_events events x86_LEAVE s t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[sail_hl_without_events; sail_hl_X86_5fLEAVE64; x86_LEAVE; assign; seq;
              LET_DEF; LET_END_DEF; RSP; RBP; GPR64; FST; SND; OUTL; OUTR;
              GSYM WORD_IWORD; WORD_VAL; NUM_OF_INT_OF_NUM;
              WORD_ZX_TRIVIAL] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  REWRITE_TAC[UNWIND_THM1; bytes64; READ_COMPONENT_COMPOSE] THEN
  CONV_TAC(TOP_DEPTH_CONV SAIL_HL_X86_EVENTS_INWARD_CONV) THEN
  CONV_TAC(DEPTH_CONV COMPONENT_WRITE_OVER_WRITE_CONV) THEN
  REWRITE_TAC[asword; through; read] THEN
  (REFL_TAC ORELSE PRINT_GOAL_TAC));;

let SAIL_HL_X86_PUSH_ROOTS =
  [sail_hl_X86_5fPUSH64_5fR0; sail_hl_X86_5fPUSH64_5fR1;
   sail_hl_X86_5fPUSH64_5fR2; sail_hl_X86_5fPUSH64_5fR3;
   sail_hl_X86_5fPUSH64_5fR4; sail_hl_X86_5fPUSH64_5fR5;
   sail_hl_X86_5fPUSH64_5fR6; sail_hl_X86_5fPUSH64_5fR7];;
let SAIL_HL_X86_POP_ROOTS =
  [sail_hl_X86_5fPOP64_5fR0; sail_hl_X86_5fPOP64_5fR1;
   sail_hl_X86_5fPOP64_5fR2; sail_hl_X86_5fPOP64_5fR3;
   sail_hl_X86_5fPOP64_5fR4; sail_hl_X86_5fPOP64_5fR5;
   sail_hl_X86_5fPOP64_5fR6; sail_hl_X86_5fPOP64_5fR7];;

let SAIL_HL_X86_STACK_CLAIM name statement roots extras =
  name,prove(parse_term statement, SAIL_HL_X86_STACK_TAC roots extras);;

(* PUSH r64 and POP r64 take REX.B as b. The register number is
   word_join b (word k). *)
let SAIL_HL_X86_PUSH_POP_CLAIMS =
  List.concat_map (fun (operation,roots,definition) ->
    map (fun k ->
      SAIL_HL_X86_STACK_CLAIM
        (Printf.sprintf "SAIL_HL_X86_%s64_R%d_EQ" operation k)
        (Printf.sprintf
          "!b:1 word. !s t:x86state. \
           sail_hl_without_events events (sail_hl_X86_5f%s64_5fR%d b) s t <=> \
           sail_hl_without_events events \
             (x86_%s (registers :> element \
                       (word_join b (word %d:3 word):4 word))) s t"
          operation k operation k)
        [List.nth roots k] [definition])
      (0--7))
    ["PUSH",SAIL_HL_X86_PUSH_ROOTS,x86_PUSH;
     "POP",SAIL_HL_X86_POP_ROOTS,x86_POP];;

let SAIL_HL_X86_PUSH64_I32_EQ = prove
 (`!imm:32 word. !s t:x86state.
     sail_hl_without_events events (sail_hl_X86_5fPUSH64_5fI32 imm) s t <=>
     sail_hl_without_events events
       (x86_PUSH (rvalue (word_sx imm:64 word))) s t`,
  SAIL_HL_X86_STACK_TAC [sail_hl_X86_5fPUSH64_5fI32] [x86_PUSH; rvalue]);;

let SAIL_HL_X86_PUSH64_I8_EQ = prove
 (`!imm:8 word. !s t:x86state.
     sail_hl_without_events events (sail_hl_X86_5fPUSH64_5fI8 imm) s t <=>
     sail_hl_without_events events
       (x86_PUSH (rvalue (word_sx imm:64 word))) s t`,
  SAIL_HL_X86_STACK_TAC [sail_hl_X86_5fPUSH64_5fI8] [x86_PUSH; rvalue]);;

let SAIL_HL_X86_CALL64_REL32_EQ = prove
 (`!vendor off s t.
     sail_hl_without_events events
       (sail_hl_X86_5fCALL64_5fREL32 RIP sail_hl_x86_next_rip vendor off)
       s t <=>
     sail_hl_without_events events
       (x86_CALL (word_add (read RIP s) (word_sx off))) s t`,
  SAIL_HL_X86_STACK_TAC [sail_hl_X86_5fCALL64_5fREL32] [x86_CALL; x86_PUSH]);;

let SAIL_HL_X86_RET64_EQ = prove
 (`!vendor s t.
     sail_hl_without_events events
       (sail_hl_X86_5fRET64 sail_hl_x86_next_rip vendor) s t <=>
     sail_hl_without_events events x86_RET s t`,
  SAIL_HL_X86_STACK_TAC [sail_hl_X86_5fRET64] [x86_RET]);;

let SAIL_HL_X86_STACK_CLAIMS =
  ["SAIL_HL_X86_LEAVE64_EQ",SAIL_HL_X86_LEAVE64_EQ] @
  SAIL_HL_X86_PUSH_POP_CLAIMS @
  ["SAIL_HL_X86_PUSH64_I32_EQ",SAIL_HL_X86_PUSH64_I32_EQ;
   "SAIL_HL_X86_PUSH64_I8_EQ",SAIL_HL_X86_PUSH64_I8_EQ;
   "SAIL_HL_X86_CALL64_REL32_EQ",SAIL_HL_X86_CALL64_REL32_EQ;
   "SAIL_HL_X86_RET64_EQ",SAIL_HL_X86_RET64_EQ];;
(* FF /6 reads its register or resolved memory source before changing RSP.
   The memory form keeps Sail's canonical-address check. *)
let SAIL_HL_X86_PUSH64_R_EQ = prove
 (`!m:4 word. !s t:x86state.
   sail_hl_without_events events (sail_hl_X86_5fPUSH64_5fR m) s t <=>
   sail_hl_without_events events (x86_PUSH (GPR64 (Gpr m Full_64))) s t`,
  SAIL_HL_X86_STACK_TAC [sail_hl_X86_5fPUSH64_5fR] [x86_PUSH]);;

let SAIL_HL_X86_PUSH64_MEM_EQ = prove
 (`!cr4 pos disp address s t.
   x86_sail_canonical cr4 address s
   ==> (sail_hl_without_events events
          (sail_hl_X86_5fPUSH64_5fMEM cr4 pos disp
             sail_hl_x86_rip_rel_inactive address) s t <=>
        sail_hl_without_events events (x86_PUSH (memory :> bytes64 address))
          s t)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `bit 12 (read cr4 (s:x86state):64 word)` THEN
  ASM_REWRITE_TAC[x86_sail_canonical] THEN DISCH_TAC THEN
  SAIL_HL_X86_STACK_TAC
    ~guards:(ASM_REWRITE_TAC(SAIL_HL_X86_REDUCED_CANONICAL @
      [SAIL_HL_X86_BIT1; SAIL_HL_X86_COND_NN; sail_hl_result_case;
       distinctness "sum"]))
    [sail_hl_X86_5fPUSH64_5fMEM] [x86_PUSH; SAIL_HL_X86_RIP_REL_READ]);;

let SAIL_HL_X86_STACK_CLAIMS = SAIL_HL_X86_STACK_CLAIMS @
  ["SAIL_HL_X86_PUSH64_R_EQ", SAIL_HL_X86_PUSH64_R_EQ;
   "SAIL_HL_X86_PUSH64_MEM_EQ", SAIL_HL_X86_PUSH64_MEM_EQ];;
if length SAIL_HL_X86_STACK_CLAIMS <> 23 ||
   length(setify(map fst SAIL_HL_X86_STACK_CLAIMS)) <> 23 then
  failwith "wrong stack claim inventory";;
List.iter sail_hl_report SAIL_HL_X86_STACK_CLAIMS;;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_X86_STACK_PROOFS_OK";;
