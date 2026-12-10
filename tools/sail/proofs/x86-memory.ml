(* Memory-address forms of x86: LEA r64/r32/r16, m; non-REP MOVSB; and the
   VEX store VMOVHPD m64, xmm.

   Each statement compares a generated Sail relation with the s2n-bignum
   function of the same instruction, on the complete state except the
   event trace: registers, SIMD registers, flags and memory. The
   generated relations keep Sail's original bodies. read_mem_linear(n, a,
   PT_Read) is interpreted as a total little-endian load and
   write_mem_linear as a total store, as in the stack suite. Paging,
   permissions, segment limits and debug breakpoints are not compared.

   Forms.
   - LEA64_RM, LEA32_RM and LEA16_RM are shina's LEA (opcode 8D) with no
     prefix and REX.W, with no prefix, and with the 0x66 prefix. They are
     compared with x86_LEA on the 64-bit register d, GPR32_Z of d and
     GPR16 of d. The 32 and 16 bit forms take the low bits of the address.
   - MOVSB is the non-REP opcode A4, compared with x86_MOVSB F RDI RSI
     (rvalue (word 1)): s2n-bignum decodes A4 as MOVSB with an immediate
     size of one byte. It copies the byte at DS:RSI to ES:RDI, and steps
     RSI and RDI by +1 or -1 as the direction flag DF says.
   - VMOVHPD_MR is VEX.128.66.0F 17, which stores bits 127..64 of xmm x to
     memory. It is compared with x86_VMOVHPD on bytes64 of the address and
     SIMD128 of the register x.

   What is supplied. The LEA and VMOVHPD roots take the already decoded
   operand: for LEA the register d and the effective address ea, for
   VMOVHPD the register x and the effective address ea, as the result of
   fetch_modrm and modrm_rm with segment DS. How Sail computes an
   effective address from base, index, scale and displacement is not
   compared; the s2n-bignum side takes the same ea as a plain argument.
   MOVSB reads its addresses from RSI and RDI itself.

   Segments and CR4. In long mode the segment base is 0, so seg_linear
   returns the offset. It then rejects a non-canonical linear address with
   a general-protection fault, which leaves no final state in this
   relation. The test reads CR4 bit 12 (LA57): with it set the top 8 bits
   of the address must be all equal (a 57-bit address), else the top 17
   bits must be (a 48-bit address). x86_sail_canonical cr4 a s states
   this as word_sx (word_zx a) = a at 57 or 48 bits, and the lemmas
   SAIL_HL_X86_CANON57 and SAIL_HL_X86_CANON48 show that Sail's test
   agrees. The roots take CR4 as a component, so the statements quantify
   over every component. s2n-bignum has no CR4, no fault and no address
   check.

   rip_rel_pending, decode_pos and rip_rel_disp. These are shina decoder
   registers, passed to MOVSB and VMOVHPD as components. Only the
   RIP-relative decoding in modrm_rm sets rip_rel_pending, and the roots
   supply the decoded operand, so rip_rel_pending is false. The statements
   bind it to sail_hl_x86_rip_rel_inactive, whose read is always false and
   whose write changes nothing. Sail reads decode_pos and rip_rel_disp
   only when rip_rel_pending holds, so the statements quantify over them
   and the proofs never use them.

   The canonical-address difference. A non-canonical RSI, RDI or ea has
   no final state in Sail but a final state in s2n-bignum. The _DIFF
   statements give this for the source address RSI of MOVSB and the
   address ea of VMOVHPD: s2n-bignum has a final state, Sail has none.
   The _EXACT statements give the exact relation: Sail's relation holds
   iff the addresses are canonical and the s2n-bignum relation holds.

   MOVSB checks RDI after its load. Sail tests RSI, loads the byte, and
   only then tests RDI. Sail's relation records no events, so the load
   does not change the state and both tests read CR4 at the initial
   state s.

   Events. s2n-bignum's x86_MOVSB records an EventLoad and an
   EventStore. Sail records no events, so the MOVSB _EXACT statement
   compares both relations through sail_hl_without_events, which empties
   the event list of the final states. s2n-bignum's x86_VMOVHPD records
   no event, so the VMOVHPD statement compares the relations directly.

   Not covered: REP MOVSB (the REP prefix), MOVSW, MOVSD and MOVSQ, a
   segment override, an address-size override, and RIP-relative addresses.

   One tactic, SAIL_HL_X86_MEMORY_TAC, serves MOVSB and VMOVHPD. It
   unfolds the root and the s2n-bignum function, evaluates the decoder on
   the fixed prefix fields and the false rip_rel_pending, rewrites each
   canonical test to x86_sail_canonical's form, and splits on every
   remaining condition: CR4 bit 12 in each state, the two address tests,
   and DF. In each case the two sides then agree after the reads are
   resolved over the writes before them and independent writes are sorted
   into one order (events, memory, registers). The LEA forms use the
   shared scalar tactic. *)
needs "x86/proofs/base.ml";;
needs "tools/sail/proofs/without-events.ml";;
needs "tools/sail/proofs/report.ml";;
needs "tools/sail/proofs/x86-scalar-lemmas.ml";;
needs "tools/sail/proofs/fresh-model.ml";;

let sail_hl_memory_standard_new_definition = new_definition;;
module Sail_hl_x86_memory_model = struct
let new_definition = Sail_hl_fresh_model.new_definition;;
loadt "tools/sail/_build/x86-memory.ml";;
end;;
open Sail_hl_x86_memory_model;;
let new_definition = sail_hl_memory_standard_new_definition;;

(* shina's rip_rel_pending: false, as the fetch loop sets it before each
   instruction; only modrm_rm's RIP-relative decoding sets it, and these
   roots supply the decoded operand. *)
let sail_hl_x86_rip_rel_inactive = new_definition
 `sail_hl_x86_rip_rel_inactive:(x86state,bool)component =
    component((\s. F), (\v s. s))`;;

let SAIL_HL_X86_RIP_REL_READ = prove
 (`!s:x86state. read sail_hl_x86_rip_rel_inactive s <=> F`,
  REWRITE_TAC[sail_hl_x86_rip_rel_inactive; read]);;

(* A canonical linear address under CR4.LA57 (bit 12): 57-bit with 5-level
   paging, else 48-bit. The name does not start with sail_hl_, which
   sail_hl_report takes for a generated root; the statements use it on
   the right of <=>. *)
let x86_sail_canonical = new_definition
 `x86_sail_canonical (cr4:(x86state,64 word)component) (a:64 word)
                     (s:x86state) <=>
    if bit 12 (read cr4 s) then word_sx(word_zx a:57 word):64 word = a
    else word_sx(word_zx a:48 word):64 word = a`;;

(* Sail's test, after unfolding, is that sign_extend of the top 8 bits
   (with LA57) or the top 17 bits (without) is neither all zeros nor all
   ones, which raises a fault. These two lemmas show that it holds exactly
   for the non-canonical addresses, and the third turns Sail's nested
   test into one condition. *)
let SAIL_HL_X86_CANON57 = prove
 (`!a:64 word.
     (word_sx(word_subword a (56,8):8 word):17 word = word 0 \/
      word_sx(word_subword a (56,8):8 word):17 word = word_not (word 0)) <=>
     word_sx(word_zx a:57 word):64 word = a`,
  GEN_TAC THEN BITBLAST_TAC);;

let SAIL_HL_X86_CANON48 = prove
 (`!a:64 word.
     (word_subword a (47,17):17 word = word 0 \/
      word_subword a (47,17):17 word = word_not (word 0)) <=>
     word_sx(word_zx a:48 word):64 word = a`,
  GEN_TAC THEN BITBLAST_TAC);;

let SAIL_HL_X86_COND_NN = prove
 (`!a b (x:A) y. (if ~a then (if ~b then x else y) else y) =
                 (if a \/ b then y else x)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `a:bool` THEN
  ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[]);;

let SAIL_HL_X86_BIT1 = prove
 (`!b. word (bitval b):1 word = word 1 <=> b`,
  GEN_TAC THEN BITBLAST_TAC);;

(* VMOVHPD's register number: modrm_xreg of the 3-bit field of x and the
   REX.R bit 3 of x is x. *)
let SAIL_HL_X86_XREG = prove
 (`!x:4 word. (iword (&(val (word_join (word (bitval (bit 3 x)):1 word)
     (word_subword (word_join (word 0:2 word)
        (word_join (word_subword x (0,3):3 word) (word 0:3 word):6 word)
        :8 word) (3,3):3 word):4 word))):5 word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM WORD_IWORD; WORD_VAL] THEN BITBLAST_TAC);;

let SAIL_HL_X86_SUBWORD_64 = prove
 (`!x:64 word. word_subword x (0,64) = x`,
  GEN_TAC THEN MATCH_MP_TAC WORD_SUBWORD_TRIVIAL THEN
  REWRITE_TAC[DIMINDEX_64; LE_REFL]);;

(* The step of 1 or -1 that Sail adds to RSI and RDI, as s2n-bignum
   writes it. *)
let SAIL_HL_X86_ADD_MINUS1 = prove
 (`!x:64 word. word_add x (iword (-- &1)) = word_sub x (word 1)`,
  GEN_TAC THEN REWRITE_TAC[IWORD_INT_NEG; WORD_IWORD] THEN
  CONV_TAC WORD_RULE);;

(* A copy of one byte. *)
let SAIL_HL_X86_MOVSB1_ONE = prove
 (`!df a b:64 word. x86_movsb df a b 1 = x86_movsb1 a b 0`,
  REWRITE_TAC[ONE; x86_movsb; I_O_ID; COND_ID]);;

(* Sort adjacent independent writes so that events come innermost, then
   memory, then the rest. A swap needs a kernel proof that the two
   components are orthogonal. *)
let SAIL_HL_X86_MEMORY_ORDER_WRITES_CONV =
  let rank component =
    if component = `events` then 0
    else if (try lhand component = `memory` with Failure _ -> false) then 1
    else 2 in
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
   function. [cases] is a tactic that splits on a state value that the
   form reads but the others do not (DF for MOVSB). *)
let SAIL_HL_X86_MEMORY_TAC roots extras cases =
  REPEAT GEN_TAC THEN
  REWRITE_TAC(sail_hl_without_events :: roots @ extras @
    [RSI; RDI; GPR64; SAIL_HL_X86_RIP_REL_READ; seq; assign;
     sail_hl_result_case; LET_DEF; LET_END_DEF; FST; SND; OUTL; OUTR;
     COND_CLAUSES; read;
     SAIL_HL_X86_COND_NN; SAIL_HL_X86_CANON57; SAIL_HL_X86_CANON48;
     SAIL_HL_X86_BIT1; SAIL_HL_X86_XREG; x86_sail_canonical; WORD_ADD_0;
     WORD_ZX_TRIVIAL]) THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  cases THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  REPEAT(COND_CASES_TAC THEN
         ASM_REWRITE_TAC[sail_hl_result_case; COND_CLAUSES;
                         distinctness "sum"; injectivity "sum"]) THEN
  REWRITE_TAC[SAIL_HL_X86_MOVSB1_ONE; x86_movsb1] THEN
  CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[SAIL_HL_X86_SUBWORD_64; WORD_IWORD; SAIL_HL_X86_ADD_MINUS1;
              WORD_ADD_0; WORD_SUB_0; UNWIND_THM1] THEN
  CONV_TAC(TOP_DEPTH_CONV SAIL_HL_X86_MEMORY_ORDER_WRITES_CONV) THEN
  CONV_TAC(DEPTH_CONV COMPONENT_WRITE_OVER_WRITE_CONV) THEN
  CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  (REFL_TAC ORELSE PRINT_GOAL_TAC);;

(* A _DIFF theorem from the _EXACT one. Where the address test fails,
   the s2n-bignum function still has a final state: unfold it into a
   chain of assignments, whose result is a closed term. Sail's relation
   has no final state, by the exact relation and the failed test.
   [wrapped] says that the exact relation compares through
   sail_hl_without_events: a final state t of Sail's relation is then
   also a final state of the wrapped relation, which the exact relation
   rejects. *)
let SAIL_HL_X86_MEMORY_DIFF_TAC wrapped exact extras =
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC(extras @ [seq; assign; LET_DEF; LET_END_DEF]) THEN
    REWRITE_TAC[UNWIND_THM1] THEN
    W(fun (_,w) -> EXISTS_TAC(lhand(snd(dest_exists w)))) THEN REFL_TAC;
    if wrapped then
      X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL exact) THEN REWRITE_TAC[sail_hl_without_events] THEN
      ASM_MESON_TAC[]
    else ASM_REWRITE_TAC[exact]];;

(* LEA at one width. The register is the 64-bit register d, GPR32_Z d or
   GPR16 d, and the value is the address truncated to the width. *)
let SAIL_HL_X86_LEA_CLAIM width root name theorem_name =
  let component = SAIL_HL_X86_GPR_COMPONENT width false "d" in
  let value = if width = 64 then "ea" else "(word_zx ea)" in
  let statement = parse_term(Printf.sprintf
    "!d ea s t. %s d ea s t <=> x86_LEA %s %s s t" name component value) in
  theorem_name,
  prove(statement, SAIL_HL_X86_SCALAR_TAC [root] [width] [] [x86_LEA]);;

let SAIL_HL_X86_LEA_CLAIMS =
  [SAIL_HL_X86_LEA_CLAIM 64 sail_hl_X86_5fLEA64_5fRM
     "sail_hl_X86_5fLEA64_5fRM" "SAIL_HL_X86_LEA64_RM_EQ";
   SAIL_HL_X86_LEA_CLAIM 32 sail_hl_X86_5fLEA32_5fRM
     "sail_hl_X86_5fLEA32_5fRM" "SAIL_HL_X86_LEA32_RM_EQ";
   SAIL_HL_X86_LEA_CLAIM 16 sail_hl_X86_5fLEA16_5fRM
     "sail_hl_X86_5fLEA16_5fRM" "SAIL_HL_X86_LEA16_RM_EQ"];;

(* MOVSB: DF selects the step. *)
let SAIL_HL_X86_MOVSB_EXACT = prove
 (`!cr4 pos disp s t.
     sail_hl_without_events events
       (sail_hl_X86_5fMOVSB cr4 pos disp sail_hl_x86_rip_rel_inactive) s t <=>
     x86_sail_canonical cr4 (read RSI s) s /\
     x86_sail_canonical cr4 (read RDI s) s /\
     sail_hl_without_events events
       (x86_MOVSB F RDI RSI (rvalue (word 1))) s t`,
  SAIL_HL_X86_MEMORY_TAC [sail_hl_X86_5fMOVSB] [x86_MOVSB; rvalue]
    (ASM_CASES_TAC `read DF (s:x86state)` THEN
     ASM_REWRITE_TAC[BITVAL_CLAUSES; COND_CLAUSES]));;

let SAIL_HL_X86_MOVSB_DIFF = prove
 (`!cr4 pos disp s.
     ~x86_sail_canonical cr4 (read RSI s) s
     ==> (?t. x86_MOVSB F RDI RSI (rvalue (word 1)) s t) /\
         (!t. ~sail_hl_X86_5fMOVSB cr4 pos disp
                 sail_hl_x86_rip_rel_inactive s t)`,
  SAIL_HL_X86_MEMORY_DIFF_TAC true SAIL_HL_X86_MOVSB_EXACT [x86_MOVSB]);;

(* VMOVHPD: neither relation records an event. *)
let SAIL_HL_X86_VMOVHPD_MR_EXACT = prove
 (`!cr4 pos disp x ea s t.
     sail_hl_X86_5fVMOVHPD_5fMR cr4 pos disp sail_hl_x86_rip_rel_inactive
       x ea s t <=>
     x86_sail_canonical cr4 ea s /\
     x86_VMOVHPD (memory :> bytes64 ea)
                 (SIMD128 (Simdreg (word_zx x) Lower_128)) s t`,
  SAIL_HL_X86_MEMORY_TAC [sail_hl_X86_5fVMOVHPD_5fMR] [x86_VMOVHPD] ALL_TAC);;

let SAIL_HL_X86_VMOVHPD_MR_DIFF = prove
 (`!cr4 pos disp x ea s.
     ~x86_sail_canonical cr4 ea s
     ==> (?t. x86_VMOVHPD (memory :> bytes64 ea)
                          (SIMD128 (Simdreg (word_zx x) Lower_128)) s t) /\
         (!t. ~sail_hl_X86_5fVMOVHPD_5fMR cr4 pos disp
                 sail_hl_x86_rip_rel_inactive x ea s t)`,
  SAIL_HL_X86_MEMORY_DIFF_TAC false SAIL_HL_X86_VMOVHPD_MR_EXACT [x86_VMOVHPD]);;

let SAIL_HL_X86_MEMORY_CLAIMS =
  SAIL_HL_X86_LEA_CLAIMS @
  ["SAIL_HL_X86_MOVSB_DIFF",SAIL_HL_X86_MOVSB_DIFF;
   "SAIL_HL_X86_MOVSB_EXACT",SAIL_HL_X86_MOVSB_EXACT;
   "SAIL_HL_X86_VMOVHPD_MR_DIFF",SAIL_HL_X86_VMOVHPD_MR_DIFF;
   "SAIL_HL_X86_VMOVHPD_MR_EXACT",SAIL_HL_X86_VMOVHPD_MR_EXACT];;
if length SAIL_HL_X86_MEMORY_CLAIMS <> 7 ||
   length(setify(map fst SAIL_HL_X86_MEMORY_CLAIMS)) <> 7 then
  failwith "wrong memory claim inventory";;
List.iter sail_hl_report SAIL_HL_X86_MEMORY_CLAIMS;;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_X86_MEMORY_PROOFS_OK";;
