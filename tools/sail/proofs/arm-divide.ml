(* Unsigned 32/64-bit division, including divisor zero, register31 and
   arbitrary overlaps. The original Sail body converts to real numbers
   and rounds toward zero; the lemma below proves that calculation equals
   natural division. No substitute instruction body is used. *)
needs "tools/sail/proofs/report.ml";;
needs "tools/sail/proofs/arm-branch-state-lemmas.ml";;
let sail_hl_divide_before = definitions ();;
loadt "tools/sail/_build/arm-divide.ml";;
let sail_hl_divide_definitions =
  filter (fun theorem ->
    if mem theorem sail_hl_divide_before then false else
    let _,body = strip_forall(concl theorem) in
    let head,_ = strip_comb(lhand body) in
    let name,_ = dest_const head in
    String.length name >= 8 && String.sub name 0 8 = "sail_hl_")
    (definitions ());;

let SAIL_HL_ARM_UDIV_ROUND = prove
 (`!n m. ~(m = 0)
   ==> (if &n / &m < &0 then --int_of_real(floor(--(&n / &m)))
        else int_of_real(floor(&n / &m))) = &(n DIV m)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_NOT_LE; REAL_LE_DIV; REAL_POS;
    FLOOR_DIV_DIV; GSYM int_of_num] THEN
  (REFL_TAC ORELSE PRINT_GOAL_TAC));;

let SAIL_HL_ARM_DIVIDE_TAC definition =
  REPEAT GEN_TAC THEN
  REWRITE_TAC([definition; arm_UDIV; assign; SEQ; LET_DEF; LET_END_DEF;
    sail_hl_without_events; SAIL_HL_ARM_BRANCH_EVENTS_ERASE; UNWIND_THM1;
    FST; SND; XREG'; WREG'; NUM_OF_INT_OF_NUM;
    int_of_num_th; GSYM VAL_EQ_0] @ sail_hl_divide_definitions) THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  W(fun (_, goal) ->
    let test = find_term (fun term ->
      let head, arguments = strip_comb term in
      is_const head && fst(dest_const head) = "=" &&
      length arguments = 2 && type_of(hd arguments) = `:num` &&
      is_numeral(last arguments) && last arguments = `0`) goal in
    ASM_CASES_TAC test) THEN
  ASM_SIMP_TAC[SAIL_HL_ARM_UDIV_ROUND; DIV_ZERO;
    GSYM WORD_IWORD; WORD_VAL; ARM_ZERO_REGISTER; READ_RVALUE] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND; UNWIND_THM1] THEN
  (REFL_TAC ORELSE PRINT_GOAL_TAC);;

let SAIL_HL_ARM_UDIV32_EQ = prove
 (`!d n m:5 word. !s t:armstate.
   sail_hl_without_events events (sail_hl_arm_5fUDIV32 d n m) s t <=>
   sail_hl_without_events events (arm_UDIV (WREG' d) (WREG' n) (WREG' m)) s t`,
  SAIL_HL_ARM_DIVIDE_TAC sail_hl_arm_5fUDIV32);;

let SAIL_HL_ARM_UDIV64_EQ = prove
 (`!d n m:5 word. !s t:armstate.
   sail_hl_without_events events (sail_hl_arm_5fUDIV64 d n m) s t <=>
   sail_hl_without_events events (arm_UDIV (XREG' d) (XREG' n) (XREG' m)) s t`,
  SAIL_HL_ARM_DIVIDE_TAC sail_hl_arm_5fUDIV64);;

List.iter sail_hl_report [
  "SAIL_HL_ARM_UDIV32_EQ", SAIL_HL_ARM_UDIV32_EQ;
  "SAIL_HL_ARM_UDIV64_EQ", SAIL_HL_ARM_UDIV64_EQ;
];;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_ARM_DIVIDE_PROOFS_OK";;
