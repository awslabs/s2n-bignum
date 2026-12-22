(* ADDHN/RADDHN and their high-half forms, for E8/E16/E32 results.
   Source sums are unbounded integers; target sums wrap at twice the
   result width. Discarding that overflow before the high-half extraction
   leaves the same result. The other destination half follows Vpart_set. *)
needs "tools/sail/proofs/report.ml";;
loadt "tools/sail/_build/arm-vector-add-high-narrow.ml";;

let SAIL_HL_ARM_ADD_HIGH_NARROW_SUM3 = prove
 (`!x y:N word. !c:num.
   word_add (word_add x y) (word c) = word(val x + val y + c)`,
  REWRITE_TAC[GSYM ADD_ASSOC; WORD_ADD; WORD_VAL; WORD_ADD_ASSOC]);;

let SAIL_HL_ARM_ADD_HIGH_NARROW_SUM2 = prove
 (`!x y:N word. word_add x y = word(val x + val y)`,
  REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let SAIL_HL_ARM_ADD_HIGH_NARROW_LANES = flat(map (fun element ->
  let wide = string_of_int (2 * element) and narrow = string_of_int element in
  map (fun rounded ->
    let amount = if rounded then " + 2 EXP " ^ string_of_int (element - 1) else "" in
    let source = "word_add x y" in
    let source = if rounded then
      "word_add (" ^ source ^ ") (word(2 EXP " ^
      string_of_int (element - 1) ^ "))" else source in
    let statement = parse_term
      ("!x y:" ^ wide ^ " word. " ^
       "word_subword (" ^ source ^ ") (" ^ narrow ^ "," ^ narrow ^
       "):" ^ narrow ^ " word = word((val x + val y" ^ amount ^
       ") DIV 2 EXP " ^ narrow ^ ")") in
    CONV_RULE NUM_REDUCE_CONV (prove(statement,
      REPEAT GEN_TAC THEN
      REWRITE_TAC[SAIL_HL_ARM_ADD_HIGH_NARROW_SUM3;
        SAIL_HL_ARM_ADD_HIGH_NARROW_SUM2; WORD_VAL] THEN
      SIMP_TAC[WORD_SUBWORD_WORD; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64;
        ARITH_RULE `8 + 8 <= 16`;
        ARITH_RULE `16 + 16 <= 32`;
        ARITH_RULE `32 + 32 <= 64`] THEN
      REWRITE_TAC[GSYM(DIMINDEX_CONV(parse_term("dimindex(:" ^ narrow ^ ")")));
        WORD_MOD_SIZE])))
    [false;true]) [8;16;32]);;

let SAIL_HL_ARM_ADD_HIGH_NARROW_TAC definition =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[definition; arm_ADDHN; arm_ADDHN2; arm_RADDHN; arm_RADDHN2;
    assign; LET_DEF; LET_END_DEF; FST; SND; QREG'; DREG;
    READ_ZEROTOP_64; WRITE_ZEROTOP_64; NUM_OF_INT_OF_NUM;
    simd8; simd4; simd2; usimd8; usimd4; usimd2;
    INT_OF_NUM_ADD; INT_OF_NUM_DIV; GSYM WORD_IWORD] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_DIV; NUM_OF_INT_OF_NUM] THEN
  CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC SAIL_HL_ARM_ADD_HIGH_NARROW_LANES THEN
  W(fun (_,goal) ->
    let is_write term = match strip_comb term with
      | Const("write",_), [_;_;_] -> true | _ -> false in
    let _,source = strip_comb(find_term is_write (lhand goal)) in
    let _,target = strip_comb(find_term is_write (rand goal)) in
    SUBGOAL_THEN (mk_eq(el 1 source,el 1 target))
      (fun theorem -> REWRITE_TAC[theorem; EQ_SYM_EQ]) THEN
    REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_INSERT; BIT_WORD_JOIN;
      BIT_WORD_SUBWORD; BIT_WORD_ZX; BIT_WORD_0] THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BIT_WORD; ADD_ASSOC; INT_OF_NUM_ADD; INT_OF_NUM_DIV;
      NUM_OF_INT_OF_NUM]);;

let SAIL_HL_ARM_ADD_HIGH_NARROW_CLAIM instruction element definition =
  let _,body = strip_forall(concl definition) in
  let source = fst(dest_const(fst(strip_comb(lhand body)))) in
  let statement = parse_term
    ("!d n m:5 word. !s t:armstate. " ^ source ^
     " d n m s t <=> arm_" ^ instruction ^
     " (QREG' d) (QREG' n) (QREG' m) " ^ string_of_int element ^ " s t") in
  let theorem = prove(statement,SAIL_HL_ARM_ADD_HIGH_NARROW_TAC definition) in
  let name = Printf.sprintf "SAIL_HL_ARM_%s64E%d_EQ" instruction element in
  sail_hl_report(name,theorem);;

List.iter (fun (instruction,element,definition) ->
  SAIL_HL_ARM_ADD_HIGH_NARROW_CLAIM instruction element definition) [
  "ADDHN",8,sail_hl_arm_5fADDHN64E8;
  "ADDHN",16,sail_hl_arm_5fADDHN64E16;
  "ADDHN",32,sail_hl_arm_5fADDHN64E32;
  "ADDHN2",8,sail_hl_arm_5fADDHN264E8;
  "ADDHN2",16,sail_hl_arm_5fADDHN264E16;
  "ADDHN2",32,sail_hl_arm_5fADDHN264E32;
  "RADDHN",8,sail_hl_arm_5fRADDHN64E8;
  "RADDHN",16,sail_hl_arm_5fRADDHN64E16;
  "RADDHN",32,sail_hl_arm_5fRADDHN64E32;
  "RADDHN2",8,sail_hl_arm_5fRADDHN264E8;
  "RADDHN2",16,sail_hl_arm_5fRADDHN264E16;
  "RADDHN2",32,sail_hl_arm_5fRADDHN264E32;
];;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_ARM_VECTOR_ADD_HIGH_NARROW_PROOFS_OK";;
