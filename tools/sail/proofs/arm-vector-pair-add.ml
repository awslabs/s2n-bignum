(* ADDP's wrapping adjacent-lane sums, at all seven legal geometries.
   Register values and overlaps remain symbolic. The successful AdvSIMD
   access interpretation is unchanged; full decoding is not compared. *)
needs "tools/sail/proofs/report.ml";;
loadt "tools/sail/_build/arm-vector-pair-add.ml";;

let SAIL_HL_ARM_VECTOR_PAIR_WRAPPING_TAC definition =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[definition; arm_ADDP_VEC; assign; LET_DEF; LET_END_DEF;
    FST; SND; NUM_OF_INT_OF_NUM; QREG'; DREG;
    READ_ZEROTOP_64; WRITE_ZEROTOP_64;
    usimd8; usimd4; usimd2; IWORD_INT_ADD; IWORD_IVAL] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[EQ_SYM_EQ] THEN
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
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let SAIL_HL_ARM_VECTOR_PAIR_WRAPPING_CLAIM width element definition =
  let _,body = strip_forall(concl definition) in
  let source = fst(dest_const(fst(strip_comb(lhand body)))) in
  let statement = parse_term
    ("!d n m:5 word. !s t:armstate. " ^ source ^
     " d n m s t <=> arm_ADDP_VEC (QREG' d) (QREG' n) (QREG' m) " ^
     string_of_int element ^ " " ^ string_of_int width ^ " s t") in
  let theorem = prove(statement,SAIL_HL_ARM_VECTOR_PAIR_WRAPPING_TAC definition) in
  let name = Printf.sprintf "SAIL_HL_ARM_ADDP_VEC%dE%d_EQ" width element in
  sail_hl_report(name,theorem);;

List.iter (fun (width,element,definition) ->
  SAIL_HL_ARM_VECTOR_PAIR_WRAPPING_CLAIM width element definition) [
  64,8,sail_hl_arm_5fADDP_5fVEC64E8;
  64,16,sail_hl_arm_5fADDP_5fVEC64E16;
  64,32,sail_hl_arm_5fADDP_5fVEC64E32;
  128,8,sail_hl_arm_5fADDP_5fVEC128E8;
  128,16,sail_hl_arm_5fADDP_5fVEC128E16;
  128,32,sail_hl_arm_5fADDP_5fVEC128E32;
  128,64,sail_hl_arm_5fADDP_5fVEC128E64;
];;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_ARM_VECTOR_PAIR_ADD_PROOFS_OK";;
