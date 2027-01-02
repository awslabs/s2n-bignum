(* Every decoded 8/16/32/64-bit single-lane load/store, retaining Q128 state. *)
loadt "tools/sail/proofs/fresh-model.ml";;
module Sail_hl_memory_model = struct
loadt "tools/sail/proofs/arm-memory-model-loader.ml";;
loadt "tools/sail/_build/arm-memory-lane.ml";;
end;;
loadt "tools/sail/proofs/arm-memory-support.ml";;

let SAIL_HL_ARM_MEMORY_LANE_FORMS =
  flat(map (fun operation -> flat(map (fun (element,bits) -> map (fun mode ->
    let fields = SAIL_HL_ARM_MEMORY_FIELDS
      (["rt";"n"] @ if mode = "POSTR" then ["m"] else []) @
      ["ix",parse_type (string_of_int bits ^ " word")] in
    "arm_" ^ operation ^ "128_SIMD_E" ^ string_of_int element ^ "_" ^ mode, fields,
    parse_term ("arm_" ^ operation ^ " (QREG' rt) (XREG_SP n) (" ^
      SAIL_HL_ARM_MEMORY_POST mode (element / 8) ^ ") " ^
      string_of_int element ^ " (val(ix:" ^ string_of_int bits ^ " word))")
  ) ["NO";"POSTI";"POSTR"]) [8,4;16,3;32,2;64,1]))
    ["LD1_LANE";"ST1_LANE"]);;

(* This exhaustive proof split retains all four encoded Q:S values.
   It does not constrain a program's lane selector. *)
let SAIL_HL_ARM_MEMORY_LANE_CASES = map (fun bits ->
  let ty = parse_type (string_of_int bits ^ " word") in
  let ix = mk_var("ix",ty) in
  let statement = parse_term
    ("!ix:" ^ string_of_int bits ^ " word. " ^
     String.concat " \\/ " (map (fun n ->
       "ix = word " ^ string_of_int n) (0--((1 lsl bits) - 1)))) in
  ty,prove(statement,
    GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD] THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(ISPEC ix VAL_BOUND) THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC)) [1;2;3;4];;

let SAIL_HL_ARM_MEMORY_LANE_TAC source_definition target_definition =
  REPEAT GEN_TAC THEN
  W(fun (_,goal) ->
    let ix = find (fun variable -> fst(dest_var variable) = "ix") (frees goal) in
    MP_TAC(SPEC ix (assoc (type_of ix) SAIL_HL_ARM_MEMORY_LANE_CASES))) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  SAIL_HL_ARM_MEMORY_STRUCTURE_TAC source_definition target_definition;;

SAIL_HL_ARM_MEMORY_CLAIMS "SAIL_HOL_LIGHT_ARM_MEMORY_LANE_PROOFS_OK"
  SAIL_HL_ARM_MEMORY_LANE_TAC SAIL_HL_ARM_MEMORY_LANE_FORMS;;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_ARM_MEMORY_LANE_PROOFS_OK";;
