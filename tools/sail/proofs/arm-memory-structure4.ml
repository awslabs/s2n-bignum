(* Every decoded LD4/ST4 layout, with no or immediate/register writeback.
   The existing SAFE_EQ claim extracts the exact target guard and proves
   a witness for it. Reserved D64/E64 forms are not exported. *)
loadt "tools/sail/proofs/fresh-model.ml";;
module Sail_hl_memory_model = struct
loadt "tools/sail/proofs/arm-memory-model-loader.ml";;
loadt "tools/sail/_build/arm-memory-structure4.ml";;
end;;
loadt "tools/sail/proofs/arm-memory-support.ml";;

let SAIL_HL_ARM_MEMORY_STRUCTURE4_FORMS =
  SAIL_HL_ARM_MEMORY_STRUCTURE_FORMS ["LD4";"ST4"] [64;128]
    SAIL_HL_ARM_MEMORY_INTERLEAVED_ELEMENTS ["NO";"POSTI";"POSTR"]
    (SAIL_HL_ARM_MEMORY_INTERLEAVED_FORM 4);;

SAIL_HL_ARM_MEMORY_CLAIMS "SAIL_HOL_LIGHT_ARM_MEMORY_STRUCTURE4_PROOFS_OK"
  (fun source_definition target_definition ->
    SAIL_HL_ARM_MEMORY_STRUCTURE_TAC source_definition
      (REWRITE_RULE[word_interleave; LET_DEF] target_definition))
  SAIL_HL_ARM_MEMORY_STRUCTURE4_FORMS;;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_ARM_MEMORY_STRUCTURE4_PROOFS_OK";;
