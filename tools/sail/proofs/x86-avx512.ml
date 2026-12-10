(* AVX-512: register forms of the EVEX-encoded instructions and the
   VEX-encoded opmask instructions modelled by s2n-bignum. Proves, for
   each generated Sail root, that it permits the same final states as
   s2n-bignum's relation. Each group of forms is proved in its own file,
   x86-avx512-<group>.ml (masked, lane, ternlog), which defines
   SAIL_HL_X86_AVX512_<GROUP>_CLAIMS, a list of (theorem name, theorem).
   The driver concatenates the lists, rejects duplicate names, and reports
   every claim through sail_hl_report. *)
needs "x86/proofs/base.ml";;
needs "tools/sail/proofs/report.ml";;
needs "tools/sail/proofs/x86-vector-lemmas.ml";;
needs "tools/sail/proofs/x86-avx512-lemmas.ml";;
needs "tools/sail/proofs/fresh-model.ml";;

let sail_hl_avx512_standard_new_definition = new_definition;;
module Sail_hl_x86_avx512_model = struct
let new_definition = Sail_hl_fresh_model.new_definition;;
loadt "tools/sail/_build/x86-avx512.ml";;
end;;
open Sail_hl_x86_avx512_model;;
let new_definition = sail_hl_avx512_standard_new_definition;;

let SAIL_HL_X86_AVX512_DEFINITIONS =
  [apply_evex_masking; evex_expand_mask; evex_mask;
   SIMD128; SIMD256; SIMD512];;

needs "tools/sail/proofs/x86-avx512-masked.ml";;
needs "tools/sail/proofs/x86-avx512-lane.ml";;
needs "tools/sail/proofs/x86-avx512-ternlog.ml";;

let SAIL_HL_X86_AVX512_CLAIMS =
  SAIL_HL_X86_AVX512_MASKED_CLAIMS @ SAIL_HL_X86_AVX512_LANE_CLAIMS @
  SAIL_HL_X86_AVX512_TERNLOG_CLAIMS;;
if length(setify(map fst SAIL_HL_X86_AVX512_CLAIMS)) <>
   length SAIL_HL_X86_AVX512_CLAIMS then failwith "avx512 duplicate claim";;
List.iter sail_hl_report SAIL_HL_X86_AVX512_CLAIMS;;
check_axioms ();;
print_endline "SAIL_HOL_LIGHT_X86_AVX512_PROOFS_OK";;
