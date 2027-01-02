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

(* After word reduction, the all-ones test has a numeral on its RHS. *)
let SAIL_HL_X86_REDUCED_CANONICAL =
  map (CONV_RULE WORD_REDUCE_CONV) [SAIL_HL_X86_CANON48; SAIL_HL_X86_CANON57];;
