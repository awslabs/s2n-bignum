(* AVX-512 lane forms: agreement of the generated Sail roots with s2n-bignum
   for the unmasked EVEX shuffles, inserts, extracts, unpacks, broadcasts
   and GPR moves, and for the opmask instructions. Loaded by x86-avx512.ml
   after the model. The EVEX roots fix aaa = 0 and z = 0, so Sail's write
   mask is KREG[0] ORed with all ones; s2n's relations take no masking
   argument. Each claim runs SAIL_HL_X86_VECTOR_TAC_WITH with the lane
   rewrites of x86-avx2-lemmas.ml plus a per-form rewrite list and
   closing tactic (SAIL_HL_X86_AVX512_LANE_EXTRA). The result is
   SAIL_HL_X86_AVX512_LANE_CLAIMS, a list of (theorem name, theorem). *)
needs "tools/sail/proofs/x86-avx2-lemmas.ml";;

let SAIL_HL_X86_AVX512_LANE_VEC bits r =
  match bits with
  | 128 -> "(SIMD128 (Simdreg " ^ r ^ " Lower_128))"
  | 256 -> "(SIMD256 (Simdreg " ^ r ^ " Lower_256))"
  | 512 -> "(SIMD512 (Simdreg " ^ r ^ " Full_512))"
  | _ -> failwith "vector length";;

let SAIL_HL_X86_AVX512_LANE_GPR r = "(GPR64 (Gpr " ^ r ^ " Full_64))";;
let SAIL_HL_X86_AVX512_LANE_IMM r = "(rvalue " ^ r ^ ")";;

(* Rewrites before, and a tactic after, the shared vector tactic, by
   relation name. *)
(* Bit positions come out as (a + b) + c. *)
let SAIL_HL_X86_AVX512_LANE_INDEX_TAC =
  REWRITE_TAC[GSYM ADD_ASSOC; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

(* A lane chosen by the low two bits of the immediate: split into the four
   lanes. *)
let SAIL_HL_X86_AVX512_LANE_SELECTOR_TAC =
  MP_TAC(ISPEC `word_subword (imm:8 word) (0,2):2 word` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_2] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`val(word_subword (imm:8 word) (0,2):2 word)`,`v:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BIT_WORD_NOT; BIT_WORD_0; INT_OF_NUM_EQ; ARITH] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[];;

(* A lane chosen by bit 0, or bits 0 and 1, of the immediate. *)
let SAIL_HL_X86_AVX512_LANE_BITS_TAC bits =
  REWRITE_TAC[VAL_WORD_BITVAL] THEN
  MAP_EVERY (fun i -> BOOL_CASES_TAC
    (mk_comb(mk_comb(`bit:num->8 word->bool`, mk_small_numeral i), `imm:8 word`)))
    bits THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SAIL_HL_X86_AVX512_LANE_INDEX_TAC;;

(* A broadcast quadword is a bit of the source's low 64 bits, and the
   upper bits of the narrower views are zero. *)
let SAIL_HL_X86_AVX512_LANE_BROADCAST_TAC =
  SAIL_HL_X86_AVX2_DUPLICATE_TAC THEN
  REWRITE_TAC[BIT_WORD_ZX] THEN CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

(* Opmask instructions. Sail selects the register as the integer
   `val n rem 8` of the three-bit number, and masks a 64-bit opmask
   register with 0xFFFF where s2n takes a 16-bit word. *)
let SAIL_HL_X86_AVX512_LANE_KREG_INDEX = prove
 (`!n:3 word. iword (&(val n) rem &8) = n`,
  GEN_TAC THEN MP_TAC(ISPEC `n:3 word` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_3] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT; GSYM WORD_IWORD; WORD_VAL]);;
let SAIL_HL_X86_AVX512_LANE_BIT_MASK16 = prove
 (`!i. bit i (word 65535:64 word) <=> i < 16`,
  GEN_TAC THEN
  SUBGOAL_THEN `word 65535:64 word = word_zx (word_not (word 0):16 word)`
    SUBST1_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[BIT_WORD_ZX; BIT_WORD_NOT; BIT_WORD_0; DIMINDEX_16;
              DIMINDEX_64] THEN
  ARITH_TAC);;

let SAIL_HL_X86_AVX512_LANE_USHR16 = prove
 (`!x:64 word n.
     word_and (word_ushr (word_and x (word 65535)) n) (word 65535) =
     word_zx (word_ushr (word_zx x:16 word) n):64 word`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_USHR; BIT_WORD_ZX;
              SAIL_HL_X86_AVX512_LANE_BIT_MASK16; DIMINDEX_16;
              DIMINDEX_64] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `bit (i + n) (x:64 word)` THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;
let SAIL_HL_X86_AVX512_LANE_SHL16 = prove
 (`!x:64 word n.
     word_and (word_shl (word_and x (word 65535)) n) (word 65535) =
     word_zx (word_shl (word_zx x:16 word) n):64 word`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_SHL; BIT_WORD_ZX;
              SAIL_HL_X86_AVX512_LANE_BIT_MASK16; DIMINDEX_16;
              DIMINDEX_64] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `bit (i - n) (x:64 word)` THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

(* A 64-bit general register has no bits at or above 64. *)
let SAIL_HL_X86_AVX512_LANE_GPR_TAC =
  SIMP_TAC[BIT_TRIVIAL; DIMINDEX_64; ARITH];;

(* A quadword chosen by bit 0 of the immediate (as VPINSRQ and VPEXTRQ in
   the AVX2 suite). *)
let SAIL_HL_X86_AVX512_LANE_QWORD_TAC =
  SAIL_HL_X86_AVX2_LANE_TAC THEN
  REWRITE_TAC[VAL_WORD_0; VAL_WORD_1; INT_OF_NUM_EQ; ARITH] THEN
  SAIL_HL_X86_AVX512_LANE_GPR_TAC;;

(* By theorem name: rewrites before, and a tactic after, the shared vector
   tactic. *)
let SAIL_HL_X86_AVX512_LANE_EXTRA = [
  "SAIL_HL_X86_VSHUFI64X2512_RRRI_EQ", ([], SAIL_HL_X86_AVX512_LANE_INDEX_TAC);
  "SAIL_HL_X86_VSHUFI64X2256_RRRI_EQ",
    ([], SAIL_HL_X86_AVX512_LANE_BITS_TAC [0; 1]);
  "SAIL_HL_X86_VINSERTI32X4512_RRRI_EQ",
    ([], SAIL_HL_X86_AVX512_LANE_SELECTOR_TAC);
  "SAIL_HL_X86_VINSERTI32X4256_RRRI_EQ",
    ([], SAIL_HL_X86_AVX512_LANE_BITS_TAC [0]);
  "SAIL_HL_X86_VEXTRACTI32X4512_RRI_EQ",
    ([], SAIL_HL_X86_AVX512_LANE_SELECTOR_TAC);
  "SAIL_HL_X86_VEXTRACTI32X4256_RRI_EQ",
    ([], SAIL_HL_X86_AVX512_LANE_BITS_TAC [0]);
  "SAIL_HL_X86_VPUNPCKLQDQ512_EVEX_RRR_EQ", ([], SAIL_HL_X86_AVX512_LANE_INDEX_TAC);
  "SAIL_HL_X86_VPUNPCKLQDQ256_EVEX_RRR_EQ", ([], SAIL_HL_X86_AVX512_LANE_INDEX_TAC);
  "SAIL_HL_X86_VPUNPCKLQDQ128_EVEX_RRR_EQ", ([], SAIL_HL_X86_AVX512_LANE_INDEX_TAC);
  "SAIL_HL_X86_VPUNPCKHQDQ512_EVEX_RRR_EQ", ([], SAIL_HL_X86_AVX512_LANE_INDEX_TAC);
  "SAIL_HL_X86_VPUNPCKHQDQ256_EVEX_RRR_EQ", ([], SAIL_HL_X86_AVX512_LANE_INDEX_TAC);
  "SAIL_HL_X86_VPUNPCKHQDQ128_EVEX_RRR_EQ", ([], SAIL_HL_X86_AVX512_LANE_INDEX_TAC);
  "SAIL_HL_X86_VPBROADCASTQ512_EVEX_RR_EQ",
    ([], SAIL_HL_X86_AVX512_LANE_BROADCAST_TAC);
  "SAIL_HL_X86_VPBROADCASTQ256_EVEX_RR_EQ",
    ([], SAIL_HL_X86_AVX512_LANE_BROADCAST_TAC);
  "SAIL_HL_X86_VPBROADCASTQ128_EVEX_RR_EQ",
    ([], SAIL_HL_X86_AVX512_LANE_BROADCAST_TAC);
  "SAIL_HL_X86_VMOVQ128_EVEX_RR_EQ", ([], SAIL_HL_X86_AVX512_LANE_GPR_TAC);
  "SAIL_HL_X86_VMOVQ128_EVEX_STORE_RR_EQ", ([], SAIL_HL_X86_AVX512_LANE_GPR_TAC);
  "SAIL_HL_X86_VPINSRQ128_EVEX_RRRI_EQ", ([], SAIL_HL_X86_AVX512_LANE_QWORD_TAC);
  "SAIL_HL_X86_VPEXTRQ128_EVEX_RRI_EQ", ([], SAIL_HL_X86_AVX512_LANE_QWORD_TAC);
  "SAIL_HL_X86_KXNORW_KKK_EQ",
    ([SAIL_HL_X86_AVX512_LANE_KREG_INDEX],
     REWRITE_TAC[SAIL_HL_X86_AVX512_LANE_BIT_MASK16] THEN
     CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);
  "SAIL_HL_X86_KSHIFTRW_KKI_EQ", ([SAIL_HL_X86_AVX512_LANE_USHR16], ALL_TAC);
  "SAIL_HL_X86_KSHIFTLW_KKI_EQ", ([SAIL_HL_X86_AVX512_LANE_SHL16], ALL_TAC);
];;

(* [binders] quantifies the root's parameters, [arguments] applies the
   root, [operands] is s2n's operand list. *)
let SAIL_HL_X86_AVX512_LANE_STATEMENT
    (name, root_name, root, binders, arguments, relation, relation_thm,
     operands) =
  parse_term
    ("!" ^ binders ^ ". !s t:x86state. " ^ root_name ^ " " ^ arguments ^
     " s t <=> " ^ relation ^ " " ^ String.concat " " operands ^ " s t");;

(* The shared vector tactic, then the form's own rewrites and tactic from
   SAIL_HL_X86_AVX512_LANE_EXTRA. *)
let SAIL_HL_X86_AVX512_LANE_TACTIC
    (name, root_name, root, binders, arguments, relation, relation_thm,
     operands) =
  let rewrites, tactic =
    try assoc name SAIL_HL_X86_AVX512_LANE_EXTRA with Failure _ ->
      failwith ("no lane tactic for " ^ name) in
  SAIL_HL_X86_VECTOR_TAC_WITH
    ([COMPONENT_COMPOSE_ASSOC; READ_ZEROTOP_128; WRITE_ZEROTOP_128;
      READ_ZEROTOP_256; WRITE_ZEROTOP_256; GSYM WORD_IWORD;
      SAIL_HL_X86_REGISTER_INDEX; SAIL_HL_X86_AVX512_REGISTER_NUMBER;
      SAIL_HL_X86_AVX512_IS_NONZERO] @ SAIL_HL_X86_AVX512_MASK_REWRITES @
     [BIT_WORD_NOT; BIT_WORD_0] @
     [WORD_OR_NOT0; WORD_AND_NOT0; WORD_AND_0; WORD_OR_0] @
     SAIL_HL_X86_AVX2_LANE_REWRITES @ rewrites)
    (root :: relation_thm :: GPR64 :: SAIL_HL_X86_AVX512_DEFINITIONS @
     [SAIL_HL_X86_AVX512_IS_NONZERO]) THEN
  tactic;;

let SAIL_HL_X86_AVX512_LANE_CLAIM row =
  let (name, root_name, _, _, _, _, _, _) = row in
  let started = Sys.time() in
  print_endline("Starting complete-state proof: " ^ root_name);
  let theorem = prove(SAIL_HL_X86_AVX512_LANE_STATEMENT row,
                      SAIL_HL_X86_AVX512_LANE_TACTIC row) in
  Printf.printf "CPU: %.3fs\n%!" (Sys.time() -. started);
  name, theorem;;

(* name, root name, root, binders, arguments, relation name, relation,
   operands. *)
let SAIL_HL_X86_AVX512_LANE_TABLE = [
  "SAIL_HL_X86_VSHUFI64X2512_RRRI_EQ", "sail_hl_X86_5fVSHUFI64X2512_5fRRRI", sail_hl_X86_5fVSHUFI64X2512_5fRRRI, "d n m:5 word. !imm:8 word", "d n m imm",
   "x86_VSHUFI64X2", x86_VSHUFI64X2, [SAIL_HL_X86_AVX512_LANE_VEC 512 "d"; SAIL_HL_X86_AVX512_LANE_VEC 512 "n"; SAIL_HL_X86_AVX512_LANE_VEC 512 "m"; SAIL_HL_X86_AVX512_LANE_IMM "imm"];
  "SAIL_HL_X86_VSHUFI64X2256_RRRI_EQ", "sail_hl_X86_5fVSHUFI64X2256_5fRRRI", sail_hl_X86_5fVSHUFI64X2256_5fRRRI, "d n m:5 word. !imm:8 word", "d n m imm",
   "x86_VSHUFI64X2", x86_VSHUFI64X2, [SAIL_HL_X86_AVX512_LANE_VEC 256 "d"; SAIL_HL_X86_AVX512_LANE_VEC 256 "n"; SAIL_HL_X86_AVX512_LANE_VEC 256 "m"; SAIL_HL_X86_AVX512_LANE_IMM "imm"];
  "SAIL_HL_X86_VINSERTI32X4512_RRRI_EQ", "sail_hl_X86_5fVINSERTI32X4512_5fRRRI", sail_hl_X86_5fVINSERTI32X4512_5fRRRI, "d n m:5 word. !imm:8 word", "d n m imm",
   "x86_VINSERTI32X4", x86_VINSERTI32X4, [SAIL_HL_X86_AVX512_LANE_VEC 512 "d"; SAIL_HL_X86_AVX512_LANE_VEC 512 "n"; SAIL_HL_X86_AVX512_LANE_VEC 128 "m"; SAIL_HL_X86_AVX512_LANE_IMM "imm"];
  "SAIL_HL_X86_VINSERTI32X4256_RRRI_EQ", "sail_hl_X86_5fVINSERTI32X4256_5fRRRI", sail_hl_X86_5fVINSERTI32X4256_5fRRRI, "d n m:5 word. !imm:8 word", "d n m imm",
   "x86_VINSERTI32X4", x86_VINSERTI32X4, [SAIL_HL_X86_AVX512_LANE_VEC 256 "d"; SAIL_HL_X86_AVX512_LANE_VEC 256 "n"; SAIL_HL_X86_AVX512_LANE_VEC 128 "m"; SAIL_HL_X86_AVX512_LANE_IMM "imm"];
  "SAIL_HL_X86_VEXTRACTI32X4512_RRI_EQ", "sail_hl_X86_5fVEXTRACTI32X4512_5fRRI", sail_hl_X86_5fVEXTRACTI32X4512_5fRRI, "m x:5 word. !imm:8 word", "m x imm",
   "x86_VEXTRACTI32X4", x86_VEXTRACTI32X4, [SAIL_HL_X86_AVX512_LANE_VEC 128 "m"; SAIL_HL_X86_AVX512_LANE_VEC 512 "x"; SAIL_HL_X86_AVX512_LANE_IMM "imm"];
  "SAIL_HL_X86_VEXTRACTI32X4256_RRI_EQ", "sail_hl_X86_5fVEXTRACTI32X4256_5fRRI", sail_hl_X86_5fVEXTRACTI32X4256_5fRRI, "m x:5 word. !imm:8 word", "m x imm",
   "x86_VEXTRACTI32X4", x86_VEXTRACTI32X4, [SAIL_HL_X86_AVX512_LANE_VEC 128 "m"; SAIL_HL_X86_AVX512_LANE_VEC 256 "x"; SAIL_HL_X86_AVX512_LANE_IMM "imm"];
  "SAIL_HL_X86_VPUNPCKLQDQ512_EVEX_RRR_EQ", "sail_hl_X86_5fVPUNPCKLQDQ512_5fEVEX_5fRRR", sail_hl_X86_5fVPUNPCKLQDQ512_5fEVEX_5fRRR, "d n m:5 word", "d n m",
   "x86_VPUNPCKLQDQ", x86_VPUNPCKLQDQ, [SAIL_HL_X86_AVX512_LANE_VEC 512 "d"; SAIL_HL_X86_AVX512_LANE_VEC 512 "n"; SAIL_HL_X86_AVX512_LANE_VEC 512 "m"];
  "SAIL_HL_X86_VPUNPCKLQDQ256_EVEX_RRR_EQ", "sail_hl_X86_5fVPUNPCKLQDQ256_5fEVEX_5fRRR", sail_hl_X86_5fVPUNPCKLQDQ256_5fEVEX_5fRRR, "d n m:5 word", "d n m",
   "x86_VPUNPCKLQDQ", x86_VPUNPCKLQDQ, [SAIL_HL_X86_AVX512_LANE_VEC 256 "d"; SAIL_HL_X86_AVX512_LANE_VEC 256 "n"; SAIL_HL_X86_AVX512_LANE_VEC 256 "m"];
  "SAIL_HL_X86_VPUNPCKLQDQ128_EVEX_RRR_EQ", "sail_hl_X86_5fVPUNPCKLQDQ128_5fEVEX_5fRRR", sail_hl_X86_5fVPUNPCKLQDQ128_5fEVEX_5fRRR, "d n m:5 word", "d n m",
   "x86_VPUNPCKLQDQ", x86_VPUNPCKLQDQ, [SAIL_HL_X86_AVX512_LANE_VEC 128 "d"; SAIL_HL_X86_AVX512_LANE_VEC 128 "n"; SAIL_HL_X86_AVX512_LANE_VEC 128 "m"];
  "SAIL_HL_X86_VPUNPCKHQDQ512_EVEX_RRR_EQ", "sail_hl_X86_5fVPUNPCKHQDQ512_5fEVEX_5fRRR", sail_hl_X86_5fVPUNPCKHQDQ512_5fEVEX_5fRRR, "d n m:5 word", "d n m",
   "x86_VPUNPCKHQDQ", x86_VPUNPCKHQDQ, [SAIL_HL_X86_AVX512_LANE_VEC 512 "d"; SAIL_HL_X86_AVX512_LANE_VEC 512 "n"; SAIL_HL_X86_AVX512_LANE_VEC 512 "m"];
  "SAIL_HL_X86_VPUNPCKHQDQ256_EVEX_RRR_EQ", "sail_hl_X86_5fVPUNPCKHQDQ256_5fEVEX_5fRRR", sail_hl_X86_5fVPUNPCKHQDQ256_5fEVEX_5fRRR, "d n m:5 word", "d n m",
   "x86_VPUNPCKHQDQ", x86_VPUNPCKHQDQ, [SAIL_HL_X86_AVX512_LANE_VEC 256 "d"; SAIL_HL_X86_AVX512_LANE_VEC 256 "n"; SAIL_HL_X86_AVX512_LANE_VEC 256 "m"];
  "SAIL_HL_X86_VPUNPCKHQDQ128_EVEX_RRR_EQ", "sail_hl_X86_5fVPUNPCKHQDQ128_5fEVEX_5fRRR", sail_hl_X86_5fVPUNPCKHQDQ128_5fEVEX_5fRRR, "d n m:5 word", "d n m",
   "x86_VPUNPCKHQDQ", x86_VPUNPCKHQDQ, [SAIL_HL_X86_AVX512_LANE_VEC 128 "d"; SAIL_HL_X86_AVX512_LANE_VEC 128 "n"; SAIL_HL_X86_AVX512_LANE_VEC 128 "m"];
  "SAIL_HL_X86_VPBROADCASTQ512_EVEX_RR_EQ", "sail_hl_X86_5fVPBROADCASTQ512_5fEVEX_5fRR", sail_hl_X86_5fVPBROADCASTQ512_5fEVEX_5fRR, "d m:5 word", "d m",
   "x86_VPBROADCASTQ", x86_VPBROADCASTQ, [SAIL_HL_X86_AVX512_LANE_VEC 512 "d"; SAIL_HL_X86_AVX512_LANE_VEC 128 "m"];
  "SAIL_HL_X86_VPBROADCASTQ256_EVEX_RR_EQ", "sail_hl_X86_5fVPBROADCASTQ256_5fEVEX_5fRR", sail_hl_X86_5fVPBROADCASTQ256_5fEVEX_5fRR, "d m:5 word", "d m",
   "x86_VPBROADCASTQ", x86_VPBROADCASTQ, [SAIL_HL_X86_AVX512_LANE_VEC 256 "d"; SAIL_HL_X86_AVX512_LANE_VEC 128 "m"];
  "SAIL_HL_X86_VPBROADCASTQ128_EVEX_RR_EQ", "sail_hl_X86_5fVPBROADCASTQ128_5fEVEX_5fRR", sail_hl_X86_5fVPBROADCASTQ128_5fEVEX_5fRR, "d m:5 word", "d m",
   "x86_VPBROADCASTQ", x86_VPBROADCASTQ, [SAIL_HL_X86_AVX512_LANE_VEC 128 "d"; SAIL_HL_X86_AVX512_LANE_VEC 128 "m"];
  "SAIL_HL_X86_VMOVQ128_EVEX_RR_EQ", "sail_hl_X86_5fVMOVQ128_5fEVEX_5fRR", sail_hl_X86_5fVMOVQ128_5fEVEX_5fRR, "d:5 word. !m:4 word", "d m",
   "x86_VMOVQ", x86_VMOVQ, [SAIL_HL_X86_AVX512_LANE_VEC 128 "d"; SAIL_HL_X86_AVX512_LANE_GPR "m"];
  "SAIL_HL_X86_VMOVQ128_EVEX_STORE_RR_EQ", "sail_hl_X86_5fVMOVQ128_5fEVEX_5fSTORE_5fRR", sail_hl_X86_5fVMOVQ128_5fEVEX_5fSTORE_5fRR, "m:4 word. !x:5 word", "m x",
   "x86_VMOVQ", x86_VMOVQ, [SAIL_HL_X86_AVX512_LANE_GPR "m"; SAIL_HL_X86_AVX512_LANE_VEC 128 "x"];
  "SAIL_HL_X86_VPINSRQ128_EVEX_RRRI_EQ", "sail_hl_X86_5fVPINSRQ128_5fEVEX_5fRRRI", sail_hl_X86_5fVPINSRQ128_5fEVEX_5fRRRI, "d n:5 word. !m:4 word. !imm:8 word", "d n m imm",
   "x86_VPINSRQ", x86_VPINSRQ, [SAIL_HL_X86_AVX512_LANE_VEC 128 "d"; SAIL_HL_X86_AVX512_LANE_VEC 128 "n"; SAIL_HL_X86_AVX512_LANE_GPR "m"; SAIL_HL_X86_AVX512_LANE_IMM "imm"];
  "SAIL_HL_X86_VPEXTRQ128_EVEX_RRI_EQ", "sail_hl_X86_5fVPEXTRQ128_5fEVEX_5fRRI", sail_hl_X86_5fVPEXTRQ128_5fEVEX_5fRRI, "m:4 word. !x:5 word. !imm:8 word", "m x imm",
   "x86_VPEXTRQ", x86_VPEXTRQ, [SAIL_HL_X86_AVX512_LANE_GPR "m"; SAIL_HL_X86_AVX512_LANE_VEC 128 "x"; SAIL_HL_X86_AVX512_LANE_IMM "imm"];
  "SAIL_HL_X86_KXNORW_KKK_EQ", "sail_hl_X86_5fKXNORW_5fKKK", sail_hl_X86_5fKXNORW_5fKKK, "d n m:3 word", "d n m",
   "x86_KXNORW", x86_KXNORW, ["d"; "n"; "m"];
  "SAIL_HL_X86_KSHIFTRW_KKI_EQ", "sail_hl_X86_5fKSHIFTRW_5fKKI", sail_hl_X86_5fKSHIFTRW_5fKKI, "d m:3 word. !imm:8 word", "d m imm",
   "x86_KSHIFTRW", x86_KSHIFTRW, ["d"; "m"; "imm"];
  "SAIL_HL_X86_KSHIFTLW_KKI_EQ", "sail_hl_X86_5fKSHIFTLW_5fKKI", sail_hl_X86_5fKSHIFTLW_5fKKI, "d m:3 word. !imm:8 word", "d m imm",
   "x86_KSHIFTLW", x86_KSHIFTLW, ["d"; "m"; "imm"]
];;

let SAIL_HL_X86_AVX512_LANE_CLAIMS =
  map SAIL_HL_X86_AVX512_LANE_CLAIM SAIL_HL_X86_AVX512_LANE_TABLE;;
