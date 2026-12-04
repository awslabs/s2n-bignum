(* AVX-512 masked forms: agreement of the generated Sail roots with
   s2n-bignum for the EVEX vector forms that take an opmask register and
   a zeroing bit, at 128, 256 and 512 bits. Loaded by x86-avx512.ml after
   the model. Each claim is stated with the decoder's masking and proved by
   SAIL_HL_X86_AVX512_MASKED_TAC (x86-avx512-lemmas.ml) after the lane
   lemmas below that the instruction needs. The result is
   SAIL_HL_X86_AVX512_MASKED_CLAIMS, a list of (theorem name, theorem). *)

(* Lane lemmas for the rotations and VPERMQV index selection. *)

(* Sail rotates a quadword by shifting left by c and right by 64 - c, with
   c reduced modulo 64: the variable form, used by VPROLVQ. *)
let SAIL_HL_X86_AVX512_ROL_VAR = prove
 (`!x:64 word c:64 word.
     word_or (word_shl x (num_of_int (&(val c) rem &64)))
             (word_ushr x (num_of_int (&64 - &(val c) rem &64))) =
     word_rol x (val c MOD 64)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_OF_NUM_REM] THEN
  SUBGOAL_THEN `val(c:64 word) MOD 64 <= 64` ASSUME_TAC THENL
   [MP_TAC(SPECL [`val(c:64 word)`; `64`] MOD_LT_EQ) THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; NUM_OF_INT_OF_NUM] THEN
  MP_TAC(ISPECL [`x:64 word`; `val(c:64 word) MOD 64`] WORD_ROL_SHIFTS) THEN
  ASM_REWRITE_TAC[DIMINDEX_64] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* The immediate form, used by VPROLQ: the count is imm & 63 and the right
   shift is (64 - count) & 63 (which is 0, not 64, for count 0; both
   shifted halves are then x, and x | x = x). *)
let SAIL_HL_X86_AVX512_VAL_AND63 = prove
 (`!imm:8 word. val (word_and imm (word 63):8 word) = val imm MOD 64`,
  GEN_TAC THEN
  SUBGOAL_THEN `word_and imm (word 63):8 word =
                word_zx (word_subword imm (0,6):6 word)` SUBST1_TAC THENL
   [BITBLAST_TAC; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_SUBWORD] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIV_1; EXP; MULT_CLAUSES] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`val(imm:8 word)`; `64`] MOD_LT_EQ) THEN ARITH_TAC);;

let SAIL_HL_X86_AVX512_AND63_WORD = prove
 (`!imm:8 word. word_and imm (word 63):8 word = word (val imm MOD 64)`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[SAIL_HL_X86_AVX512_VAL_AND63]);;

let SAIL_HL_X86_AVX512_VAL_BYTE = prove
 (`!n. n <= 64 ==> val (word n:8 word) = n`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  MATCH_MP_TAC MOD_LT THEN CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN
  ASM_ARITH_TAC);;

let SAIL_HL_X86_AVX512_SUB63 = prove
 (`!k. k < 64 ==>
       val (word_and (word_sub (word 64) (word k)) (word 63):8 word) =
       (64 - k) MOD 64`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_sub (word 64) (word k):8 word = word (64 - k)`
    SUBST1_TAC THENL
   [REWRITE_TAC[WORD_SUB] THEN
    ASM_SIMP_TAC[ARITH_RULE `k < 64 ==> k <= 64`];
    ALL_TAC] THEN
  REWRITE_TAC[SAIL_HL_X86_AVX512_VAL_AND63] THEN
  ASM_SIMP_TAC[SAIL_HL_X86_AVX512_VAL_BYTE; ARITH_RULE `64 - k <= 64`]);;

let SAIL_HL_X86_AVX512_SUB63_IMM = prove
 (`!imm:8 word.
     val (word_and (word_sub (word 64) (word_and imm (word 63))) (word 63):8 word) =
     (64 - val imm MOD 64) MOD 64`,
  GEN_TAC THEN
  MP_TAC(SPEC `val(imm:8 word) MOD 64` SAIL_HL_X86_AVX512_SUB63) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`val(imm:8 word)`; `64`] MOD_LT_EQ) THEN ARITH_TAC;
    REWRITE_TAC[GSYM SAIL_HL_X86_AVX512_AND63_WORD]]);;

let SAIL_HL_X86_AVX512_ROL_IMM = prove
 (`!x:64 word imm:8 word.
     word_or (word_shl x (val (word_and imm (word 63):8 word)))
       (word_ushr x (val (word_and (word_sub (word 64)
                                     (word_and imm (word 63))) (word 63):8 word))) =
     word_rol x (val imm)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SAIL_HL_X86_AVX512_SUB63_IMM; SAIL_HL_X86_AVX512_VAL_AND63] THEN
  SUBGOAL_THEN `val(imm:8 word) MOD 64 < 64` ASSUME_TAC THENL
   [MP_TAC(SPECL [`val(imm:8 word)`; `64`] MOD_LT_EQ) THEN ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[WORD_ROL_MOD] THEN REWRITE_TAC[DIMINDEX_64] THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`val(imm:8 word) MOD 64`,`k:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[WORD_ROL_ZERO; WORD_SHL_ZERO; WORD_USHR_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_SHL_ZERO; WORD_USHR_ZERO; WORD_OR_REFL];
    SUBGOAL_THEN `(64 - k) MOD 64 = 64 - k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `k MOD 64 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`x:64 word`; `k:num`] WORD_ROL_SHIFTS) THEN
    REWRITE_TAC[DIMINDEX_64] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC) THEN REFL_TAC]]);;

(* A subword of a zero-extended register is that subword of the register,
   when it lies within both widths: x86's operands are zero-extended views
   of 512-bit registers and Sail reads the register itself. Instances for
   the element positions and index widths that the rotations and VPERMQV
   use. *)
let SAIL_HL_X86_AVX512_ZX_SUBWORD =
  let s = string_of_int in
  let prove_one (a, b, p, l) =
    prove(parse_term ("!r:" ^ s a ^ " word. word_subword (word_zx r:" ^
        s b ^ " word) (" ^ s p ^ "," ^ s l ^ "):" ^ s l ^
        " word = word_subword r (" ^ s p ^ "," ^ s l ^ ")"),
      GEN_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_ZX] THEN
      CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN REPEAT STRIP_TAC THEN
      MAP_EVERY (fun w ->
        SUBGOAL_THEN (parse_term ("i + " ^ s p ^ " < " ^ s w)) ASSUME_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN (parse_term (s p ^ " + i < " ^ s w)) ASSUME_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC]) [a; b] THEN
      ASM_REWRITE_TAC[]) in
  let widths = [512; 256; 128] in
  flat(allpairs (fun a b ->
    if a = b then [] else
    flat(map (fun l ->
      flat(map (fun k -> let p = 64 * k in
          if p + l <= min a b then [prove_one (a, b, p, l)] else [])
        (0--7))) [64; 3; 2; 1])) widths widths);;

(* VPERMQV: Sail reduces the index element modulo the element count as an
   integer and scales it; x86 takes the low bits and scales. The index
   element is the quadword at bit position p of an a-bit register. *)
let SAIL_HL_X86_AVX512_PERM_INDEX =
  let s = string_of_int in
  let prove_one (a, n, bits, p) =
    let m = s (1 lsl bits) in
    prove(parse_term ("!x:" ^ s a ^ " word. num_of_int (&(val (word_subword x (" ^
        s p ^ ",64):64 word)) rem &" ^ s n ^ " * &64) = 64 * val (word_subword x (" ^
        s p ^ "," ^ s bits ^ "):" ^ s bits ^ " word)"),
      GEN_TAC THEN
      REWRITE_TAC[VAL_WORD_SUBWORD; INT_OF_NUM_REM; INT_OF_NUM_MUL;
                  NUM_OF_INT_OF_NUM] THEN
      CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[EXP; MULT_CLAUSES] THEN
      SUBGOAL_THEN (parse_term ("!a. a MOD 18446744073709551616 MOD " ^ m ^
                                " = a MOD " ^ m))
        (fun th -> REWRITE_TAC[th; MULT_SYM]) THEN
      GEN_TAC THEN
      SUBGOAL_THEN (parse_term ("18446744073709551616 = " ^ m ^ " * " ^
          string_of_num (power_num num_2 (Num.num_of_int (64 - bits)))))
        SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[MOD_MOD]]) in
  flat(map (fun (a, n, bits) ->
      map (fun k -> prove_one (a, n, bits, 64 * k)) (0--(a / 64 - 1)))
    [512,8,3; 256,4,2]);;

let SAIL_HL_X86_AVX512_ROL_LEMMAS =
  [SAIL_HL_X86_AVX512_ROL_VAR; SAIL_HL_X86_AVX512_ROL_IMM] @
  SAIL_HL_X86_AVX512_ZX_SUBWORD;;
let SAIL_HL_X86_AVX512_PERM_LEMMAS =
  SAIL_HL_X86_AVX512_PERM_INDEX @ SAIL_HL_X86_AVX512_ZX_SUBWORD;;

let SAIL_HL_X86_VPXORQ512_RRR_EQ = SAIL_HL_X86_AVX512_MASKED_CLAIM
  ("sail_hl_X86_5fVPXORQ512_5fRRR", sail_hl_X86_5fVPXORQ512_5fRRR,
   "x86_VPXORQ", x86_VPXORQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 512, 64);;
let SAIL_HL_X86_VPXORQ256_RRR_EQ = SAIL_HL_X86_AVX512_MASKED_CLAIM
  ("sail_hl_X86_5fVPXORQ256_5fRRR", sail_hl_X86_5fVPXORQ256_5fRRR,
   "x86_VPXORQ", x86_VPXORQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 256, 64);;
let SAIL_HL_X86_VPXORQ128_RRR_EQ = SAIL_HL_X86_AVX512_MASKED_CLAIM
  ("sail_hl_X86_5fVPXORQ128_5fRRR", sail_hl_X86_5fVPXORQ128_5fRRR,
   "x86_VPXORQ", x86_VPXORQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 128, 64);;
let SAIL_HL_X86_VPROLQ512_RRI_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVPROLQ512_5fRRI", sail_hl_X86_5fVPROLQ512_5fRRI, "x86_VPROLQ",
   x86_VPROLQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 512, 64,
   ["d","5 word"; "m","5 word"; "imm","8 word"], ["d"; "m"; "!(rvalue imm)"], SAIL_HL_X86_AVX512_ROL_LEMMAS, ALL_TAC));;
let SAIL_HL_X86_VPROLQ256_RRI_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVPROLQ256_5fRRI", sail_hl_X86_5fVPROLQ256_5fRRI, "x86_VPROLQ",
   x86_VPROLQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 256, 64,
   ["d","5 word"; "m","5 word"; "imm","8 word"], ["d"; "m"; "!(rvalue imm)"], SAIL_HL_X86_AVX512_ROL_LEMMAS, ALL_TAC));;
let SAIL_HL_X86_VPROLQ128_RRI_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVPROLQ128_5fRRI", sail_hl_X86_5fVPROLQ128_5fRRI, "x86_VPROLQ",
   x86_VPROLQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 128, 64,
   ["d","5 word"; "m","5 word"; "imm","8 word"], ["d"; "m"; "!(rvalue imm)"], SAIL_HL_X86_AVX512_ROL_LEMMAS, ALL_TAC));;
let SAIL_HL_X86_VPROLVQ512_RRR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVPROLVQ512_5fRRR", sail_hl_X86_5fVPROLVQ512_5fRRR, "x86_VPROLVQ",
   x86_VPROLVQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 512, 64,
   ["d","5 word"; "n","5 word"; "m","5 word"], ["d"; "n"; "m"], SAIL_HL_X86_AVX512_ROL_LEMMAS, ALL_TAC));;
let SAIL_HL_X86_VPROLVQ256_RRR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVPROLVQ256_5fRRR", sail_hl_X86_5fVPROLVQ256_5fRRR, "x86_VPROLVQ",
   x86_VPROLVQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 256, 64,
   ["d","5 word"; "n","5 word"; "m","5 word"], ["d"; "n"; "m"], SAIL_HL_X86_AVX512_ROL_LEMMAS, ALL_TAC));;
let SAIL_HL_X86_VPROLVQ128_RRR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVPROLVQ128_5fRRR", sail_hl_X86_5fVPROLVQ128_5fRRR, "x86_VPROLVQ",
   x86_VPROLVQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 128, 64,
   ["d","5 word"; "n","5 word"; "m","5 word"], ["d"; "n"; "m"], SAIL_HL_X86_AVX512_ROL_LEMMAS, ALL_TAC));;
let SAIL_HL_X86_VPBLENDMQ512_RRR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVPBLENDMQ512_5fRRR", sail_hl_X86_5fVPBLENDMQ512_5fRRR, "x86_VPBLENDMQ",
   x86_VPBLENDMQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 512, 64,
   ["d","5 word"; "n","5 word"; "m","5 word"], ["d"; "n"; "m"], [], ALL_TAC));;
let SAIL_HL_X86_VPBLENDMQ256_RRR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVPBLENDMQ256_5fRRR", sail_hl_X86_5fVPBLENDMQ256_5fRRR, "x86_VPBLENDMQ",
   x86_VPBLENDMQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 256, 64,
   ["d","5 word"; "n","5 word"; "m","5 word"], ["d"; "n"; "m"], [], ALL_TAC));;
let SAIL_HL_X86_VPBLENDMQ128_RRR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVPBLENDMQ128_5fRRR", sail_hl_X86_5fVPBLENDMQ128_5fRRR, "x86_VPBLENDMQ",
   x86_VPBLENDMQ :: SAIL_HL_X86_AVX512_DEFINITIONS, 128, 64,
   ["d","5 word"; "n","5 word"; "m","5 word"], ["d"; "n"; "m"], [], ALL_TAC));;
let SAIL_HL_X86_VPERMQV512_RRR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVPERMQV512_5fRRR", sail_hl_X86_5fVPERMQV512_5fRRR, "x86_VPERMQV",
   x86_VPERMQV :: SAIL_HL_X86_AVX512_DEFINITIONS, 512, 64,
   ["d","5 word"; "n","5 word"; "m","5 word"], ["d"; "n"; "m"], SAIL_HL_X86_AVX512_PERM_LEMMAS, REWRITE_TAC[ADD_CLAUSES]));;
let SAIL_HL_X86_VPERMQV256_RRR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVPERMQV256_5fRRR", sail_hl_X86_5fVPERMQV256_5fRRR, "x86_VPERMQV",
   x86_VPERMQV :: SAIL_HL_X86_AVX512_DEFINITIONS, 256, 64,
   ["d","5 word"; "n","5 word"; "m","5 word"], ["d"; "n"; "m"], SAIL_HL_X86_AVX512_PERM_LEMMAS, REWRITE_TAC[ADD_CLAUSES]));;
let SAIL_HL_X86_VMOVDQA64512_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQA64512_5fRR", sail_hl_X86_5fVMOVDQA64512_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 512, 64,
   ["d","5 word"; "m","5 word"], ["d"; "m"], [], ALL_TAC));;
let SAIL_HL_X86_VMOVDQA64256_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQA64256_5fRR", sail_hl_X86_5fVMOVDQA64256_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 256, 64,
   ["d","5 word"; "m","5 word"], ["d"; "m"], [], ALL_TAC));;
let SAIL_HL_X86_VMOVDQA64128_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQA64128_5fRR", sail_hl_X86_5fVMOVDQA64128_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 128, 64,
   ["d","5 word"; "m","5 word"], ["d"; "m"], [], ALL_TAC));;
let SAIL_HL_X86_VMOVDQA64512_STORE_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQA64512_5fSTORE_5fRR", sail_hl_X86_5fVMOVDQA64512_5fSTORE_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 512, 64,
   ["m","5 word"; "x","5 word"], ["m"; "x"], [], ALL_TAC));;
let SAIL_HL_X86_VMOVDQA64256_STORE_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQA64256_5fSTORE_5fRR", sail_hl_X86_5fVMOVDQA64256_5fSTORE_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 256, 64,
   ["m","5 word"; "x","5 word"], ["m"; "x"], [], ALL_TAC));;
let SAIL_HL_X86_VMOVDQA64128_STORE_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQA64128_5fSTORE_5fRR", sail_hl_X86_5fVMOVDQA64128_5fSTORE_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 128, 64,
   ["m","5 word"; "x","5 word"], ["m"; "x"], [], ALL_TAC));;
let SAIL_HL_X86_VMOVDQU64512_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQU64512_5fRR", sail_hl_X86_5fVMOVDQU64512_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 512, 64,
   ["d","5 word"; "m","5 word"], ["d"; "m"], [], ALL_TAC));;
let SAIL_HL_X86_VMOVDQU64256_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQU64256_5fRR", sail_hl_X86_5fVMOVDQU64256_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 256, 64,
   ["d","5 word"; "m","5 word"], ["d"; "m"], [], ALL_TAC));;
let SAIL_HL_X86_VMOVDQU64128_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQU64128_5fRR", sail_hl_X86_5fVMOVDQU64128_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 128, 64,
   ["d","5 word"; "m","5 word"], ["d"; "m"], [], ALL_TAC));;
let SAIL_HL_X86_VMOVDQU64512_STORE_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQU64512_5fSTORE_5fRR", sail_hl_X86_5fVMOVDQU64512_5fSTORE_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 512, 64,
   ["m","5 word"; "x","5 word"], ["m"; "x"], [], ALL_TAC));;
let SAIL_HL_X86_VMOVDQU64256_STORE_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQU64256_5fSTORE_5fRR", sail_hl_X86_5fVMOVDQU64256_5fSTORE_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 256, 64,
   ["m","5 word"; "x","5 word"], ["m"; "x"], [], ALL_TAC));;
let SAIL_HL_X86_VMOVDQU64128_STORE_RR_EQ = (SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
  ("sail_hl_X86_5fVMOVDQU64128_5fSTORE_5fRR", sail_hl_X86_5fVMOVDQU64128_5fSTORE_5fRR, "x86_VMOVDQ64",
   x86_VMOVDQ64 :: SAIL_HL_X86_AVX512_DEFINITIONS, 128, 64,
   ["m","5 word"; "x","5 word"], ["m"; "x"], [], ALL_TAC));;
let SAIL_HL_X86_AVX512_MASKED_CLAIMS = [
  "SAIL_HL_X86_VPXORQ512_RRR_EQ", SAIL_HL_X86_VPXORQ512_RRR_EQ;
  "SAIL_HL_X86_VPXORQ256_RRR_EQ", SAIL_HL_X86_VPXORQ256_RRR_EQ;
  "SAIL_HL_X86_VPXORQ128_RRR_EQ", SAIL_HL_X86_VPXORQ128_RRR_EQ;
  "SAIL_HL_X86_VPROLQ512_RRI_EQ", SAIL_HL_X86_VPROLQ512_RRI_EQ;
  "SAIL_HL_X86_VPROLQ256_RRI_EQ", SAIL_HL_X86_VPROLQ256_RRI_EQ;
  "SAIL_HL_X86_VPROLQ128_RRI_EQ", SAIL_HL_X86_VPROLQ128_RRI_EQ;
  "SAIL_HL_X86_VPROLVQ512_RRR_EQ", SAIL_HL_X86_VPROLVQ512_RRR_EQ;
  "SAIL_HL_X86_VPROLVQ256_RRR_EQ", SAIL_HL_X86_VPROLVQ256_RRR_EQ;
  "SAIL_HL_X86_VPROLVQ128_RRR_EQ", SAIL_HL_X86_VPROLVQ128_RRR_EQ;
  "SAIL_HL_X86_VPBLENDMQ512_RRR_EQ", SAIL_HL_X86_VPBLENDMQ512_RRR_EQ;
  "SAIL_HL_X86_VPBLENDMQ256_RRR_EQ", SAIL_HL_X86_VPBLENDMQ256_RRR_EQ;
  "SAIL_HL_X86_VPBLENDMQ128_RRR_EQ", SAIL_HL_X86_VPBLENDMQ128_RRR_EQ;
  "SAIL_HL_X86_VPERMQV512_RRR_EQ", SAIL_HL_X86_VPERMQV512_RRR_EQ;
  "SAIL_HL_X86_VPERMQV256_RRR_EQ", SAIL_HL_X86_VPERMQV256_RRR_EQ;
  "SAIL_HL_X86_VMOVDQA64512_RR_EQ", SAIL_HL_X86_VMOVDQA64512_RR_EQ;
  "SAIL_HL_X86_VMOVDQA64256_RR_EQ", SAIL_HL_X86_VMOVDQA64256_RR_EQ;
  "SAIL_HL_X86_VMOVDQA64128_RR_EQ", SAIL_HL_X86_VMOVDQA64128_RR_EQ;
  "SAIL_HL_X86_VMOVDQA64512_STORE_RR_EQ", SAIL_HL_X86_VMOVDQA64512_STORE_RR_EQ;
  "SAIL_HL_X86_VMOVDQA64256_STORE_RR_EQ", SAIL_HL_X86_VMOVDQA64256_STORE_RR_EQ;
  "SAIL_HL_X86_VMOVDQA64128_STORE_RR_EQ", SAIL_HL_X86_VMOVDQA64128_STORE_RR_EQ;
  "SAIL_HL_X86_VMOVDQU64512_RR_EQ", SAIL_HL_X86_VMOVDQU64512_RR_EQ;
  "SAIL_HL_X86_VMOVDQU64256_RR_EQ", SAIL_HL_X86_VMOVDQU64256_RR_EQ;
  "SAIL_HL_X86_VMOVDQU64128_RR_EQ", SAIL_HL_X86_VMOVDQU64128_RR_EQ;
  "SAIL_HL_X86_VMOVDQU64512_STORE_RR_EQ", SAIL_HL_X86_VMOVDQU64512_STORE_RR_EQ;
  "SAIL_HL_X86_VMOVDQU64256_STORE_RR_EQ", SAIL_HL_X86_VMOVDQU64256_STORE_RR_EQ;
  "SAIL_HL_X86_VMOVDQU64128_STORE_RR_EQ", SAIL_HL_X86_VMOVDQU64128_STORE_RR_EQ;
];;
