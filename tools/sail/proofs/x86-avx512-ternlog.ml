(* AVX-512 VPTERNLOGD/VPTERNLOGQ, masked, 128/256/512 bits: agreement of
   the generated Sail roots with s2n-bignum. Loaded by x86-avx512.ml after
   the model; defines SAIL_HL_X86_AVX512_TERNLOG_CLAIMS, a list of
   (theorem name, theorem).

   Sail's vpternlog sets bit i of the result to bit (a[i]@b[i]@c[i]) of
   imm, in a loop that the exporter unrolled into a chain of VL nested
   word_insert's. s2n-bignum defines the result as an OR of eight minterms
   selected by the bits of imm. Both are shown equal to

     word_of_bits {i | i < VL /\ <minterm OR at bit i>}

   without ever unrolling a bit-level proof over all i:
   - TL_BITIDX rewrites each step's selected imm bit into the minterm OR
     (a statement on Booleans, proved once by eight cases);
   - TL_STEP_GEN folds one word_insert step into word_of_bits, proved once
     on a variable predicate and instantiated for each step k (the only
     work that grows with VL, linearly in the number of rewrites);
   - TL_S2N_Z proves s2n's eight-minterm OR equal to the same word_of_bits
     once, for a variable word size, by a single symbolic bit i.
   The per-instruction proof then compares two terms that already agree on
   the ternary-logic part and only differ in the (shared) masking. *)

let TL_BITIDX = prove
 (`!x y z imm:8 word.
    bit (num_of_int (&(val (word_join (word (bitval x):1 word)
          (word_join (word (bitval y):1 word) (word (bitval z):1 word):2 word)
          :3 word)))) imm <=>
    ((~x /\ ~y /\ ~z /\ bit 0 imm) \/ (~x /\ ~y /\ z /\ bit 1 imm) \/
     (~x /\ y /\ ~z /\ bit 2 imm) \/ (~x /\ y /\ z /\ bit 3 imm) \/
     (x /\ ~y /\ ~z /\ bit 4 imm) \/ (x /\ ~y /\ z /\ bit 5 imm) \/
     (x /\ y /\ ~z /\ bit 6 imm) \/ (x /\ y /\ z /\ bit 7 imm))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`x:bool`;`y:bool`;`z:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INT_RED_CONV)) THEN
  REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INT_RED_CONV)) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM]);;

let tl_min a b c imm i =
  "(" ^ "(~bit "^i^" "^a^" /\\ ~bit "^i^" "^b^" /\\ ~bit "^i^" "^c^" /\\ bit 0 "^imm^") \\/ (~bit "^i^" "^a^" /\\ ~bit "^i^" "^b^" /\\ bit "^i^" "^c^" /\\ bit 1 "^imm^") \\/ (~bit "^i^" "^a^" /\\ bit "^i^" "^b^" /\\ ~bit "^i^" "^c^" /\\ bit 2 "^imm^") \\/ (~bit "^i^" "^a^" /\\ bit "^i^" "^b^" /\\ bit "^i^" "^c^" /\\ bit 3 "^imm^") \\/ (bit "^i^" "^a^" /\\ ~bit "^i^" "^b^" /\\ ~bit "^i^" "^c^" /\\ bit 4 "^imm^") \\/ (bit "^i^" "^a^" /\\ ~bit "^i^" "^b^" /\\ bit "^i^" "^c^" /\\ bit 5 "^imm^") \\/ (bit "^i^" "^a^" /\\ bit "^i^" "^b^" /\\ ~bit "^i^" "^c^" /\\ bit 6 "^imm^") \\/ (bit "^i^" "^a^" /\\ bit "^i^" "^b^" /\\ bit "^i^" "^c^" /\\ bit 7 "^imm^"))";;

let TL_BIT1 = prove(`!p. bit 0 (word (bitval p):1 word) <=> p`,
  GEN_TAC THEN ASM_CASES_TAC `p:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BIT_WORD_0] THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[NOT_IMP] THEN CONV_TAC NUM_REDUCE_CONV);;
let TL_STEP_GEN = prove
 (`!k (P:num->bool). word_insert (word_of_bits {i | i < k /\ P i}:N word) (k,1)
      (word (bitval (P k)):1 word) = (word_of_bits {i | i < k + 1 /\ P i}:N word)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_INSERT; BIT_WORD_OF_BITS; IN_ELIM_THM; DIMINDEX_1] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j:num = k` THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `k <= k /\ k < k + 1`; SUB_REFL; TL_BIT1;
                ARITH_RULE `~(k < k)`; ARITH_RULE `k < k + 1`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    REWRITE_TAC[ARITH_RULE `j < k + 1 <=> j < k \/ j = k`;
                ARITH_RULE `(k <= j /\ j < k + 1) <=> j = k`] THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `j < k` THEN ASM_REWRITE_TAC[]]);;
let TL_BASE = prove
 (`!P:num->bool. word_insert (word 0:N word) (0,1) (word (bitval (P 0)):1 word) =
        (word_of_bits {i | i < 0 + 1 /\ P i}:N word)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`0`; `P:num->bool`] (INST_TYPE [`:N`,`:N`] TL_STEP_GEN)) THEN
  SUBGOAL_THEN `(word_of_bits {i | i < 0 /\ P i}:N word) = word 0` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OF_BITS; IN_ELIM_THM; BIT_WORD_0;
                LT]; ALL_TAC] THEN
  REWRITE_TAC[]);;

let TL_BITIDX_VAL = REWRITE_RULE[NUM_OF_INT_OF_NUM] TL_BITIDX;;

(* [tl_rewrites n] are the rewrite rules that fold the unrolled chain of n
   word_insert's of Sail's vpternlog into
     word_of_bits {i | i < n /\ <minterm OR at bit i>}
   in the form the chain has after the vector tactic has normalized the
   root's let bindings: the selected immediate bit is
   [bit (val (word_join ...)) imm], or with num_of_int (&...) before
   NUM_OF_INT_OF_NUM has been applied. Each rule is quantified over the
   three operands and the immediate, so it applies to the operands as they
   appear in the root. Step k is TL_STEP_GEN at k with the predicate
   "minterm OR at bit i". *)
let tl_rewrites n =
  let sn = string_of_int n in
  let ty = parse_type sn in
  let vars = map (fun (s,t) -> mk_var(s, parse_type t))
    ["a",sn^" word"; "b",sn^" word"; "c",sn^" word"; "imm","8 word"] in
  let m i = tl_min ("(a:"^sn^" word)") ("(b:"^sn^" word)") ("(c:"^sn^" word)") "(imm:8 word)" i in
  let pred = parse_term ("\\i. " ^ m "i") in
  let tidy th =
    GENL vars (CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (CONV_RULE(DEPTH_CONV BETA_CONV) th)) in
  let step k =
    tidy (SPECL [mk_small_numeral k; pred] (INST_TYPE [ty,`:N`] TL_STEP_GEN)) in
  let base = tidy (SPEC pred (INST_TYPE [ty,`:N`] TL_BASE)) in
  TL_BITIDX :: TL_BITIDX_VAL :: base :: map step (1 -- (n-1));;

let tl_s2n_z a b c imm =
  let na = "word_not "^a and nb = "word_not "^b and nc = "word_not "^c in
  let t i x = "(if bit "^string_of_int i^" "^imm^" then "^x^" else word 0)" in
  let and3 x y z = "(word_and "^x^" (word_and "^y^" "^z^"))" in
  let ts = [t 0 (and3 ("("^na^")") ("("^nb^")") ("("^nc^")"));
            t 1 (and3 ("("^na^")") ("("^nb^")") c);
            t 2 (and3 ("("^na^")") b ("("^nc^")"));
            t 3 (and3 ("("^na^")") b c);
            t 4 (and3 a ("("^nb^")") ("("^nc^")"));
            t 5 (and3 a ("("^nb^")") c);
            t 6 (and3 a b ("("^nc^")"));
            t 7 (and3 a b c)] in
  let rec orr = function [x] -> x | x::r -> "(word_or "^x^" "^orr r^")" | [] -> failwith "" in
  orr ts;;

let TL_BIT_COND = prove
 (`!i p (x:N word) y. bit i (if p then x else y) <=> if p then bit i x else bit i y`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let TL_S2N_Z = prove(parse_term
 ("!(a:N word) (b:N word) (c:N word) (imm:8 word). " ^ tl_s2n_z "a" "b" "c" "imm" ^
  " = (word_of_bits {i | i < dimindex(:N) /\\ " ^ tl_min "a" "b" "c" "imm" "i" ^ "}:N word)"),
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OF_BITS; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[BIT_WORD_OR; BIT_WORD_AND; BIT_WORD_NOT; TL_BIT_COND; BIT_WORD_0] THEN
  REWRITE_TAC[COND_EXPAND] THEN CONV_TAC TAUT);;

(* Sail's vpternlog helper is inlined into each root as its let-bound body
   (about 40k characters at 128 bits). Expanding those lets is quadratic in
   the number of bits, so fold the body as a whole first. [tl_pattern n def]
   proves, for the helper's definition [def],
     !a b c imm. (<the helper's body on a b c imm>) = word_of_bits {...}
   whose left side is the term as it appears in the root. The unrolled
   body is expanded and folded here once per width, on variables. *)
let tl_pattern n def =
  let sn = string_of_int n in
  let vars = map (fun (s,t) -> mk_var(s, parse_type t))
    ["a",sn^" word"; "b",sn^" word"; "c",sn^" word"; "imm","8 word"] in
  let c = fst(strip_comb(lhs(concl(SPEC_ALL def)))) in
  let rhs = parse_term
    ("(word_of_bits {i | i < "^sn^" /\\ " ^
     tl_min ("(a:"^sn^" word)") ("(b:"^sn^" word)") ("(c:"^sn^" word)")
       "(imm:8 word)" "i" ^ "}:"^sn^" word)") in
  let goal = mk_eq(list_mk_comb(c,vars), rhs) in
  let folded = prove(goal,
    REWRITE_TAC[def] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC(tl_rewrites n)) in
  let d = SPEC_ALL def in
  let formals = snd(strip_comb(lhs(concl d))) in
  let d' = INST (zip vars formals) d in
  GENL vars (TRANS (SYM d') folded);;

let SAIL_HL_X86_VPTERNLOG_PATTERN_128 =
  tl_pattern 128 sail_hl_shared_x86_2davx512_vpternlog_5f50;;
let SAIL_HL_X86_VPTERNLOG_PATTERN_256 =
  tl_pattern 256 sail_hl_shared_x86_2davx512_vpternlog_5f51;;
let SAIL_HL_X86_VPTERNLOG_PATTERN_512 =
  tl_pattern 512 sail_hl_shared_x86_2davx512_vpternlog_5f52;;

(* x86 side: the instruction with the eight-minterm OR replaced by
   word_of_bits. *)
let tl_alt_theorem name definition esize =
  prove(parse_term
   ("!(dest:(x86state,N word)component) (src2:(x86state,N word)component) (src3:(x86state,N word)component) (ibyte:(x86state,byte)component) (masking:evex_masking) (s:x86state). " ^ name ^
    " dest src2 src3 ibyte masking s =
      (let a = read dest s and b = read src2 s and c = read src3 s and
           imm = read ibyte s in
       (dest := apply_evex_masking " ^ string_of_int esize ^ " masking
          (word_of_bits {i | i < dimindex(:N) /\\ " ^
          tl_min "a" "b" "c" "imm" "i" ^ "}) a s) s)"),
   REWRITE_TAC[definition; LET_DEF; LET_END_DEF; TL_S2N_Z]);;

let SAIL_HL_X86_VPTERNLOGQ_ALT = tl_alt_theorem "x86_VPTERNLOGQ" x86_VPTERNLOGQ 64;;
let SAIL_HL_X86_VPTERNLOGD_ALT = tl_alt_theorem "x86_VPTERNLOGD" x86_VPTERNLOGD 32;;

let SAIL_HL_X86_AVX512_TERNLOG_CLAIM
    (root_name, root, relation, alt, pattern, bits, esize) =
  let operand r =
    match bits with
    | 128 -> "(SIMD128 (Simdreg " ^ r ^ " Lower_128))"
    | 256 -> "(SIMD256 (Simdreg " ^ r ^ " Lower_256))"
    | 512 -> "(SIMD512 (Simdreg " ^ r ^ " Full_512))"
    | _ -> failwith "vector length" in
  let statement = parse_term
    ("!d n m:5 word. !imm:8 word. !a:3 word. !z:1 word. !s t:x86state. " ^
     root_name ^ " d n m imm a z s t <=> " ^ relation ^ " " ^
     String.concat " " (map operand ["d"; "n"; "m"]) ^
     " (rvalue imm) (if a = word 0 then Unmasked \
        else if z = word 1 then Zero_mask a else Merge_mask a) s t") in
  let started = Sys.time() in
  print_endline("Starting complete-state proof: " ^ root_name);
  let theorem = prove(statement,
    (* Fold the unrolled helper body before any let is expanded. *)
    REWRITE_TAC[root; pattern] THEN
    SAIL_HL_X86_AVX512_MASKED_TAC
      (* Both sides now end in word_of_bits: turn each bit of it into the
         propositional minterm formula before the final TAUT. *)
      (REWRITE_TAC[BIT_WORD_OF_BITS; IN_ELIM_THM] THEN
       CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
       REWRITE_TAC[SAIL_HL_X86_AVX512_COND_TF])
      [SAIL_HL_X86_AVX512_MASK_CHAIN (bits, esize)]
      [COMPONENT_COMPOSE_ASSOC; READ_ZEROTOP_128; WRITE_ZEROTOP_128;
       READ_ZEROTOP_256; WRITE_ZEROTOP_256; GSYM WORD_IWORD;
       SAIL_HL_X86_REGISTER_INDEX; SAIL_HL_X86_AVX512_REGISTER_NUMBER]
      (alt :: SAIL_HL_X86_AVX512_DEFINITIONS)) in
  Printf.printf "CPU: %.3fs\n%!" (Sys.time() -. started);
  theorem;;

let SAIL_HL_X86_VPTERNLOGQ512_RRRI_EQ = SAIL_HL_X86_AVX512_TERNLOG_CLAIM
  ("sail_hl_X86_5fVPTERNLOGQ512_5fRRRI", sail_hl_X86_5fVPTERNLOGQ512_5fRRRI,
   "x86_VPTERNLOGQ", SAIL_HL_X86_VPTERNLOGQ_ALT, SAIL_HL_X86_VPTERNLOG_PATTERN_512, 512, 64);;
let SAIL_HL_X86_VPTERNLOGQ256_RRRI_EQ = SAIL_HL_X86_AVX512_TERNLOG_CLAIM
  ("sail_hl_X86_5fVPTERNLOGQ256_5fRRRI", sail_hl_X86_5fVPTERNLOGQ256_5fRRRI,
   "x86_VPTERNLOGQ", SAIL_HL_X86_VPTERNLOGQ_ALT, SAIL_HL_X86_VPTERNLOG_PATTERN_256, 256, 64);;
let SAIL_HL_X86_VPTERNLOGQ128_RRRI_EQ = SAIL_HL_X86_AVX512_TERNLOG_CLAIM
  ("sail_hl_X86_5fVPTERNLOGQ128_5fRRRI", sail_hl_X86_5fVPTERNLOGQ128_5fRRRI,
   "x86_VPTERNLOGQ", SAIL_HL_X86_VPTERNLOGQ_ALT, SAIL_HL_X86_VPTERNLOG_PATTERN_128, 128, 64);;
let SAIL_HL_X86_VPTERNLOGD512_RRRI_EQ = SAIL_HL_X86_AVX512_TERNLOG_CLAIM
  ("sail_hl_X86_5fVPTERNLOGD512_5fRRRI", sail_hl_X86_5fVPTERNLOGD512_5fRRRI,
   "x86_VPTERNLOGD", SAIL_HL_X86_VPTERNLOGD_ALT, SAIL_HL_X86_VPTERNLOG_PATTERN_512, 512, 32);;
let SAIL_HL_X86_VPTERNLOGD256_RRRI_EQ = SAIL_HL_X86_AVX512_TERNLOG_CLAIM
  ("sail_hl_X86_5fVPTERNLOGD256_5fRRRI", sail_hl_X86_5fVPTERNLOGD256_5fRRRI,
   "x86_VPTERNLOGD", SAIL_HL_X86_VPTERNLOGD_ALT, SAIL_HL_X86_VPTERNLOG_PATTERN_256, 256, 32);;
let SAIL_HL_X86_VPTERNLOGD128_RRRI_EQ = SAIL_HL_X86_AVX512_TERNLOG_CLAIM
  ("sail_hl_X86_5fVPTERNLOGD128_5fRRRI", sail_hl_X86_5fVPTERNLOGD128_5fRRRI,
   "x86_VPTERNLOGD", SAIL_HL_X86_VPTERNLOGD_ALT, SAIL_HL_X86_VPTERNLOG_PATTERN_128, 128, 32);;

let SAIL_HL_X86_AVX512_TERNLOG_CLAIMS : (string * thm) list = [
  "SAIL_HL_X86_VPTERNLOGQ512_RRRI_EQ", SAIL_HL_X86_VPTERNLOGQ512_RRRI_EQ;
  "SAIL_HL_X86_VPTERNLOGQ256_RRRI_EQ", SAIL_HL_X86_VPTERNLOGQ256_RRRI_EQ;
  "SAIL_HL_X86_VPTERNLOGQ128_RRRI_EQ", SAIL_HL_X86_VPTERNLOGQ128_RRRI_EQ;
  "SAIL_HL_X86_VPTERNLOGD512_RRRI_EQ", SAIL_HL_X86_VPTERNLOGD512_RRRI_EQ;
  "SAIL_HL_X86_VPTERNLOGD256_RRRI_EQ", SAIL_HL_X86_VPTERNLOGD256_RRRI_EQ;
  "SAIL_HL_X86_VPTERNLOGD128_RRRI_EQ", SAIL_HL_X86_VPTERNLOGD128_RRRI_EQ;
];;
