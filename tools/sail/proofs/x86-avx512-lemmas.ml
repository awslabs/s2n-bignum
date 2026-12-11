(* Shared lemmas and tactic for the AVX-512 (EVEX) masked-instruction
   agreement proofs: opmask expansion chains, the opmask-selector test,
   all-ones numerals, SAIL_HL_X86_AVX512_MASKED_TAC (case split on the
   opmask selector and zeroing flag, then the vector tactic and a
   propositional check per bit), and the claim functions that state each
   masked form. Needs the x86 base, x86-vector-lemmas.ml, and the
   generated model to be loaded by the driver. *)
needs "tools/sail/proofs/x86-vector-lemmas.ml";;

let SAIL_HL_X86_AVX512_COND_TF = prove
 (`!p. (if p then T else F) <=> p`,
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* x86's expansion of an opmask (one mask bit per element of esize bits) is
   the chain of word_insert's that the Sail model builds, with each element
   all ones or all zeros. [mask_chain_theorem (bits,esize)] proves, for
   k:64 word, that
     word_of_bits {i | i < bits /\ bit (i DIV esize) k}
   equals that chain. *)
let SAIL_HL_X86_AVX512_MASK_CHAIN =
  let proof_of =
    REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OF_BITS; IN_ELIM_THM;
                SAIL_HL_X86_BIT_COND; BIT_WORD_INSERT; BIT_WORD_NOT;
                BIT_WORD_0] THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BIT_WORD_NOT; BIT_WORD_0; SAIL_HL_X86_AVX512_COND_TF] THEN
    REWRITE_TAC[] in
  fun (bits,esize) ->
    let n = bits / esize in
    let sb = string_of_int bits and se = string_of_int esize in
    let element j =
      "(if bit " ^ string_of_int j ^ " k then word_not (word 0:" ^ se ^
      " word) else word 0:" ^ se ^ " word)" in
    let rec chain j =
      if j = 0 then
        "(word_insert (word 0:" ^ sb ^ " word) (0," ^ se ^ ") " ^
        element 0 ^ ":" ^ sb ^ " word)"
      else
        "(word_insert " ^ chain (j - 1) ^ " (" ^
        string_of_int (j * esize) ^ "," ^ se ^ ") " ^ element j ^
        ":" ^ sb ^ " word)" in
    let statement = parse_term
      ("!k:64 word. (word_of_bits {i | i < " ^ sb ^ " /\\ bit (i DIV " ^
       se ^ ") k}:" ^ sb ^ " word) = " ^ chain (n - 1)) in
    prove(statement, GEN_TAC THEN proof_of);;

(* The Sail or_reduce/is_nonzero chain applied to the three-bit opmask
   selector, as it appears in the unfolded roots. *)
let SAIL_HL_X86_AVX512_IS_NONZERO = prove
 (`!x:3 word.
  (word (bitval (bit 0
   (let v3 = word_zx x:512 word in
    let v4 = word_or v3 (word_ushr v3 1) in
    let v5 = word_or v4 (word_ushr v4 2) in
    let v6 = word_or v5 (word_ushr v5 4) in
    let v7 = word_or v6 (word_ushr v6 8) in
    let v8 = word_or v7 (word_ushr v7 16) in
    let v9 = word_or v8 (word_ushr v8 32) in
    let v10 = word_or v9 (word_ushr v9 64) in
    let v11 = word_or v10 (word_ushr v10 128) in
    let v12 = word_or v11 (word_ushr v11 256) in
    word (bitval (bit 0 v12)):1 word)))) =
  (word (bitval (~(x = word 0))):1 word)`,
  GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[BITVAL_CLAUSES; BIT_WORD_0] THEN
  REWRITE_TAC[bitval] THEN BITBLAST_TAC);;

(* The decoder's zeroing flag is a one-bit word. *)
let SAIL_HL_X86_AVX512_ZERO_FLAG = prove
 (`!z:1 word. z = word 1 <=> bit 0 z`,
  GEN_TAC THEN BITBLAST_TAC);;

(* Sail's blend and writemask sign-extend a one-bit selector, here the
   negation of a Boolean. *)
let SAIL_HL_X86_AVX512_SX_NOT_BITVAL = prove
 (`!b. word_sx (word_not (word (bitval b):1 word)):N word =
       if b then word 0 else word_not (word 0)`,
  GEN_TAC THEN ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THENL
   [SUBGOAL_THEN `word_not (word 1:1 word) = word 0` SUBST1_TAC THENL
     [CONV_TAC WORD_REDUCE_CONV; REWRITE_TAC[WORD_SX_0]];
    REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SX; BIT_WORD_NOT; BIT_WORD_0;
                DIMINDEX_1] THEN
    REPEAT STRIP_TAC THEN ASM_ARITH_TAC]);;

(* All-ones words of 8 to 512 bits, as numerals: WORD_REDUCE_CONV evaluates
   word_not (word 0) to these, and BIT_WORD_NOT would not see them. *)
let SAIL_HL_X86_AVX512_ALL_ONES =
  map (fun w ->
        let ones = string_of_num (power_num num_2 (Num.num_of_int w) -/ num_1) in
        prove(parse_term ("word " ^ ones ^ ":" ^ string_of_int w ^
                          " word = word_not (word 0)"),
              CONV_TAC WORD_REDUCE_CONV))
      [8; 16; 32; 64; 128; 256; 512];;

(* The decoder's opmask selector is nonzero exactly when one of its three
   bits is set. *)
let SAIL_HL_X86_AVX512_SELECTOR_BITS = prove
 (`!a:3 word. a = word 0 <=> forall i. i < 3 ==> ~bit i a`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_0; DIMINDEX_3]);;

(* Bit-level rewrites for Sail's opmask expression. *)
let SAIL_HL_X86_AVX512_MASK_REWRITES =
  [SAIL_HL_X86_AVX512_SX_NOT_BITVAL] @ SAIL_HL_X86_AVX512_ALL_ONES @
  [BITVAL_CLAUSES; BIT_WORD_0];;

(* Prove  !d n m a z s t. root d n m a z s t <=> x86 instruction ... s t
   where the x86 side's masking is the decoder's
     if a = word 0 then Unmasked
     else if z = word 1 then Zero_mask a else Merge_mask a.
   [chains] are SAIL_HL_X86_AVX512_MASK_CHAIN instances for the vector
   length and element size; [extra] and [definitions] are as for
   SAIL_HL_X86_VECTOR_TAC_WITH. The opmask-selector case a = 0 is solved
   with a substituted, so Sail's opmask test evaluates; for a <> 0 the
   test is rewritten by SAIL_HL_X86_AVX512_IS_NONZERO. The zeroing flag is
   split only when a <> 0. Each case fails loudly if it does not close.
   [finish] runs on the propositional bit identities before TAUT (use
   ALL_TAC for none); VPERMQV uses it to drop additions of 0. *)
let SAIL_HL_X86_AVX512_MASKED_TAC finish chains extra definitions =
  let body assumptions =
    SAIL_HL_X86_VECTOR_TAC_WITH
      (assumptions @ chains @ SAIL_HL_X86_AVX512_MASK_REWRITES @ extra)
      (assumptions @ SAIL_HL_X86_AVX512_IS_NONZERO :: definitions) THEN
    (* What is left, if anything, is one propositional identity per bit,
       between the Sail blend and x86's mask expression. *)
    REWRITE_TAC[SAIL_HL_X86_AVX512_COND_TF] THEN finish THEN
    REPEAT CONJ_TAC THEN CONV_TAC TAUT in
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `a:3 word = word 0` THENL
   [ASM_REWRITE_TAC[] THEN body [];
    REWRITE_TAC[SAIL_HL_X86_AVX512_ZERO_FLAG] THEN
    ASM_CASES_TAC `bit 0 (z:1 word)` THEN ASM_REWRITE_TAC[] THEN
    ASSUM_LIST(fun facts ->
      let nonzero = find (fun th -> concl th = `~(a:3 word = word 0)`) facts in
      body (REWRITE_RULE[SAIL_HL_X86_AVX512_SELECTOR_BITS] nonzero :: facts))];;

(* The generated roots assemble a register index from the bit fields of the
   five-bit register number; it is that number again. *)
let SAIL_HL_X86_AVX512_REGISTER_NUMBER = prove
 (`!d:5 word.
    word_add
      (word_add (word_mul (word_zx (word(bitval(bit 4 d)):1 word):5 word) (word 16))
                (word_mul (word_zx (word(bitval(bit 3 d)):1 word):5 word) (word 8)))
      (word_zx (word_subword d (0,3):3 word):5 word) = d`,
  GEN_TAC THEN BITBLAST_TAC);;

(* The statement of one form: the generated root applied to its fields is
   s2n-bignum's relation applied to the SIMD views of the three registers,
   with the decoder's masking. [esize] is the element size in bits that
   the instruction's opmask applies to. *)
let SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH (root_name, root, relation, definitions, bits, esize, fields, operands, extra, finish) =
  (* [fields] are (name, type) pairs in the root's parameter order, before
     the opmask selector a and zeroing flag z. In [operands], "!text" is
     used verbatim and any other name is that vector register's view. *)
  let operand r =
    match bits with
    | 128 -> "(SIMD128 (Simdreg " ^ r ^ " Lower_128))"
    | 256 -> "(SIMD256 (Simdreg " ^ r ^ " Lower_256))"
    | 512 -> "(SIMD512 (Simdreg " ^ r ^ " Full_512))"
    | _ -> failwith "vector length" in
  let operand_text = String.concat " "
    (map (fun opd -> if String.sub opd 0 1 = "!" then String.sub opd 1 (String.length opd - 1)
                   else operand opd) operands) in
  let statement = parse_term
    ("!" ^ String.concat " " (map (fun (n,ty) -> "(" ^ n ^ ":" ^ ty ^ ")") fields) ^
     ". !a:3 word. !z:1 word. !s t:x86state. " ^ root_name ^ " " ^
     String.concat " " (map fst fields) ^ " a z s t <=> " ^ relation ^ " " ^
     operand_text ^
     " (if a = word 0 then Unmasked \
        else if z = word 1 then Zero_mask a else Merge_mask a) s t") in
  let started = Sys.time() in
  print_endline("Starting complete-state proof: " ^ root_name);
  let theorem = prove(statement,
    SAIL_HL_X86_AVX512_MASKED_TAC finish
      [SAIL_HL_X86_AVX512_MASK_CHAIN (bits, esize)]
      ([COMPONENT_COMPOSE_ASSOC; READ_ZEROTOP_128; WRITE_ZEROTOP_128;
       READ_ZEROTOP_256; WRITE_ZEROTOP_256; GSYM WORD_IWORD;
       SAIL_HL_X86_REGISTER_INDEX; SAIL_HL_X86_AVX512_REGISTER_NUMBER] @ extra)
      (root :: definitions)) in
  Printf.printf "CPU: %.3fs\n%!" (Sys.time() -. started);
  theorem;;
let SAIL_HL_X86_AVX512_MASKED_CLAIM (root_name, root, relation, definitions, bits, esize) =
  SAIL_HL_X86_AVX512_MASKED_CLAIM_WITH
    (root_name, root, relation, definitions, bits, esize,
     ["d","5 word"; "n","5 word"; "m","5 word"], ["d"; "n"; "m"], [], ALL_TAC);;

