(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared lemmas and tactics for the proofs of the four ARM signed-comb      *)
(* scalar multiplications of the P-384 generator, loaded by                  *)
(*                                                                           *)
(*   arm/proofs/p384_jscalarmulbase_alt.ml                                   *)
(*   arm/proofs/p384_jscalarmulbase.ml                                       *)
(*   arm/proofs/p384_montjscalarmulbase_alt.ml                               *)
(*   arm/proofs/p384_montjscalarmulbase.ml                                   *)
(*                                                                           *)
(* The mathematics of the comb is in common/p384_signed_comb.ml. The four    *)
(* codes differ in the field arithmetic, the scan registers and the frame,   *)
(* and the code-dependent proofs here are functions of those:                *)
(*                                                                           *)
(*  - the scan registers, a record of type hmb_scanregs;                     *)
(*  - the mixed addition with the interleaved table scan, through the        *)
(*    description of its scan computed by hmb_scan_analyse, which the        *)
(*    scan-aware stepping tactics (HMB_SCAN_STEPS_TAC, ...) take instead of  *)
(*    an EXEC;                                                               *)
(*  - the main code, through its EXEC (the mc and the code length are read   *)
(*    from it): HMB_DIGITS_PROVE, HMB_PREP_A_PROVE, HMB_PREP_B_PROVE,        *)
(*    HMB_SEL_PROVE and HMB_STOREENTRY_PROVE prove its lemmas, and the       *)
(*    tactics for the main loops (HMB_STORE_ENTRY_TAC, ...) and for the      *)
(*    safety proofs step it;                                                 *)
(*  - stack offsets, as numbers.                                             *)
(*                                                                           *)
(* Each proof keeps its own code, statements, mixed addition, main loop and  *)
(* safety control flow.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "common/p384_signed_comb.ml";;
needs "arm/proofs/consttime.ml";;

(* ------------------------------------------------------------------------- *)
(* The scan registers. A lookup selects entry bf - 1 of a table row (six     *)
(* 16-byte chunks per entry) into v_acc, ..., v_(acc+5): v_bf holds bf in    *)
(* both lanes, v_one holds 1, v_cnt counts the entries and v_mask is the     *)
(* mask "bf > counter"; the two separate scan loops load each entry into     *)
(* v_ld, ..., v_(ld+5). In the mixed addition, every instruction that        *)
(* mentions a Q register numbered acc or more is a scan instruction.         *)
(* ------------------------------------------------------------------------- *)

type hmb_scanregs =
  { scan_acc : int; scan_ld : int; scan_mask : int;
    scan_cnt : int; scan_bf : int; scan_one : int };;

(* The register Qn, and a variable standing for a Q register. *)

let hmb_qreg n = mk_const("Q" ^ string_of_int n,[]);;

let hmb_qvar s = mk_var(s,`:(armstate,int128)component`);;

(* The statements below are templates in which the variables q_acc0, ...,    *)
(* q_acc5, q_cnt, q_bf and q_one stand for the scan registers and q_change   *)
(* for the MAYCHANGE of the registers that a scan loop writes; hmb_main_mc   *)
(* and hmb_main_size stand for the mc and the length of the main code.       *)
(* hmb_scanregs_inst regs and hmb_code_inst execth instantiate them, and     *)
(* fail if one of their placeholders is left free (e.g. with a wrong type).  *)

let hmb_check_inst names tm =
  match filter (fun v -> mem (name_of v) names) (frees tm) with
    [] -> tm
  | v::_ -> failwith ("hmb_check_inst: " ^ name_of v ^ " left in a template");;

let hmb_scanregs_inst regs tm =
  let acc = map (fun c -> hmb_qreg(regs.scan_acc + c),
                          hmb_qvar("q_acc" ^ string_of_int c)) (0--5) in
  let qs = sort (<) ((regs.scan_acc--(regs.scan_acc + 5)) @
                     (regs.scan_ld--(regs.scan_ld + 5)) @
                     [regs.scan_mask; regs.scan_cnt]) in
  let ch = mk_icomb(`MAYCHANGE:((armstate,int128)component)list->
                               armstate->armstate->bool`,
                    mk_list(map hmb_qreg qs,`:(armstate,int128)component`)) in
  hmb_check_inst
   ["q_acc0"; "q_acc1"; "q_acc2"; "q_acc3"; "q_acc4"; "q_acc5";
    "q_cnt"; "q_bf"; "q_one"; "q_change"]
   (vsubst (acc @ [hmb_qreg regs.scan_cnt,hmb_qvar "q_cnt";
                   hmb_qreg regs.scan_bf,hmb_qvar "q_bf";
                   hmb_qreg regs.scan_one,hmb_qvar "q_one";
                   ch,`q_change:armstate->armstate->bool`]) tm);;

(* The mc constant and the code length of the main code, from its EXEC. *)

let hmb_code_of_exec (execth:thm * thm option array) =
  let l,r = dest_eq(concl(fst execth)) in
  fst(strip_comb(rand l)),r;;

let hmb_code_inst execth tm =
  let mc,n = hmb_code_of_exec execth in
  hmb_check_inst ["hmb_main_mc"; "hmb_main_size"]
   (vsubst [mc,`hmb_main_mc:num->num->byte list`; n,`hmb_main_size:num`] tm);;

(* ------------------------------------------------------------------------- *)
(* The scan: closed forms of the selected entry.                             *)
(* ------------------------------------------------------------------------- *)

let hmb_sel_entry = new_definition
 `hmb_sel_entry (tab:int64) e c s =
    read (memory :> bytes128 (word_add tab (word(96 * (e - 1) + 16 * c)))) s`;;

(* Chunk k (k = 0..5, 16 bytes) of entry e (e = 0..63) of a row whose
   6144 bytes, read as a number, are t. *)

let hmb_scan_ent = new_definition
 `hmb_scan_ent (t:num) (e:num) (k:num) : int128 =
    word (t DIV 2 EXP (128 * (6 * e + k)))`;;

(* Chunk k of the entry held in v_(acc+k) once entries 0 .. e-1 have been
   scanned with magnitude bf: entry 0 is loaded directly and entry e'
   (e' >= 1) replaces it iff bf > e', so this is entry MIN bf e - 1
   (natural subtraction: entry 0 when bf = 0). *)

let hmb_scan_sel = new_definition
 `hmb_scan_sel (t:num) (bf:int64) (e:num) (k:num) : int128 =
    hmb_scan_ent t (MIN (val bf) e - 1) k`;;

(* Chunk k of entry e of a row, read from the 6144 bytes of the row. *)

let HMB_SCAN_READ_BYTES_SLICE16 = prove
 (`!(a:A word) n m s t.
      read (bytes(a,m)) s = t /\ n + 16 <= m
      ==> read (bytes(word_add a (word n),16)) s =
          (t DIV 2 EXP (8 * n)) MOD 2 EXP 128`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add a (word n):A word`; `m - n:num`; `16`;
                 `s:A word->byte`] READ_BYTES_MOD) THEN
  MP_TAC(ISPECL [`a:A word`; `m:num`; `n:num`; `s:A word->byte`]
    READ_BYTES_DIV) THEN
  ASM_SIMP_TAC[ARITH_RULE `n + 16 <= m ==> MIN (m - n) 16 = 16`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `8 * 16 = 128`]);;

let HMB_SCAN_ROW_READ = prove
 (`!(tab:int64) t s e k.
     read (memory :> bytes(tab,6144)) s = t /\ 6 * e + k < 384
     ==> read (memory :> bytes128 (word_add tab (word (96 * e + 16 * k)))) s =
         hmb_scan_ent t e k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hmb_scan_ent] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  MP_TAC(ISPECL [`tab:int64`; `96 * e + 16 * k`; `6144`; `read memory s`;
                 `t:num`] HMB_SCAN_READ_BYTES_SLICE16) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(ACCEPT_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE]);
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ARITH_RULE `8 * (96 * e + 16 * k) = 128 * (6 * e + k)`] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_128; MOD_MOD_REFL]);;

(* Normalizing the cmhi mask: v_bf is word_duplicate bf, the counter a
   numeral or word_duplicate (word 1). *)

let HMB_SCAN_DUP_SUBWORD = prove
 (`!x:int64. word_subword (word_duplicate x:int128) (64,64):int64 = x /\
             word_subword (word_duplicate x:int128) (0,64):int64 = x`,
  CONV_TAC WORD_BLAST);;

let HMB_SCAN_JOIN_SUBWORD = prove
 (`!x y:int64. word_subword (word_join x y:int128) (64,64):int64 = x /\
               word_subword (word_join x y:int128) (0,64):int64 = y`,
  CONV_TAC WORD_BLAST);;

let HMB_SCAN_BIT_MASK = prove
 (`!b (d:int128) (n:int128).
     word_or (word_and d
               (word_not (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))))
             (word_and n (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))) =
     if b then n else d`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_BLAST);;

(* Entry 0 loaded directly is the closed form after one entry. *)

let HMB_SCAN_SEL_1 = prove
 (`!t bf k. hmb_scan_ent t 0 k = hmb_scan_sel t bf 1 k`,
  REWRITE_TAC[hmb_scan_sel] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* One bit instruction: chunk k of the selection and chunk k of entry e
   under the mask for counter e. *)

let HMB_SCAN_SEL_STEP = prove
 (`!t bf e k.
     e < 2 EXP 64
     ==> word_or
          (word_and (hmb_scan_sel t bf e k)
            (word_not
              (word_join
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
               :int128)))
          (word_and (hmb_scan_ent t e k)
              (word_join
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
               :int128)) =
         hmb_scan_sel t bf (e + 1) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HMB_SCAN_BIT_MASK] THEN
  REWRITE_TAC[WORD_UGT; GT] THEN
  SUBGOAL_THEN `val(word e:int64) = e` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN ASM_REWRITE_TAC[DIMINDEX_64]; ALL_TAC] THEN
  REWRITE_TAC[hmb_scan_sel] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `MIN (val(bf:int64)) (e + 1) - 1 = e` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]];
    SUBGOAL_THEN `MIN (val(bf:int64)) (e + 1) = MIN (val bf) e` SUBST1_TAC
    THENL [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

(* After all 64 entries: entry bf - 1 (entry 0 if bf = 0), as a memory
   read and in the form hmb_sel_entry used by the main proof. *)

let HMB_SCAN_SEL_64 = prove
 (`!(tab:int64) t s bf k.
     read (memory :> bytes(tab,6144)) s = t /\ val bf <= 64 /\ k < 6
     ==> hmb_scan_sel t bf 64 k =
         read (memory :> bytes128
                (word_add tab (word (96 * (val bf - 1) + 16 * k)))) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hmb_scan_sel] THEN
  SUBGOAL_THEN `MIN (val(bf:int64)) 64 = val bf` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HMB_SCAN_ROW_READ THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HMB_SCAN_SEL_64_ENTRY = prove
 (`!(tab:int64) t s bf k.
     read (memory :> bytes(tab,6144)) s = t /\ val bf <= 64 /\ k < 6
     ==> hmb_scan_sel t bf 64 k = hmb_sel_entry tab (val bf) k s`,
  REWRITE_TAC[hmb_sel_entry; HMB_SCAN_SEL_64]);;

(* ------------------------------------------------------------------------- *)
(* The scan state at each point of the code, by abstract interpretation of   *)
(* the scan instructions in code order. A scan instruction is one of         *)
(*   ldr q_d, [x_row, #96e+16k]   q_d := chunk k of entry e                  *)
(*                                (d = acc + k: only entry 0, the direct     *)
(*                                load, giving hmb_scan_sel tt bf 1 k)       *)
(*   cmhi v_d, v_bf, v_cnt        v_d := mask "bf > counter"                 *)
(*   add v_cnt, v_cnt, v_one      counter := counter + 1                     *)
(*   bit v_d, v_j, v_m            v_d := hmb_scan_sel tt bf (e+1) k, needing *)
(*                                d = acc + k, v_d = hmb_scan_sel tt bf e k, *)
(*                                v_j = chunk k of entry e and v_m the mask  *)
(*                                for e                                      *)
(* with v_bf = word_duplicate bf and v_one = word_duplicate (word 1) fixed.  *)
(* The generated conjuncts mention the variables row (the row pointer, in    *)
(* x_row), tt (the row's 6144 bytes) and bf, which must be the names used    *)
(* in the goal.                                                              *)
(* ------------------------------------------------------------------------- *)

type hmb_scan_val =
    Hmb_scan_sel of int         (* v_(acc+k) = hmb_scan_sel tt bf e k *)
  | Hmb_scan_ent of int * int   (* hmb_scan_ent tt e k *)
  | Hmb_scan_mask of int        (* the mask for counter e *)
  | Hmb_scan_cnt0               (* counter 1 as word_duplicate (word 1) *)
  | Hmb_scan_cnt of int         (* counter c as the numeral c * (2^64 + 1) *)
  | Hmb_scan_bf                 (* word_duplicate bf *)
  | Hmb_scan_one;;              (* word_duplicate (word 1) *)

(* A scan description: the code (mc and EXEC), the scan registers, the row
   pointer, the scan instructions (as an array) and the abstract state
   before each, states.(p) being the state after p scan instructions. *)

type hmb_scan =
  { scan_mc : thm; scan_exec : thm * thm option array;
    scan_regs : hmb_scanregs; scan_row : string;
    scan_insts : term array; scan_states : (int * hmb_scan_val) list array };;

(* The state at the entry of the mixed addition: counter 1 (entry 0 is
   loaded directly). *)

let hmb_scan_init_state regs =
  [regs.scan_cnt,Hmb_scan_cnt0; regs.scan_bf,Hmb_scan_bf;
   regs.scan_one,Hmb_scan_one];;

(* Register numbers, the scan instructions, and the instruction at byte
   offset off of the code (None if off is not that of an instruction). *)

let hmb_scan_is_acc regs r = regs.scan_acc <= r && r < regs.scan_acc + 6;;

let hmb_scan_dup_num c =
  Num.mult_num (Num.num_of_int c) (Num.num_of_string "18446744073709551617");;

let hmb_scan_is_qreg t =
  match t with
    Const(c,_) ->
      String.length c >= 2 && c.[0] = 'Q' &&
      (try ignore(int_of_string (String.sub c 1 (String.length c - 1))); true
       with _ -> false)
  | _ -> false;;

let hmb_scan_qnum t =
  if hmb_scan_is_qreg t then
    let c = fst(dest_const t) in
    int_of_string (String.sub c 1 (String.length c - 1))
  else failwith "hmb_scan_qnum";;

let hmb_is_scan_inst regs inst =
  can (find_term (fun t -> hmb_scan_is_qreg t &&
                           hmb_scan_qnum t >= regs.scan_acc)) inst;;

let hmb_scan_inst_at execth off =
  if off < 0 || off >= Array.length (snd execth) then None else
  match (snd execth).(off) with
    Some th -> Some (rand (snd (dest_imp (snd (strip_forall (concl th))))))
  | None -> None;;

(* The scan instructions of the code, in order, as (byte offset, inst). *)

let hmb_scan_instructions regs execth =
  let n = Array.length (snd execth) in
  let rec go off acc =
    if off >= n then rev acc else
    match hmb_scan_inst_at execth off with
      Some i -> go (off + 4) (if hmb_is_scan_inst regs i then (off,i)::acc
                              else acc)
    | None -> go (off + 4) acc in
  go 0 [];;

(* The abstract effect of one scan instruction, rowreg being the register
   of the row pointer; it fails on anything not of the forms above. *)

let hmb_scan_counter v =
  match v with
    Hmb_scan_cnt0 -> 1
  | Hmb_scan_cnt c -> c
  | _ -> failwith "hmb_scan_counter";;

let hmb_scan_update st r v = (r,v) :: filter (fun (r',_) -> r' <> r) st;;

let hmb_scan_get st r =
  try assoc r st with Failure _ ->
    failwith ("hmb_scan: Q" ^ string_of_int r ^ " undefined");;

let hmb_scan_absstep regs rowreg st inst =
  let f,args = strip_comb inst in
  let opc = fst(dest_const f) in
  let q i = hmb_scan_qnum (el i args) in
  if opc = "arm_LDR" then
    let d = q 0 in
    let _ = if fst(dest_const(el 1 args)) <> rowreg
            then failwith "hmb_scan_absstep: ldr base" else () in
    let off = dest_small_numeral (rand(rand(el 2 args))) in
    let e = off / 96 and k = (off mod 96) / 16 in
    if off mod 16 <> 0 || e >= 64 then failwith "hmb_scan_absstep: ldr offset"
    else if hmb_scan_is_acc regs d then
      if e = 0 && k = d - regs.scan_acc
      then hmb_scan_update st d (Hmb_scan_sel 1)
      else failwith "hmb_scan_absstep: ldr into the selection"
    else hmb_scan_update st d (Hmb_scan_ent(e,k))
  else if opc = "arm_CMHI_VEC" then
    let d = q 0 and n = q 1 and m = q 2 in
    if hmb_scan_get st n <> Hmb_scan_bf then failwith "hmb_scan_absstep: cmhi"
    else hmb_scan_update st d
           (Hmb_scan_mask(hmb_scan_counter(hmb_scan_get st m)))
  else if opc = "arm_ADD_VEC" then
    let d = q 0 and n = q 1 and m = q 2 in
    if hmb_scan_get st m <> Hmb_scan_one then failwith "hmb_scan_absstep: add"
    else hmb_scan_update st d
           (Hmb_scan_cnt(hmb_scan_counter(hmb_scan_get st n) + 1))
  else if opc = "arm_BIT" then
    let d = q 0 and n = q 1 and m = q 2 in
    (match hmb_scan_get st d, hmb_scan_get st n, hmb_scan_get st m with
       Hmb_scan_sel e, Hmb_scan_ent(e',k), Hmb_scan_mask e''
         when e' = e && e'' = e && k = d - regs.scan_acc ->
           hmb_scan_update st d (Hmb_scan_sel(e + 1))
     | _ -> failwith "hmb_scan_absstep: bit")
  else failwith ("hmb_scan_absstep: unexpected " ^ opc);;

(* Registers read and written by a scan instruction. *)

let hmb_scan_rw inst =
  let f,args = strip_comb inst in
  let opc = fst(dest_const f) in
  let q i = hmb_scan_qnum (el i args) in
  if opc = "arm_LDR" then [],[q 0]
  else if opc = "arm_BIT" then [q 0; q 1; q 2],[q 0]
  else [q 1; q 2],[q 0];;

(* The scan description of a mixed addition with the row pointer in rowreg
   (e.g. "X28"), checking that it has the expected number n of scan
   instructions and that they select the whole entry. *)

let hmb_scan_analyse regs rowreg mc execth n =
  let insts = Array.of_list (map snd (hmb_scan_instructions regs execth)) in
  let sts = Array.make (Array.length insts + 1) (hmb_scan_init_state regs) in
  for p = 0 to Array.length insts - 1 do
    sts.(p+1) <- hmb_scan_absstep regs rowreg sts.(p) insts.(p)
  done;
  if Array.length insts <> n ||
     map (fun k -> assoc (regs.scan_acc + k) sts.(n)) (0--5) <>
     replicate (Hmb_scan_sel 64) 6
  then failwith "hmb_scan_analyse: not the expected scan" else
  {scan_mc = mc; scan_exec = execth; scan_regs = regs; scan_row = rowreg;
   scan_insts = insts; scan_states = sts};;

(* Whether a scan instruction from number p on reads register r before
   one writes it. *)

let hmb_scan_live insts p r =
  let n = Array.length insts in
  let rec go q =
    if q >= n then false else
    let rd,wr = hmb_scan_rw insts.(q) in
    if mem r rd then true else if mem r wr then false else go (q + 1) in
  go p;;

(* The state after p scan instructions as conjuncts for state variable sv.
   The selection, v_bf and v_one are always given; the temporaries, the
   mask and the counter only while some later scan instruction reads them. *)

let hmb_scan_conjs sc p sv =
  let st = sc.scan_states.(p) in
  let one r =
    match hmb_scan_get st r with
      Hmb_scan_sel e ->
        Some(sprintf "read Q%d %s = hmb_scan_sel tt bf %d %d" r sv e
                     (r - sc.scan_regs.scan_acc))
    | Hmb_scan_bf ->
        Some(sprintf "read Q%d %s = word_duplicate (bf:int64)" r sv)
    | Hmb_scan_one ->
        Some(sprintf "read Q%d %s = word_duplicate (word 1:int64)" r sv)
    | _ when not (hmb_scan_live sc.scan_insts p r) -> None
    | Hmb_scan_ent(e,k) ->
        Some(sprintf "read Q%d %s = hmb_scan_ent tt %d %d" r sv e k)
    | Hmb_scan_mask e ->
        let w = "(word_neg (word (bitval (word_ugt (bf:int64) (word " ^
                string_of_int e ^ ")))):int64)" in
        Some(sprintf "read Q%d %s = word_join %s %s" r sv w w)
    | Hmb_scan_cnt0 ->
        Some(sprintf "read Q%d %s = word_duplicate (word 1:int64)" r sv)
    | Hmb_scan_cnt c ->
        Some(sprintf "read Q%d %s = word %s" r sv
               (Num.string_of_num (hmb_scan_dup_num c))) in
  let regs = sort (<) (map fst st) in
  [sprintf "read %s %s = row" sc.scan_row sv;
   sprintf "read (memory :> bytes(row,6144)) %s = tt" sv] @
  mapfilter (fun r -> match one r with Some x -> x | None -> failwith "")
            regs;;

(* The same as one string, for the templates of the field operations. *)

let hmb_scan_state sc p sv =
  String.concat " /\\\n " (hmb_scan_conjs sc p sv);;

(* ------------------------------------------------------------------------- *)
(* Scan-aware stepping. HMB_SCAN_PENDING_TAC steps every scan instruction    *)
(* at the current PC, keeping the selection in the closed form and the       *)
(* other scan registers canonical; HMB_SCAN_ACCSTEPS_TAC and                 *)
(* HMB_SCAN_STEPS_TAC replace ARM_ACCSTEPS_TAC and ARM_STEPS_TAC, calling    *)
(* it before each step, so a core tactic written with them works unchanged   *)
(* on code with scan instructions interleaved. They take a scan description  *)
(* where the originals take an EXEC. Scan steps name their states v<n>, n    *)
(* the instruction index.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The byte offset of the PC in the current state, and the instruction
   there. *)

let hmb_scan_pc_offset (asl,w) =
  let s = rand w in
  let pcth = snd (find (fun (_,th) ->
    let c = concl th in
    is_eq c && is_read_pc (lhs c) && rand (lhs c) = s) asl) in
  match rand (concl pcth) with
    Comb(Const("word",_),Var("pc",_)) -> 0
  | Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n)) ->
      dest_small_numeral n
  | _ -> failwith "hmb_scan_pc_offset";;

let hmb_scan_next_inst execth (asl,w) =
  match hmb_scan_inst_at execth (hmb_scan_pc_offset (asl,w)) with
    Some i -> i
  | None -> failwith "hmb_scan_next_inst";;

(* The fact giving the 6144 bytes of the row in state s. *)

let hmb_scan_find_row (asl:(string*thm) list) (s:term) =
  let pat = `read (memory :> bytes(p:int64,6144)) s = t:num` in
  let ok th =
    try let i = term_match [] pat (concl th) in
        rand(lhand(instantiate i pat)) = s
    with Failure _ -> false in
  snd (find (fun (_,th) -> ok th) asl);;

(* Whether tm is "read c s = ..." for a register c in the list names. *)

let hmb_scan_is_read_of names tm =
  is_eq tm &&
  (match lhs tm with
     Comb(Comb(Const("read",_),Const(c,_)),Var(_,_)) -> mem c names
   | _ -> false);;

(* Before ldr q_d,[x_row,#96e+16k]: the read of that chunk. *)

let HMB_SCAN_READ_CHUNK_TAC e k : tactic =
  fun (asl,w) ->
    let s = rand w in
    let rowth = hmb_scan_find_row asl s in
    let ptr = lhand(rand(rand(lhand(lhand(concl rowth))))) in
    let bound = mk_binary "<"
      (mk_binary "+" (mk_binary "*" (`6`,mk_small_numeral e),
                      mk_small_numeral k),`384`) in
    let th = MATCH_MP (SPECL [mk_small_numeral e; mk_small_numeral k]
                        (SPECL [ptr; rand(concl rowth); s] HMB_SCAN_ROW_READ))
               (CONJ rowth (EQT_ELIM (NUM_REDUCE_CONV bound))) in
    ASSUME_TAC (CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV NUM_REDUCE_CONV THENC
                                      REWRITE_CONV[WORD_ADD_0])) th) (asl,w);;

(* After that ldr: the chunk read is no longer needed. *)

let hmb_scan_is_entry_read tm =
  is_eq tm &&
  (match lhs tm, rhs tm with
     Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
          Comb(Const("bytes128",_),_))),_),
     Comb(Comb(Comb(Const("hmb_scan_ent",_),_),_),_) -> true
   | _ -> false);;

let HMB_SCAN_DROP_READS_TAC =
  DISCARD_ASSUMPTIONS_TAC (hmb_scan_is_entry_read o concl);;

(* After cmhi: the mask in canonical form. *)

let HMB_SCAN_NORM_MASK_TAC d =
  let qd = "Q" ^ string_of_int d in
  RULE_ASSUM_TAC (fun th ->
    if hmb_scan_is_read_of [qd] (concl th) then
      CONV_RULE (RAND_CONV (REWRITE_CONV[HMB_SCAN_DUP_SUBWORD;
                                         HMB_SCAN_JOIN_SUBWORD])) th
    else th);;

(* After bit v_d: fold v_d into the closed form for one more entry. *)

let HMB_SCAN_FOLD_CONV tm =
  let th = PART_MATCH (lhs o rand) HMB_SCAN_SEL_STEP tm in
  let th' = MP th (EQT_ELIM (NUM_REDUCE_CONV (lhand (concl th)))) in
  CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV NUM_ADD_CONV)) th';;

let HMB_SCAN_FOLD_TAC d =
  let qd = "Q" ^ string_of_int d in
  let is_wor tm = match tm with
      Comb(Comb(Const("word_or",_),_),_) -> true | _ -> false in
  RULE_ASSUM_TAC (fun th ->
    let c = concl th in
    if hmb_scan_is_read_of [qd] c && is_wor (rhs c) then
      (try CONV_RULE (RAND_CONV HMB_SCAN_FOLD_CONV) th with Failure _ ->
        failwith ("HMB_SCAN_FOLD_TAC: cannot fold " ^ string_of_term c))
    else th);;

(* After ldr q_d,[x_row,#16k], d = acc + k: entry 0 loaded directly is the
   closed form hmb_scan_sel tt bf 1 k; bf is read off v_bf. *)

let hmb_scan_find_bf regs (asl:(string*thm) list) s =
  let qbf = "Q" ^ string_of_int regs.scan_bf in
  let c = concl (snd (find (fun (_,th) ->
            hmb_scan_is_read_of [qbf] (concl th) && rand(lhs(concl th)) = s)
            asl)) in
  match rhs c with
    Comb(Const("word_duplicate",_),a) -> a
  | Comb(Comb(Const("word_join",_),a),_) -> a
  | _ -> failwith "hmb_scan_find_bf";;

let HMB_SCAN_DIRECT_TAC regs d : tactic =
  fun (asl,w) ->
    let s = rand w in
    let bf = hmb_scan_find_bf regs asl s in
    let qd = "Q" ^ string_of_int d in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if hmb_scan_is_read_of [qd] c && rand(lhs c) = s then
        match rhs c with
          Comb(Comb(Comb(Const("hmb_scan_ent",_),tt),e),kk) when e = `0` ->
            TRANS th (SPECL [tt; bf; kk] HMB_SCAN_SEL_1)
        | _ -> th
      else th) (asl,w);;

(* One scan instruction. *)

let HMB_SCAN_STEP_TAC sc : tactic =
  fun (asl,w) ->
    let n = hmb_scan_pc_offset (asl,w) in
    let inst = hmb_scan_next_inst sc.scan_exec (asl,w) in
    let sname = "v" ^ string_of_int (n / 4) in
    let f,args = strip_comb inst in
    let opc = fst(dest_const f) in
    let pre,post =
      if opc = "arm_LDR" then
        let off = dest_small_numeral (rand(rand(el 2 args))) in
        let d = hmb_scan_qnum (el 0 args) in
        HMB_SCAN_READ_CHUNK_TAC (off / 96) ((off mod 96) / 16),
        (HMB_SCAN_DROP_READS_TAC THEN
         (if hmb_scan_is_acc sc.scan_regs d
          then HMB_SCAN_DIRECT_TAC sc.scan_regs d else ALL_TAC))
      else if opc = "arm_CMHI_VEC" then
        ALL_TAC, HMB_SCAN_NORM_MASK_TAC (hmb_scan_qnum (el 0 args))
      else if opc = "arm_BIT" then
        ALL_TAC, HMB_SCAN_FOLD_TAC (hmb_scan_qnum (el 0 args))
      else ALL_TAC, ALL_TAC in
    (pre THEN ARM_SINGLE_STEP_TAC sc.scan_exec sname THEN post) (asl,w);;

(* All the scan instructions from the current PC on, up to the next
   instruction that is not one. *)

let rec HMB_SCAN_PENDING_TAC sc : tactic =
  fun (asl,w) ->
    let scan = try hmb_is_scan_inst sc.scan_regs
                     (hmb_scan_next_inst sc.scan_exec (asl,w))
               with Failure _ -> false in
    if scan then
      (HMB_SCAN_STEP_TAC sc THEN HMB_SCAN_PENDING_TAC sc) (asl,w)
    else ALL_TAC (asl,w);;

(* ARM_ACCSTEPS_TAC, ARM_STEPS_TAC, ARM_SINGLE_STEP_TAC and ARM_SIM_TAC,
   stepping the pending scan instructions before each step. *)

let HMB_SCAN_ACCSTEPS_TAC sc anums snums =
  MAP_EVERY (fun n ->
    HMB_SCAN_PENDING_TAC sc THEN
    ARM_XACCSTEP_TAC sc.scan_exec [`SP`] (mem n anums) ("s"^string_of_int n))
   snums;;

let HMB_SCAN_STEPS_TAC sc snums =
  MAP_EVERY (fun n ->
    HMB_SCAN_PENDING_TAC sc THEN
    ARM_SINGLE_STEP_TAC sc.scan_exec ("s"^string_of_int n)) snums;;

let HMB_SCAN_SINGLE_STEP_TAC sc sname =
  HMB_SCAN_PENDING_TAC sc THEN ARM_SINGLE_STEP_TAC sc.scan_exec sname;;

let HMB_SCAN_SIM_TAC sc snums =
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ENSURES_INIT_TAC "s0" THEN
  HMB_SCAN_STEPS_TAC sc snums THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN ASM_REWRITE_TAC[];;

(* For the macro templates: the number of scan instructions before byte
   offset off, and the extent of the macro instance of nmacro (non-scan)
   instructions starting at off as (scan instructions in it, total
   instructions). An instance ends right after its last macro instruction,
   so scan instructions between two instances belong to the second. *)

let hmb_scan_before sc off =
  let rec count p acc =
    if p >= off then acc else
    match hmb_scan_inst_at sc.scan_exec p with
      Some i -> count (p + 4)
                  (if hmb_is_scan_inst sc.scan_regs i then acc + 1 else acc)
    | None -> count (p + 4) acc in
  count 0 0;;

let hmb_scan_instance_extent sc off nmacro =
  let rec walk p nm ns =
    if nm = nmacro then (ns, nm + ns) else
    match hmb_scan_inst_at sc.scan_exec p with
      Some i -> if hmb_is_scan_inst sc.scan_regs i
                then walk (p + 4) nm (ns + 1)
                else walk (p + 4) (nm + 1) ns
    | None -> failwith "hmb_scan_instance_extent: no instruction" in
  walk off 0 0;;

(* A macro instance with the scan state at its ends: template_fn p0 p1
   gives the template for scan positions p0 (start) and p1 (end); prep
   (non-scan) instructions are stepped first, as ARM_MACRO_SIM_ABBREV_TAC
   does. *)

let HMB_SCAN_MACRO_SIM_ABBREV_TAC sc lvs nmacro template_fn core_tac =
  fun prep ilist (asl,w) ->
    let off0 = hmb_scan_pc_offset (asl,w) in
    let off = off0 + 4 * prep in
    let p0 = hmb_scan_before sc off in
    let _ = if hmb_scan_before sc off0 <> p0
            then failwith "HMB_SCAN_MACRO_SIM_ABBREV_TAC: scan in prep"
            else () in
    let nscan,total = hmb_scan_instance_extent sc off nmacro in
    let template = template_fn p0 (p0 + nscan) in
    ARM_MACRO_SIM_ABBREV_TAC sc.scan_exec sc.scan_mc total lvs template
      core_tac prep ilist (asl,w);;

(* For the core tactics of the field operations, and the preparation of an   *)
(* instance's assumptions.                                                   *)

let HMB_SCAN_DESUM_RULE = cache DESUM_RULE
and HMB_SCAN_DECARRY_RULE = cache DECARRY_RULE;;

let HMB_SCAN_CORE_PREP_TAC =
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);;

(* At the end of the scan: v_(acc+k) = hmb_scan_sel tt bf 64 k as
   hmb_sel_entry row (val bf) k in the current state. *)

let HMB_SCAN_SEL_TO_ENTRY_TAC : tactic =
  fun (asl,w) ->
    let s = rand w in
    let rowth = hmb_scan_find_row asl s in
    let row = lhand(rand(rand(lhand(lhand(concl rowth))))) in
    let bfth bf =
      snd(find (fun (_,th) ->
        concl th = mk_binary "<=" (mk_comb(`val:int64->num`,bf),`64`)) asl) in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if is_eq c && is_comb(lhs c) && rand(lhs c) = s then
        match rhs c with
          Comb(Comb(Comb(Comb(Const("hmb_scan_sel",_),tt),bf),e),k)
            when e = `64` ->
             let kth = EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<" (k,`6`))) in
             TRANS th (MP (SPECL [row; tt; s; bf; k] HMB_SCAN_SEL_64_ENTRY)
                          (CONJ rowth (CONJ (bfth bf) kth)))
        | _ -> th
      else th) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The comb digit computation (combdigit7 / combdigit6 in the code).         *)
(* ------------------------------------------------------------------------- *)

(* Bit k of a 64-bit window of u starting at bit p. *)

let HMB_BIT_OF_WINDOW = prove
 (`!u p (x:int64) k.
        val x = (u DIV 2 EXP p) MOD 2 EXP 64 /\ k < 64
        ==> (u DIV 2 EXP (p + k)) MOD 2 = bitval(bit k x)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[BIT_VAL; BITVAL_ODD] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SPEC_TAC(`u DIV 2 EXP p`,`a:num`) THEN GEN_TAC THEN
  REWRITE_TAC[DIV_MOD] THEN
  SUBGOAL_THEN `2 EXP k * 2 = 2 EXP (k + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_ADD; EXP_1]; ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  ASM_SIMP_TAC[ARITH_RULE `k < 64 ==> MIN 64 (k + 1) = k + 1`]);;

(* The bf and mask that the combdigit code computes from the 64-bit window
   x of u, for a block of nt teeth (6 for the top block, 7 for the others). *)

let hmb_cd_terms nt =
  let mask = if nt = 7 then `word 63:int64` else `word 31:int64` in
  let topb = if nt = 7 then `42` else `35` in
  let x = `x:int64` in
  let v = mk_binop `word_and:int64->int64->int64` x `word 34630287489:int64` in
  let orsh v n = mk_binop `word_or:int64->int64->int64` v
                   (mk_binop `word_ushr:int64->num->int64` v
                             (mk_small_numeral n)) in
  let v3 = orsh (orsh (orsh v 6) 12) 24 in
  let m = mk_binop `word_sub:int64->int64->int64`
            (mk_comb(mk_comb(`word_subword:int64->num#num->int64`,x),
                     mk_pair(topb,`1`))) `word 1:int64` in
  let r = mk_binop `word_add:int64->int64->int64`
           (mk_binop `word_and:int64->int64->int64`
             (mk_binop `word_xor:int64->int64->int64` v3 m) mask)
           `word 1:int64` in
  r,m;;

(* The combdigit lemma for the blocks m of nt teeth: from the window of u
   at bit 49 * m + i, the code computes bf = hmb_idx u m i + 1 and the mask
   that is all ones iff hmb_neg u m i. *)

let HMB_COMBDIGIT_PROVE nt =
  let r,m = hmb_cd_terms nt in
  let tb = if nt = 7 then 42 else 35 in
  let ntm = mk_small_numeral nt in
  let w = end_itlist (fun a b -> mk_binop `(+):num->num->num` a b)
    (map (fun t -> let bt = subst [mk_small_numeral(7*t),`k:num`]
                     `bitval(bit k (x:int64))` in
                   if t = 0 then bt else
                   mk_binop `( * ):num->num->num`
                            (mk_small_numeral(1 lsl t)) bt)
         (0--(nt-1))) in
  let h = mk_small_numeral(1 lsl (nt-1))
  and h1 = mk_small_numeral(1 lsl (nt-1) - 1) in
  let top = subst [mk_small_numeral tb,`k:num`] `bit k (x:int64)` in
  let ra = lhand r in
  let tha = BITBLAST_RULE
    (subst [ra,`r:int64`; w,`w:num`; top,`b:bool`; h,`h:num`]
      `b ==> val(r:int64) + h = w`)
  and thb = BITBLAST_RULE
    (subst [ra,`r:int64`; w,`w:num`; top,`b:bool`; h1,`h1:num`]
      `~b ==> val(r:int64) + w = h1`)
  and thc = BITBLAST_RULE
    (subst [m,`m:int64`; top,`b:bool`]
      `m:int64 = if b then word 0 else word 18446744073709551615`)
  and thw = BITBLAST_RULE
    (subst [w,`w:num`; top,`b:bool`; h,`h:num`] `w < h <=> ~b`) in
  let mcond = if nt = 7 then `m < 7` else `m = 7` in
  let mt = if nt = 7 then `m:num` else `7` in
  let goal = list_mk_forall([`u:num`; `m:num`; `i:num`; `x:int64`],
   subst [mcond,`c:bool`; r,`r:int64`; m,`mm:int64`]
   `c /\ val (x:int64) = (u DIV 2 EXP (49 * m + i)) MOD 2 EXP 64
    ==> r:int64 = word(hmb_idx u m i + 1) /\
        mm:int64 =
          if hmb_neg u m i then word 18446744073709551615 else word 0`) in
  prove(goal,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    (if nt = 6 then
       FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
       RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV))
     else ALL_TAC) THEN
    SUBGOAL_THEN (subst [ntm,`n:num`; mt,`m:num`] `hmb_teeth m = n`)
    ASSUME_TAC THENL
     [REWRITE_TAC[hmb_teeth] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (mk_eq(subst [mt,`m:num`] `hmb_window u m i`,w))
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[hmb_window] THEN
      REWRITE_TAC[ARITH_RULE `a + 7 * t + i = (a + i) + 7 * t`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(LAND_CONV EXPAND_NSUM_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC(map (fun k -> MP (SPEC (mk_small_numeral k)
           (MATCH_MP (MESON[HMB_BIT_OF_WINDOW]
             `val (x:int64) = (u DIV 2 EXP p) MOD 2 EXP 64
              ==> !k. k < 64
                      ==> (u DIV 2 EXP (p + k)) MOD 2 = bitval(bit k x)`) th))
           (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool`
              (mk_small_numeral k) `64`))))
          (map (fun t -> 7 * t) (0--(nt-1))))) THEN
      REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; ADD_AC; MULT_AC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[hmb_idx; hmb_neg] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[thw] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
      REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN
      MP_TAC tha THEN MP_TAC thb THEN
      ASM_CASES_TAC top THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC;
      REWRITE_TAC[thc] THEN ASM_CASES_TAC top THEN ASM_REWRITE_TAC[]]);;

let HMB_COMBDIGIT7 = time HMB_COMBDIGIT_PROVE 7;;
let HMB_COMBDIGIT6 = time HMB_COMBDIGIT_PROVE 6;;

(* ------------------------------------------------------------------------- *)
(* The array of (bf,mask) pairs written by the code: pair j < 56 is for      *)
(* block m = 7 - j MOD 8 at position i = 6 - j DIV 8, and pair 56 is the     *)
(* dummy (1,0). Word k of the array is the bf (k even) or the mask (k odd)   *)
(* of pair k DIV 2.                                                          *)
(* ------------------------------------------------------------------------- *)

let hmb_pbf = new_definition
 `hmb_pbf u j:int64 =
    if j = 56 then word 1
    else word(hmb_idx u (7 - j MOD 8) (6 - j DIV 8) + 1)`;;

let hmb_pmask = new_definition
 `hmb_pmask u j:int64 =
    if j = 56 then word 0
    else if hmb_neg u (7 - j MOD 8) (6 - j DIV 8)
    then word 18446744073709551615 else word 0`;;

let hmb_dword = new_definition
 `hmb_dword u k =
    if EVEN k then hmb_pbf u (k DIV 2) else hmb_pmask u (k DIV 2)`;;

let hmb_digits = new_definition
 `hmb_digits u = bignum_of_wordlist (list_of_seq (hmb_dword u) 114)`;;

(* ------------------------------------------------------------------------- *)
(* The digit computation: from u in x3..x9, the 57 (bf,mask) pairs.          *)
(* ------------------------------------------------------------------------- *)

let HMB_EXTR_WINDOW = prove
 (`!u p l (lo:int64) (hi:int64) sh.
        u DIV 2 EXP p = bignum_of_wordlist (CONS lo (CONS hi l)) /\ sh < 64
        ==> val(word_subword (word_join hi lo:int128) (sh,64):int64) =
            (u DIV 2 EXP (p + sh)) MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN; DIMINDEX_64; LE_REFL] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  ONCE_REWRITE_TAC[ARITH_RULE
   `a + b * (c + d * e):num = (a + b * c) + (b * d) * e`] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  SUBGOAL_THEN `2 EXP (64 + 64) = 2 EXP sh * 2 EXP (128 - sh)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  SUBGOAL_THEN `2 EXP (128 - sh) = 2 EXP 64 * 2 EXP (64 - sh)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MULT_ASSOC; MOD_MULT_ADD] THEN
  REWRITE_TAC[ADD_SYM; MULT_SYM]);;

(* The 7 words of u and the facts u DIV 2^(64k) = words k.. of u. *)

let hmb_hs = [`h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`;
              `h4:int64`; `h5:int64`; `h6:int64`];;

let hmb_u_tm = mk_comb(`bignum_of_wordlist`,mk_list(hmb_hs,`:int64`));;

let HMB_U_DIV_THMS =
  let mk_th k =
    let p = mk_small_numeral(64 * k) in
    let tm = mk_eq(mk_binop `DIV` hmb_u_tm (mk_binop `EXP` `2` p),
                   mk_comb(`bignum_of_wordlist`,
                           mk_list(snd(chop_list k hmb_hs),`:int64`))) in
    if k = 0 then prove(tm,REWRITE_TAC[EXP; DIV_1]) else
    let prod = end_itlist (fun a b -> mk_binop `( * ):num->num->num` a b)
                 (replicate `2 EXP 64` k) in
    prove(tm,
      SUBST1_TAC(EQT_ELIM(NUM_REDUCE_CONV
        (mk_eq(mk_binop `EXP` `2` p,prod)))) THEN
      REWRITE_TAC[GSYM DIV_DIV; BIGNUM_OF_WORDLIST_DIV]) in
  map mk_th (0--5);;

(* The theorem for the digit pair j < 56: the two stored terms are bf and
   mask. *)

let HMB_EXP_REDUCE_CONV =
  DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV);;

let hmb_digit_thm j =
  let m = 7 - j mod 8 and i = 6 - j / 8 in
  let p = 49 * m + i in
  let k = p / 64 and sh = p mod 64 in
  let lo = el k hmb_hs and hi = el (k + 1) hmb_hs in
  let dth = el k HMB_U_DIV_THMS in
  let x = subst [hi,`hi:int64`; lo,`lo:int64`; mk_small_numeral sh,`sh:num`]
   `word_subword (word_join (hi:int64) (lo:int64):int128) (sh,64):int64` in
  let eth = MP (SPECL [hmb_u_tm; mk_small_numeral(64 * k);
                       mk_list(snd(chop_list (k + 2) hmb_hs),`:int64`);
                       lo; hi; mk_small_numeral sh] HMB_EXTR_WINDOW)
               (CONJ dth (EQT_ELIM(NUM_REDUCE_CONV
                  (mk_binop `(<):num->num->bool` (mk_small_numeral sh)
                            `64`)))) in
  let eth' =
    CONV_RULE(RAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) eth in
  let cth = SPECL [hmb_u_tm; mk_small_numeral m; mk_small_numeral i; x]
                  (if m = 7 then HMB_COMBDIGIT6 else HMB_COMBDIGIT7) in
  let cth' = CONV_RULE(LAND_CONV HMB_EXP_REDUCE_CONV THENC
                       LAND_CONV(LAND_CONV NUM_REDUCE_CONV) THENC
                       REWRITE_CONV[]) cth in
  MP cth' eth';;

(* The theorem in the list ths with the term as its left side. *)

let HMB_ASSOC_CONV ths =
  let prs = map (fun th -> lhs(concl th),th) ths in
  fun tm -> try assoc tm prs with Failure _ -> failwith "HMB_ASSOC_CONV";;

let hmb_digit_thms = map hmb_digit_thm (0--55);;

(* The recoding, 623 instructions that are the same in all four codes, for
   the main code with EXEC execth. *)

let HMB_DIGITS_PROVE execth = time prove
 (hmb_code_inst execth
  `!pc tables stackpointer (h0:int64) h1 h2 h3 h4 h5 h6.
    nonoverlapping (word pc,hmb_main_size)
                   (word_add stackpointer (word 384),912)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc)
            ((hmb_main_mc:num->num->byte list) pc tables) /\
          read PC s = word(pc + 0x134) /\ read SP s = stackpointer /\
          read X3 s = h0 /\ read X4 s = h1 /\ read X5 s = h2 /\
          read X6 s = h3 /\ read X7 s = h4 /\ read X8 s = h5 /\
          read X9 s = h6)
     (\s. read PC s = word(pc + 0xaf0) /\
          read (memory :> bytes(word_add stackpointer (word 384),912)) s =
          hmb_digits (bignum_of_wordlist [h0;h1;h2;h3;h4;h5;h6]))
     (MAYCHANGE [PC; X0; X10; X11; X12; X13] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add stackpointer (word 384),912)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC execth (1--623) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[hmb_digits] THEN
  CONV_TAC(RAND_CONV(RAND_CONV LIST_OF_SEQ_CONV)) THEN
  SUBST1_TAC(ARITH_RULE `912 = 8 * 114`) THEN
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV(HMB_ASSOC_CONV(map CONJUNCT1 hmb_digit_thms))) THEN
  CONV_TAC(ONCE_DEPTH_CONV(HMB_ASSOC_CONV(map CONJUNCT2 hmb_digit_thms))) THEN
  REWRITE_TAC[hmb_dword] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[hmb_pbf; hmb_pmask] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

(* Reading one pair back from the array. *)

let HMB_DIGITS_READ = prove
 (`!d u s j.
     read (memory :> bytes(d,912)) s = hmb_digits u /\ j < 57
     ==> read (memory :> bytes64 (word_add d (word(16 * j)))) s =
         hmb_pbf u j /\
         read (memory :> bytes64 (word_add d (word(16 * j + 8)))) s =
         hmb_pmask u j`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(ARITH_RULE `912 = 8 * 114`) THEN
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`114`; `d:int64`; `s:armstate`]
    BIGDIGIT_BIGNUM_FROM_MEMORY) THEN
  ASM_REWRITE_TAC[hmb_digits] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `list_of_seq (hmb_dword u) 114`
    BIGDIGIT_BIGNUM_OF_WORDLIST) THEN
  ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN DISCH_TAC THEN
  CONJ_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `2 * j`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `2 * j`);
    FIRST_X_ASSUM(MP_TAC o SPEC `2 * j + 1`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `2 * j + 1`)] THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ; ARITH_RULE `j < 57 ==> 2 * j < 114`;
               ARITH_RULE `j < 57 ==> 2 * j + 1 < 114`] THEN
  REWRITE_TAC[hmb_dword; EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
  REWRITE_TAC[ARITH_RULE `(2 * j) DIV 2 = j /\ (2 * j + 1) DIV 2 = j`] THEN
  REWRITE_TAC[ARITH_RULE `8 * 2 * j = 16 * j /\
                          8 * (2 * j + 1) = 16 * j + 8`] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The scalar preparation: k = n mod n_384, the fold, the parity and u.      *)
(* ------------------------------------------------------------------------- *)

(* Halving, parity and the top word, for the fold. *)

let HMB_SUBWORD1 = REWRITE_RULE[EXP_1; ARITH_RULE `64 - 1 = 63`]
  (MATCH_MP VAL_WORD_SUBWORD_JOIN_64 (ARITH_RULE `1 <= 64`));;

let HMB_HALVE = prove
 (`!a0 a1 a2 a3 a4 a5:int64.
        bignum_of_wordlist
         [word_subword (word_join a1 a0:int128) (1,64);
          word_subword (word_join a2 a1:int128) (1,64);
          word_subword (word_join a3 a2:int128) (1,64);
          word_subword (word_join a4 a3:int128) (1,64);
          word_subword (word_join a5 a4:int128) (1,64);
          word_ushr a5 1] =
        bignum_of_wordlist [a0;a1;a2;a3;a4;a5] DIV 2`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `val(a0:int64) MOD 2` THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_USHR; HMB_SUBWORD1; EXP_1] THEN
  CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  (let avs = map (fun i -> mk_var("a" ^ string_of_int i,`:int64`)) (0--5) in
   MAP_EVERY (fun t -> MP_TAC(SPECL [mk_comb(`val:int64->num`,t); `2`]
                                    (CONJUNCT1 DIVISION_SIMP))) avs THEN
   MAP_EVERY (fun t ->
      let vt = mk_comb(`val:int64->num`,t) and n = name_of t in
      SPEC_TAC(mk_binop `MOD` vt `2`,mk_var("r" ^ n,`:num`)) THEN
      SPEC_TAC(mk_binop `DIV` vt `2`,mk_var("q" ^ n,`:num`))) avs THEN
   MAP_EVERY (fun t ->
      SPEC_TAC(mk_comb(`val:int64->num`,t),
               mk_var("b" ^ String.sub (name_of t) 1 1,`:num`))) avs) THEN
  ARITH_TAC);;

let HMB_EVEN_BIT = prove
 (`!a:int64.
     word_xor (word_and a (word 1)) (word 1):int64 =
     word(bitval(~bit 0 a))`,
  GEN_TAC THEN REWRITE_TAC[WORD_AND_1_BITVAL] THEN
  BOOL_CASES_TAC `bit 0 (a:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let HMB_BIGNUM_TOP1 = prove
 (`!a0 a1 a2 a3 a4 a5:int64.
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5;word 1] =
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5] + 2 EXP 384`,
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_1] THEN ARITH_TAC);;

let HMB_EVEN_BIGNUM = prove
 (`!(a:int64) l. EVEN(bignum_of_wordlist (CONS a l)) <=> ~bit 0 a`,
  REWRITE_TAC[bignum_of_wordlist; BIT_LSB; GSYM NOT_EVEN; EVEN_ADD; EVEN_MULT;
              EVEN_EXP; ARITH_EVEN; ARITH_EQ]);;

(* Part B, for the main code with EXEC execth: from k = n mod n_384 in
   X3..X8 to kf DIV 2, the parity and the fold flag. *)

let HMB_PREP_B_PROVE execth = prove
 (hmb_code_inst execth
  `!res n pc tables.
     ensures arm
      (\s. aligned_bytes_loaded s (word pc)
             ((hmb_main_mc:num->num->byte list) pc tables) /\
           read PC s = word(pc + 0x8c) /\
           read X21 s = res /\
           bignum_of_wordlist [read X3 s; read X4 s; read X5 s; read X6 s;
                               read X7 s; read X8 s] = n MOD n_384 /\
           read X15 s = word 0xecec196accc52973 /\
           read X16 s = word 0x581a0db248b0a77a /\
           read X17 s = word 0xc7634d81f4372ddf)
      (\s. read PC s = word(pc + 0x134) /\
           read X21 s = res /\
           bignum_of_wordlist [read X3 s; read X4 s; read X5 s; read X6 s;
                               read X7 s; read X8 s] = hmb_kf n DIV 2 /\
           read X9 s = word 1 /\
           read X24 s = word(bitval(hmb_even n)) /\
           read X25 s = word(bitval(hmb_fold n)))
      (MAYCHANGE [PC; X0; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                  X13; X14; X15; X16; X17; X24; X25] ,,
       MAYCHANGE SOME_FLAGS)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),r)))
   [("k0",`read X3 s0`); ("k1",`read X4 s0`); ("k2",`read X5 s0`);
    ("k3",`read X6 s0`); ("k4",`read X7 s0`); ("k5",`read X8 s0`)] THEN
  ABBREV_TAC `k = n MOD n_384` THEN
  SUBGOAL_THEN `k < n_384` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[MOD_LT_EQ; n_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC execth
   [2;3;4;5;6;7;21;22;23;24;25;26] (1--42) THEN
  SUBGOAL_THEN `carry_s26 <=> (n_384 - 1) DIV 2 < k` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    UNDISCH_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5] = k`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[HMB_N384_HALF; bignum_of_wordlist;
                GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `carry_s7 <=> n_384 < k` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    UNDISCH_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5] = k`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n_384 < k)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; BITVAL_CLAUSES])) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s2; sum_s3; sum_s4; sum_s5; sum_s6; sum_s7] =
    n_384 - k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
    UNDISCH_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5] = k`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[hmb_kf; hmb_even; hmb_fold] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(n_384 - 1) DIV 2 < k` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; HMB_HALVE; HMB_EVEN_BIT] THENL
   [UNDISCH_THEN
     `bignum_of_wordlist [sum_s2; sum_s3; sum_s4; sum_s5; sum_s6; sum_s7] =
      n_384 - k` (SUBST1_TAC o SYM);
    UNDISCH_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5] = k`
     (SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[HMB_EVEN_BIGNUM]);;

(* Part A, for the main code with EXEC execth: k = n mod n_384 in X3..X8. *)

let HMB_PREP_A_PROVE execth = prove
 (hmb_code_inst execth
  `!res scalar n pc tables.
     ensures arm
      (\s. aligned_bytes_loaded s (word pc)
             ((hmb_main_mc:num->num->byte list) pc tables) /\
           read PC s = word(pc + 0x1c) /\
           C_ARGUMENTS [res; scalar] s /\
           bignum_from_memory (scalar,6) s = n)
      (\s. read PC s = word(pc + 0x8c) /\
           read X21 s = res /\
           bignum_of_wordlist [read X3 s; read X4 s; read X5 s; read X6 s;
                               read X7 s; read X8 s] = n MOD n_384 /\
           read X15 s = word 0xecec196accc52973 /\
           read X16 s = word 0x581a0db248b0a77a /\
           read X17 s = word 0xc7634d81f4372ddf)
      (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                  X14; X15; X16; X17; X21] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `pc:num`; `tables:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  BIGNUM_TERMRANGE_TAC `6` `n:num` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 6)) s0` THEN
  ARM_ACCSTEPS_TAC execth (17--22) (1--28) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [REAL_BITVAL_NOT; ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN `carry_s22 <=> n_384 <= n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    EXPAND_TAC "n" THEN REWRITE_TAC[n_384; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[NOT_LE] THEN DISCARD_STATE_TAC "s28" THEN
  MP_TAC(SPEC `n:num` HMB_MOD_REDUCE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `384 = 64 * 6`]; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `n < n_384` THEN ASM_REWRITE_TAC[] THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[bignum_of_wordlist; n_384; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two constant-time scan loops for the first two lookups: entry e is    *)
(* taken iff bf > e, so the last one taken is entry bf - 1.                  *)
(* ------------------------------------------------------------------------- *)

let HMB_DUP0 = prove
 (`word_duplicate (word 0:int64):int128 = word 0`, CONV_TAC WORD_BLAST);;

let HMB_DUP_JOIN = prove
 (`!x:int64. (word_duplicate x:int128) = word_join x x`, CONV_TAC WORD_BLAST);;

let HMB_DUP1 = prove
 (`word_duplicate (word 1:int64):int128 = word 18446744073709551617`,
  REWRITE_TAC[HMB_DUP_JOIN] THEN CONV_TAC WORD_REDUCE_CONV);;

(* The invariant of a scan loop of k iterations, with the scan registers
   regs. *)

let hmb_sel_inv regs k =
  hmb_scanregs_inst regs (subst [mk_small_numeral k,`k:num`]
  `\i s.
   read X0 s = word_add tab (word(96 * i)) /\
   read X3 s = word(k - i) /\
   read q_cnt s = word_duplicate (word i:int64):int128 /\
   read q_bf s = word_duplicate (bf:int64):int128 /\
   read q_one s = word_duplicate (word 1:int64):int128 /\
   read q_acc0 s = (if MIN (val bf) i = 0 then word 0
                    else hmb_sel_entry tab (MIN (val bf) i) 0 s) /\
   read q_acc1 s = (if MIN (val bf) i = 0 then word 0
                    else hmb_sel_entry tab (MIN (val bf) i) 1 s) /\
   read q_acc2 s = (if MIN (val bf) i = 0 then word 0
                    else hmb_sel_entry tab (MIN (val bf) i) 2 s) /\
   read q_acc3 s = (if MIN (val bf) i = 0 then word 0
                    else hmb_sel_entry tab (MIN (val bf) i) 3 s) /\
   read q_acc4 s = (if MIN (val bf) i = 0 then word 0
                    else hmb_sel_entry tab (MIN (val bf) i) 4 s) /\
   read q_acc5 s = (if MIN (val bf) i = 0 then word 0
                    else hmb_sel_entry tab (MIN (val bf) i) 5 s) /\
   (0 < i ==> (read ZF s <=> i = k))`);;

(* The statement of the scan loop at byte offset off of the main code
   (EXEC execth), which selects entry bf - 1 of the k entries at tab, or
   zero if bf = 0. *)

let hmb_sel_goal regs execth off k =
  hmb_code_inst execth (hmb_scanregs_inst regs
  (subst [mk_small_numeral off,`off:num`;
          mk_small_numeral (off + 0x38),`fin:num`; mk_small_numeral k,`k:num`]
  `!pc tables tab bf.
     val bf <= k
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 ((hmb_main_mc:num->num->byte list) pc tables) /\
               read PC s = word(pc + off) /\
               read X0 s = tab /\ read X3 s = word k /\
               read q_cnt s = word 0:int128 /\
               read q_bf s = word_duplicate (bf:int64):int128 /\
               read q_one s = word_duplicate (word 1:int64):int128 /\
               read q_acc0 s = word 0 /\ read q_acc1 s = word 0 /\
               read q_acc2 s = word 0 /\ read q_acc3 s = word 0 /\
               read q_acc4 s = word 0 /\ read q_acc5 s = word 0)
          (\s. read PC s = word(pc + fin) /\
               read q_acc0 s = (if val bf = 0 then word 0
                                else hmb_sel_entry tab (val bf) 0 s) /\
               read q_acc1 s = (if val bf = 0 then word 0
                                else hmb_sel_entry tab (val bf) 1 s) /\
               read q_acc2 s = (if val bf = 0 then word 0
                                else hmb_sel_entry tab (val bf) 2 s) /\
               read q_acc3 s = (if val bf = 0 then word 0
                                else hmb_sel_entry tab (val bf) 3 s) /\
               read q_acc4 s = (if val bf = 0 then word 0
                                else hmb_sel_entry tab (val bf) 4 s) /\
               read q_acc5 s = (if val bf = 0 then word 0
                                else hmb_sel_entry tab (val bf) 5 s))
          (MAYCHANGE [PC; X0; X3] ,, q_change ,,
           MAYCHANGE [NF; ZF; CF; VF] ,, MAYCHANGE [events])`));;

(* Abbreviate the six 128-bit reads of entry i in state s0. *)

let HMB_SEL_ABBREV_TAC prefix =
  MAP_EVERY (fun c ->
    let v = mk_var(prefix ^ string_of_int c, `:int128`) in
    let rhs =
      if c = 0 then
        `read (memory :> bytes128 (word_add tab (word (96 * i)):int64)) s0`
      else subst [mk_small_numeral(16 * c),`ofs:num`]
        `read (memory :> bytes128
                (word_add tab (word (96 * i + ofs)):int64)) s0` in
    ABBREV_TAC (mk_eq(v,rhs))) (0--5);;

(* Abbreviate the six 128-bit reads at word_add tab (word (base + 16 * c))
   in state s0 (the form used in the invariant). *)

let HMB_SEL_PREV_ABBREV_TAC prefix base =
  MAP_EVERY (fun c ->
    let v = mk_var(prefix ^ string_of_int c, `:int128`) in
    let rhs = subst [base,`b:num`; mk_small_numeral c,`c:num`]
     `read (memory :> bytes128 (word_add tab (word (b + 16 * c)):int64)) s0` in
    ABBREV_TAC (mk_eq(v,rhs))) (0--5);;

(* One register of the loop body: entry i is taken iff i < val bf. *)

let HMB_MASK_TAC =
  REWRITE_TAC[HMB_DUP_JOIN; HMB_SCAN_JOIN_SUBWORD] THEN
  REWRITE_TAC[HMB_SCAN_BIT_MASK];;

let HMB_SEL_CASE_TAC =
  ASM_CASES_TAC `i < val(bf:int64)` THENL
   [SUBGOAL_THEN `MIN (val(bf:int64)) (i + 1) = i + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN HMB_MASK_TAC THEN ASM_REWRITE_TAC[WORD_UGT; GT];
    SUBGOAL_THEN `MIN (val(bf:int64)) (i + 1) = MIN (val bf) i`
     SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN HMB_MASK_TAC THEN ASM_REWRITE_TAC[WORD_UGT; GT]];;

(* The scan loop lemma, with the parameters of hmb_sel_goal. *)

let HMB_SEL_PROVE regs execth off k =
  let kt = mk_small_numeral k in
  let pc1 = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)
  and pc2 =
    mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral (off+0x34)) in
  time prove
  (hmb_sel_goal regs execth off k,
   REPEAT STRIP_TAC THEN
   ENSURES_WHILE_UP_TAC kt pc1 pc2 (hmb_sel_inv regs k) THEN
   REPEAT CONJ_TAC THENL
    [ARITH_TAC;

     ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
     ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; LT_REFL;
                 ARITH_RULE `MIN m 0 = 0`; HMB_DUP0];

     X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[hmb_sel_entry] THEN
     ENSURES_INIT_TAC "s0" THEN HMB_SEL_ABBREV_TAC "t" THEN
     HMB_SEL_PREV_ABBREV_TAC "m" `96 * (MIN (val(bf:int64)) i - 1)` THEN
     ARM_STEPS_TAC execth (1--13) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN (subst [kt,`k:num`]
       `word_sub (word (k - i)) (word 1):int64 = word(k - (i + 1))`)
      SUBST1_TAC THENL
      [REWRITE_TAC[ARITH_RULE `k - (i + 1) = (k - i) - 1`] THEN
       GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
       ASM_SIMP_TAC[ARITH_RULE `i < k ==> 1 <= k - i`];
       REWRITE_TAC[]] THEN
     SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
      [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
       UNDISCH_TAC (subst [kt,`k:num`] `i < k`) THEN ARITH_TAC; ALL_TAC] THEN
     REPEAT CONJ_TAC THENL
      [CONV_TAC WORD_RULE;
       REWRITE_TAC[HMB_DUP_JOIN; HMB_SCAN_JOIN_SUBWORD; WORD_ADD];
       HMB_SEL_CASE_TAC; HMB_SEL_CASE_TAC; HMB_SEL_CASE_TAC;
       HMB_SEL_CASE_TAC; HMB_SEL_CASE_TAC; HMB_SEL_CASE_TAC;
       SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64;
                ARITH_RULE (subst [kt,`k:num`] `k - (i + 1) < 2 EXP 64`)] THEN
       UNDISCH_TAC (subst [kt,`k:num`] `i < k`) THEN ARITH_TAC];

     X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[hmb_sel_entry] THEN
     SUBGOAL_THEN (subst [kt,`k:num`] `~(i:num = k)`) ASSUME_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
     ASM_REWRITE_TAC[] THEN
     ENSURES_INIT_TAC "s0" THEN
     HMB_SEL_PREV_ABBREV_TAC "m" `96 * (MIN (val(bf:int64)) i - 1)` THEN
     ARM_STEPS_TAC execth (1--1) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

     REWRITE_TAC[hmb_sel_entry] THEN
     SUBGOAL_THEN (subst [kt,`k:num`] `MIN (val(bf:int64)) k = val bf`)
      SUBST1_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
     CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
     ENSURES_INIT_TAC "s0" THEN
     HMB_SEL_PREV_ABBREV_TAC "m" `96 * (val(bf:int64) - 1)` THEN
     ARM_STEPS_TAC execth (1--1) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The storeentry blocks: store the selected entry in v_acc, ..., v_(acc+5)  *)
(* to the stack, negating y (p_384 - y) if the mask is all ones.             *)
(* ------------------------------------------------------------------------- *)

(* The term stackpointer + ofs. *)

let hmb_stack_addr ofs =
  if ofs = 0 then `stackpointer:int64`
  else mk_comb(mk_comb(`word_add:int64->int64->int64`,`stackpointer:int64`),
               mk_comb(`word:num->int64`,mk_small_numeral ofs));;

(* The statement of the storeentry block at byte offset off of the main
   code (EXEC execth): it stores the entry in the scan registers regs to
   stackpointer + pofs, y negated iff the register flag is all ones. *)

let hmb_storeentry_goal regs execth off pofs flag =
  let pt = hmb_stack_addr pofs and pt48 = hmb_stack_addr (pofs + 48) in
  list_mk_forall
   ([`pc:num`; `tables:num`; `stackpointer:int64`; `row:int64`; `idx:num`;
     `x:num`; `y:num`; `b:bool`],
  hmb_code_inst execth (hmb_scanregs_inst regs
  (subst [mk_small_numeral off,`off:num`;
          mk_small_numeral (off + 0x68),`fin:num`;
          pt,`pt:int64`; pt48,`pt48:int64`;
          flag,`FLAGREG:(armstate,int64)component`]
  `aligned 16 stackpointer /\
   nonoverlapping (word pc,hmb_main_size) (pt:int64,96) /\ y < p_384
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 ((hmb_main_mc:num->num->byte list) pc tables) /\
               read PC s = word(pc + off) /\ read SP s = stackpointer /\
               read q_acc0 s = hmb_sel_entry row (idx + 1) 0 s /\
               read q_acc1 s = hmb_sel_entry row (idx + 1) 1 s /\
               read q_acc2 s = hmb_sel_entry row (idx + 1) 2 s /\
               read q_acc3 s = hmb_sel_entry row (idx + 1) 3 s /\
               read q_acc4 s = hmb_sel_entry row (idx + 1) 4 s /\
               read q_acc5 s = hmb_sel_entry row (idx + 1) 5 s /\
               bignum_from_memory (word_add row (word(96 * idx)),6) s = x /\
               bignum_from_memory (word_add row (word(96 * idx + 48)),6) s =
               y /\
               read FLAGREG s =
               (if b then word 18446744073709551615 else word 0:int64))
          (\s. read PC s = word(pc + fin) /\
               bignum_from_memory (pt,6) s = x /\
               bignum_from_memory (pt48,6) s = (if b then p_384 - y else y))
          (MAYCHANGE [PC; X0; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(pt,96)])`)));;

(* Apply rule to the assumptions about Q registers. *)

let hmb_is_qread tm =
  is_eq tm &&
  (match lhs tm with
     Comb(Comb(Const("read",_),Const(c,_)),_) ->
       String.length c >= 2 && c.[0] = 'Q'
   | _ -> false);;

let HMB_QRULE_TAC rule =
  RULE_ASSUM_TAC(fun th -> if hmb_is_qread(concl th) then rule th else th);;

(* The storeentry lemma, with the parameters of hmb_storeentry_goal. *)

let HMB_STOREENTRY_PROVE regs execth off pofs flag =
  time prove(hmb_storeentry_goal regs execth off pofs flag,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[SOME_FLAGS; hmb_sel_entry; ADD_SUB;
                BIGNUM_FROM_MEMORY_BYTES] THEN
    BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
    (ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `ent = word_add row (word(96 * idx)):int64` THEN
    SUBGOAL_THEN
     `!c. word_add row (word (96 * idx + 16 * c)):int64 =
          word_add ent (word (16 * c))`
    (fun th -> HMB_QRULE_TAC(REWRITE_RULE[th])) THENL
     [GEN_TAC THEN EXPAND_TAC "ent" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    SUBGOAL_THEN
     `word_add row (word (96 * idx + 48)):int64 = word_add ent (word 48)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [EXPAND_TAC "ent" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    HMB_QRULE_TAC(REWRITE_RULE[WORD_ADD_0] o
                  CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
    HMB_QRULE_TAC
     (REWRITE_RULE[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)]) THEN
    HMB_QRULE_TAC
     (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes(ent,8 * 6)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "y_"
     `read (memory :> bytes(word_add ent (word 48),8 * 6)) s0` THEN
    ARM_STEPS_TAC execth (1--3) THEN
    MEMORY_SPLIT_TAC 1 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HMB_SCAN_JOIN_SUBWORD]) THEN
    ARM_ACCSTEPS_TAC execth [8;10;12;14;15;16] (4--26) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    TRY(MATCH_MP_TAC CONG_IMP_EQ THEN
        EXISTS_TAC `2 EXP 384` THEN
        CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
        CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
        REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
        REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
        REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
        EXPAND_TAC "y" THEN
        REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
        ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC)));;

(* A storeentry lemma in the form used after a mixed addition with scan,
   whose Q facts have hmb_sel_entry unfolded and (idx + 1) - 1 simplified. *)

let HMB_STOREENTRY_RULE =
  CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) o
  REWRITE_RULE[hmb_sel_entry; ADD_SUB];;

(* ------------------------------------------------------------------------- *)
(* The table lemma: the entries of the precomputed table represent the       *)
(* multiples of G given by hmb_entry, and the last one -G.                   *)
(* ------------------------------------------------------------------------- *)

(* Rewriting with the 5772 read facts by REWRITE_TAC is slow, so the reads
   are resolved by a hash table keyed on the read term. *)

let hmb_read_tbl : (string, thm) Hashtbl.t = Hashtbl.create 10000;;

let hmb_is_read64 tm =
  match tm with
    Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                   Comb(Const("bytes64",_),_))),_) -> true
  | _ -> false;;

let HMB_READ_CONV tm =
  if hmb_is_read64 tm then
    try Hashtbl.find hmb_read_tbl (string_of_term tm)
    with Not_found -> failwith "HMB_READ_CONV: not found"
  else failwith "HMB_READ_CONV";;

let HMB_FILL_READ_TABLE_TAC (asl,w) =
  Hashtbl.clear hmb_read_tbl;
  List.iter
   (fun c -> Hashtbl.replace hmb_read_tbl (string_of_term(lhs(concl c))) c)
   (CONJUNCTS(snd(hd asl)));
  ALL_TAC (asl,w);;

(* The proof of the table lemma, stated for the address wpc and state s as
   in the four proofs, from the bytes_loaded form of the table data, the
   definition of the data and the represents theorems of the entries. *)

let HMB_TABLE_TAC bytes_th data_def entry_thms =
  REWRITE_TAC[GSYM bytes_th; data_def] THEN
  SUBST1_TAC(WORD_RULE `wpc:int64 = word(val wpc + 0)`) THEN
  SPEC_TAC(`val(wpc:int64)`,`pc:num`) THEN GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  HMB_FILL_READ_TABLE_TAC THEN
  CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(RAND_CONV(LAND_CONV(BINDER_CONV(RAND_CONV EXPAND_CASES_CONV)))) THEN
  CONV_TAC(RAND_CONV(LAND_CONV EXPAND_CASES_CONV)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV HMB_READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC entry_thms;;

(* ------------------------------------------------------------------------- *)
(* The (bf,mask) pairs at the indices used by the loops.                     *)
(* ------------------------------------------------------------------------- *)

(* Pair 8 * (6 - i) + (7 - m) is for block m at position i; the others are
   its forms in the inner loop, for the top row and for row 6. *)

let HMB_PAIR_GEN = prove
 (`!u i m. i < 7 /\ m < 8
           ==> hmb_pbf u (8 * (6 - i) + (7 - m)) = word(hmb_idx u m i + 1) /\
               hmb_pmask u (8 * (6 - i) + (7 - m)) =
               (if hmb_neg u m i then word 18446744073709551615 else word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hmb_pbf; hmb_pmask] THEN
  SUBGOAL_THEN `~(8 * (6 - i) + (7 - m) = 56)`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(8 * (6 - i) + (7 - m)) MOD 8 = 7 - m /\
                (8 * (6 - i) + (7 - m)) DIV 8 = 6 - i`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `6 - i`;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `7 - m`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `7 - (7 - m) = m /\ 6 - (6 - i) = i`
   (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;

let HMB_PAIR_INNER = prove
 (`!u i t. i < 7 /\ t < 6
           ==> hmb_pbf u (8 * (6 - i) + 2 + t) =
               word(hmb_idx u (5 - t) i + 1) /\
               hmb_pmask u (8 * (6 - i) + 2 + t) =
               (if hmb_neg u (5 - t) i
                then word 18446744073709551615 else word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `5 - t`] HMB_PAIR_GEN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `8 * (6 - i) + (7 - (5 - t)) = 8 * (6 - i) + 2 + t`
   (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;

let HMB_PAIR_TOP = prove
 (`!u j. j < 6
         ==> hmb_pbf u (8 * (j + 1)) = word(hmb_idx u 7 (5 - j) + 1) /\
             hmb_pmask u (8 * (j + 1)) =
             (if hmb_neg u 7 (5 - j)
              then word 18446744073709551615 else word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `5 - j`; `7`] HMB_PAIR_GEN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `8 * (6 - (5 - j)) + (7 - 7) = 8 * (j + 1)`
   (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;

let HMB_PAIR_ROW6 = prove
 (`!u j. j < 6
         ==> hmb_pbf u (8 * (j + 1) + 1) = word(hmb_idx u 6 (5 - j) + 1) /\
             hmb_pmask u (8 * (j + 1) + 1) =
             (if hmb_neg u 6 (5 - j)
              then word 18446744073709551615 else word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `5 - j`; `6`] HMB_PAIR_GEN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `8 * (6 - (5 - j)) + (7 - 6) = 8 * (j + 1) + 1`
   (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;

(* Bounds on the entry indices (32 entries in the top row, 64 in the
   others) and the value of a bf word. *)

let HMB_IDX_BOUND_ROW = prove
 (`!u m i. hmb_idx u m i < (if m = 7 then 32 else 64)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] HMB_IDX_BOUND) THEN
  REWRITE_TAC[hmb_teeth] THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let HMB_IDX_LT_32 = prove
 (`!u i. hmb_idx u 7 i < 32`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`u:num`; `7`; `i:num`] HMB_IDX_BOUND_ROW) THEN REWRITE_TAC[]);;

let HMB_IDX_LT_64 = prove
 (`!u m i. hmb_idx u m i < 64`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] HMB_IDX_BOUND_ROW) THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let HMB_VAL_BF = prove
 (`!u m i. val(word(hmb_idx u m i + 1):int64) = hmb_idx u m i + 1 /\
           1 <= val(word(hmb_idx u m i + 1):int64) /\
           val(word(hmb_idx u m i + 1):int64) <= 64`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] HMB_IDX_BOUND_ROW) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word(hmb_idx u m i + 1):int64) = hmb_idx u m i + 1`
   SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ARITH_TAC);;

(* The digit pair reads in the address form of the ldp at the digit pointer
   word_add sp (word(d + 16 * j)), the array being at sp + d. *)

let HMB_DIGITS_READ_OFFSET = prove
 (`!d sp u s j.
      read (memory :> bytes(word_add sp (word d),912)) s = hmb_digits u /\
      j < 57
      ==> read (memory :> bytes64 (word_add sp (word(d + 16 * j)))) s =
          hmb_pbf u j /\
          read (memory :> bytes64 (word_add sp (word((d + 16 * j) + 8)))) s =
          hmb_pmask u j`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HMB_DIGITS_READ) THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add sp (word d)) (word(16 * j)):int64 =
    word_add sp (word(d + 16 * j))`;
   WORD_RULE
   `word_add (word_add sp (word d)) (word(16 * j + 8)):int64 =
    word_add sp (word((d + 16 * j) + 8))`]);;

(* The range of each bf, and the first two pairs (for the scan loops). *)

let HMB_PBF_RANGE = prove
 (`!u j. 1 <= val(hmb_pbf u j) /\ val(hmb_pbf u j) <= 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hmb_pbf] THEN COND_CASES_TAC THEN
  REWRITE_TAC[HMB_VAL_BF; VAL_WORD_1] THEN CONV_TAC NUM_REDUCE_CONV);;

let HMB_PAIR0 = prove
 (`!u. hmb_pbf u 0 = word(hmb_idx u 7 6 + 1) /\
       hmb_pmask u 0 =
       (if hmb_neg u 7 6 then word 18446744073709551615 else word 0)`,
  GEN_TAC THEN MP_TAC(SPECL [`u:num`; `6`; `7`] HMB_PAIR_GEN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HMB_PAIR1 = prove
 (`!u. hmb_pbf u 1 = word(hmb_idx u 6 6 + 1) /\
       hmb_pmask u 1 =
       (if hmb_neg u 6 6 then word 18446744073709551615 else word 0)`,
  GEN_TAC THEN MP_TAC(SPECL [`u:num`; `6`; `6`] HMB_PAIR_GEN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the main loops.                                               *)
(* ------------------------------------------------------------------------- *)

let HMB_SEL_OFFSETS = ARITH_RULE
  `16 * 0 = 0 /\ 16 * 1 = 16 /\ 16 * 2 = 32 /\ 16 * 3 = 48 /\
   16 * 4 = 64 /\ 16 * 5 = 80`;;

(* Abbreviate the 384-bit stack values at the offsets ofs of the list of
   (name,ofs) in state sname. *)

let HMB_ABBREV_STACK_TAC sname vofs =
  let sv = mk_var(sname,`:armstate`) in
  MAP_EVERY (fun (v,ofs) ->
    ABBREV_TAC (mk_eq(mk_var(v,`:num`),
      subst [mk_small_numeral ofs,`ofs:num`; sv,`s:armstate`]
       `read (memory :> bytes(word_add stackpointer (word ofs),8 * 6)) s`)))
   vofs;;

(* Given the mixadd_scan result assumption, prove the represents goal for
   group_zpow G (hmb_acc u i m) from p1 = group_zpow G (hmb_acc u i (m + 1))
   (in the form a1) and p2 = group_zpow G (hmb_comb u m i). The arithmetic
   facts needed to put the lemma instances in the right form are given. *)

let hmb_is_mixadd_result th =
  is_forall(concl th) &&
  can (find_term (fun t -> is_const t && fst(dest_const t) = "group_mul"))
      (concl th);;

let HMB_MIXADD_RESULT_TAC p1 p2 nodbl accstep arith =
  FIRST_X_ASSUM(MP_TAC o SPECL [p1; p2] o check hmb_is_mixadd_result) THEN
  MP_TAC nodbl THEN MP_TAC accstep THEN
  REWRITE_TAC arith THEN ASM_REWRITE_TAC[ADD_CLAUSES; ARITH] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

(* Rewrite only the assumptions that mention the given state. *)

let HMB_STATE_ASM_REWRITE_TAC sname ths =
  let sv = mk_var(sname,`:armstate`) in
  RULE_ASSUM_TAC(fun th -> if free_in sv (concl th) then REWRITE_RULE ths th
                           else th);;

(* word_add (word_add x (word a)) (word b) = word_add x (word c), a + b = c. *)

let HMB_PTR_EQ_TAC =
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;;

(* A storeentry block of a main proof, whose variables are pc, tables and
   stackpointer. At state sname the entry hmb_idx u m i of a table row is
   in v_acc, ..., v_(acc+5) and the storeentry lemma th stores it, negated
   if hmb_neg u m i, to the frame at stackpointer + frame, stepping to the
   next state. Its coordinates are abbreviated as xe and ye (primed if
   these are taken), with the represents2 fact (r2def defines the
   predicate) from the table lemma tabth: row is None for the top row
   (m = 7) and Some r for the row at tables + 3072 + 6144 * r (m = 6 - r). *)

let HMB_STORE_ENTRY_TAC execth tabth r2def frame th sname u (m,i) row =
  let sv = mk_var(sname,`:armstate`) in
  let next = "s" ^ string_of_int
    (int_of_string(String.sub sname 1 (String.length sname - 1)) + 1) in
  let idx = list_mk_comb(`hmb_idx`,[u; m; i])
  and neg = list_mk_comb(`hmb_neg`,[u; m; i]) in
  let arith_tac = ARITH_TAC ORELSE ASM_ARITH_TAC in
  let rowptr,select_tac =
    match row with
      None ->
        `word tables:int64`,
        DISCH_THEN(MP_TAC o SPEC idx o CONJUNCT1) THEN
        ANTS_TAC THENL [REWRITE_TAC[HMB_IDX_LT_32]; ALL_TAC]
    | Some r ->
        let oth = NUM_REDUCE_CONV
          (mk_binary "+" (`3072`,mk_binary "*" (`6144`,r))) in
        mk_comb(`word_add (word tables):int64->int64`,
                mk_comb(`word:num->int64`,rand(concl oth))),
        DISCH_THEN(MP_TAC o SPEC r o CONJUNCT1 o CONJUNCT2) THEN
        ANTS_TAC THENL [arith_tac; ALL_TAC] THEN
        SUBGOAL_THEN (mk_eq(mk_binary "-" (`6`,r),m)) SUBST1_TAC THENL
         [arith_tac; ALL_TAC] THEN
        SUBST1_TAC oth THEN
        DISCH_THEN(MP_TAC o SPEC idx) THEN
        ANTS_TAC THENL [REWRITE_TAC[HMB_IDX_LT_64]; ALL_TAC] in
  let abbrev_tac (asl,w as gl) =
    let x,y = dest_pair(rand(concl(snd(hd asl)))) in
    let avoid = itlist (union o frees o concl o snd) asl (frees w) in
    let xv = variant avoid `xe:num` in
    let yv = variant (xv::avoid) `ye:num` in
    (ABBREV_TAC(mk_eq(xv,x)) THEN ABBREV_TAC(mk_eq(yv,y)) THEN
     MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
             (REWRITE_RULE[SOME_FLAGS]
               (SPECL [`pc:num`; `tables:num`; hmb_stack_addr frame;
                       rowptr; idx; xv; yv; neg] th)))) gl in
  FIRST_ASSUM(MP_TAC o MATCH_MP tabth o check (free_in sv o concl)) THEN
  select_tac THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  DISCH_TAC THEN abbrev_tac THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
      FIRST_X_ASSUM(MP_TAC o check (free_in `hmb_entry` o concl)) THEN
      SIMP_TAC[r2def]];
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC execth next;;

(* The back edge of the outer loop. *)

let HMB_MAIN_BACK_TAC execth =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[hmb_sel_entry] THEN
  SUBGOAL_THEN `~(j = 6)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC execth (1--1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* A point in memory as its three coordinates. *)

let HMB_TRIPLE_BYTES = prove
 (`!a s. bignum_triple_from_memory (a,6) s =
         (read (memory :> bytes(a,8 * 6)) s,
          read (memory :> bytes(word_add a (word 48),8 * 6)) s,
          read (memory :> bytes(word_add a (word 96),8 * 6)) s)`,
  REWRITE_TAC[bignum_triple_from_memory; BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety. The event trace of the main function     *)
(* is split along the control flow: the initialization (straight-line        *)
(* code with the two scan loops and the inner loop for position 6), then     *)
(* the outer loop over the positions 5, ..., 0 with the inner loop nested    *)
(* in each iteration, then the final correction and the copy to the          *)
(* output. Each segment of straight-line code contains at most one           *)
(* subroutine call. The segment tactics take the EXEC of the main code       *)
(* and the tactics for the calls (mixadd, jdouble), which take the step      *)
(* number of the call.                                                       *)
(* ------------------------------------------------------------------------- *)

let HMB_APPEND_REASSOC = prove
 (`!a b l p:(A)list.
    APPEND (APPEND (APPEND a b) l) p = APPEND (APPEND a b) (APPEND l p)`,
  REWRITE_TAC[APPEND_ASSOC]);;

(* The PC after the conditional branch closing a loop counted down in a
   register from k: back to the start unless i + 1 = k. *)

let HMB_LOOP_PC_TAC k =
  let tm = subst [k,`k:num`]
    `~(val (word_sub (word (k - i)) (word 1):int64) = 0) <=> i + 1 < k` in
  fun i ->
    let tm' = subst [i,`i:num`] tm in
    SUBGOAL_THEN tm' SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1] THEN
      W(fun (asl,w) ->
        let t = lhand(rand(lhand w)) in
        SUBGOAL_THEN (mk_eq(t,rand(rand t))) SUBST1_TAC) THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN REFL_TAC];;

(* A loop counter: word_sub (word a) (word b) = word c with a - b = c. *)

let HMB_COUNTER_TAC =
  IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];;

(* Rewrite only the postcondition of an ensures goal. *)

let HMB_POST_CONV_TAC conv = CONV_TAC(RATOR_CONV(RAND_CONV conv));;

(* For the tactics of the calls of the local subroutines in each proof:      *)
(* the trace before a call may use the public arguments, the loop counters   *)
(* and the f_ev* functions.                                                  *)

let HMB_EXISTS_E2_TAC : tactic =
  fun (asl,w) ->
    let ok v =
      let n = name_of v in
      mem n ["scalar"; "res"; "tables"; "pc"; "stackpointer"; "i"; "j"] ||
      (String.length n >= 4 && String.sub n 0 4 = "f_ev") in
    EXISTS_E2_TAC (ref (filter ok (frees w))) (asl,w);;

(* The event trace: f_ev_i1 up to the first scan loop (the scalar            *)
(* preparation and the digit recoding), f_ev_i2 between the two scan         *)
(* loops, f_ev_i4 up to the inner loop for position 6 and f_ev_i5 after      *)
(* it. In an iteration i of the outer loop, f_ev_obpre1 is the code up to    *)
(* the doubling, f_ev_obpre2 the code up to the inner loop and               *)
(* f_ev_obpost the code after it; f_ev_post follows the outer loop.          *)

let hmb_safe_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
  APPEND (f_ev_post scalar res tables pc stackpointer)
   (APPEND
     (ENUMERATEL 6 (\i.
        APPEND (f_ev_obpost scalar res tables pc stackpointer i)
         (APPEND
           (ENUMERATEL 6 (\j. f_ev_ib scalar res tables pc stackpointer i j))
           (APPEND (f_ev_obpre2 scalar res tables pc stackpointer i)
                   (f_ev_obpre1 scalar res tables pc stackpointer i)))))
     (APPEND (f_ev_i5 scalar res tables pc stackpointer)
      (APPEND (ENUMERATEL 6 (\j. f_ev_ib0 scalar res tables pc stackpointer j))
       (APPEND (f_ev_i4 scalar res tables pc stackpointer)
        (APPEND
          (ENUMERATEL 64 (\j. f_ev_s64 scalar res tables pc stackpointer j))
         (APPEND (f_ev_i2 scalar res tables pc stackpointer)
          (APPEND
            (ENUMERATEL 32 (\j. f_ev_s32 scalar res tables pc stackpointer j))
            (f_ev_i1 scalar res tables pc stackpointer))))))))
  :(uarch_event)list`;;

(* Normalize the X28 and X22 updates of an inner iteration, where the X22    *)
(* offset is base + 16 * j.                                                  *)

let HMB_SAFE_IB_NORM_TAC base =
  let tm = subst [base,`b:num`]
   `word_add (word_add (word tables) (word (3072 + 6144 * j)))
             (word 6144):int64 =
    word_add (word tables) (word(3072 + 6144 * (j + 1))) /\
    word_add (word_add stackpointer (word (b + 16 * j))) (word 16):int64 =
    word_add stackpointer (word(b + 16 * (j + 1)))` in
  SUBGOAL_THEN tm (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [CONJ_TAC THEN HMB_PTR_EQ_TAC; ALL_TAC];;

(* The scalar preparation, the digit recoding and the setup of the scan of   *)
(* the top row: 709 instructions without branches.                           *)

let HMB_SAFE_INIT_S32_TAC execth =
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC execth (1--695) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC execth (696--709) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* One step of a scan loop of k iterations: every entry is loaded. *)

let HMB_SAFE_SCAN_BODY_TAC execth k =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC execth (1--14) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [HMB_LOOP_PC_TAC k `j:num`; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  CONJ_TAC THENL [HMB_COUNTER_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* Straight-line code of n instructions without calls. *)

let HMB_SAFE_STRAIGHT_TAC execth n =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC execth (1--n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* One iteration of an inner loop: the mixed addition with the scan of the   *)
(* next row, and the store of the selected entry.                            *)

let HMB_SAFE_IB_BODY_TAC execth mixadd base =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC execth (1--9) THEN
  HMB_SAFE_IB_NORM_TAC base THEN
  mixadd 10 THEN
  ARM_STEPS_TAC execth (11--38) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [HMB_LOOP_PC_TAC `6` `j:num`; ALL_TAC] THEN
  CONJ_TAC THENL [HMB_COUNTER_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* After the inner loop for position 6: the mixed addition with the scan     *)
(* of the top row, then the branch to the outer loop.                        *)

let HMB_SAFE_POST_IB0_TAC execth mixadd =
  CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC execth (1--8) THEN
  mixadd 9 THEN
  ARM_STEPS_TAC execth (10--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* In an iteration of the outer loop: the code up to the doubling and the    *)
(* doubling (OBPRE1), and the code after the inner loop, the last mixed      *)
(* addition with the scan of the top row and the branch (OBPOST).            *)

let HMB_SAFE_OBPRE1_TAC execth jdouble =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC execth (1--29) THEN
  jdouble 30 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let HMB_SAFE_OBPOST_TAC execth mixadd =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC execth (1--8) THEN
  mixadd 9 THEN
  ARM_STEPS_TAC execth (10--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [HMB_LOOP_PC_TAC `6` `i:num`; ALL_TAC] THEN
  CONJ_TAC THENL [HMB_COUNTER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [HMB_PTR_EQ_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;
