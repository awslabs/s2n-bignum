(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Mulcache precomputation for base multiplication.                          *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/mlkem_mldsa.ml";;

(**** print_literal_from_elf "arm/mlkem/mlkem_mulcache_compute.o";;
****)

let mlkem_mulcache_compute_mc = define_assert_from_elf
   "mlkem_mulcache_compute_mc" "arm/mlkem/mlkem_mulcache_compute.o"
(*** BYTECODE START ***)
[
  0x5281a025;       (* arm_MOV W5 (rvalue (word 3329)) *)
  0x4e020ca6;       (* arm_DUP_GEN Q6 X5 16 128 *)
  0x5289d7e5;       (* arm_MOV W5 (rvalue (word 20159)) *)
  0x4e020ca7;       (* arm_DUP_GEN Q7 X5 16 128 *)
  0xd2800204;       (* arm_MOV X4 (rvalue (word 16)) *)
  0x3cc20420;       (* arm_LDR Q0 X1 (Postimmediate_Offset (word 32)) *)
  0x3cdf0022;       (* arm_LDR Q2 X1 (Immediate_Offset (word 18446744073709551600)) *)
  0x3cc20433;       (* arm_LDR Q19 X1 (Postimmediate_Offset (word 32)) *)
  0x3cc1047d;       (* arm_LDR Q29 X3 (Postimmediate_Offset (word 16)) *)
  0x3cdf0030;       (* arm_LDR Q16 X1 (Immediate_Offset (word 18446744073709551600)) *)
  0x3cc10452;       (* arm_LDR Q18 X2 (Postimmediate_Offset (word 16)) *)
  0x3cc2043a;       (* arm_LDR Q26 X1 (Postimmediate_Offset (word 32)) *)
  0x3cc10459;       (* arm_LDR Q25 X2 (Postimmediate_Offset (word 16)) *)
  0x4e425805;       (* arm_UZP2 Q5 Q0 Q2 16 *)
  0x3cc1047c;       (* arm_LDR Q28 X3 (Postimmediate_Offset (word 16)) *)
  0x3cdf0027;       (* arm_LDR Q7 X1 (Immediate_Offset (word 18446744073709551600)) *)
  0x3cc20422;       (* arm_LDR Q2 X1 (Postimmediate_Offset (word 32)) *)
  0x4e505a7b;       (* arm_UZP2 Q27 Q19 Q16 16 *)
  0x6e7db4b0;       (* arm_SQRDMULH_VEC Q16 Q5 Q29 16 128 *)
  0x3cc10471;       (* arm_LDR Q17 X3 (Postimmediate_Offset (word 16)) *)
  0x3cc10473;       (* arm_LDR Q19 X3 (Postimmediate_Offset (word 16)) *)
  0x4e729ca5;       (* arm_MUL_VEC Q5 Q5 Q18 16 128 *)
  0x4e475b5d;       (* arm_UZP2 Q29 Q26 Q7 16 *)
  0x4e799f7a;       (* arm_MUL_VEC Q26 Q27 Q25 16 128 *)
  0x6e7cb764;       (* arm_SQRDMULH_VEC Q4 Q27 Q28 16 128 *)
  0x6f464205;       (* arm_MLS_VEC Q5 Q16 (Q6 :> LANE_H 0) 16 128 *)
  0xd341fc84;       (* arm_LSR X4 X4 1 *)
  0xd1000884;       (* arm_SUB X4 X4 (rvalue (word 2)) *)
  0x3c810405;       (* arm_STR Q5 X0 (Postimmediate_Offset (word 16)) *)
  0x6e71b7b6;       (* arm_SQRDMULH_VEC Q22 Q29 Q17 16 128 *)
  0x3cc1045c;       (* arm_LDR Q28 X2 (Postimmediate_Offset (word 16)) *)
  0x3cdf0038;       (* arm_LDR Q24 X1 (Immediate_Offset (word 18446744073709551600)) *)
  0x3cc20420;       (* arm_LDR Q0 X1 (Postimmediate_Offset (word 32)) *)
  0x6f46409a;       (* arm_MLS_VEC Q26 Q4 (Q6 :> LANE_H 0) 16 128 *)
  0x3cdf0030;       (* arm_LDR Q16 X1 (Immediate_Offset (word 18446744073709551600)) *)
  0x3cc10471;       (* arm_LDR Q17 X3 (Postimmediate_Offset (word 16)) *)
  0x4e7c9fa5;       (* arm_MUL_VEC Q5 Q29 Q28 16 128 *)
  0x4e585857;       (* arm_UZP2 Q23 Q2 Q24 16 *)
  0x3cc10452;       (* arm_LDR Q18 X2 (Postimmediate_Offset (word 16)) *)
  0x6f4642c5;       (* arm_MLS_VEC Q5 Q22 (Q6 :> LANE_H 0) 16 128 *)
  0x4e50581d;       (* arm_UZP2 Q29 Q0 Q16 16 *)
  0x6e73b6e4;       (* arm_SQRDMULH_VEC Q4 Q23 Q19 16 128 *)
  0x3cc20422;       (* arm_LDR Q2 X1 (Postimmediate_Offset (word 32)) *)
  0x3cc10473;       (* arm_LDR Q19 X3 (Postimmediate_Offset (word 16)) *)
  0x3c81041a;       (* arm_STR Q26 X0 (Postimmediate_Offset (word 16)) *)
  0x4e729efa;       (* arm_MUL_VEC Q26 Q23 Q18 16 128 *)
  0xf1000484;       (* arm_SUBS X4 X4 (rvalue (word 1)) *)
  0xb5fffda4;       (* arm_CBNZ X4 (word 2097076) *)
  0x6f46409a;       (* arm_MLS_VEC Q26 Q4 (Q6 :> LANE_H 0) 16 128 *)
  0x3c810405;       (* arm_STR Q5 X0 (Postimmediate_Offset (word 16)) *)
  0x3cc10445;       (* arm_LDR Q5 X2 (Postimmediate_Offset (word 16)) *)
  0x3cdf0024;       (* arm_LDR Q4 X1 (Immediate_Offset (word 18446744073709551600)) *)
  0x6e71b7b0;       (* arm_SQRDMULH_VEC Q16 Q29 Q17 16 128 *)
  0x3cc10440;       (* arm_LDR Q0 X2 (Postimmediate_Offset (word 16)) *)
  0x4e659fbd;       (* arm_MUL_VEC Q29 Q29 Q5 16 128 *)
  0x4e445852;       (* arm_UZP2 Q18 Q2 Q4 16 *)
  0x3c81041a;       (* arm_STR Q26 X0 (Postimmediate_Offset (word 16)) *)
  0x6e73b651;       (* arm_SQRDMULH_VEC Q17 Q18 Q19 16 128 *)
  0x6f46421d;       (* arm_MLS_VEC Q29 Q16 (Q6 :> LANE_H 0) 16 128 *)
  0x4e609e5a;       (* arm_MUL_VEC Q26 Q18 Q0 16 128 *)
  0x6f46423a;       (* arm_MLS_VEC Q26 Q17 (Q6 :> LANE_H 0) 16 128 *)
  0x3c81041d;       (* arm_STR Q29 X0 (Postimmediate_Offset (word 16)) *)
  0x3c81041a;       (* arm_STR Q26 X0 (Postimmediate_Offset (word 16)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;
(*** BYTECODE END ***)

let MLKEM_MULCACHE_COMPUTE_EXEC = ARM_MK_EXEC_RULE mlkem_mulcache_compute_mc;;

(* ------------------------------------------------------------------------- *)
(* Data tables that are assumed in the precondition.                         *)
(* ------------------------------------------------------------------------- *)

let mulcache_zetas = define
   `mulcache_zetas:int list =
     [
       &17; -- &17; -- &568; &568; &583; -- &583; -- &680; &680;
       &1637; -- &1637; &723; -- &723; -- &1041; &1041; &1100; -- &1100;
       &1409; -- &1409; -- &667; &667; -- &48; &48; &233; -- &233;
       &756; -- &756; -- &1173; &1173; -- &314; &314; -- &279; &279;
       -- &1626; &1626; &1651; -- &1651; -- &540; &540; -- &1540; &1540;
       -- &1482; &1482; &952; -- &952; &1461; -- &1461; -- &642; &642;
       &939; -- &939; -- &1021; &1021; -- &892; &892; -- &941; &941;
       &733; -- &733; -- &992; &992; &268; -- &268; &641; -- &641;
       &1584; -- &1584; -- &1031; &1031; -- &1292; &1292; -- &109; &109;
       &375; -- &375; -- &780; &780; -- &1239; &1239; &1645; -- &1645;
       &1063; -- &1063; &319; -- &319; -- &556; &556; &757; -- &757;
       -- &1230; &1230; &561; -- &561; -- &863; &863; -- &735; &735;
       -- &525; &525; &1092; -- &1092; &403; -- &403; &1026; -- &1026;
       &1143; -- &1143; -- &1179; &1179; -- &554; &554; &886; -- &886;
       -- &1607; &1607; &1212; -- &1212; -- &1455; &1455; &1029; -- &1029;
       -- &1219; &1219; -- &394; &394; &885; -- &885; -- &1175; &1175
     ]`;;

let mulcache_zetas_twisted = define
  `mulcache_zetas_twisted: int list =
  [
   &167; -- &167; -- &5591; &5591; &5739; -- &5739; -- &6693; &6693;
   &16113; -- &16113; &7117; -- &7117; -- &10247; &10247; &10828; -- &10828;
   &13869; -- &13869; -- &6565; &6565; -- &472; &472; &2293; -- &2293;
   &7441; -- &7441; -- &11546; &11546; -- &3091; &3091; -- &2746; &2746;
   -- &16005; &16005; &16251; -- &16251; -- &5315; &5315; -- &15159; &15159;
   -- &14588; &14588; &9371; -- &9371; &14381; -- &14381; -- &6319; &6319;
   &9243; -- &9243; -- &10050; &10050; -- &8780; &8780; -- &9262; &9262;
   &7215; -- &7215; -- &9764; &9764; &2638; -- &2638; &6309; -- &6309;
   &15592; -- &15592; -- &10148; &10148; -- &12717; &12717; -- &1073; &1073;
   &3691; -- &3691; -- &7678; &7678; -- &12196; &12196; &16192; -- &16192;
   &10463; -- &10463; &3140; -- &3140; -- &5473; &5473; &7451; -- &7451;
   -- &12107; &12107; &5522; -- &5522; -- &8495; &8495; -- &7235; &7235;
   -- &5168; &5168; &10749; -- &10749; &3967; -- &3967; &10099; -- &10099;
   &11251; -- &11251; -- &11605; &11605; -- &5453; &5453; &8721; -- &8721;
   -- &15818; &15818; &11930; -- &11930; -- &14322; &14322; &10129; -- &10129;
   -- &11999; &11999; -- &3878; &3878; &8711; -- &8711; -- &11566; &11566
  ]`;;

(* ------------------------------------------------------------------------- *)
(* Code length constants                                                     *)
(* ------------------------------------------------------------------------- *)

let LENGTH_MLKEM_MULCACHE_COMPUTE_MC =
  REWRITE_CONV[mlkem_mulcache_compute_mc] `LENGTH mlkem_mulcache_compute_mc`
  |> CONV_RULE (RAND_CONV LENGTH_CONV);;

let MLKEM_MULCACHE_COMPUTE_PREAMBLE_LENGTH = new_definition
  `MLKEM_MULCACHE_COMPUTE_PREAMBLE_LENGTH = 0`;;

let MLKEM_MULCACHE_COMPUTE_POSTAMBLE_LENGTH = new_definition
  `MLKEM_MULCACHE_COMPUTE_POSTAMBLE_LENGTH = 4`;;

let MLKEM_MULCACHE_COMPUTE_CORE_START = new_definition
  `MLKEM_MULCACHE_COMPUTE_CORE_START = MLKEM_MULCACHE_COMPUTE_PREAMBLE_LENGTH`;;

let MLKEM_MULCACHE_COMPUTE_CORE_END = new_definition
  `MLKEM_MULCACHE_COMPUTE_CORE_END = LENGTH mlkem_mulcache_compute_mc - MLKEM_MULCACHE_COMPUTE_POSTAMBLE_LENGTH`;;

let LENGTH_SIMPLIFY_CONV =
  REWRITE_CONV[LENGTH_MLKEM_MULCACHE_COMPUTE_MC;
              MLKEM_MULCACHE_COMPUTE_CORE_START; MLKEM_MULCACHE_COMPUTE_CORE_END;
              MLKEM_MULCACHE_COMPUTE_PREAMBLE_LENGTH; MLKEM_MULCACHE_COMPUTE_POSTAMBLE_LENGTH] THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV [ADD_0];;

(* ------------------------------------------------------------------------- *)
(* Specification                                                             *)
(* ------------------------------------------------------------------------- *)

let have_mulcache_zetas = define
 `have_mulcache_zetas zetas zetas_twisted s <=>
     (!i. i < 128 ==> read(memory :> bytes16(word_add zetas (word (2*i)))) s =
                         iword (EL i mulcache_zetas)) /\
     (!i. i < 128 ==> read(memory :> bytes16(word_add zetas_twisted (word (2*i)))) s =
                         iword (EL i mulcache_zetas_twisted))
 `;;

let MLKEM_MULCACHE_COMPUTE_GOAL = `!dst src zetas zetas_twisted x pc.
    ALL (nonoverlapping (dst, 256))
        [(word pc, LENGTH mlkem_mulcache_compute_mc); (src, 512); (zetas, 256); (zetas_twisted, 256)]
    ==>
    ensures arm
      (\s. // Assert that mlkem_mulcache_compute is loaded at PC
           aligned_bytes_loaded s (word pc) mlkem_mulcache_compute_mc /\
           read PC s = word pc  /\
           C_ARGUMENTS [dst; src; zetas; zetas_twisted] s  /\
           // Give name to 16-bit coefficients stored at src to be
           // able to refer to them in the post-condition
           (!i. i < 256 ==> read(memory :> bytes16(word_add src (word (2 * i)))) s = x i) /\
           // Assert that zetas are correct
           have_mulcache_zetas zetas zetas_twisted s
      )
      (\s. // We have reached the LR
           read PC s = word(pc + MLKEM_MULCACHE_COMPUTE_CORE_END) /\
           // Odd coefficients have been multiplied with respective root of unity
           (!i. i < 128 ==> let z_i = read(memory :> bytes16(word_add dst (word (2 * i)))) s
                            in (ival z_i == (mulcache (ival o x)) i) (mod &3329) /\
                                abs(ival z_i) <= &3328))
      // Register and memory footprint
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(dst, 256)])
  `;;

(* ------------------------------------------------------------------------- *)
(* Proof                                                                     *)
(* ------------------------------------------------------------------------- *)

let MLKEM_MULCACHE_COMPUTE_CORRECT = prove(MLKEM_MULCACHE_COMPUTE_GOAL,
    CONV_TAC LENGTH_SIMPLIFY_CONV THEN
    REWRITE_TAC [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
      NONOVERLAPPING_CLAUSES; ALL; C_ARGUMENTS; fst MLKEM_MULCACHE_COMPUTE_EXEC;
      have_mulcache_zetas] THEN
    REPEAT STRIP_TAC THEN

    (* Split quantified assumptions into separate cases *)
    CONV_TAC(RATOR_CONV(LAND_CONV(ONCE_DEPTH_CONV
      (EXPAND_CASES_CONV THENC ONCE_DEPTH_CONV NUM_MULT_CONV)))) THEN

    (* Initialize symbolic execution *)
    ENSURES_INIT_TAC "s0" THEN

    (* Rewrite memory-read assumptions from 16-bit granularity
     * to 128-bit granularity. *)
    MEMORY_128_FROM_16_TAC "src" 32 THEN
    MEMORY_128_FROM_16_TAC "dst" 16 THEN
    MEMORY_128_FROM_16_TAC "zetas_twisted" 16 THEN
    MEMORY_128_FROM_16_TAC "zetas" 16 THEN
    ASM_REWRITE_TAC [WORD_ADD_0] THEN
    (* Forget original shape of assumption *)
    DISCARD_MATCHING_ASSUMPTIONS [`read (memory :> bytes16 any) s = x`] THEN

    (* Symbolic execution
       Note that we simplify eagerly after every step.
       This reduces the proof time *)
    REPEAT STRIP_TAC THEN
    (let step = ARM_STEPS_TAC MLKEM_MULCACHE_COMPUTE_EXEC
     and simplify = SIMD_SIMPLIFY_TAC [barmul] in
     MAP_UNTIL_TARGET_PC (fun n -> step [n] THEN simplify) 1) THEN
    ENSURES_FINAL_STATE_TAC THEN
    REPEAT CONJ_TAC THEN
    ASM_REWRITE_TAC [] THEN

    (* Reverse restructuring *)
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      CONV_RULE (SIMD_SIMPLIFY_CONV []) o
      CONV_RULE(READ_MEMORY_SPLIT_CONV 3) o
      check (can (term_match [] `read qqq s:int128 = xxx`) o concl))) THEN

    (* Split quantified post-condition into separate cases *)
    CONV_TAC(EXPAND_CASES_CONV THENC ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC [WORD_ADD_0] THEN

    (* Forget all assumptions *)
    POP_ASSUM_LIST (K ALL_TAC) THEN

    (* Split into pairs of congruence and absolute value goals *)
    REPEAT(W(fun (asl,w) ->
    if length(conjuncts w) > 3 then CONJ_TAC else NO_TAC)) THEN

    REWRITE_TAC[mulcache; mulcache_zetas_twisted; mulcache_zetas] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN

    (* Instantiate general congruence and bounds rule for Barrett multiplication
     * so it matches the current goal, and add as new assumption. *)
    W (MP_TAC o CONGBOUND_RULE o rand o rand o rator o rator o lhand o snd) THEN
    ASM_REWRITE_TAC [o_THM] THEN

    MATCH_MP_TAC MONO_AND THEN (CONJ_TAC THENL [
      (* Correctness *)
      REWRITE_TAC [GSYM INT_REM_EQ; o_THM] THEN
      CONV_TAC INT_REM_DOWN_CONV THEN
      STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
      CONV_TAC ((GEN_REWRITE_CONV ONCE_DEPTH_CONV [BITREVERSE7_CLAUSES])
                THENC (REPEATC (CHANGED_CONV (ONCE_DEPTH_CONV NUM_RED_CONV)))) THEN
      REWRITE_TAC[INT_REM_EQ] THEN
        REWRITE_TAC [REAL_INT_CONGRUENCE; INT_OF_NUM_EQ; ARITH_EQ] THEN
        REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
        CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC

      ;

      (* Bounds *)
      REWRITE_TAC [INT_ABS_BOUNDS] THEN
      MATCH_MP_TAC(INT_ARITH
        `l':int <= l /\ u <= u'
         ==> l <= x /\ x <= u ==> l' <= x /\ x <= u'`) THEN
      CONV_TAC INT_REDUCE_CONV])
);;

let MLKEM_MULCACHE_COMPUTE_SUBROUTINE_CORRECT = prove
 (`!dst src zetas zetas_twisted x pc returnaddress.
    ALL (nonoverlapping (dst, 256))
        [(word pc, LENGTH mlkem_mulcache_compute_mc);
         (src, 512); (zetas, 256); (zetas_twisted, 256)]
    ==>
    ensures arm
      (\s. // Assert that mlkem_mulcache_compute is loaded at PC
           aligned_bytes_loaded s (word pc) mlkem_mulcache_compute_mc /\
           read PC s = word pc  /\
           // Remember LR as point-to-stop
           read X30 s = returnaddress /\
           C_ARGUMENTS [dst; src; zetas; zetas_twisted] s  /\
           // Give name to 16-bit coefficients stored at src to be
           // able to refer to them in the post-condition
           (!i. i < 256
                ==> read(memory :> bytes16(word_add src (word (2 * i)))) s =
                    x i) /\
           // Assert that zetas are correct
           have_mulcache_zetas zetas zetas_twisted s)
      (\s. // We have reached the LR
           read PC s = returnaddress /\
           // Odd coefficients have been multiplied with
           // respective root of unity
           !i. i < 128
               ==> let z_i = read(memory :> bytes16
                                (word_add dst (word (2 * i)))) s in
                   (ival z_i == (mulcache (ival o x)) i) (mod &3329) /\
                   (abs(ival z_i) <= &3328))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(dst, 256)])`,
  CONV_TAC LENGTH_SIMPLIFY_CONV THEN
  let TWEAK_CONV =
    ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC
    ONCE_DEPTH_CONV NUM_MULT_CONV THENC
    ONCE_DEPTH_CONV let_CONV THENC
    PURE_REWRITE_CONV [WORD_ADD_0] in
  CONV_TAC TWEAK_CONV THEN
  ARM_ADD_RETURN_NOSTACK_TAC MLKEM_MULCACHE_COMPUTE_EXEC
   (CONV_RULE TWEAK_CONV (CONV_RULE LENGTH_SIMPLIFY_CONV MLKEM_MULCACHE_COMPUTE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "mlkem_mulcache_compute" subroutine_signatures)
    MLKEM_MULCACHE_COMPUTE_SUBROUTINE_CORRECT
    MLKEM_MULCACHE_COMPUTE_EXEC;;

let MLKEM_MULCACHE_COMPUTE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e dst src zetas zetas_twisted pc returnaddress.
           ALL (nonoverlapping (dst,256))
           [word pc,LENGTH mlkem_mulcache_compute_mc; src,512; zetas,256;
            zetas_twisted,256]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                    mlkem_mulcache_compute_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [dst; src; zetas; zetas_twisted] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    exists e2.
                        read events s = APPEND e2 e /\
                        e2 =
                        f_events src zetas zetas_twisted dst pc returnaddress /\
                        memaccess_inbounds e2
                        [src,512; zetas,256; zetas_twisted,256; dst,256]
                        [dst,256])
               (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars MLKEM_MULCACHE_COMPUTE_EXEC);;
