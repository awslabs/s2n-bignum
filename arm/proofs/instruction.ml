(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Simplified model of aarch64 (64-bit ARM) semantics.                       *)
(* ========================================================================= *)

(*** For convenience we lump the stack pointer in as general register 31.
 *** The indexing is cleaner for a 32-bit enumeration via words, and in
 *** fact in some settings this may be interpreted correctly when register 31
 *** is used in an encoding (in our setting it means the zero register).
 ***
 *** As with x86 we assume a full 64-bit address space even though in practice
 *** it is often restricted to smaller (signed) portions
 ***
 *** We just have the basic flags and ignore exception masking flags, other
 *** system level stuff (for now)
 ***)

let armstate_INDUCT,armstate_RECURSION,armstate_COMPONENTS =
  define_auto_record_type
   "armstate =
     { PC: int64;                       // One 64-bit program counter
       registers : 5 word->int64;       // 31 general-purpose registers plus SP
       simdregisters: 5 word->int128;   // 32 SIMD registers
       flags: 4 word;                   // NZCV flags
       memory: 64 word -> byte;         // memory
       events: uarch_event list            // Observable uarch events
     }";;

loadt "common/code_loading.ml";;

let DIVIDES_4_VAL_WORD_64 = DIVIDES_4_VAL_WORD;;

(* ------------------------------------------------------------------------- *)
(* Tweak for aligned_bytes_loaded s (word pc) (APPEND program data)          *)
(* ------------------------------------------------------------------------- *)

let ALIGNED_BYTES_LOADED_APPEND_CLAUSE = prove
 (`aligned_bytes_loaded s (word pc) (APPEND prog data) /\
   read PC s = pcin /\
   rest <=>
   aligned_bytes_loaded s (word pc) prog /\
   read PC s = pcin /\
   bytes_loaded s (word(pc + LENGTH prog)) data /\
   rest`,
  REWRITE_TAC[aligned_bytes_loaded_append_alt; GSYM WORD_ADD; CONJ_ACI]);;

(* ------------------------------------------------------------------------- *)
(* Individual flags. The numbering matches "nzcv" immediates, but does not   *)
(* otherwise matter for the current model since they are used individually.  *)
(* ------------------------------------------------------------------------- *)

let NF = define `NF = flags :> bitelement 3`;;

let ZF = define `ZF = flags :> bitelement 2`;;

let CF = define `CF = flags :> bitelement 1`;;

let VF = define `VF = flags :> bitelement 0`;;

add_component_alias_thms [NF; ZF; CF; VF];;

(* ------------------------------------------------------------------------- *)
(* The zero register: zero as source, ignored as destination.                *)
(* This isn't literally a state component but is naturally considered one.   *)
(* ------------------------------------------------------------------------- *)

let XZR = define `XZR:(armstate,int64)component = rvalue(word 0)`;;

let WZR = define `WZR = XZR :> bottom_32`;;

add_component_alias_thms [XZR; WZR];;

(*** We also define a generic ZR to aid in alias definitions below ***)

let ZR = define `ZR:(armstate,N word)component = rvalue(word 0)`;;

(* ------------------------------------------------------------------------- *)
(* Main integer registers, defaulting to zero register for >= 31.            *)
(* ------------------------------------------------------------------------- *)

let XREG = define
  `XREG n = if n >= 31 then XZR else registers :> element(word n)`;;

(*** To precompute the case split add the whole slew individually ***)

add_component_alias_thms
 (map (fun n -> let tm = mk_comb(`XREG`,mk_small_numeral n) in
                (GEN_REWRITE_CONV I [XREG] THENC NUM_REDUCE_CONV) tm)
      (0--31));;

let  X0 = define ` X0 = XREG  0`;;
let  X1 = define ` X1 = XREG  1`;;
let  X2 = define ` X2 = XREG  2`;;
let  X3 = define ` X3 = XREG  3`;;
let  X4 = define ` X4 = XREG  4`;;
let  X5 = define ` X5 = XREG  5`;;
let  X6 = define ` X6 = XREG  6`;;
let  X7 = define ` X7 = XREG  7`;;
let  X8 = define ` X8 = XREG  8`;;
let  X9 = define ` X9 = XREG  9`;;
let X10 = define `X10 = XREG 10`;;
let X11 = define `X11 = XREG 11`;;
let X12 = define `X12 = XREG 12`;;
let X13 = define `X13 = XREG 13`;;
let X14 = define `X14 = XREG 14`;;
let X15 = define `X15 = XREG 15`;;
let X16 = define `X16 = XREG 16`;;
let X17 = define `X17 = XREG 17`;;
let X18 = define `X18 = XREG 18`;;
let X19 = define `X19 = XREG 19`;;
let X20 = define `X20 = XREG 20`;;
let X21 = define `X21 = XREG 21`;;
let X22 = define `X22 = XREG 22`;;
let X23 = define `X23 = XREG 23`;;
let X24 = define `X24 = XREG 24`;;
let X25 = define `X25 = XREG 25`;;
let X26 = define `X26 = XREG 26`;;
let X27 = define `X27 = XREG 27`;;
let X28 = define `X28 = XREG 28`;;
let X29 = define `X29 = XREG 29`;;
let X30 = define `X30 = XREG 30`;;

add_component_alias_thms
 [ X0;  X1;  X2;  X3;  X4;  X5;  X6;  X7;
   X8;  X9; X10; X11; X12; X13; X14; X15;
  X16; X17; X18; X19; X20; X21; X22; X23;
  X24; X25; X26; X27; X28; X29; X30];;

(* ------------------------------------------------------------------------- *)
(* Stack pointer.                                                            *)
(* ------------------------------------------------------------------------- *)

let SP = define `SP = registers :> element (word 31)`;;

add_component_alias_thms [SP];;

(* ------------------------------------------------------------------------- *)
(* 32-bit versions of the main integer registers. NB! As lvalues all these   *)
(* zero the top 32 bits, which matches the usual 64-bit mode behavior.       *)
(* To get pure alternatives use "bottom_32" instead of "zerotop_32".         *)
(* ------------------------------------------------------------------------- *)

let WREG = define `WREG n = XREG n :> zerotop_32`;;

let WSP = define `WSP = SP :> zerotop_32`;;

add_component_alias_thms [WREG; WSP];;

let  W0 = define ` W0 = WREG  0`;;
let  W1 = define ` W1 = WREG  1`;;
let  W2 = define ` W2 = WREG  2`;;
let  W3 = define ` W3 = WREG  3`;;
let  W4 = define ` W4 = WREG  4`;;
let  W5 = define ` W5 = WREG  5`;;
let  W6 = define ` W6 = WREG  6`;;
let  W7 = define ` W7 = WREG  7`;;
let  W8 = define ` W8 = WREG  8`;;
let  W9 = define ` W9 = WREG  9`;;
let W10 = define `W10 = WREG 10`;;
let W11 = define `W11 = WREG 11`;;
let W12 = define `W12 = WREG 12`;;
let W13 = define `W13 = WREG 13`;;
let W14 = define `W14 = WREG 14`;;
let W15 = define `W15 = WREG 15`;;
let W16 = define `W16 = WREG 16`;;
let W17 = define `W17 = WREG 17`;;
let W18 = define `W18 = WREG 18`;;
let W19 = define `W19 = WREG 19`;;
let W20 = define `W20 = WREG 20`;;
let W21 = define `W21 = WREG 21`;;
let W22 = define `W22 = WREG 22`;;
let W23 = define `W23 = WREG 23`;;
let W24 = define `W24 = WREG 24`;;
let W25 = define `W25 = WREG 25`;;
let W26 = define `W26 = WREG 26`;;
let W27 = define `W27 = WREG 27`;;
let W28 = define `W28 = WREG 28`;;
let W29 = define `W29 = WREG 29`;;
let W30 = define `W30 = WREG 30`;;

add_component_alias_thms
 [ W0;  W1;  W2;  W3;  W4;  W5;  W6;  W7;
   W8;  W9; W10; W11; W12; W13; W14; W15;
  W16; W17; W18; W19; W20; W21; W22; W23;
  W24; W25; W26; W27; W28; W29; W30];;

(* ------------------------------------------------------------------------- *)
(* Shifted register operands. The ROR one is only encodable for some logical *)
(* operations, not arithmetic ones, and the shift itself is an immediate     *)
(* that has to be < the word size in the 32-bit operand case. All that is    *)
(* deferred to the decoder. The lvalue form is likewise not actually meant   *)
(* to be used, and for simplicity is the same as the core register.          *)
(* ------------------------------------------------------------------------- *)

let regshift_INDUCT,regshift_RECURSION = define_type
  "regshift = LSL | LSR | ASR | ROR";;

let regshift_operation = define
 `regshift_operation LSL = word_shl /\
  regshift_operation LSR = word_ushr /\
  regshift_operation ASR = word_ishr /\
  regshift_operation ROR = word_ror`;;

let Shiftedreg_DEF = define
 `Shiftedreg reg sty sam =
        component((\s. regshift_operation sty (read reg s) sam),write reg)`;;

let SHIFTEDREG_TRIVIAL = prove
 (`!reg:(armstate,N word)component. Shiftedreg reg LSL 0 = reg`,
  REWRITE_TAC[COMPONENT_EQ; read; write; Shiftedreg_DEF;
              regshift_operation; WORD_SHL_ZERO; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Extended register operands. Again the lvalue form is arbitrary.           *)
(* ------------------------------------------------------------------------- *)

let extendtype_INDUCT,extendtype_RECURSION = define_type
  "extendtype = UXTB | UXTH | UXTW | UXTX | SXTB | SXTH | SXTW | SXTX";;

(*** For flexibility, this takes arbitrary input and output word sizes ***)

let extendreg_operation = define
 `extendreg_operation UXTB x = word_zx (word_zx x:byte) /\
  extendreg_operation UXTH x = word_zx (word_zx x:int16) /\
  extendreg_operation UXTW x = word_zx (word_zx x:int32) /\
  extendreg_operation UXTX x = word_zx (word_zx x:int64) /\
  extendreg_operation SXTB x = word_sx (word_zx x:byte) /\
  extendreg_operation SXTH x = word_sx (word_zx x:int16) /\
  extendreg_operation SXTW x = word_sx (word_zx x:int32) /\
  extendreg_operation SXTX x = word_sx (word_zx x:int64)`;;

let Extendedreg_DEF = define
 `Extendedreg reg ety =
        component((\s. extendreg_operation ety (read reg s)),ARB)`;;

(* ------------------------------------------------------------------------- *)
(* The main SIMD register parts                                              *)
(* ------------------------------------------------------------------------- *)

let QREG = define `QREG n = simdregisters :> element(word n)`;;

let DREG = define `DREG n = QREG n :> zerotop_64`;;

let SREG = define `SREG n = DREG n :> zerotop_32`;;

let HREG = define `HREG n = SREG n :> zerotop_16`;;

let BREG = define `BREG n = HREG n :> zerotop_8`;;

add_component_alias_thms [QREG; DREG; SREG; HREG; BREG];;

let  Q0 = define ` Q0 = QREG  0`;;
let  Q1 = define ` Q1 = QREG  1`;;
let  Q2 = define ` Q2 = QREG  2`;;
let  Q3 = define ` Q3 = QREG  3`;;
let  Q4 = define ` Q4 = QREG  4`;;
let  Q5 = define ` Q5 = QREG  5`;;
let  Q6 = define ` Q6 = QREG  6`;;
let  Q7 = define ` Q7 = QREG  7`;;
let  Q8 = define ` Q8 = QREG  8`;;
let  Q9 = define ` Q9 = QREG  9`;;
let Q10 = define `Q10 = QREG 10`;;
let Q11 = define `Q11 = QREG 11`;;
let Q12 = define `Q12 = QREG 12`;;
let Q13 = define `Q13 = QREG 13`;;
let Q14 = define `Q14 = QREG 14`;;
let Q15 = define `Q15 = QREG 15`;;
let Q16 = define `Q16 = QREG 16`;;
let Q17 = define `Q17 = QREG 17`;;
let Q18 = define `Q18 = QREG 18`;;
let Q19 = define `Q19 = QREG 19`;;
let Q20 = define `Q20 = QREG 20`;;
let Q21 = define `Q21 = QREG 21`;;
let Q22 = define `Q22 = QREG 22`;;
let Q23 = define `Q23 = QREG 23`;;
let Q24 = define `Q24 = QREG 24`;;
let Q25 = define `Q25 = QREG 25`;;
let Q26 = define `Q26 = QREG 26`;;
let Q27 = define `Q27 = QREG 27`;;
let Q28 = define `Q28 = QREG 28`;;
let Q29 = define `Q29 = QREG 29`;;
let Q30 = define `Q30 = QREG 30`;;
let Q31 = define `Q31 = QREG 31`;;

add_component_alias_thms
 [ Q0;  Q1;  Q2;  Q3;  Q4;  Q5;  Q6;  Q7;
   Q8;  Q9; Q10; Q11; Q12; Q13; Q14; Q15;
  Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
  Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31];;

let  D0 = define ` D0 = DREG  0`;;
let  D1 = define ` D1 = DREG  1`;;
let  D2 = define ` D2 = DREG  2`;;
let  D3 = define ` D3 = DREG  3`;;
let  D4 = define ` D4 = DREG  4`;;
let  D5 = define ` D5 = DREG  5`;;
let  D6 = define ` D6 = DREG  6`;;
let  D7 = define ` D7 = DREG  7`;;
let  D8 = define ` D8 = DREG  8`;;
let  D9 = define ` D9 = DREG  9`;;
let D10 = define `D10 = DREG 10`;;
let D11 = define `D11 = DREG 11`;;
let D12 = define `D12 = DREG 12`;;
let D13 = define `D13 = DREG 13`;;
let D14 = define `D14 = DREG 14`;;
let D15 = define `D15 = DREG 15`;;
let D16 = define `D16 = DREG 16`;;
let D17 = define `D17 = DREG 17`;;
let D18 = define `D18 = DREG 18`;;
let D19 = define `D19 = DREG 19`;;
let D20 = define `D20 = DREG 20`;;
let D21 = define `D21 = DREG 21`;;
let D22 = define `D22 = DREG 22`;;
let D23 = define `D23 = DREG 23`;;
let D24 = define `D24 = DREG 24`;;
let D25 = define `D25 = DREG 25`;;
let D26 = define `D26 = DREG 26`;;
let D27 = define `D27 = DREG 27`;;
let D28 = define `D28 = DREG 28`;;
let D29 = define `D29 = DREG 29`;;
let D30 = define `D30 = DREG 30`;;
let D31 = define `D31 = DREG 31`;;

add_component_alias_thms
 [ D0;  D1;  D2;  D3;  D4;  D5;  D6;  D7;
   D8;  D9; D10; D11; D12; D13; D14; D15;
  D16; D17; D18; D19; D20; D21; D22; D23;
  D24; D25; D26; D27; D28; D29; D30; D31];;

(* ------------------------------------------------------------------------- *)
(* Additional subcomponents for individual lanes of a SIMD register.         *)
(* These effectively duplicate the chosen lane so that it can be treated as  *)
(* another SIMD value when used in elementwise contexts. It is only intended *)
(* for reading, hence the dummy identity function in the other direction.    *)
(* ------------------------------------------------------------------------- *)

let LANE_B = define
 `LANE_B i =
  through((\w:int128. word_duplicate (word_subword w (8*i,8):byte)),I)`;;

let LANE_H = define
 `LANE_H i =
  through((\w:int128. word_duplicate (word_subword w (16*i,16):int16)),I)`;;

let LANE_S = define
 `LANE_S i =
  through((\w:int128. word_duplicate (word_subword w (32*i,32):int32)),I)`;;

let LANE_D = define
 `LANE_D i =
  through((\w:int128. word_duplicate (word_subword w (64*i,64):int64)),I)`;;

(* ------------------------------------------------------------------------- *)
(* The zero registers are all basically what we expect                       *)
(* ------------------------------------------------------------------------- *)

let ARM_ZERO_REGISTER = prove
 (`ZR = rvalue(word 0) /\
   XZR = rvalue(word 0) /\
   XREG 31 = rvalue(word 0) /\
   WZR = rvalue(word 0) /\
   WREG 31 = rvalue(word 0)`,
  REWRITE_TAC[XZR; WZR; XREG; WREG; GE; LE_REFL; COMPONENT_COMPOSE_RVALUE] THEN
  REWRITE_TAC[ZR] THEN CONJ_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; bottom_32; bottomhalf; READ_SUBWORD_0] THEN
  REWRITE_TAC[zerotop_32; read; through; WORD_ZX_0]);;

let XZR_ZR = prove
 (`XZR = ZR`,
  REWRITE_TAC[ARM_ZERO_REGISTER; ZR]);;

let WZR_ZR = prove
 (`WZR = ZR`,
  REWRITE_TAC[ARM_ZERO_REGISTER; ZR]);;

(*** We use ZR in some aliases but we only want these two cases ***)

add_component_alias_thms [GSYM XZR_ZR; GSYM WZR_ZR];;

(* ------------------------------------------------------------------------- *)
(* Condition codes via 4-bit encoding (ARM reference manual C.1.2.4)         *)
(* ------------------------------------------------------------------------- *)

let condition_INDUCT,condition_RECURSION = define_type
 "condition = Condition (4 word)";;

let Condition_EQ = define `Condition_EQ = Condition(word 0b0000)`;;
let Condition_NE = define `Condition_NE = Condition(word 0b0001)`;;
let Condition_CS = define `Condition_CS = Condition(word 0b0010)`;;
let Condition_HS = define `Condition_HS = Condition(word 0b0010)`;;
let Condition_CC = define `Condition_CC = Condition(word 0b0011)`;;
let Condition_LO = define `Condition_LO = Condition(word 0b0011)`;;
let Condition_MI = define `Condition_MI = Condition(word 0b0100)`;;
let Condition_PL = define `Condition_PL = Condition(word 0b0101)`;;
let Condition_VS = define `Condition_VS = Condition(word 0b0110)`;;
let Condition_VC = define `Condition_VC = Condition(word 0b0111)`;;
let Condition_HI = define `Condition_HI = Condition(word 0b1000)`;;
let Condition_LS = define `Condition_LS = Condition(word 0b1001)`;;
let Condition_GE = define `Condition_GE = Condition(word 0b1010)`;;
let Condition_LT = define `Condition_LT = Condition(word 0b1011)`;;
let Condition_GT = define `Condition_GT = Condition(word 0b1100)`;;
let Condition_LE = define `Condition_LE = Condition(word 0b1101)`;;
let Condition_AL = define `Condition_AL = Condition(word 0b1110)`;;
let Condition_NV = define `Condition_NV = Condition(word 0b1111)`;;

let CONDITION_CLAUSES =
  [Condition_EQ; Condition_NE; Condition_CS; Condition_HS;
   Condition_CC; Condition_LO; Condition_MI; Condition_PL;
   Condition_VS; Condition_VC; Condition_HI; Condition_LS;
   Condition_GE; Condition_LT; Condition_GT; Condition_LE;
   Condition_AL; Condition_NV];;

(* ------------------------------------------------------------------------- *)
(* Semantics of conditions. Note that NV = AL! (see C.1.2.4).                *)
(* We can't yet define functions by pattern-matching over words, so we need  *)
(* to justify the definition we want via an uglier unpacking.                *)
(* ------------------------------------------------------------------------- *)

let condition_semantics =
  let th = prove
   (`?f. (!s. f Condition_EQ s <=> read ZF s) /\
         (!s. f Condition_NE s <=> ~read ZF s) /\
         (!s. f Condition_CS s <=> read CF s) /\
         (!s. f Condition_HS s <=> read CF s) /\
         (!s. f Condition_CC s <=> ~read CF s) /\
         (!s. f Condition_LO s <=> ~read CF s) /\
         (!s. f Condition_MI s <=> read NF s) /\
         (!s. f Condition_PL s <=> ~read NF s) /\
         (!s. f Condition_VS s <=> read VF s) /\
         (!s. f Condition_VC s <=> ~read VF s) /\
         (!s. f Condition_HI s <=> read CF s /\ ~read ZF s) /\
         (!s. f Condition_LS s <=> ~(read CF s /\ ~read ZF s)) /\
         (!s. f Condition_GE s <=> (read NF s <=> read VF s)) /\
         (!s. f Condition_LT s <=> ~(read NF s <=> read VF s)) /\
         (!s. f Condition_GT s <=> ~read ZF s /\ (read NF s <=> read VF s)) /\
         (!s. f Condition_LE s <=>
                ~(~read ZF s /\ (read NF s <=> read VF s))) /\
         (!s. f Condition_AL s <=> T) /\
         (!s. f Condition_NV s <=> T)`,
    ONCE_REWRITE_TAC[GSYM FUN_EQ_THM] THEN REWRITE_TAC[ETA_AX] THEN
    W(MP_TAC o DISCH_ALL o instantiate_casewise_recursion o snd) THEN
    REWRITE_TAC[IMP_IMP] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC CONDITION_CLAUSES THEN
    REWRITE_TAC[injectivity "condition"; WORD_EQ; CONG] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[SUPERADMISSIBLE_CONST] THEN
    EXISTS_TAC `\(x:condition) (y:condition). F` THEN
    REWRITE_TAC[WF_FALSE]) in
  new_specification ["condition_semantics"] th;;

(* ------------------------------------------------------------------------- *)
(* Inversion of conditions (used in aliases like CSET and CSETM)             *)
(* ------------------------------------------------------------------------- *)

let invert_condition =
 let th = prove
   (`?f. f Condition_EQ = Condition_NE /\
         f Condition_NE = Condition_EQ /\
         f Condition_CS = Condition_CC /\
         f Condition_HS = Condition_LO /\
         f Condition_CC = Condition_CS /\
         f Condition_LO = Condition_HS /\
         f Condition_MI = Condition_PL /\
         f Condition_PL = Condition_MI /\
         f Condition_VS = Condition_VC /\
         f Condition_VC = Condition_VS /\
         f Condition_HI = Condition_LS /\
         f Condition_LS = Condition_HI /\
         f Condition_GE = Condition_LT /\
         f Condition_LT = Condition_GE /\
         f Condition_GT = Condition_LE /\
         f Condition_LE = Condition_GT /\
         f Condition_AL = Condition_NV /\
         f Condition_NV = Condition_AL`,
    W(MP_TAC o DISCH_ALL o instantiate_casewise_recursion o snd) THEN
    REWRITE_TAC[IMP_IMP] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC CONDITION_CLAUSES THEN
    REWRITE_TAC[injectivity "condition"; WORD_EQ; CONG] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[SUPERADMISSIBLE_CONST] THEN
    EXISTS_TAC `\(x:condition) (y:condition). F` THEN
    REWRITE_TAC[WF_FALSE]) in
  new_specification ["invert_condition"] th;;

let INVERT_CONDITION = prove
 (`!w. invert_condition(Condition w) = Condition(word_xor w (word 1))`,
  ONCE_REWRITE_TAC[FORALL_VAL_GEN] THEN
  REWRITE_TAC[DIMINDEX_4] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[REWRITE_RULE CONDITION_CLAUSES invert_condition]);;

let INVERT_CONDITION_TWICE = prove
 (`!cc. invert_condition(invert_condition cc) = cc`,
  MATCH_MP_TAC condition_INDUCT THEN REWRITE_TAC[INVERT_CONDITION;
    WORD_BITWISE_RULE `word_xor (word_xor a b) b = a`]);;

(*** Because of the special treatment of NV this is a bit ugly ***)
(*** But that is made quite explicit in the ARM documentation  ***)
(*** See "ConditionHolds" pseudocode with just this case split ***)
(*** There might be an argument for not defining Condition_NV  ***)

let CONDITION_SEMANTICS_INVERT_CONDITION = prove
 (`!cc s. condition_semantics (invert_condition cc) s =
                if cc = Condition_AL \/ cc = Condition_NV
                then condition_semantics cc s
                else ~(condition_semantics cc s)`,
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC condition_INDUCT THEN
  ONCE_REWRITE_TAC[FORALL_VAL_GEN] THEN
  REWRITE_TAC[DIMINDEX_4] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[REWRITE_RULE CONDITION_CLAUSES invert_condition] THEN
  REWRITE_TAC[REWRITE_RULE CONDITION_CLAUSES condition_semantics] THEN
  REWRITE_TAC(injectivity "condition" :: CONDITION_CLAUSES) THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Addressing modes and offsets for loads and stores (LDP, LDR, STP, STR)    *)
(* ------------------------------------------------------------------------- *)

(*** We don't support quite all the addressing modes in C1.3.3.
 *** Extended 32-bit register offsets are represented by composing an
 *** Extendedreg component with Register_Offset or Shiftreg_Offset.
 ***
 *** We have a numeric parameter in the Shiftreg_Offset but it's only
 *** allowed to be log_2(transfer_size), i.e. usually 3. We also just treat all
 *** immediates as 64-bit without worrying about the actual limits.
 ***)

let offset_INDUCT,offset_RECURSION = define_type
 "offset =
    Register_Offset ((armstate,int64)component)      // [base, reg]
  | Shiftreg_Offset ((armstate,int64)component) num  // [base, reg, LSL k]
  | Postreg_Offset ((armstate, int64)component)      // [base], [reg]
  | Immediate_Offset (64 word)                       // [base, #n] or [base]
  | Preimmediate_Offset (64 word)                    // [base, #n]!
  | Postimmediate_Offset (64 word)                   // [base], #n
 ";;

let no_offset = define `No_Offset = Immediate_Offset (word 0)`;;

(*** This defines the actual address offset used, so 0 for post-index ***)

let offset_address = define
 `offset_address (Register_Offset r) s = read r s /\
  offset_address (Shiftreg_Offset r k) s = word_shl (read r s) k /\
  offset_address (Postreg_Offset r) s = word 0 /\
  offset_address (Immediate_Offset w) s = w /\
  offset_address (Preimmediate_Offset w) s = w /\
  offset_address (Postimmediate_Offset w) s = word 0`;;

(*** This one defines the offset to add to the register ***)

let offset_writeback = define
 `offset_writeback (Register_Offset r) s = word 0 /\
  offset_writeback (Shiftreg_Offset r k) s = word 0 /\
  offset_writeback (Postreg_Offset r) s = read r s /\
  offset_writeback (Immediate_Offset w) s = word 0 /\
  offset_writeback (Preimmediate_Offset w) s = w /\
  offset_writeback (Postimmediate_Offset w) s = w`;;

let offset_writesback = define
 `(offset_writesback (Register_Offset r) <=> F) /\
  (offset_writesback (Shiftreg_Offset r k) <=> F) /\
  (offset_writesback (Postreg_Offset r) <=> T) /\
  (offset_writesback (Immediate_Offset w) <=> F) /\
  (offset_writesback (Preimmediate_Offset w) <=> T) /\
  (offset_writesback (Postimmediate_Offset w) <=> T)`;;

(* ------------------------------------------------------------------------- *)
(* Shorthand for the set of all flags for modification lists.                *)
(* ------------------------------------------------------------------------- *)

let SOME_FLAGS = new_definition
 `SOME_FLAGS = [NF; ZF; CF; VF]`;;

(* ------------------------------------------------------------------------- *)
(* ABI things: Procedure Call Standard for the Arm Architecture,             *)
(*   https://github.com/ARM-software/abi-aa/releases                         *)
(* "A subroutine invocation must preserve r19-r29 and SP. In all versions of *)
(* the procedure call standard r16, r17, r29 and r30 have special roles".    *)
(* There's also some stuff implying one should avoid r18. I'm conservative   *)
(* in this and just  treat all >= 18 as to be preserved and throw in SP too  *)
(* even though it's not "really" a general-purpose register.                 *)
(* ------------------------------------------------------------------------- *)

let C_ARGUMENTS = define
 `(C_ARGUMENTS [a0;a1;a2;a3;a4;a5;a6;a7] s <=>
        read X0 s = a0 /\ read X1 s = a1 /\
        read X2 s = a2 /\ read X3 s = a3 /\
        read X4 s = a4 /\ read X5 s = a5 /\
        read X6 s = a6 /\ read X7 s = a7) /\
  (C_ARGUMENTS [a0;a1;a2;a3;a4;a5;a6] s <=>
        read X0 s = a0 /\ read X1 s = a1 /\
        read X2 s = a2 /\ read X3 s = a3 /\
        read X4 s = a4 /\ read X5 s = a5 /\
        read X6 s = a6) /\
  (C_ARGUMENTS [a0;a1;a2;a3;a4;a5] s <=>
        read X0 s = a0 /\ read X1 s = a1 /\
        read X2 s = a2 /\ read X3 s = a3 /\
        read X4 s = a4 /\ read X5 s = a5) /\
  (C_ARGUMENTS [a0;a1;a2;a3;a4] s <=>
        read X0 s = a0 /\ read X1 s = a1 /\
        read X2 s = a2 /\ read X3 s = a3 /\
        read X4 s = a4) /\
  (C_ARGUMENTS [a0;a1;a2;a3] s <=>
        read X0 s = a0 /\ read X1 s = a1 /\
        read X2 s = a2 /\ read X3 s = a3) /\
  (C_ARGUMENTS [a0;a1;a2] s <=>
        read X0 s = a0 /\ read X1 s = a1 /\
        read X2 s = a2) /\
  (C_ARGUMENTS [a0;a1] s <=>
        read X0 s = a0 /\ read X1 s = a1) /\
  (C_ARGUMENTS [a0] s <=>
        read X0 s = a0) /\
  (C_ARGUMENTS [] s <=>
        T)`;;

let C_RETURN = define
 `C_RETURN = read X0`;;

let PRESERVED_GPRS = define
 `PRESERVED_GPRS =
    [X18; X19; X20; X21; X22; X23; X24;
     X25; X26; X27; X28; X29; X30; SP]`;;

let MODIFIABLE_GPRS = define
 `MODIFIABLE_GPRS =
    [ X0;  X1;  X2;  X3;  X4;  X5;  X6;  X7;  X8;
      X9; X10; X11; X12; X13; X14; X15; X16; X17]`;;

(* SIMD registers: "Registers v8-v15 must be preserved by a callee across
    subroutine calls; the remaining registers (v0-v7, v16-v31) do not need to
    be preserved (or should be preserved by the caller). Additionally, only
    the bottom 64 bits of each value stored in v8-v15 need to be preserved"
 *)

let MODIFIABLE_SIMD_REGS = define
 `MODIFIABLE_SIMD_REGS =
    [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20; Q21;
      Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31]`;;

let MODIFIABLE_UPPER_SIMD_REGS = define
 `MODIFIABLE_UPPER_SIMD_REGS =
   [Q8 :> tophalf; Q9 :> tophalf; Q10 :> tophalf; Q11 :> tophalf;
    Q12 :> tophalf; Q13 :> tophalf; Q14 :> tophalf; Q15 :> tophalf]`;;

let MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI = REWRITE_RULE
    [SOME_FLAGS; MODIFIABLE_GPRS; MODIFIABLE_SIMD_REGS;
     MODIFIABLE_UPPER_SIMD_REGS]
 (new_definition `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI =
    MAYCHANGE [PC] ,, MAYCHANGE MODIFIABLE_GPRS ,,
    MAYCHANGE MODIFIABLE_SIMD_REGS ,,
    MAYCHANGE MODIFIABLE_UPPER_SIMD_REGS ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`);;

(* ------------------------------------------------------------------------- *)
(* Mask-creating version of a comparison-type operation.                     *)
(* ------------------------------------------------------------------------- *)

let masking = new_definition
 `(masking p:N word->N word->N word) x y = word_neg(word(bitval(p x y)))`;;

(* ------------------------------------------------------------------------- *)
(* General register-register instructions.                                   *)
(* ------------------------------------------------------------------------- *)

let arm_ADC = define
 `arm_ADC Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s
        and c = bitval(read CF s) in
        let d:N word = word_add (word_add m n) (word c) in
        (Rd := d) s`;;

let arm_ADCS = define
 `arm_ADCS Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s
        and c = bitval(read CF s) in
        let d:N word = word_add (word_add m n) (word c) in
        (Rd := d ,,
         NF := (ival d < &0) ,,
         ZF := (val d = 0) ,,
         CF := ~(val m + val n + c = val d) ,,
         VF := ~(ival m + ival n + &c = ival d)) s`;;

let arm_ADD = define
 `arm_ADD Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_add m n in
        (Rd := d) s`;;

let arm_ADD_VEC = define
 `arm_ADD_VEC Rd Rn Rm esize datasize =
    \s. let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 word_add n m
            else if esize = 32 then simd4 word_add n m
            else if esize = 16 then simd8 word_add n m
            else simd16 word_add n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 word_add n m
            else if esize = 16 then simd4 word_add n m
            else simd8 word_add n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_ABS_VEC = define
 `arm_ABS_VEC Rd Rn esize datasize =
    \s. let n = read Rn (s:armstate) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then usimd2 (\x. iword(abs(ival x))) n
            else if esize = 32 then usimd4 (\x. iword(abs(ival x))) n
            else if esize = 16 then usimd8 (\x. iword(abs(ival x))) n
            else usimd16 (\x. iword(abs(ival x))) n in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let d:(64)word =
            if esize = 32 then usimd2 (\x. iword(abs(ival x))) n
            else if esize = 16 then usimd4 (\x. iword(abs(ival x))) n
            else usimd8 (\x. iword(abs(ival x))) n in
          (Rd := word_zx d:(128)word) s`;;

let arm_NEG_VEC = define
 `arm_NEG_VEC Rd Rn esize datasize =
    \s. let n = read Rn (s:armstate) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then usimd2 word_neg n
            else if esize = 32 then usimd4 word_neg n
            else if esize = 16 then usimd8 word_neg n
            else usimd16 word_neg n in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let d:(64)word =
            if esize = 32 then usimd2 word_neg n
            else if esize = 16 then usimd4 word_neg n
            else usimd8 word_neg n in
          (Rd := word_zx d:(128)word) s`;;

let arm_ADDS = define
 `arm_ADDS Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_add m n in
        (Rd := d ,,
         NF := (ival d < &0) ,,
         ZF := (val d = 0) ,,
         CF := ~(val m + val n = val d) ,,
         VF := ~(ival m + ival n = ival d)) s`;;

let arm_ADR = define
 `arm_ADR Rd (off:21 word) =
    \s. let d = word_add (word_sub (read PC s) (word 4)) (word_sx off) in
        (Rd := d) s`;;

let arm_ADRP = define
 `arm_ADRP Rd (off:21 word) =
    \s. let pc0 = word_sub (read PC s) (word 4) in
        // get its 4KB(=2^12) page boundary
        let pc_page = word_and pc0 (word 0xFFFFFFFFFFFFF000) in
        let off0 = word_sx (word_join off (word 0:(12)word):(33)word) in
        let d = word_add pc_page off0 in
        (Rd := d) s`;;

let arm_AND = define
 `arm_AND Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_and m n in
        (Rd := d) s`;;

let arm_AND_VEC = define
 `arm_AND_VEC Rd Rn Rm datasize =
    \s. let m = read Rm s
        and n = read Rn s in
        if datasize = 128 then
          let d:(128)word = word_and m n in
          (Rd := d) s
        else
          let d:(64)word = word_subword (word_and m n) (0,64) in
          (Rd := word_zx d:(128)word) s`;;

let arm_ANDS = define
 `arm_ANDS Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_and m n in
        (Rd := d ,,
         NF := (ival d < &0) ,,
         ZF := (val d = 0) ,,
         CF := F ,,
         VF := F) s`;;

let arm_ASRV = define
 `arm_ASRV Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_jshr m n in
        (Rd := d) s`;;

(*** For unconditional branch the offset is encoded as a 26-bit word   ***)
(*** This is turned into a 28-bit word when multiplied by 4, then sx   ***)
(*** Note that this is a longer immediate than in conditional branches ***)

let arm_B = define
 `arm_B (off:28 word) =
    \s. let pc = word_sub (read PC s) (word 4) in
        let pc_next = word_add pc (word_sx off) in
        (PC := pc_next ,,
         events := CONS (EventJump (pc,pc_next,T)) (read events s)) s`;;

let arm_BFM = define
 `arm_BFM Rd Rn immr imms =
    \s:armstate.
      let x:N word = read Rn s
      and d:N word = read Rd s in
      let y:N word =
        if imms >= immr then
          word_insert d (0,(imms-immr)+1) (word_ushr x immr)
        else
          word_insert d (dimindex(:N) - immr,imms+1) x in
      (Rd := y) s`;;

let arm_BIC = define
 `arm_BIC Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_and m (word_not n) in
        (Rd := d) s`;;

let arm_BIC_VEC = define
 `arm_BIC_VEC Rd Rn Rm datasize =
    \s. let n = read Rn s
        and m = word_not(read Rm s) in
        if datasize = 128 then
          let d:(128)word = word_and n m in
          (Rd := d) s
        else
          let d:(64)word = word_subword (word_and n m) (0,64) in
          (Rd := word_zx d:(128)word) s`;;

let arm_BICS = define
 `arm_BICS Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_and m (word_not n) in
        (Rd := d ,,
         NF := (ival d < &0) ,,
         ZF := (val d = 0) ,,
         CF := F ,,
         VF := F) s`;;

let arm_BIT = define
 `arm_BIT Rd Rn Rm datasize =
    \s. let m = read Rm s
        and n = read Rn s
        and d = read Rd s in
        let out:(128)word = word_or (word_and d (word_not m)) (word_and n m) in
        if datasize = 128 then
          (Rd := out) s
        else
          let out':(64)word = word_subword out (0,64) in
          (Rd := word_zx out':(128)word) s`;;

let arm_BIF = define
 `arm_BIF Rd Rn Rm datasize =
    \s. let m = read Rm s
        and n = read Rn s
        and d = read Rd s in
        let out:(128)word = word_or (word_and d m) (word_and n (word_not m)) in
        if datasize = 128 then
          (Rd := out) s
        else
          let out':(64)word = word_subword out (0,64) in
          (Rd := word_zx out':(128)word) s`;;

let arm_BSL = define
 `arm_BSL Rd Rn Rm datasize =
    \s. let m = read Rm s
        and n = read Rn s
        and d = read Rd s in
        let out:(128)word = word_or (word_and n d) (word_and m (word_not d)) in
        if datasize = 128 then
          (Rd := out) s
        else
          let out':(64)word = word_subword out (0,64) in
          (Rd := word_zx out':(128)word) s`;;

(*** As with x86, we have relative and absolute versions of branch & link ***)
(*** The absolute one gives a natural way of handling linker-insertions.  ***)

let arm_BL = define
 `arm_BL (off:28 word) =
    \s. let pc_incr = read PC s in
        let pc = word_sub pc_incr (word 4) in
        let pc_next = word_add pc (word_sx off) in
        (X30 := pc_incr ,,
         PC := pc_next ,,
         events := CONS (EventJump (pc,pc_next,T)) (read events s)) s`;;

let arm_BL_ABSOLUTE = define
 `arm_BL_ABSOLUTE (target:64 word) =
    \s. let pc_incr = read PC s in
        let pc = word_sub pc_incr (word 4) in
        (X30 := pc_incr ,,
         PC := target ,,
         events := CONS (EventJump (pc,target,T)) (read events s)) s`;;

(*** For conditional branches, including CBZ and CBNZ the offset is       ***)
(*** encoded as a 19-bit word that's turned into a 21-bit word multiplied ***)
(*** by 4 then sign-extended.                                             ***)

let arm_Bcond = define
 `arm_Bcond cc (off:21 word) =
        \s. let pc = word_sub (read PC s) (word 4) in
            let taken = condition_semantics cc s in
            let pc_next = if taken
                   then word_add pc (word_sx off)
                   else read PC s in
            (PC := pc_next ,,
             events := CONS (EventJump (pc,pc_next,taken)) (read events s)) s`;;

let arm_CBNZ = define
 `arm_CBNZ Rt (off:21 word) =
        \s. let pc = word_sub (read PC s) (word 4) in
            let taken = ~(read Rt s = word 0) in
            let pc_next = if taken
                   then word_add pc (word_sx off)
                   else read PC s in
            (PC := pc_next ,,
             events := CONS (EventJump (pc,pc_next,taken)) (read events s)) s`;;

let arm_CBZ = define
 `arm_CBZ Rt (off:21 word)  =
        \s. let pc = word_sub (read PC s) (word 4) in
            let taken = (read Rt s = word 0) in
            let pc_next = if taken
                   then word_add pc (word_sx off)
                   else read PC s in
            (PC := pc_next ,,
             events := CONS (EventJump (pc,pc_next,taken)) (read events s)) s`;;

(*** TBZ/TBNZ test a single bit (bit n) of the operand register and branch ***)
(*** to a PC-relative target. The offset is encoded as a signed 14-bit      ***)
(*** word, multiplied by 4 (so represented here as a 16-bit word) then      ***)
(*** sign-extended, exactly as for the conditional branches above.          ***)

let arm_TBNZ = define
 `arm_TBNZ Rt (n:num) (off:16 word) =
        \s. let pc = word_sub (read PC s) (word 4) in
            let taken = bit n (read Rt s) in
            let pc_next = if taken
                   then word_add pc (word_sx off)
                   else read PC s in
            (PC := pc_next ,,
             events := CONS (EventJump (pc,pc_next,taken)) (read events s)) s`;;

let arm_TBZ = define
 `arm_TBZ Rt (n:num) (off:16 word) =
        \s. let pc = word_sub (read PC s) (word 4) in
            let taken = ~(bit n (read Rt s)) in
            let pc_next = if taken
                   then word_add pc (word_sx off)
                   else read PC s in
            (PC := pc_next ,,
             events := CONS (EventJump (pc,pc_next,taken)) (read events s)) s`;;

let arm_CCMN = define
 `arm_CCMN Rm Rn (nzcv:4 word) cc =
    \s. let m = read Rm s
        and n = read Rn s
        and p = condition_semantics cc s in
        let d:N word = word_add m n in
        (NF := (if p then ival d < &0 else bit 3 nzcv) ,,
         ZF := (if p then val d = 0 else bit 2 nzcv) ,,
         CF := (if p then ~(val m + val n = val d) else bit 1 nzcv) ,,
         VF := (if p then ~(ival m + ival n = ival d) else bit 0 nzcv)) s`;;

let arm_CCMP = define
 `arm_CCMP Rm Rn (nzcv:4 word) cc =
    \s. let m = read Rm s
        and n = read Rn s
        and p = condition_semantics cc s in
        let d:N word = word_sub m n in
        (NF := (if p then ival d < &0 else bit 3 nzcv) ,,
         ZF := (if p then val d = 0 else bit 2 nzcv) ,,
         CF := (if p then &(val m) - &(val n):int = &(val d)
                else bit 1 nzcv) ,,
         VF := (if p then ~(ival m - ival n = ival d) else bit 0 nzcv)) s`;;

let arm_CLZ = define
 `arm_CLZ Rd Rn =
        \s. (Rd := (word(word_clz (read Rn s:N word)):N word)) s`;;

let arm_CMHI_VEC = define
 `arm_CMHI_VEC Rd Rn Rm esize datasize =
    \s:armstate.
        let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 (masking word_ugt) n m
            else if esize = 32 then simd4 (masking word_ugt) n m
            else if esize = 16 then simd8 (masking word_ugt) n m
            else simd16 (masking word_ugt) n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 (masking word_ugt) n m
            else if esize = 16 then simd4 (masking word_ugt) n m
            else simd8 (masking word_ugt) n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_CMHS_VEC = define
 `arm_CMHS_VEC Rd Rn Rm esize datasize =
    \s:armstate.
        let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 (masking word_uge) n m
            else if esize = 32 then simd4 (masking word_uge) n m
            else if esize = 16 then simd8 (masking word_uge) n m
            else simd16 (masking word_uge) n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 (masking word_uge) n m
            else if esize = 16 then simd4 (masking word_uge) n m
            else simd8 (masking word_uge) n m in
          (Rd := word_zx d:(128)word) s`;;

(*** CMTST sets a lane to all ones if the lanes of Rn and Rm have a 1 bit ***)
(*** in common, i.e. their AND is nonzero, and to zero otherwise.         ***)

let word_tst = new_definition
 `(word_tst:N word->N word->bool) x y = ~(word_and x y = word 0)`;;

let arm_CMTST_VEC = define
 `arm_CMTST_VEC Rd Rn Rm esize datasize =
    \s:armstate.
        let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 (masking word_tst) n m
            else if esize = 32 then simd4 (masking word_tst) n m
            else if esize = 16 then simd8 (masking word_tst) n m
            else simd16 (masking word_tst) n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 (masking word_tst) n m
            else if esize = 16 then simd4 (masking word_tst) n m
            else simd8 (masking word_tst) n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_CMGE_VEC = define
 `arm_CMGE_VEC Rd Rn Rm esize datasize =
    \s:armstate.
        let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 (masking (\x y. ival x >= ival y)) n m
            else if esize = 32 then simd4 (masking (\x y. ival x >= ival y)) n m
            else if esize = 16 then simd8 (masking (\x y. ival x >= ival y)) n m
            else simd16 (masking (\x y. ival x >= ival y)) n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 (masking (\x y. ival x >= ival y)) n m
            else if esize = 16 then simd4 (masking (\x y. ival x >= ival y)) n m
            else simd8 (masking (\x y. ival x >= ival y)) n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_CMGT_VEC = define
 `arm_CMGT_VEC Rd Rn Rm esize datasize =
    \s:armstate.
        let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 (masking word_igt) n m
            else if esize = 32 then simd4 (masking word_igt) n m
            else if esize = 16 then simd8 (masking word_igt) n m
            else simd16 (masking word_igt) n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 (masking word_igt) n m
            else if esize = 16 then simd4 (masking word_igt) n m
            else simd8 (masking word_igt) n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_CMLE_VEC_ZERO = define
 `arm_CMLE_VEC_ZERO Rd Rn esize datasize =
    \s:armstate.
        let n = read Rn s in
        let z:(128)word = word 0 in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 (masking word_ile) n z
            else if esize = 32 then simd4 (masking word_ile) n z
            else if esize = 16 then simd8 (masking word_ile) n z
            else simd16 (masking word_ile) n z in
          (Rd := d) s
        else
          let n':(64)word = word_subword n (0,64) in
          let z':(64)word = word 0 in
          let d:(64)word =
            if esize = 32 then simd2 (masking word_ile) n' z'
            else if esize = 16 then simd4 (masking word_ile) n' z'
            else simd8 (masking word_ile) n' z' in
          (Rd := word_zx d:(128)word) s`;;

let arm_CNT = define
 `arm_CNT Rd Rn datasize =
    \s:armstate.
        let n = read Rn s in
        if datasize = 128 then
          let d:(128)word = usimd16 (word o word_popcount) n in
          (Rd := d) s
        else
          let n':int64 = word_subword n (0,64) in
          let d:int64 = usimd8 (word o word_popcount) n' in
          (Rd := word_zx d) s`;;

let arm_CSEL = define
 `arm_CSEL Rd Rn Rm cc =
        \s. (Rd := if condition_semantics cc s
                   then read Rn s
                   else read Rm s) s`;;

let arm_CSINC = define
 `arm_CSINC Rd Rn Rm cc =
        \s. (Rd := if condition_semantics cc s
                   then read Rn s
                   else word_add (read Rm s) (word 1)) s`;;

let arm_CSINV = define
 `arm_CSINV Rd Rn Rm cc =
        \s. (Rd := if condition_semantics cc s
                   then read Rn s
                   else word_not(read Rm s)) s`;;

let arm_CSNEG = define
 `arm_CSNEG Rd Rn Rm cc =
        \s. (Rd := if condition_semantics cc s
                   then read Rn s
                   else word_neg(read Rm s)) s`;;

(* DUP (general) *)
let arm_DUP_GEN = define
 `arm_DUP_GEN Rd Rn esize datasize =
    \s. let n:int64 = read Rn (s:armstate) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then word_duplicate n
            else if esize = 32 then word_duplicate (word_zx n:32 word)
            else if esize = 16 then word_duplicate (word_zx n:16 word)
            else word_duplicate (word_zx n:8 word) in
          (Rd := d) s
        else
          let d:64 word =
            if esize = 32 then word_duplicate (word_zx n:32 word)
            else if esize = 16 then word_duplicate (word_zx n:16 word)
            else word_duplicate (word_zx n:8 word) in
          (Rd := word_zx d:(128)word) s`;;

(*** DUP (element), scalar form (e.g. mov Dd, Vn.d[index]): extract the     ***)
(*** index-th esize-bit element of Rn and write it, zero-extended, to the      ***)
(*** 128-bit SIMD destination.  Distinct from the vector arm_DUP_ELEM.        ***)
let arm_DUP_ELEM_SCALAR = define
 `arm_DUP_ELEM_SCALAR Rd Rn idx esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let e:(64)word = word_subword n (idx * esize, esize) in
        (Rd := word_zx e:(128)word) s`;;

(*** DUP (element): broadcast a single esize-bit lane (index idx) of Vn        ***)
(*** across the destination.  esize is the element size; idx is the source     ***)
(*** lane index.  datasize is 64 or 128.                                       ***)
let arm_DUP_ELEM = define
 `arm_DUP_ELEM Rd Rn idx esize datasize =
    \s. let n:(128)word = read Rn (s:armstate) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then word_duplicate (word_subword n (64*idx,64):64 word)
            else if esize = 32 then word_duplicate (word_subword n (32*idx,32):32 word)
            else if esize = 16 then word_duplicate (word_subword n (16*idx,16):16 word)
            else word_duplicate (word_subword n (8*idx,8):8 word) in
          (Rd := d) s
        else
          let d:64 word =
            if esize = 32 then word_duplicate (word_subword n (32*idx,32):32 word)
            else if esize = 16 then word_duplicate (word_subword n (16*idx,16):16 word)
            else word_duplicate (word_subword n (8*idx,8):8 word) in
          (Rd := word_zx d:(128)word) s`;;

let arm_EON = define
 `arm_EON Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_xor m (word_not n) in
        (Rd := d) s`;;

let arm_EOR = define
 `arm_EOR Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_xor m n in
        (Rd := d) s`;;

let arm_EOR_VEC = define
 `arm_EOR_VEC Rd Rn Rm datasize =
    \s. let m = read Rm s
        and n = read Rn s in
        if datasize = 128 then
          let d:(128)word = word_xor m n in
          (Rd := d) s
        else
          let d:(64)word = word_subword (word_xor m n) (0,64) in
          (Rd := word_zx d:(128)word) s`;;

let arm_EXT = define
 `arm_EXT Rd Rn Rm pos =
    \s. let m:N word = read Rm s
        and n:N word = read Rn s in
        let mn:(N tybit0)word = word_join m n in
        let d:N word = word_subword mn (pos,dimindex(:N)):(N)word in
        (Rd := d) s`;;

(*** The lsb argument is forced modulo the wordsize here, but that should
 *** happen implicitly from the size of the immediate when using the decoder.
 ***)

let arm_EXTR = define
 `arm_EXTR Rd Rn Rm lsb =
    \s. let n:N word = read Rn s
        and m:N word = read Rm s
        and l = lsb MOD dimindex(:N) in
        let concat:(N tybit0)word = word_join n m in
        let d:N word = word_subword concat (l,dimindex(:N)) in
        (Rd := d) s`;;

let arm_FCSEL = define
 `arm_FCSEL Rd Rn Rm cc datasize =
   \s. let n:int128 = read Rn s
       and m:int128 = read Rm s
       and p = condition_semantics cc s in
       (Rd := word_subword (if p then n else m) (0,datasize)) s`;;

let arm_INS = define
 `arm_INS Rd Rn destindex srcindex esize datasize =
    \s:armstate.
        let d:int128 = read Rd s
        and n:int128 = read Rn s in
        let n':int128 = word_subword n (0,datasize) in
        let n'':int128 = word_subword n' (srcindex,esize) in
        let d':(128)word = word_insert d (destindex,esize) n'' in
        (Rd := d') s`;;

let arm_INS_GEN = define
 `arm_INS_GEN Rd Rn ix esize =
    \s:armstate.
        let d:int128 = read Rd s
        and n:N word = read Rn s in
        let d':int128 = word_insert d (ix,esize) n in
        (Rd := d') s`;;

let arm_LSLV = define
 `arm_LSLV Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_jshl m n in
        (Rd := d) s`;;

let arm_LSRV = define
 `arm_LSRV Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_jushr m n in
        (Rd := d) s`;;

let arm_MADD = define
 `arm_MADD Rd Rn Rm Ra =
    \s. let n:N word = read Rn s
        and m:N word = read Rm s
        and a:N word = read Ra s in
        let d:N word = word(val a + val n * val m) in
        (Rd := d) s`;;

let arm_MLS_VEC = define
 `arm_MLS_VEC Rd Rn Rm esize datasize =
    \s. let d = read Rd s
        and n = read Rn s
        and m = read Rm s in
        if datasize = 128 then
          let d':(128)word =
            if esize = 32 then simd4 word_sub d (simd4 word_mul n m)
            else if esize = 16 then simd8 word_sub d (simd8 word_mul n m)
            else simd16 word_sub d (simd16 word_mul n m) in
          (Rd := d') s
        else
          let d:(64)word = word_subword d (0,64)
          and n:(64)word = word_subword n (0,64)
          and m:(64)word = word_subword m (0,64) in
          let d':(64)word =
            if esize = 32 then simd2 word_sub d (simd2 word_mul n m)
            else if esize = 16 then simd4 word_sub d (simd4 word_mul n m)
            else simd8 word_sub d (simd8 word_mul n m) in
          (Rd := word_zx d':(128)word) (s:armstate)`;;

let arm_MLA_VEC = define
 `arm_MLA_VEC Rd Rn Rm esize datasize =
    \s. let d = read Rd s
        and n = read Rn s
        and m = read Rm s in
        if datasize = 128 then
          let d':(128)word =
            if esize = 32 then simd4 word_add d (simd4 word_mul n m)
            else if esize = 16 then simd8 word_add d (simd8 word_mul n m)
            else simd16 word_add d (simd16 word_mul n m) in
          (Rd := d') s
        else
          let d:(64)word = word_subword d (0,64)
          and n:(64)word = word_subword n (0,64)
          and m:(64)word = word_subword m (0,64) in
          let d':(64)word =
            if esize = 32 then simd2 word_add d (simd2 word_mul n m)
            else if esize = 16 then simd4 word_add d (simd4 word_mul n m)
            else simd8 word_add d (simd8 word_mul n m) in
          (Rd := word_zx d':(128)word) (s:armstate)`;;

let arm_MOVI = define
 `arm_MOVI (Rd:(armstate,N word)component) (imm:int64) =
    \s. let immN:N word = if dimindex(:N) = 128
          then word_join imm imm:(N)word
          else word (val imm):(N)word // identity
        in
        (Rd := immN) s`;;

let arm_MOVK = define
 `arm_MOVK (Rd:(armstate,N word)component) (imm:int16) pos =
    Rd :> subword(pos,16) := imm`;;

let arm_MOVN = define
 `arm_MOVN (Rd:(armstate,N word)component) (imm:int16) pos =
    Rd := word_not (word (val imm * 2 EXP pos))`;;

let arm_MOVZ = define
 `arm_MOVZ (Rd:(armstate,N word)component) (imm:int16) pos =
    Rd := word (val imm * 2 EXP pos)`;;

let arm_FMOV_FtoI = define
 `arm_FMOV_FtoI Rd Rn (part:num) esize  =
    \s. let n:(128)word = read Rn s in
        let intval = word_subword n (part*esize,esize) in
        (Rd := intval) s
    `;;

let arm_FMOV_ItoF = define
 `arm_FMOV_ItoF Rd (Rn:(armstate,N word)component) (part:num) =
    \s. let fltval:N word = read Rn s in
        let d:(128)word = read Rd s in
        if part = 0
        then (Rd := word_zx fltval:(128)word) s
        else (Rd := word_insert d (64, 64) fltval) s
    `;;

let arm_MSUB = define
 `arm_MSUB Rd Rn Rm Ra =
    \s. let n:N word = read Rn s
        and m:N word = read Rm s
        and a:N word = read Ra s in
        let d:N word = iword(ival a - ival n * ival m) in
        (Rd := d) s`;;

let arm_MUL_VEC = define
 `arm_MUL_VEC Rd Rn Rm esize datasize =
    \s. let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 32 then simd4 word_mul n m
            else if esize = 16 then simd8 word_mul n m
            else simd16 word_mul n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 word_mul n m
            else if esize = 16 then simd4 word_mul n m
            else simd8 word_mul n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_PMUL_VEC = define
 `arm_PMUL_VEC Rd Rn Rm datasize =
    \s. let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word = simd16 word_pmul n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word = simd8 word_pmul n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_NOP = new_definition
  `arm_NOP = \s s':armstate. s = s'`;;

(*** This is the BTI instruction (BTI c), the landing pad emitted at entry
 *** points by AARCH64_VALID_CALL_TARGET, treated as a NOP. That is exactly how
 *** it behaves on machines without BTI enabled, and we do not model the
 *** restrictions imposed when it is: those arguably belong on the indirect
 *** branches themselves, of which there are none in s2n-bignum. It gets its own
 *** constant rather than reusing arm_NOP so machine-code literals distinguish a
 *** landing pad from padding, as x86_ENDBR64 does.
 ***)

let arm_BTI = new_definition
  `arm_BTI = \s s':armstate. s = s'`;;

let arm_ORN = define
 `arm_ORN Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_or m (word_not n) in
        (Rd := d) s`;;

let arm_ORR = define
 `arm_ORR Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_or m n in
        (Rd := d) s`;;

let arm_ORR_VEC = define
 `arm_ORR_VEC Rd Rn Rm datasize =
    \s. let m = read Rm s
        and n = read Rn s in
        if datasize = 128 then
          let d:(128)word = word_or m n in
          (Rd := d) s
        else
          let d:(64)word = word_subword (word_or m n) (0,64) in
          (Rd := word_zx d:(128)word) s`;;

(*** The default RET uses X30. ***)

let arm_RET = define
 `arm_RET Rn =
    \s. let pc = word_sub (read PC s) (word 4) in
        let pc_next = read Rn s in
        (PC := pc_next ,,
         events := CONS (EventJump (pc,pc_next,T)) (read events s)) s`;;

(*** BR is the same as RET except for the hint to branch prediction ***)

let arm_BR = define
 `arm_BR Rn =
    \s. let pc = word_sub (read PC s) (word 4) in
        let pc_next = read Rn s in
        (PC := pc_next ,,
         events := CONS (EventJump (pc,pc_next,T)) (read events s)) s`;;

let arm_REV = define
 `arm_REV Rd Rn =
    \s. let n = read Rn s in
        let d = word_bytereverse n in
        (Rd := d) s`;;

let arm_REV64_VEC = define
 `arm_REV64_VEC Rd Rn esize datasize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let n_reversed32 = usimd2 (\x. word_join
          (word_subword x (0,32):(32)word) (word_subword x (32,32):(32)word)
          : (64)word) n in
        let n_reversed16 = usimd4 (\x. word_join
          (word_subword x (0,16):(16)word) (word_subword x (16,16):(16)word)
          : (32)word) n_reversed32 in
        let n_reversed8 = usimd8 (\x. word_join
          (word_subword x (0,8):(8)word) (word_subword x (8,8):(8)word)
          : (16)word) n_reversed16 in
        let d:(128)word =
          if esize = 32 then n_reversed32
          else if esize = 16 then n_reversed16
          else n_reversed8 in
        if datasize = 128 then (Rd := d) s
        else (Rd := word_zx (word_subword d (0,64):(64)word):(128)word) s`;;

let arm_REV32_VEC = define
 `arm_REV32_VEC Rd Rn esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let n_reversed = usimd4 (word_reversefields esize) n in
        (Rd := n_reversed) s`;;

let arm_RORV = define
 `arm_RORV Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_jror m n in
        (Rd := d) s`;;

(*** Note that the carry flag is inverted for subtractions ***)
(*** Flag set means no borrow, flag clear means borrow.    ***)
(*** The (signed) overflow flag is as usual.               ***)

let arm_SBC = define
 `arm_SBC Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s
        and c = bitval(~read CF s) in
        let d:N word = word_sub m (word_add n (word c)) in
        (Rd := d) s`;;

let arm_SBCS = define
 `arm_SBCS Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s
        and c = bitval(~read CF s) in
        let d:N word = word_sub m (word_add n (word c)) in
        (Rd := d ,,
         NF := (ival d < &0) ,,
         ZF := (val d = 0) ,,
         CF := (&(val m) - (&(val n) + &c):int = &(val d)) ,,
         VF := ~(ival m - (ival n + &c) = ival d)) s`;;

let arm_SBFM = define
 `arm_SBFM Rd Rn immr imms =
    \s. let x:N word = read Rn (s:armstate) in
        let y:N word =
          if imms >= immr then
            word_sxfrom (imms - immr) (word_subword x (immr,(imms-immr)+1))
          else
            word_sxfrom (dimindex(:N) - (immr - imms))
             (word_shl (word_subword x (0,imms+1)) (dimindex(:N) - immr)) in
        (Rd := y) s`;;

let arm_SHL_VEC = define
 `arm_SHL_VEC Rd Rn amt esize datasize =
    \s. let n = read Rn s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then usimd2 (\x. word_shl x amt) n
            else if esize = 32 then usimd4 (\x. word_shl x amt) n
            else if esize = 16 then usimd8 (\x. word_shl x amt) n
            else usimd16 (\x. word_shl x amt) n in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let d:(64)word =
            if esize = 64 then word_shl n amt
            else if esize = 32 then usimd2 (\x. word_shl x amt) n
            else if esize = 16 then usimd4 (\x. word_shl x amt) n
            else usimd8 (\x. word_shl x amt) n in
          (Rd := word_zx d:(128)word) s`;;

let word_ishr_round = new_definition
 `(word_ishr_round:N word ->num->N word) x n =
  iword((ival x + &2 pow n div &2) div (&2 pow n))`;;

let arm_SRSHR_VEC = define
 `arm_SRSHR_VEC Rd Rn amt esize datasize =
    \s. let n = read Rn (s:armstate) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then usimd2 (\x. word_ishr_round x amt) n
            else if esize = 32 then usimd4 (\x. word_ishr_round x amt) n
            else if esize = 16 then usimd8 (\x. word_ishr_round x amt) n
            else usimd16 (\x. word_ishr_round x amt) n in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let d:(64)word =
            if esize = 32 then usimd2 (\x. word_ishr_round x amt) n
            else if esize = 16 then usimd4 (\x. word_ishr_round x amt) n
            else usimd8 (\x. word_ishr_round x amt) n in
          (Rd := word_zx d:(128)word) s`;;

let word_ushr_round = new_definition
 `(word_ushr_round:N word->num->N word) x n =
  word((val x + 2 EXP n DIV 2) DIV 2 EXP n)`;;

let arm_URSHR_VEC = define
 `arm_URSHR_VEC Rd Rn amt esize datasize =
    \s. let n = read Rn (s:armstate) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then usimd2 (\x. word_ushr_round x amt) n
            else if esize = 32 then usimd4 (\x. word_ushr_round x amt) n
            else if esize = 16 then usimd8 (\x. word_ushr_round x amt) n
            else usimd16 (\x. word_ushr_round x amt) n in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let d:(64)word =
            if esize = 32 then usimd2 (\x. word_ushr_round x amt) n
            else if esize = 16 then usimd4 (\x. word_ushr_round x amt) n
            else usimd8 (\x. word_ushr_round x amt) n in
          (Rd := word_zx d:(128)word) s`;;

let arm_SSHR_VEC = define
 `arm_SSHR_VEC Rd Rn amt esize datasize =
    \s. let n = read Rn (s:armstate) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then usimd2 (\x. word_ishr x amt) n
            else if esize = 32 then usimd4 (\x. word_ishr x amt) n
            else if esize = 16 then usimd8 (\x. word_ishr x amt) n
            else usimd16 (\x. word_ishr x amt) n in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let d:(64)word =
            if esize = 32 then usimd2 (\x. word_ishr x amt) n
            else if esize = 16 then usimd4 (\x. word_ishr x amt) n
            else usimd8 (\x. word_ishr x amt) n in
          (Rd := word_zx d:(128)word) s`;;

(* SLI (vector) *)
let arm_SLI_VEC = define
 `arm_SLI_VEC Rd Rn shiftamnt datasize esize =
    \s. let n:(128)word = read Rn s
        and d:(128)word = read Rd s in
        let mask = (2 EXP shiftamnt) - 1 in
        let op8  = (\ni (di:  8 word). word_or (word_shl ni shiftamnt) (word_and di (word mask))) in
        let op16 = (\ni (di: 16 word). word_or (word_shl ni shiftamnt) (word_and di (word mask))) in
        let op32 = (\ni (di: 32 word). word_or (word_shl ni shiftamnt) (word_and di (word mask))) in
        let op64 = (\ni (di: 64 word). word_or (word_shl ni shiftamnt) (word_and di (word mask))) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 op64 n d
            else if esize = 32 then simd4 op32 n d
            else if esize = 16 then simd8 op16 n d
            else simd16 op8 n d in
          (Rd := d) s
        else
        let n:(64)word = word_subword n (0, 64) in
        let d:(64)word = word_subword d (0, 64) in
          let d:(64)word =
            if esize = 32 then simd2 op32 n d
            else if esize = 16 then simd4 op16 n d
            else simd8 op8 n d in
          (Rd := word_zx d:(128)word) s`;;

(* SRI (vector) *)
let arm_SRI_VEC = define
 `arm_SRI_VEC Rd Rn shiftamnt esize datasize =
   \s. let n:(128)word = read Rn s in
       let d:(128)word = read Rd s in
       let mask = (2 EXP (esize - shiftamnt)) - 1 in
       if datasize = 128 then
         let d:(128)word = if esize = 64 then
             simd2 (\ni di. word_or
               (word_ushr ni shiftamnt) (word_and di (word_not (word mask)))) n d
           else if esize = 32 then
             simd4 (\ni di. word_or
               (word_ushr ni shiftamnt) (word_and di (word_not (word mask)))) n d
           else if esize = 16 then
             simd8 (\ni di. word_or
               (word_ushr ni shiftamnt) (word_and di (word_not (word mask)))) n d
           else
             simd16 (\ni di. word_or
               (word_ushr ni shiftamnt) (word_and di (word_not (word mask)))) n d in
         (Rd := d) s
       else
         let nd:(64)word = word_subword n (0, 64) in
         let dd:(64)word = word_subword d (0, 64) in
         let dd:(64)word = if esize = 32 then
             simd2 (\ni di. word_or
               (word_ushr ni shiftamnt) (word_and di (word_not (word mask)))) nd dd
           else if esize = 16 then
             simd4 (\ni di. word_or
               (word_ushr ni shiftamnt) (word_and di (word_not (word mask)))) nd dd
           else
             simd8 (\ni di. word_or
               (word_ushr ni shiftamnt) (word_and di (word_not (word mask)))) nd dd in
         (Rd := word_zx dd:(128)word) s`;;

let arm_SHRN = define
 `arm_SHRN Rd Rn amnt esize = // esize is Rd's element size
    \s. let n:(128)word = read Rn s in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\(x:(64)word).
              word_subword (word_ushr x amnt) (0,32):(32)word) n
          else if esize = 16 then
            usimd4 (\(x:(32)word).
              word_subword (word_ushr x amnt) (0,16):(16)word) n
          else // esize = 8
            usimd8 (\(x:(16)word).
              word_subword (word_ushr x amnt) (0,8):(8)word) n in
        // equivalent to word_zx res:(128)word, but use word_subword instead
        (Rd := word_subword res (0,128)) s`;;

(*** SHRN2: same shift-right-narrow as SHRN but the narrowed lanes are        ***)
(*** written into the HIGH 64 bits of Vd, preserving its low 64 bits.         ***)
(*** esize is Rd's (destination, narrow) element size.                        ***)
let arm_SHRN2 = define
 `arm_SHRN2 Rd Rn amnt esize = // esize is Rd's element size
    \s. let n:(128)word = read Rn s in
        let d:(128)word = read Rd s in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\(x:(64)word).
              word_subword (word_ushr x amnt) (0,32):(32)word) n
          else if esize = 16 then
            usimd4 (\(x:(32)word).
              word_subword (word_ushr x amnt) (0,16):(16)word) n
          else // esize = 8
            usimd8 (\(x:(16)word).
              word_subword (word_ushr x amnt) (0,8):(8)word) n in
        (Rd := word_join res (word_subword d (0,64):(64)word):(128)word) s`;;

(* ------------------------------------------------------------------------- *)
(* Saturating / rounding narrowing shift-right helpers (per-lane).           *)
(*                                                                           *)
(* In each case x:(N)word is a wide source lane and the result is a narrow   *)
(* (M)word lane (M = N DIV 2).                                               *)
(*                                                                           *)
(*   word_uqshrun:  SQSHRUN  - signed source, arithmetic shift right by      *)
(*                  shift, clamp into the UNSIGNED narrow range [0,2^M-1].   *)
(*   word_uqrshrun: SQRSHRUN - as above but add the rounding constant        *)
(*                  2^(shift-1) before the (rounding) shift, then clamp.     *)
(*   word_rshrn:    RSHRN    - rounding shift right then truncate to the     *)
(*                  low M bits (NO saturation): treat the source bits as an  *)
(*                  unsigned value, add 2^(shift-1), shift right, keep low M.*)
(* ------------------------------------------------------------------------- *)

let word_uqshrun = new_definition
 `(word_uqshrun:(N)word->num->(M)word) x shift =
    let v = ival x div (&2 pow shift) in
    if v < &0 then word 0
    else if v > &2 pow dimindex(:M) - &1 then word(2 EXP dimindex(:M) - 1)
    else iword v`;;

let word_uqrshrun = new_definition
 `(word_uqrshrun:(N)word->num->(M)word) x shift =
    let v = (ival x + &2 pow (shift - 1)) div (&2 pow shift) in
    if v < &0 then word 0
    else if v > &2 pow dimindex(:M) - &1 then word(2 EXP dimindex(:M) - 1)
    else iword v`;;

let word_rshrn = new_definition
 `(word_rshrn:(N)word->num->(M)word) x shift =
    word((val x + 2 EXP (shift - 1)) DIV (2 EXP shift))`;;

(* SQSHRUN: signed saturating shift right unsigned narrow (Q=0, low half). *)
let arm_SQSHRUN = define
 `arm_SQSHRUN Rd Rn amnt esize = // esize is Rd's element size
    \s. let n:(128)word = read Rn (s:armstate) in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\(x:(64)word). word_uqshrun x amnt:(32)word) n
          else if esize = 16 then
            usimd4 (\(x:(32)word). word_uqshrun x amnt:(16)word) n
          else // esize = 8
            usimd8 (\(x:(16)word). word_uqshrun x amnt:(8)word) n in
        (Rd := word_subword res (0,128)) s`;;

(* SQSHRUN2: as SQSHRUN but writes the upper 64 bits, preserving the low. *)
let arm_SQSHRUN2 = define
 `arm_SQSHRUN2 Rd Rn amnt esize = // esize is Rd's element size
    \s. let n:(128)word = read Rn (s:armstate) in
        let d:(128)word = read Rd s in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\(x:(64)word). word_uqshrun x amnt:(32)word) n
          else if esize = 16 then
            usimd4 (\(x:(32)word). word_uqshrun x amnt:(16)word) n
          else // esize = 8
            usimd8 (\(x:(16)word). word_uqshrun x amnt:(8)word) n in
        (Rd := word_join res (word_subword d (0,64):(64)word):(128)word) s`;;

(* SQRSHRUN: signed saturating ROUNDING shift right unsigned narrow. *)
let arm_SQRSHRUN = define
 `arm_SQRSHRUN Rd Rn amnt esize = // esize is Rd's element size
    \s. let n:(128)word = read Rn (s:armstate) in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\(x:(64)word). word_uqrshrun x amnt:(32)word) n
          else if esize = 16 then
            usimd4 (\(x:(32)word). word_uqrshrun x amnt:(16)word) n
          else // esize = 8
            usimd8 (\(x:(16)word). word_uqrshrun x amnt:(8)word) n in
        (Rd := word_subword res (0,128)) s`;;

(* SQRSHRUN2: as SQRSHRUN but writes the upper 64 bits, preserving the low. *)
let arm_SQRSHRUN2 = define
 `arm_SQRSHRUN2 Rd Rn amnt esize = // esize is Rd's element size
    \s. let n:(128)word = read Rn (s:armstate) in
        let d:(128)word = read Rd s in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\(x:(64)word). word_uqrshrun x amnt:(32)word) n
          else if esize = 16 then
            usimd4 (\(x:(32)word). word_uqrshrun x amnt:(16)word) n
          else // esize = 8
            usimd8 (\(x:(16)word). word_uqrshrun x amnt:(8)word) n in
        (Rd := word_join res (word_subword d (0,64):(64)word):(128)word) s`;;

(* RSHRN: rounding shift right narrow (no saturation, truncated). *)
let arm_RSHRN = define
 `arm_RSHRN Rd Rn amnt esize = // esize is Rd's element size
    \s. let n:(128)word = read Rn (s:armstate) in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\(x:(64)word). word_rshrn x amnt:(32)word) n
          else if esize = 16 then
            usimd4 (\(x:(32)word). word_rshrn x amnt:(16)word) n
          else // esize = 8
            usimd8 (\(x:(16)word). word_rshrn x amnt:(8)word) n in
        (Rd := word_subword res (0,128)) s`;;

(* RSHRN2: as RSHRN but writes the upper 64 bits, preserving the low. *)
let arm_RSHRN2 = define
 `arm_RSHRN2 Rd Rn amnt esize = // esize is Rd's element size
    \s. let n:(128)word = read Rn (s:armstate) in
        let d:(128)word = read Rd s in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\(x:(64)word). word_rshrn x amnt:(32)word) n
          else if esize = 16 then
            usimd4 (\(x:(32)word). word_rshrn x amnt:(16)word) n
          else // esize = 8
            usimd8 (\(x:(16)word). word_rshrn x amnt:(8)word) n in
        (Rd := word_join res (word_subword d (0,64):(64)word):(128)word) s`;;

let arm_SMADDL = define
 `arm_SMADDL Rd Rn Rm Ra =
    \s. let n:int32 = read Rn (s:armstate)
        and m:int32 = read Rm s
        and a:int64 = read Ra s in
        let d:int64 = iword(ival a + ival n * ival m) in
        (Rd := d) s`;;

let arm_SMSUBL = define
 `arm_SMSUBL Rd Rn Rm Ra =
    \s. let n:int32 = read Rn (s:armstate)
        and m:int32 = read Rm s
        and a:int64 = read Ra s in
        let d:int64 = iword(ival a - ival n * ival m) in
        (Rd := d) s`;;

let arm_SMULH = define
 `arm_SMULH Rd Rn Rm =
    \s. let n:N word = read Rn (s:armstate)
        and m:N word = read Rm s in
        let d:N word = iword((ival n * ival m) div (&2 pow dimindex(:N))) in
        (Rd := d) s`;;

let word_2smulh = define
 `(word_2smulh:N word->N word->N word) x y =
  iword_saturate((&2 * ival x * ival y) div &2 pow dimindex(:N))`;;

let arm_SQDMULH_VEC = define
 `arm_SQDMULH_VEC Rd Rn Rm esize datasize =
    \s. let n = read Rn (s:armstate)
        and m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 32 then simd4 word_2smulh n m
            else if esize = 16 then simd8 word_2smulh n m
            else simd16 word_2smulh n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 word_2smulh n m
            else if esize = 16 then simd4 word_2smulh n m
            else simd8 word_2smulh n m in
          (Rd := word_zx d:(128)word) s`;;

let word_2smulh_round = define
 `(word_2smulh_round:N word->N word->N word) x y =
    iword_saturate((&2 * ival x * ival y + &2 pow (dimindex(:N) - 1)) div
                    &2 pow dimindex(:N))`;;

let arm_SQRDMULH_VEC = define
 `arm_SQRDMULH_VEC Rd Rn Rm esize datasize =
    \s. let n = read Rn (s:armstate)
        and m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 32 then simd4 word_2smulh_round n m
            else if esize = 16 then simd8 word_2smulh_round n m
            else simd16 word_2smulh_round n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 word_2smulh_round n m
            else if esize = 16 then simd4 word_2smulh_round n m
            else simd8 word_2smulh_round n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_SUB = define
 `arm_SUB Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_sub m n in
        (Rd := d) s`;;

let arm_SUB_VEC = define
 `arm_SUB_VEC Rd Rn Rm esize datasize =
    \s. let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 word_sub n m
            else if esize = 32 then simd4 word_sub n m
            else if esize = 16 then simd8 word_sub n m
            else simd16 word_sub n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 word_sub n m
            else if esize = 16 then simd4 word_sub n m
            else simd8 word_sub n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_SUBS = define
 `arm_SUBS Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:N word = word_sub m n in
        (Rd := d ,,
         NF := (ival d < &0) ,,
         ZF := (val d = 0) ,,
         CF := (&(val m) - &(val n):int = &(val d)) ,,
         VF := ~(ival m - ival n = ival d)) s`;;

let arm_UADDLP = define
 `arm_UADDLP Rd Rn esize =
    \s. let n = read Rn (s:armstate) in
        if esize = 32 then
          let res = usimd2
            (\x. word_add (word_zx (word_subword x (0,32):(32)word):(64)word)
                          (word_zx (word_subword x (32,32):(32)word):(64)word)) n in
          (Rd := res) s
        else if esize = 16 then
          let res = usimd4
            (\x. word_add (word_zx (word_subword x (0,16):(32)word):(32)word)
                          (word_zx (word_subword x (16,16):(32)word):(32)word)) n in
          (Rd := res) s
        else // esize=8
          let res = usimd8
            (\x. word_add (word_zx (word_subword x (0,8):(32)word):(16)word)
                          (word_zx (word_subword x (8,8):(32)word):(16)word)) n in
          (Rd := res) s`;;

let arm_UMIN_VEC = define
 `arm_UMIN_VEC Rd Rn Rm esize datasize =
    \s:armstate.
        let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 word_umin n m
            else if esize = 32 then simd4 word_umin n m
            else if esize = 16 then simd8 word_umin n m
            else simd16 word_umin n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 word_umin n m
            else if esize = 16 then simd4 word_umin n m
            else simd8 word_umin n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_UADDLV = define
 `arm_UADDLV Rd Rn elements esize =
    \s:armstate.
        let n:128 word = read Rn s in
        let d = nsum (0..elements-1)
                    (\i. val(word_subword n (esize*i,esize):int128)) in
         (Rd := (word d:128 word)) s`;;

let NEUTRAL_MAX = prove
 (`neutral MAX = 0`,
  REWRITE_TAC[neutral] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  REWRITE_TAC[] THEN
  GEN_TAC THEN EQ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN ARITH_TAC);;

let MONOIDAL_MAX = prove
 (`monoidal MAX`,
  REWRITE_TAC[monoidal; NEUTRAL_MAX] THEN ARITH_TAC);;

let ITERATE_MAX_CLAUSES =
  REWRITE_RULE[NEUTRAL_MAX] (MATCH_MP ITERATE_CLAUSES MONOIDAL_MAX);;

let EXPAND_ITERATE_MAX_CONV =
  let [pth_0; pth_1; pth_2] = (CONJUNCTS o prove)
   (`(n < m ==> iterate MAX (m..n) f = 0) /\
     iterate MAX (m..m) f = f m /\
     (m <= n ==> iterate MAX (m..n) f = MAX (f m) (iterate MAX (m + 1..n) f))`,
    SIMP_TAC[GSYM NUMSEG_EMPTY; ITERATE_MAX_CLAUSES;
             MATCH_MP ITERATE_SING MONOIDAL_MAX; NUMSEG_SING;
             GSYM NUMSEG_LREC; FINITE_NUMSEG; IN_NUMSEG] THEN
    ARITH_TAC)
  and ns_tm = `..` and f_tm = `f:num->num`
  and m_tm = `m:num` and n_tm = `n:num` in
  let rec conv tm =
    let smn,ftm = dest_comb tm in
    let s,mn = dest_comb smn in
    let mtm,ntm = dest_binop ns_tm mn in
    let m = dest_numeral mtm and n = dest_numeral ntm in
    if n < m then
      let th1 = INST [ftm,f_tm; mtm,m_tm; ntm,n_tm] pth_0 in
      MP th1 (EQT_ELIM(NUM_LT_CONV(lhand(concl th1))))
    else if n = m then CONV_RULE (RAND_CONV(TRY_CONV BETA_CONV))
                                 (INST [ftm,f_tm; mtm,m_tm] pth_1)
    else
      let th1 = INST [ftm,f_tm; mtm,m_tm; ntm,n_tm] pth_2 in
      let th2 = MP th1 (EQT_ELIM(NUM_LE_CONV(lhand(concl th1)))) in
      CONV_RULE (RAND_CONV(COMB2_CONV (RAND_CONV(TRY_CONV BETA_CONV))
       (LAND_CONV(LAND_CONV NUM_ADD_CONV) THENC conv))) th2 in
  conv;;

let arm_UMAXV = define
 `arm_UMAXV Rd Rn elements esize =
    \s:armstate.
        let n:128 word = read Rn s in
        let d = iterate MAX (0..elements-1)
                    (\i. val(word_subword n (esize*i,esize):int128)) in
        (Rd := (word d:128 word)) s`;;

let arm_UBFM = define
 `arm_UBFM Rd Rn immr imms =
    \s. let x:N word = read Rn (s:armstate) in
        let y:N word =
          if imms >= immr then word_subword x (immr,(imms-immr)+1)
          else word_shl (word_subword x (0,imms+1)) (dimindex(:N) - immr) in
        (Rd := y) s`;;

let arm_UMADDL = define
 `arm_UMADDL Rd Rn Rm Ra =
    \s. let n:int32 = read Rn (s:armstate)
        and m:int32 = read Rm s
        and a:int64 = read Ra s in
        let d:int64 = word(val a + val n * val m) in
        (Rd := d) s`;;

let arm_UMLAL_VEC = define
 `arm_UMLAL_VEC Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let d:(128)word = read Rd (s:armstate) in
        let nlow:(64)word = word_subword n (0,64) in
        let mlow:(64)word = word_subword m (0,64) in
        if esize = 32 then
          let nlowzx = usimd2 (word_zx:(32)word->(64)word) nlow in
          let mlowzx = usimd2 (word_zx:(32)word->(64)word) mlow in
          (Rd := simd2 word_add (simd2 word_mul nlowzx mlowzx) d) s
        else if esize = 16 then
          let nlowzx = usimd4 (word_zx:(16)word->(32)word) nlow in
          let mlowzx = usimd4 (word_zx:(16)word->(32)word) mlow in
          (Rd := simd4 word_add (simd4 word_mul nlowzx mlowzx) d) s
        else // esize=8
          let nlowzx = usimd8 (word_zx:(8)word->(16)word) nlow in
          let mlowzx = usimd8 (word_zx:(8)word->(16)word) mlow in
          (Rd := simd8 word_add (simd8 word_mul nlowzx mlowzx) d) s`;;

let arm_UMLAL2_VEC = define
 `arm_UMLAL2_VEC Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let d:(128)word = read Rd (s:armstate) in
        let nhi:(64)word = word_subword n (64,64) in
        let mhi:(64)word = word_subword m (64,64) in
        if esize = 32 then
          let nhizx = usimd2 (word_zx:(32)word->(64)word) nhi in
          let mhizx = usimd2 (word_zx:(32)word->(64)word) mhi in
          (Rd := simd2 word_add (simd2 word_mul nhizx mhizx) d) s
        else if esize = 16 then
          let nhizx = usimd4 (word_zx:(16)word->(32)word) nhi in
          let mhizx = usimd4 (word_zx:(16)word->(32)word) mhi in
          (Rd := simd4 word_add (simd4 word_mul nhizx mhizx) d) s
        else // esize=8
          let nhizx = usimd8 (word_zx:(8)word->(16)word) nhi in
          let mhizx = usimd8 (word_zx:(8)word->(16)word) mhi in
          (Rd := simd8 word_add (simd8 word_mul nhizx mhizx) d) s`;;

let arm_UMLSL_VEC = define
 `arm_UMLSL_VEC Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let d:(128)word = read Rd (s:armstate) in
        let nlow:(64)word = word_subword n (0,64) in
        let mlow:(64)word = word_subword m (0,64) in
        if esize = 32 then
          let nlowzx = usimd2 (word_zx:(32)word->(64)word) nlow in
          let mlowzx = usimd2 (word_zx:(32)word->(64)word) mlow in
          (Rd := simd2 word_sub d (simd2 word_mul nlowzx mlowzx)) s
        else if esize = 16 then
          let nlowzx = usimd4 (word_zx:(16)word->(32)word) nlow in
          let mlowzx = usimd4 (word_zx:(16)word->(32)word) mlow in
          (Rd := simd4 word_sub d (simd4 word_mul nlowzx mlowzx)) s
        else // esize=8
          let nlowzx = usimd8 (word_zx:(8)word->(16)word) nlow in
          let mlowzx = usimd8 (word_zx:(8)word->(16)word) mlow in
          (Rd := simd8 word_sub d (simd8 word_mul nlowzx mlowzx)) s`;;

let arm_UMLSL2_VEC = define
 `arm_UMLSL2_VEC Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let d:(128)word = read Rd (s:armstate) in
        let nhi:(64)word = word_subword n (64,64) in
        let mhi:(64)word = word_subword m (64,64) in
        if esize = 32 then
          let nhizx = usimd2 (word_zx:(32)word->(64)word) nhi in
          let mhizx = usimd2 (word_zx:(32)word->(64)word) mhi in
          (Rd := simd2 word_sub d (simd2 word_mul nhizx mhizx)) s
        else if esize = 16 then
          let nhizx = usimd4 (word_zx:(16)word->(32)word) nhi in
          let mhizx = usimd4 (word_zx:(16)word->(32)word) mhi in
          (Rd := simd4 word_sub d (simd4 word_mul nhizx mhizx)) s
        else // esize=8
          let nhizx = usimd8 (word_zx:(8)word->(16)word) nhi in
          let mhizx = usimd8 (word_zx:(8)word->(16)word) mhi in
          (Rd := simd8 word_sub d (simd8 word_mul nhizx mhizx)) s`;;

let arm_SMLAL_VEC = define
 `arm_SMLAL_VEC Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let d:(128)word = read Rd (s:armstate) in
        let nlow:(64)word = word_subword n (0,64) in
        let mlow:(64)word = word_subword m (0,64) in
        if esize = 32 then
          let nlowsx = usimd2 (word_sx:(32)word->(64)word) nlow in
          let mlowsx = usimd2 (word_sx:(32)word->(64)word) mlow in
          (Rd := simd2 word_add (simd2 word_mul nlowsx mlowsx) d) s
        else if esize = 16 then
          let nlowsx = usimd4 (word_sx:(16)word->(32)word) nlow in
          let mlowsx = usimd4 (word_sx:(16)word->(32)word) mlow in
          (Rd := simd4 word_add (simd4 word_mul nlowsx mlowsx) d) s
        else // esize=8
          let nlowsx = usimd8 (word_sx:(8)word->(16)word) nlow in
          let mlowsx = usimd8 (word_sx:(8)word->(16)word) mlow in
          (Rd := simd8 word_add (simd8 word_mul nlowsx mlowsx) d) s`;;

let arm_SMLAL2_VEC = define
 `arm_SMLAL2_VEC Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let d:(128)word = read Rd (s:armstate) in
        let nhi:(64)word = word_subword n (64,64) in
        let mhi:(64)word = word_subword m (64,64) in
        if esize = 32 then
          let nhisx = usimd2 (word_sx:(32)word->(64)word) nhi in
          let mhisx = usimd2 (word_sx:(32)word->(64)word) mhi in
          (Rd := simd2 word_add (simd2 word_mul nhisx mhisx) d) s
        else if esize = 16 then
          let nhisx = usimd4 (word_sx:(16)word->(32)word) nhi in
          let mhisx = usimd4 (word_sx:(16)word->(32)word) mhi in
          (Rd := simd4 word_add (simd4 word_mul nhisx mhisx) d) s
        else // esize=8
          let nhisx = usimd8 (word_sx:(8)word->(16)word) nhi in
          let mhisx = usimd8 (word_sx:(8)word->(16)word) mhi in
          (Rd := simd8 word_add (simd8 word_mul nhisx mhisx) d) s`;;

let arm_SMLSL_VEC = define
 `arm_SMLSL_VEC Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let d:(128)word = read Rd (s:armstate) in
        let nlow:(64)word = word_subword n (0,64) in
        let mlow:(64)word = word_subword m (0,64) in
        if esize = 32 then
          let nlowsx = usimd2 (word_sx:(32)word->(64)word) nlow in
          let mlowsx = usimd2 (word_sx:(32)word->(64)word) mlow in
          (Rd := simd2 word_sub d (simd2 word_mul nlowsx mlowsx)) s
        else if esize = 16 then
          let nlowsx = usimd4 (word_sx:(16)word->(32)word) nlow in
          let mlowsx = usimd4 (word_sx:(16)word->(32)word) mlow in
          (Rd := simd4 word_sub d (simd4 word_mul nlowsx mlowsx)) s
        else // esize=8
          let nlowsx = usimd8 (word_sx:(8)word->(16)word) nlow in
          let mlowsx = usimd8 (word_sx:(8)word->(16)word) mlow in
          (Rd := simd8 word_sub d (simd8 word_mul nlowsx mlowsx)) s`;;

let arm_SMLSL2_VEC = define
 `arm_SMLSL2_VEC Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let d:(128)word = read Rd (s:armstate) in
        let nhi:(64)word = word_subword n (64,64) in
        let mhi:(64)word = word_subword m (64,64) in
        if esize = 32 then
          let nhisx = usimd2 (word_sx:(32)word->(64)word) nhi in
          let mhisx = usimd2 (word_sx:(32)word->(64)word) mhi in
          (Rd := simd2 word_sub d (simd2 word_mul nhisx mhisx)) s
        else if esize = 16 then
          let nhisx = usimd4 (word_sx:(16)word->(32)word) nhi in
          let mhisx = usimd4 (word_sx:(16)word->(32)word) mhi in
          (Rd := simd4 word_sub d (simd4 word_mul nhisx mhisx)) s
        else // esize=8
          let nhisx = usimd8 (word_sx:(8)word->(16)word) nhi in
          let mhisx = usimd8 (word_sx:(8)word->(16)word) mhi in
          (Rd := simd8 word_sub d (simd8 word_mul nhisx mhisx)) s`;;

let arm_UMSUBL = define
 `arm_UMSUBL Rd Rn Rm Ra =
    \s. let n:int32 = read Rn (s:armstate)
        and m:int32 = read Rm s
        and a:int64 = read Ra s in
        let d:int64 = iword(&(val a) - &(val n) * &(val m)) in
        (Rd := d) s`;;

let arm_UMOV = define
 `arm_UMOV Rd Rn idx size =
   \s. let n = read Rn (s:armstate) in
       let d:N word = word_subword n (idx*size*8,size*8) in
       (Rd := d) s`;;

let arm_UDIV = define
 `arm_UDIV Rd Rn Rm =
    \s. let n:N word = read Rn (s:armstate)
        and m:N word = read Rm s in
        let d:N word = word(val n DIV val m) in
        (Rd := d ,,
         events := CONS (EventDIV (word_zx n,word_zx m)) (read events s)) s`;;

let arm_UMULH = define
 `arm_UMULH Rd Rn Rm =
    \s. let n:N word = read Rn (s:armstate)
        and m:N word = read Rm s in
        let d:N word = word((val n * val m) DIV (2 EXP dimindex(:N))) in
        (Rd := d) s`;;

let arm_UMULL_VEC = define
 `arm_UMULL_VEC Rd Rn Rm esize =
    \s. // Get the low halfs
        let nl:(64)word = word_subword (read Rn s:(128)word) (0,64):(64)word in
        let ml:(64)word = word_subword (read Rm s:(128)word) (0,64):(64)word in
        if esize = 32 then
          let nlzx:(128)word = usimd2 (word_zx:(32)word->(64)word) nl in
          let mlzx:(128)word = usimd2 (word_zx:(32)word->(64)word) ml in
          (Rd := simd2 word_mul nlzx mlzx) s
        else if esize = 16 then
          let nlzx:(128)word = usimd4 (word_zx:(16)word->(32)word) nl in
          let mlzx:(128)word = usimd4 (word_zx:(16)word->(32)word) ml in
          (Rd := simd4 word_mul nlzx mlzx) s
        else // esize = 8
          let nlzx:(128)word = usimd8 (word_zx:(8)word->(16)word) nl in
          let mlzx:(128)word = usimd8 (word_zx:(8)word->(16)word) ml in
          (Rd := simd8 word_mul nlzx mlzx) s`;;

let arm_UMULL2_VEC = define
 `arm_UMULL2_VEC Rd Rn Rm esize =
    \s. // Get the low halfs
        let nl:(64)word = word_subword (read Rn s:(128)word) (64,64):(64)word in
        let ml:(64)word = word_subword (read Rm s:(128)word) (64,64):(64)word in
        if esize = 32 then
          let nlzx:(128)word = usimd2 (word_zx:(32)word->(64)word) nl in
          let mlzx:(128)word = usimd2 (word_zx:(32)word->(64)word) ml in
          (Rd := simd2 word_mul nlzx mlzx) s
        else if esize = 16 then
          let nlzx:(128)word = usimd4 (word_zx:(16)word->(32)word) nl in
          let mlzx:(128)word = usimd4 (word_zx:(16)word->(32)word) ml in
          (Rd := simd4 word_mul nlzx mlzx) s
        else // esize = 8
          let nlzx:(128)word = usimd8 (word_zx:(8)word->(16)word) nl in
          let mlzx:(128)word = usimd8 (word_zx:(8)word->(16)word) ml in
          (Rd := simd8 word_mul nlzx mlzx) s`;;

let arm_SMULL_VEC = define
 `arm_SMULL_VEC Rd Rn Rm esize =
    \s. // Get the low halfs
        let nl:(64)word = word_subword (read Rn s:(128)word) (0,64):(64)word in
        let ml:(64)word = word_subword (read Rm s:(128)word) (0,64):(64)word in
        if esize = 32 then
          let nlsx:(128)word = usimd2 (word_sx:(32)word->(64)word) nl in
          let mlsx:(128)word = usimd2 (word_sx:(32)word->(64)word) ml in
          (Rd := simd2 word_mul nlsx mlsx) s
        else if esize = 16 then
          let nlsx:(128)word = usimd4 (word_sx:(16)word->(32)word) nl in
          let mlsx:(128)word = usimd4 (word_sx:(16)word->(32)word) ml in
          (Rd := simd4 word_mul nlsx mlsx) s
        else // esize = 8
          let nlsx:(128)word = usimd8 (word_sx:(8)word->(16)word) nl in
          let mlsx:(128)word = usimd8 (word_sx:(8)word->(16)word) ml in
          (Rd := simd8 word_mul nlsx mlsx) s`;;

let arm_SMULL2_VEC = define
 `arm_SMULL2_VEC Rd Rn Rm esize =
    \s. // Get the low halfs
        let nl:(64)word = word_subword (read Rn s:(128)word) (64,64):(64)word in
        let ml:(64)word = word_subword (read Rm s:(128)word) (64,64):(64)word in
        if esize = 32 then
          let nlsx:(128)word = usimd2 (word_sx:(32)word->(64)word) nl in
          let mlsx:(128)word = usimd2 (word_sx:(32)word->(64)word) ml in
          (Rd := simd2 word_mul nlsx mlsx) s
        else if esize = 16 then
          let nlsx:(128)word = usimd4 (word_sx:(16)word->(32)word) nl in
          let mlsx:(128)word = usimd4 (word_sx:(16)word->(32)word) ml in
          (Rd := simd4 word_mul nlsx mlsx) s
        else // esize = 8
          let nlsx:(128)word = usimd8 (word_sx:(8)word->(16)word) nl in
          let mlsx:(128)word = usimd8 (word_sx:(8)word->(16)word) ml in
          (Rd := simd8 word_mul nlsx mlsx) s`;;

let arm_PMULL_VEC = define
 `arm_PMULL_VEC Rd Rn Rm esize =
    \s. let nl:(64)word = word_subword (read Rn s:(128)word) (0,64):(64)word in
        let ml:(64)word = word_subword (read Rm s:(128)word) (0,64):(64)word in
        if esize = 64 then
          (Rd := (word_pmul:(64)word->(64)word->(128)word) nl ml) s
        else // esize = 8
          let nlzx:(128)word = usimd8 (word_zx:(8)word->(16)word) nl in
          let mlzx:(128)word = usimd8 (word_zx:(8)word->(16)word) ml in
          (Rd := simd8 word_pmul nlzx mlzx) s`;;

let arm_PMULL2_VEC = define
 `arm_PMULL2_VEC Rd Rn Rm esize =
    \s. let nl:(64)word = word_subword (read Rn s:(128)word) (64,64):(64)word in
        let ml:(64)word = word_subword (read Rm s:(128)word) (64,64):(64)word in
        if esize = 64 then
          (Rd := (word_pmul:(64)word->(64)word->(128)word) nl ml) s
        else // esize = 8
          let nlzx:(128)word = usimd8 (word_zx:(8)word->(16)word) nl in
          let mlzx:(128)word = usimd8 (word_zx:(8)word->(16)word) ml in
          (Rd := simd8 word_pmul nlzx mlzx) s`;;
let arm_USHLL_VEC = define
 `arm_USHLL_VEC Rd Rn shift esize =
    \s. let nl:(64)word = word_subword (read Rn s:(128)word) (0,64):(64)word in
        if esize = 32 then
          let r:(128)word = usimd2 (\x. word_shl (word_zx x:(64)word) shift) nl in
          (Rd := r) s
        else if esize = 16 then
          let r:(128)word = usimd4 (\x. word_shl (word_zx x:(32)word) shift) nl in
          (Rd := r) s
        else // esize = 8
          let r:(128)word = usimd8 (\x. word_shl (word_zx x:(16)word) shift) nl in
          (Rd := r) s`;;

let arm_USHLL2_VEC = define
 `arm_USHLL2_VEC Rd Rn shift esize =
    \s. let nl:(64)word = word_subword (read Rn s:(128)word) (64,64):(64)word in
        if esize = 32 then
          let r:(128)word = usimd2 (\x. word_shl (word_zx x:(64)word) shift) nl in
          (Rd := r) s
        else if esize = 16 then
          let r:(128)word = usimd4 (\x. word_shl (word_zx x:(32)word) shift) nl in
          (Rd := r) s
        else // esize = 8
          let r:(128)word = usimd8 (\x. word_shl (word_zx x:(16)word) shift) nl in
          (Rd := r) s`;;

let arm_SSHLL_VEC = define
 `arm_SSHLL_VEC Rd Rn shift esize =
    \s. let nl:(64)word = word_subword (read Rn s:(128)word) (0,64):(64)word in
        if esize = 32 then
          let r:(128)word = usimd2 (\x. word_shl (word_sx x:(64)word) shift) nl in
          (Rd := r) s
        else if esize = 16 then
          let r:(128)word = usimd4 (\x. word_shl (word_sx x:(32)word) shift) nl in
          (Rd := r) s
        else // esize = 8
          let r:(128)word = usimd8 (\x. word_shl (word_sx x:(16)word) shift) nl in
          (Rd := r) s`;;

let arm_SSHLL2_VEC = define
 `arm_SSHLL2_VEC Rd Rn shift esize =
    \s. let nl:(64)word = word_subword (read Rn s:(128)word) (64,64):(64)word in
        if esize = 32 then
          let r:(128)word = usimd2 (\x. word_shl (word_sx x:(64)word) shift) nl in
          (Rd := r) s
        else if esize = 16 then
          let r:(128)word = usimd4 (\x. word_shl (word_sx x:(32)word) shift) nl in
          (Rd := r) s
        else // esize = 8
          let r:(128)word = usimd8 (\x. word_shl (word_sx x:(16)word) shift) nl in
          (Rd := r) s`;;

(*** SADDW <Vd>.<Ta>, <Vn>.<Ta>, <Vm>.<Tb>: signed widening add (low half) ***)
(*** Vn is the wide (already 2*esize per lane) operand; the low 64 bits of   ***)
(*** Vm hold the narrow (esize-bit) lanes that are sign-extended and added.  ***)
(*** Here esize is the *source* (narrow) element size in bits (8/16/32);     ***)
(*** the destination element size is 2*esize.                                ***)
let arm_SADDW = define
 `arm_SADDW Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let mlow:(64)word = word_subword m (0,64) in
        if esize = 32 then
          let mlowsx:(128)word = usimd2 (word_sx:(32)word->(64)word) mlow in
          (Rd := simd2 word_add n mlowsx) s
        else if esize = 16 then
          let mlowsx:(128)word = usimd4 (word_sx:(16)word->(32)word) mlow in
          (Rd := simd4 word_add n mlowsx) s
        else // esize = 8
          let mlowsx:(128)word = usimd8 (word_sx:(8)word->(16)word) mlow in
          (Rd := simd8 word_add n mlowsx) s`;;

(*** SADDW2: same as SADDW but takes the high 64 bits of Vm as the narrow    ***)
(*** source operand.                                                         ***)
let arm_SADDW2 = define
 `arm_SADDW2 Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let mhi:(64)word = word_subword m (64,64) in
        if esize = 32 then
          let mhisx:(128)word = usimd2 (word_sx:(32)word->(64)word) mhi in
          (Rd := simd2 word_add n mhisx) s
        else if esize = 16 then
          let mhisx:(128)word = usimd4 (word_sx:(16)word->(32)word) mhi in
          (Rd := simd4 word_add n mhisx) s
        else // esize = 8
          let mhisx:(128)word = usimd8 (word_sx:(8)word->(16)word) mhi in
          (Rd := simd8 word_add n mhisx) s`;;

(*** SSUBL <Vd>.<Ta>, <Vn>.<Tb>, <Vm>.<Tb>: signed widening long subtract.   ***)
(*** Both operands are narrow: the low 64 bits of Vn and Vm hold esize-bit    ***)
(*** lanes that are each sign-extended to 2*esize bits, then subtracted        ***)
(*** lane-wise (Vd = sx(Vn) - sx(Vm)).  esize is the *source* element size.   ***)
let arm_SSUBL = define
 `arm_SSUBL Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let nlow:(64)word = word_subword n (0,64) in
        let mlow:(64)word = word_subword m (0,64) in
        if esize = 32 then
          let nlowsx:(128)word = usimd2 (word_sx:(32)word->(64)word) nlow in
          let mlowsx:(128)word = usimd2 (word_sx:(32)word->(64)word) mlow in
          (Rd := simd2 word_sub nlowsx mlowsx) s
        else if esize = 16 then
          let nlowsx:(128)word = usimd4 (word_sx:(16)word->(32)word) nlow in
          let mlowsx:(128)word = usimd4 (word_sx:(16)word->(32)word) mlow in
          (Rd := simd4 word_sub nlowsx mlowsx) s
        else // esize = 8
          let nlowsx:(128)word = usimd8 (word_sx:(8)word->(16)word) nlow in
          let mlowsx:(128)word = usimd8 (word_sx:(8)word->(16)word) mlow in
          (Rd := simd8 word_sub nlowsx mlowsx) s`;;

(*** SSUBL2: same as SSUBL but reads the high 64 bits of Vn and Vm.           ***)
let arm_SSUBL2 = define
 `arm_SSUBL2 Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let nhi:(64)word = word_subword n (64,64) in
        let mhi:(64)word = word_subword m (64,64) in
        if esize = 32 then
          let nhisx:(128)word = usimd2 (word_sx:(32)word->(64)word) nhi in
          let mhisx:(128)word = usimd2 (word_sx:(32)word->(64)word) mhi in
          (Rd := simd2 word_sub nhisx mhisx) s
        else if esize = 16 then
          let nhisx:(128)word = usimd4 (word_sx:(16)word->(32)word) nhi in
          let mhisx:(128)word = usimd4 (word_sx:(16)word->(32)word) mhi in
          (Rd := simd4 word_sub nhisx mhisx) s
        else // esize = 8
          let nhisx:(128)word = usimd8 (word_sx:(8)word->(16)word) nhi in
          let mhisx:(128)word = usimd8 (word_sx:(8)word->(16)word) mhi in
          (Rd := simd8 word_sub nhisx mhisx) s`;;

(*** SSUBW <Vd>.<Ta>, <Vn>.<Ta>, <Vm>.<Tb>: signed widening subtract.         ***)
(*** Vn is the wide (already 2*esize per lane) operand; the low 64 bits of    ***)
(*** Vm hold the narrow (esize-bit) lanes that are sign-extended and          ***)
(*** subtracted (Vd = Vn - sx(Vm)).                                           ***)
let arm_SSUBW = define
 `arm_SSUBW Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let mlow:(64)word = word_subword m (0,64) in
        if esize = 32 then
          let mlowsx:(128)word = usimd2 (word_sx:(32)word->(64)word) mlow in
          (Rd := simd2 word_sub n mlowsx) s
        else if esize = 16 then
          let mlowsx:(128)word = usimd4 (word_sx:(16)word->(32)word) mlow in
          (Rd := simd4 word_sub n mlowsx) s
        else // esize = 8
          let mlowsx:(128)word = usimd8 (word_sx:(8)word->(16)word) mlow in
          (Rd := simd8 word_sub n mlowsx) s`;;

(*** SSUBW2: same as SSUBW but takes the high 64 bits of Vm.                  ***)
let arm_SSUBW2 = define
 `arm_SSUBW2 Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let mhi:(64)word = word_subword m (64,64) in
        if esize = 32 then
          let mhisx:(128)word = usimd2 (word_sx:(32)word->(64)word) mhi in
          (Rd := simd2 word_sub n mhisx) s
        else if esize = 16 then
          let mhisx:(128)word = usimd4 (word_sx:(16)word->(32)word) mhi in
          (Rd := simd4 word_sub n mhisx) s
        else // esize = 8
          let mhisx:(128)word = usimd8 (word_sx:(8)word->(16)word) mhi in
          (Rd := simd8 word_sub n mhisx) s`;;

(*** USUBL <Vd>.<Ta>, <Vn>.<Tb>, <Vm>.<Tb>: unsigned widening long subtract.  ***)
(*** Like SSUBL but both narrow operands are *zero*-extended.                 ***)
let arm_USUBL = define
 `arm_USUBL Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let nlow:(64)word = word_subword n (0,64) in
        let mlow:(64)word = word_subword m (0,64) in
        if esize = 32 then
          let nlowzx:(128)word = usimd2 (word_zx:(32)word->(64)word) nlow in
          let mlowzx:(128)word = usimd2 (word_zx:(32)word->(64)word) mlow in
          (Rd := simd2 word_sub nlowzx mlowzx) s
        else if esize = 16 then
          let nlowzx:(128)word = usimd4 (word_zx:(16)word->(32)word) nlow in
          let mlowzx:(128)word = usimd4 (word_zx:(16)word->(32)word) mlow in
          (Rd := simd4 word_sub nlowzx mlowzx) s
        else // esize = 8
          let nlowzx:(128)word = usimd8 (word_zx:(8)word->(16)word) nlow in
          let mlowzx:(128)word = usimd8 (word_zx:(8)word->(16)word) mlow in
          (Rd := simd8 word_sub nlowzx mlowzx) s`;;

(*** USUBL2: same as USUBL but reads the high 64 bits of Vn and Vm.           ***)
let arm_USUBL2 = define
 `arm_USUBL2 Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let nhi:(64)word = word_subword n (64,64) in
        let mhi:(64)word = word_subword m (64,64) in
        if esize = 32 then
          let nhizx:(128)word = usimd2 (word_zx:(32)word->(64)word) nhi in
          let mhizx:(128)word = usimd2 (word_zx:(32)word->(64)word) mhi in
          (Rd := simd2 word_sub nhizx mhizx) s
        else if esize = 16 then
          let nhizx:(128)word = usimd4 (word_zx:(16)word->(32)word) nhi in
          let mhizx:(128)word = usimd4 (word_zx:(16)word->(32)word) mhi in
          (Rd := simd4 word_sub nhizx mhizx) s
        else // esize = 8
          let nhizx:(128)word = usimd8 (word_zx:(8)word->(16)word) nhi in
          let mhizx:(128)word = usimd8 (word_zx:(8)word->(16)word) mhi in
          (Rd := simd8 word_sub nhizx mhizx) s`;;

(*** USUBW <Vd>.<Ta>, <Vn>.<Ta>, <Vm>.<Tb>: unsigned widening subtract.       ***)
(*** Like SSUBW but the narrow Vm lanes are *zero*-extended (Vd = Vn-zx(Vm)). ***)
let arm_USUBW = define
 `arm_USUBW Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let mlow:(64)word = word_subword m (0,64) in
        if esize = 32 then
          let mlowzx:(128)word = usimd2 (word_zx:(32)word->(64)word) mlow in
          (Rd := simd2 word_sub n mlowzx) s
        else if esize = 16 then
          let mlowzx:(128)word = usimd4 (word_zx:(16)word->(32)word) mlow in
          (Rd := simd4 word_sub n mlowzx) s
        else // esize = 8
          let mlowzx:(128)word = usimd8 (word_zx:(8)word->(16)word) mlow in
          (Rd := simd8 word_sub n mlowzx) s`;;

(*** USUBW2: same as USUBW but takes the high 64 bits of Vm.                  ***)
let arm_USUBW2 = define
 `arm_USUBW2 Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let mhi:(64)word = word_subword m (64,64) in
        if esize = 32 then
          let mhizx:(128)word = usimd2 (word_zx:(32)word->(64)word) mhi in
          (Rd := simd2 word_sub n mhizx) s
        else if esize = 16 then
          let mhizx:(128)word = usimd4 (word_zx:(16)word->(32)word) mhi in
          (Rd := simd4 word_sub n mhizx) s
        else // esize = 8
          let mhizx:(128)word = usimd8 (word_zx:(8)word->(16)word) mhi in
          (Rd := simd8 word_sub n mhizx) s`;;

let arm_USHR_VEC = define
 `arm_USHR_VEC Rd Rn amt esize datasize =
    \s. let n = read Rn s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then usimd2 (\x. word_ushr x amt) n
            else if esize = 32 then usimd4 (\x. word_ushr x amt) n
            else if esize = 16 then usimd8 (\x. word_ushr x amt) n
            else usimd16 (\x. word_ushr x amt) n in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let d:(64)word =
            if esize = 32 then usimd2 (\x. word_ushr x amt) n
            else if esize = 16 then usimd4 (\x. word_ushr x amt) n
            else usimd8 (\x. word_ushr x amt) n in
          (Rd := word_zx d:(128)word) s`;;

let word_ushl = new_definition
 `(word_ushl:N word->N word->N word) x y =
    let amt:byte = word_subword y (0,8) in
    if ~(bit 7 amt) then word_shl x (val amt)
    else word_ushr x (val(word_neg amt))`;;

let arm_USHL_VEC = define
 `arm_USHL_VEC Rd Rn Rm esize datasize =
    \s. let n = read Rn s
        and m = read Rm (s:armstate) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 word_ushl n m
            else if esize = 32 then simd4 word_ushl n m
            else if esize = 16 then simd8 word_ushl n m
            else simd16 word_ushl n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 word_ushl n m
            else if esize = 16 then simd4 word_ushl n m
            else simd8 word_ushl n m in
          (Rd := word_zx d:(128)word) s`;;

(*** URHADD <Vd>.<T>, <Vn>.<T>, <Vm>.<T>: unsigned rounding halving add.     ***)
(*** Each lane is (UInt(n_i) + UInt(m_i) + 1) >> 1, kept in esize bits.        ***)
(*** No widening: lanes stay esize wide.  esize 8/16 are the kernel needs;     ***)
(*** 32 is also modelled for completeness.  datasize 64 or 128.               ***)
let word_urhadd = define
 `(word_urhadd:N word->N word->N word) x y =
    word((val x + val y + 1) DIV 2)`;;

let arm_URHADD_VEC = define
 `arm_URHADD_VEC Rd Rn Rm esize datasize =
    \s. let n = read Rn s
        and m = read Rm (s:armstate) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 32 then simd4 word_urhadd n m
            else if esize = 16 then simd8 word_urhadd n m
            else simd16 word_urhadd n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 word_urhadd n m
            else if esize = 16 then simd4 word_urhadd n m
            else simd8 word_urhadd n m in
          (Rd := word_zx d:(128)word) s`;;

(*** SMAX <Vd>.<T>, <Vn>.<T>, <Vm>.<T>: signed element-wise maximum.          ***)
(*** Each destination lane is the signed max of the two source lanes.         ***)
let arm_SMAX_VEC = define
 `arm_SMAX_VEC Rd Rn Rm esize datasize =
    \s. let n = read Rn s
        and m = read Rm (s:armstate) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 32 then simd4 word_imax n m
            else if esize = 16 then simd8 word_imax n m
            else simd16 word_imax n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 word_imax n m
            else if esize = 16 then simd4 word_imax n m
            else simd8 word_imax n m in
          (Rd := word_zx d:(128)word) s`;;

(*** UMAX <Vd>.<T>, <Vn>.<T>, <Vm>.<T>: unsigned element-wise maximum.         ***)
(*** Each destination lane is the unsigned max of the two source lanes.       ***)
(*** (Distinct from UMAXV, the across-vector reduction.)                       ***)
let arm_UMAX_VEC = define
 `arm_UMAX_VEC Rd Rn Rm esize datasize =
    \s. let n = read Rn s
        and m = read Rm (s:armstate) in
        if datasize = 128 then
          let d:(128)word =
            if esize = 32 then simd4 word_umax n m
            else if esize = 16 then simd8 word_umax n m
            else simd16 word_umax n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then simd2 word_umax n m
            else if esize = 16 then simd4 word_umax n m
            else simd8 word_umax n m in
          (Rd := word_zx d:(128)word) s`;;

(*** UADALP <Vd>.<Ta>, <Vn>.<Tb>: unsigned pairwise add and ACCUMULATE long.  ***)
(*** Like UADDLP but the pairwise sums are added into the existing Rd lanes.   ***)
(*** Vn holds 2*N narrow esize-bit lanes; each adjacent pair is zero-extended  ***)
(*** to 2*esize, summed, and added to the corresponding wide Rd lane.          ***)
(*** datasize is 64 or 128 according to Q. 64-bit forms zero the high half.    ***)
let arm_UADALP = define
 `arm_UADALP Rd Rn esize datasize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let d:(128)word = read Rd (s:armstate) in
        if datasize = 128 then
          if esize = 32 then
            let res = usimd2
              (\x. word_add (word_zx (word_subword x (0,32):(32)word):(64)word)
                            (word_zx (word_subword x (32,32):(32)word):(64)word)) n in
            (Rd := simd2 word_add d res) s
          else if esize = 16 then
            let res = usimd4
              (\x. word_add (word_zx (word_subword x (0,16):(16)word):(32)word)
                            (word_zx (word_subword x (16,16):(16)word):(32)word)) n in
            (Rd := simd4 word_add d res) s
          else // esize=8
            let res = usimd8
              (\x. word_add (word_zx (word_subword x (0,8):(8)word):(16)word)
                            (word_zx (word_subword x (8,8):(8)word):(16)word)) n in
            (Rd := simd8 word_add d res) s
        else
          let n:(64)word = word_subword n (0,64) in
          let d:(64)word = word_subword d (0,64) in
          let d:(64)word =
            if esize = 32 then
              let res:(64)word =
                word_add (word_zx (word_subword n (0,32):(32)word):(64)word)
                         (word_zx (word_subword n (32,32):(32)word):(64)word) in
              word_add d res
            else if esize = 16 then
              let res = usimd2
                (\x. word_add (word_zx (word_subword x (0,16):(16)word):(32)word)
                              (word_zx (word_subword x (16,16):(16)word):(32)word)) n in
              simd2 word_add d res
            else // esize=8
              let res = usimd4
                (\x. word_add (word_zx (word_subword x (0,8):(8)word):(16)word)
                              (word_zx (word_subword x (8,8):(8)word):(16)word)) n in
              simd4 word_add d res in
          (Rd := word_zx d:(128)word) s`;;

(*** ADDV <V><d>, <Vn>.<T>: across-vector add reduction.  The scalar result   ***)
(*** is the sum (modulo 2^esize) of all lanes of Vn.<T>.  Modelled like        ***)
(*** UADDLV / UMAXV but with summation and NO widening (result is esize-wide,  ***)
(*** placed in the low bits of Rd).  Kernel needs 8h (8 lanes of 16) and 4s.   ***)
let arm_ADDV = define
 `arm_ADDV Rd Rn elements esize =
    \s:armstate.
        let n:128 word = read Rn s in
        let d = nsum (0..elements-1)
                    (\i. val(word_subword n (esize*i,esize):int128)) in
        (Rd := (word (d MOD 2 EXP esize):128 word)) s`;;

let arm_USRA_VEC = define
 `arm_USRA_VEC Rd Rn shift esize datasize =
    \s. let n:(128)word = read Rn s in
        let n:(128)word =
          if esize = 64 then usimd2 (\x. word_ushr x shift) n
          else if esize = 32 then usimd4 (\x. word_ushr x shift) n
          else if esize = 16 then usimd8 (\x. word_ushr x shift) n
          else usimd16 (\x. word_ushr x shift) n in
        let d:(128)word = read Rd s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then simd2 word_add d n
            else if esize = 32 then simd4 word_add d n
            else if esize = 16 then simd8 word_add d n
            else simd16 word_add d n in
          (Rd := d) s
        else // datasize = 64
          let n:(64)word = word_subword n (0,64):(64)word in
          let d:(64)word = word_subword d (0,64):(64)word in
          let d:(64)word =
            if esize = 32 then simd2 word_add d n
            else if esize = 16 then simd4 word_add d n
            else simd8 word_add d n in
          (Rd := word_zx d:(128)word) s`;;

let arm_UZP1 = define
 `arm_UZP1 Rd Rn Rm esize datasize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        if datasize = 128 then
          if esize = 64 then
            let neven:(64)word = word_subword n (0,64) in
            let meven:(64)word = word_subword m (0,64) in
            (Rd := (word_join meven neven:(128)word)) s
          else if esize = 32 then
            let neven:(64)word = usimd2 (\x. word_subword x (0,32): (32)word) n in
            let meven:(64)word = usimd2 (\x. word_subword x (0,32): (32)word) m in
            (Rd := (word_join meven neven:(128)word)) s
          else if esize = 16 then
            let neven:(64)word = usimd4 (\x. word_subword x (0,16): (16)word) n in
            let meven:(64)word = usimd4 (\x. word_subword x (0,16): (16)word) m in
            (Rd := (word_join meven neven:(128)word)) s
          else // esize=8
            let neven:(64)word = usimd8 (\x. word_subword x (0,8): (8)word) n in
            let meven:(64)word = usimd8 (\x. word_subword x (0,8): (8)word) m in
            (Rd := (word_join meven neven:(128)word)) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          if esize = 32 then
            let neven:(32)word = word_subword n (0,32) in
            let meven:(32)word = word_subword m (0,32) in
            (Rd := (word_zx (word_join meven neven:(64)word):(128)word)) s
          else if esize = 16 then
            let neven:(32)word = usimd2 (\x. word_subword x (0,16): (16)word) n in
            let meven:(32)word = usimd2 (\x. word_subword x (0,16): (16)word) m in
            (Rd := (word_zx (word_join meven neven:(64)word):(128)word)) s
          else // esize=8
            let neven:(32)word = usimd4 (\x. word_subword x (0,8): (8)word) n in
            let meven:(32)word = usimd4 (\x. word_subword x (0,8): (8)word) m in
            (Rd := (word_zx (word_join meven neven:(64)word):(128)word)) s`;;

let arm_UZP2 = define
 `arm_UZP2 Rd Rn Rm esize datasize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        if datasize = 128 then
          if esize = 64 then
            let nodd:(64)word = word_subword n (64,64) in
            let modd:(64)word = word_subword m (64,64) in
            (Rd := (word_join modd nodd:(128)word)) s
          else if esize = 32 then
            let nodd:(64)word = usimd2 (\x. word_subword x (32,32): (32)word) n in
            let modd:(64)word = usimd2 (\x. word_subword x (32,32): (32)word) m in
            (Rd := (word_join modd nodd:(128)word)) s
          else if esize = 16 then
            let nodd:(64)word = usimd4 (\x. word_subword x (16,16): (16)word) n in
            let modd:(64)word = usimd4 (\x. word_subword x (16,16): (16)word) m in
            (Rd := (word_join modd nodd:(128)word)) s
          else // esize=8
            let nodd:(64)word = usimd8 (\x. word_subword x (8,8): (8)word) n in
            let modd:(64)word = usimd8 (\x. word_subword x (8,8): (8)word) m in
            (Rd := (word_join modd nodd:(128)word)) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          if esize = 32 then
            let nodd:(32)word = word_subword n (32,32) in
            let modd:(32)word = word_subword m (32,32) in
            (Rd := (word_zx (word_join modd nodd:(64)word):(128)word)) s
          else if esize = 16 then
            let nodd:(32)word = usimd2 (\x. word_subword x (16,16): (16)word) n in
            let modd:(32)word = usimd2 (\x. word_subword x (16,16): (16)word) m in
            (Rd := (word_zx (word_join modd nodd:(64)word):(128)word)) s
          else // esize=8
            let nodd:(32)word = usimd4 (\x. word_subword x (8,8): (8)word) n in
            let modd:(32)word = usimd4 (\x. word_subword x (8,8): (8)word) m in
            (Rd := (word_zx (word_join modd nodd:(64)word):(128)word)) s`;;

let arm_XTN = define
 `arm_XTN Rd Rn esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        if esize = 32 then
          let nlow:(64)word = usimd2 (\x. word_subword x (0,32): (32)word) n in
          (Rd := (word_zx nlow:(128)word)) s
        else if esize = 16 then
          let nlow:(64)word = usimd4 (\x. word_subword x (0,16): (16)word) n in
          (Rd := (word_zx nlow:(128)word)) s
        else // esize=8
          let nlow:(64)word = usimd8 (\x. word_subword x (0,8): (8)word) n in
          (Rd := (word_zx nlow:(128)word)) s`;;

(*** XTN2: same extract-narrow as XTN but the narrowed lanes are written into  ***)
(*** the HIGH 64 bits of Vd, preserving its low 64 bits (Q=1 form).            ***)
(*** esize is Rd's (destination, narrow) element size.                         ***)
let arm_XTN2 = define
 `arm_XTN2 Rd Rn esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let d:(128)word = read Rd s in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\x. word_subword x (0,32): (32)word) n
          else if esize = 16 then
            usimd4 (\x. word_subword x (0,16): (16)word) n
          else // esize=8
            usimd8 (\x. word_subword x (0,8): (8)word) n in
        (Rd := word_join res (word_subword d (0,64):(64)word):(128)word) s`;;

(*** ADDHN: add the 2*esize-bit lanes of Vn and Vm and narrow each sum to  ***)
(*** its high esize bits, in the low 64 bits of Vd (the rest cleared).     ***)
(*** ADDHN2 writes them to the high 64 bits, keeping the low 64 bits of Vd ***)
(*** (Q=1 form). esize is Rd's (destination, narrow) element size.         ***)
let arm_ADDHN = define
 `arm_ADDHN Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\x. word_subword x (32,32): (32)word)
                   (simd2 word_add n m)
          else if esize = 16 then
            usimd4 (\x. word_subword x (16,16): (16)word)
                   (simd4 word_add n m)
          else // esize=8
            usimd8 (\x. word_subword x (8,8): (8)word)
                   (simd8 word_add n m) in
        (Rd := (word_zx res:(128)word)) s`;;

let arm_ADDHN2 = define
 `arm_ADDHN2 Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let d:(128)word = read Rd s in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\x. word_subword x (32,32): (32)word)
                   (simd2 word_add n m)
          else if esize = 16 then
            usimd4 (\x. word_subword x (16,16): (16)word)
                   (simd4 word_add n m)
          else // esize=8
            usimd8 (\x. word_subword x (8,8): (8)word)
                   (simd8 word_add n m) in
        (Rd := word_join res (word_subword d (0,64):(64)word):(128)word) s`;;

(*** RADDHN and RADDHN2 are ADDHN and ADDHN2 with rounding: 2^(esize-1) is ***)
(*** added to each 2*esize-bit sum (modulo 2^(2*esize)) before narrowing.  ***)
let arm_RADDHN = define
 `arm_RADDHN Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\x. word_subword (word_add x (word(2 EXP 31))) (32,32)
                           :(32)word)
                   (simd2 word_add n m)
          else if esize = 16 then
            usimd4 (\x. word_subword (word_add x (word(2 EXP 15))) (16,16)
                           :(16)word)
                   (simd4 word_add n m)
          else // esize=8
            usimd8 (\x. word_subword (word_add x (word(2 EXP 7))) (8,8)
                           :(8)word)
                   (simd8 word_add n m) in
        (Rd := (word_zx res:(128)word)) s`;;

let arm_RADDHN2 = define
 `arm_RADDHN2 Rd Rn Rm esize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        let d:(128)word = read Rd s in
        let res:(64)word =
          if esize = 32 then
            usimd2 (\x. word_subword (word_add x (word(2 EXP 31))) (32,32)
                           :(32)word)
                   (simd2 word_add n m)
          else if esize = 16 then
            usimd4 (\x. word_subword (word_add x (word(2 EXP 15))) (16,16)
                           :(16)word)
                   (simd4 word_add n m)
          else // esize=8
            usimd8 (\x. word_subword (word_add x (word(2 EXP 7))) (8,8)
                           :(8)word)
                   (simd8 word_add n m) in
        (Rd := word_join res (word_subword d (0,64):(64)word):(128)word) s`;;

(*** ADDP (vector): the pairwise sums of the lanes of the concatenation    ***)
(*** Rm:Rn, so the lower half of the result has the sums of adjacent lanes ***)
(*** of Rn and the upper half those of Rm.                                 ***)
let arm_ADDP_VEC = define
 `arm_ADDP_VEC Rd Rn Rm esize datasize =
    \s. let n:(128)word = read Rn (s:armstate) in
        let m:(128)word = read Rm (s:armstate) in
        if datasize = 128 then
          let pn:(64)word =
            if esize = 64 then
              word_add (word_subword n (0,64)) (word_subword n (64,64))
            else if esize = 32 then
              usimd2 (\x. word_add (word_subword x (0,32):(32)word)
                                   (word_subword x (32,32))) n
            else if esize = 16 then
              usimd4 (\x. word_add (word_subword x (0,16):(16)word)
                                   (word_subword x (16,16))) n
            else
              usimd8 (\x. word_add (word_subword x (0,8):(8)word)
                                   (word_subword x (8,8))) n
          and pm:(64)word =
            if esize = 64 then
              word_add (word_subword m (0,64)) (word_subword m (64,64))
            else if esize = 32 then
              usimd2 (\x. word_add (word_subword x (0,32):(32)word)
                                   (word_subword x (32,32))) m
            else if esize = 16 then
              usimd4 (\x. word_add (word_subword x (0,16):(16)word)
                                   (word_subword x (16,16))) m
            else
              usimd8 (\x. word_add (word_subword x (0,8):(8)word)
                                   (word_subword x (8,8))) m in
          (Rd := (word_join pm pn:(128)word)) s
        else
          let n:(64)word = word_subword n (0,64)
          and m:(64)word = word_subword m (0,64) in
          let pn:(32)word =
            if esize = 32 then
              word_add (word_subword n (0,32)) (word_subword n (32,32))
            else if esize = 16 then
              usimd2 (\x. word_add (word_subword x (0,16):(16)word)
                                   (word_subword x (16,16))) n
            else
              usimd4 (\x. word_add (word_subword x (0,8):(8)word)
                                   (word_subword x (8,8))) n
          and pm:(32)word =
            if esize = 32 then
              word_add (word_subword m (0,32)) (word_subword m (32,32))
            else if esize = 16 then
              usimd2 (\x. word_add (word_subword x (0,16):(16)word)
                                   (word_subword x (16,16))) m
            else
              usimd4 (\x. word_add (word_subword x (0,8):(8)word)
                                   (word_subword x (8,8))) m in
          (Rd := (word_zx (word_join pm pn:(64)word):(128)word)) s`;;


let word_split_lohi = new_definition
 `(word_split_lohi:(N tybit0)word->((N)word # (N)word)) x =
    (word_subword x (0,dimindex(:N)):(N)word,
     word_subword x (dimindex(:N),dimindex(:N)):(N)word)`;;

let word_split_lo = new_definition
 `(word_split_lo:(N tybit0)word->(N)word) x =
    word_subword x (0,dimindex(:N)):(N)word`;;

let word_split_hi = new_definition
 `(word_split_hi:(N tybit0)word->(N)word) x =
    word_subword x (dimindex(:N),dimindex(:N)):(N)word`;;

(* Given x = [xlo; xhi] (LSB to MSB) and y = [ylo; yhi],
   return [xlo;ylo;xhi;yhi]. *)
let word_interleave2 = new_definition
 `(word_interleave2:(N tybit0)word->(N tybit0)word->((N tybit0)tybit0)word)
      x y =
    let xlo,xhi = word_split_lohi x in
    let ylo,yhi = word_split_lohi y in
    word_join (word_join yhi xhi:(N tybit0)word)
              (word_join ylo xlo:(N tybit0)word)`;;

(* Given x = [x0;x1;x2;x3] (LSB to MSB) and y = [y0;y1;y2;y3],
   return [x0;y0;x1;y1;x2;y2;x3;y3]. *)
let word_interleave4 = new_definition
 `(word_interleave4:((N tybit0)tybit0)word->((N tybit0)tybit0)word
      ->(((N tybit0)tybit0)tybit0)word)
      x y =
    let xlo,xhi = word_split_lohi x in
    let ylo,yhi = word_split_lohi y in
    word_join (word_interleave2 xhi yhi) (word_interleave2 xlo ylo)`;;

let word_interleave8 = new_definition
 `(word_interleave8:(((N tybit0)tybit0)tybit0)word
      ->(((N tybit0)tybit0)tybit0)word
      ->((((N tybit0)tybit0)tybit0)tybit0)word)
      x y =
    let xlo,xhi = word_split_lohi x in
    let ylo,yhi = word_split_lohi y in
    word_join (word_interleave4 xhi yhi) (word_interleave4 xlo ylo)`;;

let word_interleave16 = new_definition
 `(word_interleave16:((((N tybit0)tybit0)tybit0)tybit0)word
      ->((((N tybit0)tybit0)tybit0)tybit0)word
      ->(((((N tybit0)tybit0)tybit0)tybit0)tybit0)word)
      x y =
    let xlo,xhi = word_split_lohi x in
    let ylo,yhi = word_split_lohi y in
    word_join (word_interleave8 xhi yhi) (word_interleave8 xlo ylo)`;;

let arm_ZIP1 = new_definition
 `arm_ZIP1 Rd Rn Rm esize datasize =
    \s. let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(128)word =
            if esize = 64 then word_join m n
            else if esize = 32 then word_interleave2 n m
            else if esize = 16 then word_interleave4 n m
            else word_interleave8 n m in // esize = 8
          (Rd := d) s
        else // datasize = 64
          let n:(32)word = word_subword n (0,32) in
          let m:(32)word = word_subword m (0,32) in
          let d:(64)word =
            if esize = 32 then word_join m n:(64)word
            else if esize = 16 then word_interleave2 n m
            else word_interleave4 n m in // esize = 8
          (Rd := word_zx d:(128)word) s // overwrite high bits with zero
          `;;

let arm_ZIP2 = new_definition
 `arm_ZIP2 Rd Rn Rm esize datasize =
    \s. let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let n:(64)word = word_subword n (64,64) in
          let m:(64)word = word_subword m (64,64) in
          let d:(128)word =
            if esize = 64 then word_join m n
            else if esize = 32 then word_interleave2 n m
            else if esize = 16 then word_interleave4 n m
            else word_interleave8 n m in // esize = 8
          (Rd := d) s
        else // datasize = 64
          let n:(32)word = word_subword n (32,32) in
          let m:(32)word = word_subword m (32,32) in
          let d:(64)word =
            if esize = 32 then word_join m n:(64)word
            else if esize = 16 then word_interleave2 n m
            else word_interleave4 n m in // esize = 8
          (Rd := word_zx d:(128)word) s // overwrite high bits with zero
          `;;

(* Given x = [xlo; xhi] (LSB to MSB) and y = [ylo; yhi], return [xlo;ylo]. *)

let word_interleave_lo = define
 `(word_interleave_lo:((N)tybit0)word->((N)tybit0)word->((N)tybit0)word) x y =
  word_join (word_subword y (0,dimindex(:N)):N word)
            (word_subword x (0,dimindex(:N)):N word)`;;

let word_interleave_hi = define
 `(word_interleave_hi:((N)tybit0)word->((N)tybit0)word->((N)tybit0)word) x y =
  word_join (word_subword y (dimindex(:N),dimindex(:N)):N word)
            (word_subword x (dimindex(:N),dimindex(:N)):N word)`;;

let arm_TRN1 = define
 `arm_TRN1 Rd Rn Rm esize datasize =
    \s. let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then word_interleave_lo n m
            else if esize = 32 then simd2 word_interleave_lo n m
            else if esize = 16 then simd4 word_interleave_lo n m
            else simd8 word_interleave_lo n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then word_interleave_lo n m
            else if esize = 16 then simd2 word_interleave_lo n m
            else simd4 word_interleave_lo n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_TRN2 = define
 `arm_TRN2 Rd Rn Rm esize datasize =
    \s. let n = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d:(128)word =
            if esize = 64 then word_interleave_hi n m
            else if esize = 32 then simd2 word_interleave_hi n m
            else if esize = 16 then simd4 word_interleave_hi n m
            else simd8 word_interleave_hi n m in
          (Rd := d) s
        else
          let n:(64)word = word_subword n (0,64) in
          let m:(64)word = word_subword m (0,64) in
          let d:(64)word =
            if esize = 32 then word_interleave_hi n m
            else if esize = 16 then simd2 word_interleave_hi n m
            else simd4 word_interleave_hi n m in
          (Rd := word_zx d:(128)word) s`;;

let arm_TBL = define
 `arm_TBL Rd [Rn] Rm datasize =
    \s:armstate.
        let n:int128 = read Rn s in
        let m = read Rm s in
        if datasize = 128 then
          let d = usimd16 (\x. word_subword n (8 * val x,8):byte) m in
          (Rd := d) s
        else
          let d =
             usimd8 (\x. word_subword n (8 * val x,8):byte) (word_zx m:int64) in
          (Rd := word_zx d:(128)word) s`;;

let arm_TBL2 = define
 `arm_TBL2 Rd Rn1 Rn2 Rm datasize =
    \s:armstate.
        let n1:int128 = read Rn1 s in
        let n2:int128 = read Rn2 s in
        let table:(256)word = word_join n2 n1 in
        let m = read Rm s in
        if datasize = 128 then
          let d = usimd16 (\x. word_subword table (8 * val x,8):byte) m in
          (Rd := d) s
        else
          let d =
             usimd8 (\x. word_subword table (8 * val x,8):byte) (word_zx m:int64) in
          (Rd := word_zx d:(128)word) s`;;

(*** TBL (3-register table, len = 2): the lookup table is the concatenation    ***)
(*** of three consecutive 128-bit registers (48 bytes); indices >= 48 read 0.  ***)
let arm_TBL3 = define
 `arm_TBL3 Rd Rn1 Rn2 Rn3 Rm datasize =
    \s:armstate.
        let n1:int128 = read Rn1 s in
        let n2:int128 = read Rn2 s in
        let n3:int128 = read Rn3 s in
        let table:(384)word = word_join n3 (word_join n2 n1:(256)word) in
        let m = read Rm s in
        if datasize = 128 then
          let d = usimd16 (\x. word_subword table (8 * val x,8):byte) m in
          (Rd := d) s
        else
          let d =
             usimd8 (\x. word_subword table (8 * val x,8):byte) (word_zx m:int64) in
          (Rd := word_zx d:(128)word) s`;;

(*** TBL (4-register table, len = 3): the lookup table is the concatenation   ***)
(*** of four consecutive 128-bit registers (64 bytes); indices >= 64 read 0.  ***)
let arm_TBL4 = define
 `arm_TBL4 Rd Rn1 Rn2 Rn3 Rn4 Rm datasize =
    \s:armstate.
        let n1:int128 = read Rn1 s in
        let n2:int128 = read Rn2 s in
        let n3:int128 = read Rn3 s in
        let n4:int128 = read Rn4 s in
        let table:(512)word =
          word_join (word_join n4 n3:(256)word) (word_join n2 n1:(256)word) in
        let m = read Rm s in
        if datasize = 128 then
          let d = usimd16 (\x. word_subword table (8 * val x,8):byte) m in
          (Rd := d) s
        else
          let d =
             usimd8 (\x. word_subword table (8 * val x,8):byte) (word_zx m:int64) in
          (Rd := word_zx d:(128)word) s`;;

(* ------------------------------------------------------------------------- *)
(* Load and store instructions.                                              *)
(* ------------------------------------------------------------------------- *)

(*** The use of SP as a base register is special-cased because
 *** according to the architecture "when the base register is SP
 *** the stack pointer is required to be quadword (16 byte, 128 bit)
 *** aligned prior to the address calculation and write-backs ---
 *** misalignment will cause a stack alignment fault". As usual we
 *** model the "fault" with a completely undefined end state. Note
 *** that this restriction is different from 32-bit ARM: the register
 *** SP itself may for us be unaligned when not used in addressing.
 ***
 *** In the case where there is a writeback to the register being
 *** loaded/stored, the manual actually gives a more precise ramification
 *** of the undefined behavior, but we assume a worst-case completely
 *** undefined state. I am not sure if a pre/post of zero is encodable
 *** but I consider even that as a writeback.
 ***)

let arm_LDR = define
 `arm_LDR (Rt:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           Rt := read (memory :> wbytes addr) s ,,
           events := CONS (EventLoad (addr,dimindex (:N) DIV 8))
                          (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_STR = define
 `arm_STR (Rt:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           memory :> wbytes addr := read Rt s ,,
           events := CONS (EventStore (addr,dimindex (:N) DIV 8))
                          (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_LDRB = define
 `arm_LDRB (Rt:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           Rt := word_zx (read (memory :> bytes8 addr) s) ,,
           events := CONS (EventLoad (addr,1)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_STRB = define
 `arm_STRB (Rt:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           memory :> bytes8 addr := word_zx (read Rt s) ,,
           events := CONS (EventStore (addr,1)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_LDRH = define
 `arm_LDRH (Rt:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           Rt := word_zx (read (memory :> bytes16 addr) s) ,,
           events := CONS (EventLoad (addr,2)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_STRH = define
 `arm_STRH (Rt:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           memory :> bytes16 addr := word_zx (read Rt s) ,,
           events := CONS (EventStore (addr,2)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_LDRSB = define
 `arm_LDRSB (Rt:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           Rt := word_sx (read (memory :> bytes8 addr) s) ,,
           events := CONS (EventLoad (addr,1)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_LDRSH = define
 `arm_LDRSH (Rt:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           Rt := word_sx (read (memory :> bytes16 addr) s) ,,
           events := CONS (EventLoad (addr,2)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

(*** LDRSW loads a word and sign-extends it; the decoder always supplies
 *** an X register Rt.
 ***)

let arm_LDRSW = define
 `arm_LDRSW (Rt:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           Rt := word_sx (read (memory :> bytes32 addr) s) ,,
           events := CONS (EventLoad (addr,4)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

(*** the actually encodable offsets are a bit more limited for LDP ***)
(*** But this is all ignored at the present level and left to decoder ***)

(*** LDP with Rt1 = Rt2 is CONSTRAINED UNPREDICTABLE (the result may be ***)
(*** UNKNOWN, or the instruction a NOP or UNDEFINED), so like the other ***)
(*** unpredictable cases it has arbitrary semantics, ASSIGNS entirety.  ***)
(*** The orthogonality condition already excludes Rt1 = Rt2 except for  ***)
(*** the zero registers XZR and WZR, which as constants are orthogonal  ***)
(*** to themselves; hence the explicit ~(Rt1 = Rt2).                    ***)

let arm_LDP = define
 `arm_LDP (Rt1:(armstate,N word)component)
          (Rt2:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            ~(Rt1 = Rt2) /\ orthogonal_components Rt1 Rt2 /\
            (offset_writesback off
             ==> orthogonal_components Rt1 Rn /\ orthogonal_components Rt2 Rn)
         then
           let w = dimindex(:N) DIV 8 in
           Rt1 := read (memory :> wbytes addr) s ,,
           Rt2 := read (memory :> wbytes(word_add addr (word w))) s ,,
           events := CONS (EventLoad (addr,2 * w)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

(*** LDP of two S registers. The S registers have no named constants as ***)
(*** the D and Q registers have, so that ~(Rt1 = Rt2) of arm_LDP cannot  ***)
(*** be decided for them; for S registers the orthogonality condition    ***)
(*** alone excludes Rt1 = Rt2, as there is no zero register to exempt.   ***)

let arm_LDP_S = define
 `arm_LDP_S (Rt1:(armstate,N word)component)
            (Rt2:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            orthogonal_components Rt1 Rt2 /\
            (offset_writesback off
             ==> orthogonal_components Rt1 Rn /\ orthogonal_components Rt2 Rn)
         then
           let w = dimindex(:N) DIV 8 in
           Rt1 := read (memory :> wbytes addr) s ,,
           Rt2 := read (memory :> wbytes(word_add addr (word w))) s ,,
           events := CONS (EventLoad (addr,2 * w)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

(*** LDPSW loads two words and sign-extends each to an X register. As for ***)
(*** LDP, Rt1 = Rt2 is CONSTRAINED UNPREDICTABLE and has arbitrary     ***)
(*** semantics; the decoder always supplies X registers.                 ***)

let arm_LDPSW = define
 `arm_LDPSW (Rt1:(armstate,N word)component)
            (Rt2:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            ~(Rt1 = Rt2) /\ orthogonal_components Rt1 Rt2 /\
            (offset_writesback off
             ==> orthogonal_components Rt1 Rn /\ orthogonal_components Rt2 Rn)
         then
           Rt1 := word_sx (read (memory :> bytes32 addr) s) ,,
           Rt2 := word_sx (read (memory :> bytes32 (word_add addr (word 4))) s) ,,
           events := CONS (EventLoad (addr,8)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_STP = define
 `arm_STP (Rt1:(armstate,N word)component)
          (Rt2:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off
             ==> orthogonal_components Rt1 Rn /\ orthogonal_components Rt2 Rn)
         then
           let w = dimindex(:N) DIV 8 in
           memory :> wbytes addr := read Rt1 s ,,
           memory :> wbytes(word_add addr (word w)) := read Rt2 s ,,
           events := CONS (EventStore (addr,2 * w)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

(* Four-register contiguous load/store for little-endian LD1/ST1. *)

let arm_LDP4 = define
 `arm_LDP4 (Rt1:(armstate,N word)component)
           (Rt2:(armstate,N word)component)
           (Rt3:(armstate,N word)component)
           (Rt4:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            orthogonal_components Rt1 Rt2 /\
            orthogonal_components Rt1 Rt3 /\
            orthogonal_components Rt1 Rt4 /\
            orthogonal_components Rt2 Rt3 /\
            orthogonal_components Rt2 Rt4 /\
            orthogonal_components Rt3 Rt4 /\
            (offset_writesback off
             ==> orthogonal_components Rt1 Rn /\ orthogonal_components Rt2 Rn /\
                 orthogonal_components Rt3 Rn /\ orthogonal_components Rt4 Rn)
         then
           let w = dimindex(:N) DIV 8 in
           Rt1 := read (memory :> wbytes addr) s ,,
           Rt2 := read (memory :> wbytes(word_add addr (word w))) s ,,
           Rt3 := read (memory :> wbytes(word_add addr (word(2 * w)))) s ,,
           Rt4 := read (memory :> wbytes(word_add addr (word(3 * w)))) s ,,
           events := CONS (EventLoad (addr,4 * w)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_STP4 = define
 `arm_STP4 (Rt1:(armstate,N word)component)
           (Rt2:(armstate,N word)component)
           (Rt3:(armstate,N word)component)
           (Rt4:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off
             ==> orthogonal_components Rt1 Rn /\ orthogonal_components Rt2 Rn /\
                 orthogonal_components Rt3 Rn /\ orthogonal_components Rt4 Rn)
         then
           let w = dimindex(:N) DIV 8 in
           memory :> wbytes addr := read Rt1 s ,,
           memory :> wbytes(word_add addr (word w)) := read Rt2 s ,,
           memory :> wbytes(word_add addr (word(2 * w))) := read Rt3 s ,,
           memory :> wbytes(word_add addr (word(3 * w))) := read Rt4 s ,,
           events := CONS (EventStore (addr,4 * w)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

(* There is a bit of duplication in the following defintions.
  We have to do this because one step in symbolic execution
  doesn't handle let binding of pairs. *)
let word_deinterleave2_x = new_definition
  `(word_deinterleave2_x:
    ((N tybit0)tybit0)word->(N tybit0)word)
      z =
    let zlo = word_split_lo z in
    let zhi = word_split_hi z in
    let xlo = word_split_lo zlo in
    let xhi = word_split_lo zhi in
    word_join xhi xlo`;;

let word_deinterleave2_y = new_definition
  `(word_deinterleave2_y:
    ((N tybit0)tybit0)word->(N tybit0)word)
      z =
    let zlo = word_split_lo z in
    let zhi = word_split_hi z in
    let ylo = word_split_hi zlo in
    let yhi = word_split_hi zhi in
    word_join yhi ylo`;;

let word_deinterleave4_x = new_definition
  `(word_deinterleave4_x:
      (((N tybit0)tybit0)tybit0)word
      ->((N tybit0)tybit0)word)
      z =
    let zlo = word_split_lo z in
    let zhi = word_split_hi z in
    let xlo = word_deinterleave2_x zlo in
    let xhi = word_deinterleave2_x zhi in
    word_join xhi xlo`;;

let word_deinterleave4_y = new_definition
  `(word_deinterleave4_y:
      (((N tybit0)tybit0)tybit0)word
      ->((N tybit0)tybit0)word)
      z =
    let zlo = word_split_lo z in
    let zhi = word_split_hi z in
    let ylo = word_deinterleave2_y zlo in
    let yhi = word_deinterleave2_y zhi in
    word_join yhi ylo`;;

let word_deinterleave8_x = new_definition
  `(word_deinterleave8_x:
      ((((N tybit0)tybit0)tybit0)tybit0)word
      ->(((N tybit0)tybit0)tybit0)word)
      z =
    let zlo = word_split_lo z in
    let zhi = word_split_hi z in
    let xlo = word_deinterleave4_x zlo in
    let xhi = word_deinterleave4_x zhi in
    word_join xhi xlo`;;

let word_deinterleave8_y = new_definition
  `(word_deinterleave8_y:
      ((((N tybit0)tybit0)tybit0)tybit0)word
      ->(((N tybit0)tybit0)tybit0)word)
      z =
    let zlo = word_split_lo z in
    let zhi = word_split_hi z in
    let ylo = word_deinterleave4_y zlo in
    let yhi = word_deinterleave4_y zhi in
    word_join yhi ylo`;;

let word_deinterleave16_x = new_definition
  `(word_deinterleave16_x:
     (((((N tybit0)tybit0)tybit0)tybit0)tybit0)word
    ->((((N tybit0)tybit0)tybit0)tybit0)word)
      z =
    let zlo = word_split_lo z in
    let zhi = word_split_hi z in
    let xlo = word_deinterleave8_x zlo in
    let xhi = word_deinterleave8_x zhi in
    word_join xhi xlo`;;

let word_deinterleave16_y = new_definition
  `(word_deinterleave16_y:
     (((((N tybit0)tybit0)tybit0)tybit0)tybit0)word
    ->((((N tybit0)tybit0)tybit0)tybit0)word)
      z =
    let zlo = word_split_lo z in
    let zhi = word_split_hi z in
    let ylo = word_deinterleave8_y zlo in
    let yhi = word_deinterleave8_y zhi in
    word_join yhi ylo`;;

(* Association of ,, is not well understood by symbolic execution.
   So instead of doing `((a := x ,, b := y) ,, c := z) s`, we do
   `(a := x ,, b := y ,, c := z) s` *)
let arm_LD2 = define
  `arm_LD2 Rt Rtt Rn off datasize esize =
    \s. let address = read Rn s in
        let eaddr = word_add address (offset_address off s) in
        (if (Rn = SP ==> aligned 16 address) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           (if datasize = 128 then
              let tmp:(256 word) = read (memory :> wbytes eaddr) s in
              let (x:128 word) =
                if esize = 64 then word_deinterleave2_x tmp
                else if esize = 32 then word_deinterleave4_x tmp
                else if esize = 16 then word_deinterleave8_x tmp
                else word_deinterleave16_x tmp in
              let (y:128 word) =
                if esize = 64 then word_deinterleave2_y tmp
                else if esize = 32 then word_deinterleave4_y tmp
                else if esize = 16 then word_deinterleave8_y tmp
                else word_deinterleave16_y tmp in
              (Rt := x),, (Rtt := y) ,,
              events := CONS (EventLoad (eaddr,32)) (read events s) ,,
              (if offset_writesback off
               then Rn := word_add address (offset_writeback off s)
               else (=))
            else
              let tmp:(128 word) = read (memory :> wbytes eaddr) s in
              let (x:64 word) =
                if esize = 32 then word_deinterleave2_x tmp
                else if esize = 16 then word_deinterleave4_x tmp
                else word_deinterleave8_x tmp in
              let (y:64 word) =
                if esize = 32 then word_deinterleave2_y tmp
                else if esize = 16 then word_deinterleave4_y tmp
                else word_deinterleave8_y tmp in
              (Rt := word_zx x:(128)word),, (Rtt := word_zx y:(128)word) ,,
              events := CONS (EventLoad (eaddr,16)) (read events s) ,,
              (if offset_writesback off
               then Rn := word_add address (offset_writeback off s)
               else (=)))
         else ASSIGNS entirety) s`;;

let arm_ST2 = define
  `arm_ST2 Rt Rtt Rn off datasize esize =
    \s. let address = read Rn s in
        let eaddr = word_add address (offset_address off s) in
        (if (Rn = SP ==> aligned 16 address) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           let (x:128 word) = read Rt s in
           let (y:128 word) = read Rtt s in
           (if datasize = 128 then
              let (tmp:256 word) =
                if esize = 64 then word_interleave2 x y
                else if esize = 32 then word_interleave4 x y
                else if esize = 16 then word_interleave8 x y
                else word_interleave16 x y in
              memory :> wbytes eaddr := tmp
            else
              let (x:64 word) = word_subword x (0, 64) in
              let (y:64 word) = word_subword y (0, 64) in
              let (tmp:128 word) =
                if esize = 32 then word_interleave2 x y
                else if esize = 16 then word_interleave4 x y
                else word_interleave8 x y in
              memory :> wbytes eaddr := tmp) ,,
            events := CONS (EventStore (eaddr,datasize DIV 4)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add address (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_LD1R = define
  `arm_LD1R (Rt:(armstate,(128)word)component) Rn off esize datasize =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           (if datasize = 128 then
              let (replicated:128 word) =
                (if esize = 64 then
                  word_duplicate ((read (memory :> wbytes addr) s):(64)word)
                else if esize = 32 then
                  word_duplicate ((read (memory :> wbytes addr) s):(32)word)
                else if esize = 16 then
                  word_duplicate ((read (memory :> wbytes addr) s):(16)word)
                else
                  word_duplicate ((read (memory :> wbytes addr) s):(8)word)) in
              (Rt := replicated)
            else
              let (replicated:64 word) =
                (if esize = 64 then read (memory :> wbytes addr) s
                else if esize = 32 then
                  word_duplicate ((read (memory :> wbytes addr) s):(32)word)
                else if esize = 16 then
                  word_duplicate ((read (memory :> wbytes addr) s):(16)word)
                else
                  word_duplicate ((read (memory :> wbytes addr) s):(8)word)) in
              (Rt := (word_zx replicated):(128)word)) ,,
            events := CONS (EventLoad (addr,esize DIV 8)) (read events s) ,,
            (if offset_writesback off
             then Rn := word_add base (offset_writeback off s)
             else (=))
         else ASSIGNS entirety) s`;;

let arm_LD3 = define
 `arm_LD3 [Rt1;Rt2;Rt3] Rn off datasize esize =
    \s:armstate.
        let address = read Rn s in
        let eaddr = word_add address (offset_address off s) in
        (if Rn = SP ==> aligned 16 address then
          (if datasize = 128 then
             let raw:384 word = read (memory :> wbytes eaddr) s in
             let [il1;il2;il3]:int128 list = word_deinterleave 3 esize raw in
             (Rt1 := il1) ,, (Rt2 := il2) ,, (Rt3 := il3)
           else
             let raw:192 word = read (memory :> wbytes eaddr) s in
             let [il1;il2;il3]:int64 list = word_deinterleave 3 esize raw in
             (Rt1 := word_zx il1) ,,
             (Rt2 := word_zx il2) ,,
             (Rt3 := word_zx il3)) ,,
           events := CONS (EventLoad (eaddr,3 * datasize DIV 8))
                          (read events s) ,,
           (if offset_writesback off
            then Rn := word_add address (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_ST3 = define
 `arm_ST3 [Rt1;Rt2;Rt3] Rn off datasize esize =
    \s:armstate.
        let address = read Rn s in
        let eaddr = word_add address (offset_address off s) in
        (if Rn = SP ==> aligned 16 address then
           let raw1:int128 = read Rt1 s
           and raw2 = read Rt2 s
           and raw3 = read Rt3 s in
           (if datasize = 128 then
             let ilv:384 word = word_interleave esize [raw1;raw2;raw3] in
             (memory :> wbytes eaddr) := ilv
           else
             let ilv:192 word = word_interleave esize
                [word_zx raw1:int64; word_zx raw2; word_zx raw3] in
             (memory :> wbytes eaddr) := ilv) ,,
           events := CONS (EventStore (eaddr,3 * datasize DIV 8))
                          (read events s) ,,
           (if offset_writesback off
            then Rn := word_add address (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

(*** LD4/ST4 are the analogs of LD3/ST3 for four consecutive registers:    ***)
(*** element i of the j-th register is element 4 * i + j of the memory.    ***)

let arm_LD4 = define
 `arm_LD4 [Rt1;Rt2;Rt3;Rt4] Rn off datasize esize =
    \s:armstate.
        let address = read Rn s in
        let eaddr = word_add address (offset_address off s) in
        (if Rn = SP ==> aligned 16 address then
          (if datasize = 128 then
             let raw:512 word = read (memory :> wbytes eaddr) s in
             let [il1;il2;il3;il4]:int128 list =
               word_deinterleave 4 esize raw in
             (Rt1 := il1) ,, (Rt2 := il2) ,, (Rt3 := il3) ,, (Rt4 := il4)
           else
             let raw:256 word = read (memory :> wbytes eaddr) s in
             let [il1;il2;il3;il4]:int64 list =
               word_deinterleave 4 esize raw in
             (Rt1 := word_zx il1) ,,
             (Rt2 := word_zx il2) ,,
             (Rt3 := word_zx il3) ,,
             (Rt4 := word_zx il4)) ,,
           events := CONS (EventLoad (eaddr,4 * datasize DIV 8))
                          (read events s) ,,
           (if offset_writesback off
            then Rn := word_add address (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_ST4 = define
 `arm_ST4 [Rt1;Rt2;Rt3;Rt4] Rn off datasize esize =
    \s:armstate.
        let address = read Rn s in
        let eaddr = word_add address (offset_address off s) in
        (if Rn = SP ==> aligned 16 address then
           let raw1:int128 = read Rt1 s
           and raw2 = read Rt2 s
           and raw3 = read Rt3 s
           and raw4 = read Rt4 s in
           (if datasize = 128 then
             let ilv:512 word = word_interleave esize [raw1;raw2;raw3;raw4] in
             (memory :> wbytes eaddr) := ilv
           else
             let ilv:256 word = word_interleave esize
                [word_zx raw1:int64; word_zx raw2; word_zx raw3;
                 word_zx raw4] in
             (memory :> wbytes eaddr) := ilv) ,,
           events := CONS (EventStore (eaddr,4 * datasize DIV 8))
                          (read events s) ,,
           (if offset_writesback off
            then Rn := word_add address (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

(* Three-register contiguous load/store for little-endian LD1/ST1. *)

let arm_LDP3 = define
 `arm_LDP3 (Rt1:(armstate,N word)component)
           (Rt2:(armstate,N word)component)
           (Rt3:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            orthogonal_components Rt1 Rt2 /\
            orthogonal_components Rt1 Rt3 /\
            orthogonal_components Rt2 Rt3 /\
            (offset_writesback off
             ==> orthogonal_components Rt1 Rn /\ orthogonal_components Rt2 Rn /\
                 orthogonal_components Rt3 Rn)
         then
           let w = dimindex(:N) DIV 8 in
           Rt1 := read (memory :> wbytes addr) s ,,
           Rt2 := read (memory :> wbytes(word_add addr (word w))) s ,,
           Rt3 := read (memory :> wbytes(word_add addr (word(2 * w)))) s ,,
           events := CONS (EventLoad (addr,3 * w)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_STP3 = define
 `arm_STP3 (Rt1:(armstate,N word)component)
           (Rt2:(armstate,N word)component)
           (Rt3:(armstate,N word)component) Rn off =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off
             ==> orthogonal_components Rt1 Rn /\ orthogonal_components Rt2 Rn /\
                 orthogonal_components Rt3 Rn)
         then
           let w = dimindex(:N) DIV 8 in
           memory :> wbytes addr := read Rt1 s ,,
           memory :> wbytes(word_add addr (word w)) := read Rt2 s ,,
           memory :> wbytes(word_add addr (word(2 * w))) := read Rt3 s ,,
           events := CONS (EventStore (addr,3 * w)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

(* LD1/ST1 (single structure, single lane). Loads/stores one element of a
   vector register, leaving the other lanes intact for LD1 (asisdlso class).
   esize selects the lane width (8/16/32/64), ix the lane index. *)

let arm_LD1_LANE = define
 `arm_LD1_LANE (Rt:(armstate,(128)word)component) Rn off esize ix =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           let old:(128)word = read Rt s in
           let nu:(128)word =
             (if esize = 64 then
                word_insert old (64 * ix,64)
                  ((read (memory :> wbytes addr) s):(64)word)
              else if esize = 32 then
                word_insert old (32 * ix,32)
                  ((read (memory :> wbytes addr) s):(32)word)
              else if esize = 16 then
                word_insert old (16 * ix,16)
                  ((read (memory :> wbytes addr) s):(16)word)
              else
                word_insert old (8 * ix,8)
                  ((read (memory :> wbytes addr) s):(8)word)) in
           Rt := nu ,,
           events := CONS (EventLoad (addr,esize DIV 8)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

let arm_ST1_LANE = define
 `arm_ST1_LANE (Rt:(armstate,(128)word)component) Rn off esize ix =
    \s. let base = read Rn s in
        let addr = word_add base (offset_address off s) in
        (if (Rn = SP ==> aligned 16 base) /\
            (offset_writesback off ==> orthogonal_components Rt Rn)
         then
           let v:(128)word = read Rt s in
           (if esize = 64 then
              memory :> wbytes addr := (word_subword v (64 * ix,64):(64)word)
            else if esize = 32 then
              memory :> wbytes addr := (word_subword v (32 * ix,32):(32)word)
            else if esize = 16 then
              memory :> wbytes addr := (word_subword v (16 * ix,16):(16)word)
            else
              memory :> wbytes addr := (word_subword v (8 * ix,8):(8)word)) ,,
           events := CONS (EventStore (addr,esize DIV 8)) (read events s) ,,
           (if offset_writesback off
            then Rn := word_add base (offset_writeback off s)
            else (=))
         else ASSIGNS entirety) s`;;

(* ------------------------------------------------------------------------- *)
(* SHA-related SIMD operations                                               *)
(* ------------------------------------------------------------------------- *)

let arm_SHA256H = define
 `arm_SHA256H Rd Rn Rm =
    \s:armstate.
        let d = read Rd s
        and n = read Rn s
        and m = read Rm s in
        let d' = sha256h d n m in
        (Rd := d') s`;;

let arm_SHA256H2 = define
 `arm_SHA256H2 Rd Rn Rm =
    \s:armstate.
        let d = read Rd s
        and n = read Rn s
        and m = read Rm s in
        let d' = sha256h2 d n m in
        (Rd := d') s`;;

let arm_SHA256SU0 = define
 `arm_SHA256SU0 Rd Rm =
    \s:armstate.
        let d = read Rd s
        and m = read Rm s in
        let d' = sha256su0 d m in
        (Rd := d') s`;;

let arm_SHA256SU1 = define
 `arm_SHA256SU1 Rd Rn Rm =
    \s:armstate.
        let d = read Rd s
        and n = read Rn s
        and m = read Rm s in
        let d' = sha256su1 d n m in
        (Rd := d') s`;;

let arm_SHA512H = define
 `arm_SHA512H Rd Rn Rm =
    \s:armstate.
        let d = read Rd s
        and n = read Rn s
        and m = read Rm s in
        let d' = sha512h d n m in
        (Rd := d') s`;;

let arm_SHA512H2 = define
 `arm_SHA512H2 Rd Rn Rm =
    \s:armstate.
        let d = read Rd s
        and n = read Rn s
        and m = read Rm s in
        let d' = sha512h2 d n m in
        (Rd := d') s`;;

let arm_SHA512SU0 = define
 `arm_SHA512SU0 Rd Rm =
    \s:armstate.
        let d = read Rd s
        and m = read Rm s in
        let d' = sha512su0 d m in
        (Rd := d') s`;;

let arm_SHA512SU1 = define
 `arm_SHA512SU1 Rd Rn Rm =
    \s:armstate.
        let d = read Rd s
        and n = read Rn s
        and m = read Rm s in
        let d' = sha512su1 d n m in
        (Rd := d') s`;;

let arm_RAX1 = define
 `arm_RAX1 Rd Rn Rm =
    \s:armstate.
      let n:int128 = read Rn s
      and m:int128 = read Rm s in
      let hi:int64 = word_subword m (64,64)
      and lo:int64 = word_subword m (0,64) in
      let d' = word_xor n (word_join (word_rol hi 1) (word_rol lo 1)) in
      (Rd := d') s`;;

(* ------------------------------------------------------------------------- *)
(* Cryptographic four-register                                               *)
(* ------------------------------------------------------------------------- *)

let arm_EOR3 = define
 `arm_EOR3 Rd Rn Rm Ra =
    \s:armstate.
      let n:int128 = read Rn s
      and m:int128 = read Rm s
      and a:int128 = read Ra s in
      let d':int128 = word_xor (word_xor n m) a in
      (Rd := d') s`;;

let arm_BCAX = define
 `arm_BCAX Rd Rn Rm Ra =
    \s:armstate.
      let n:int128 = read Rn s
      and m:int128 = read Rm s
      and a:int128 = read Ra s in
      let d':int128 = word_xor n (word_and m (word_not a)) in
      (Rd := d') s`;;


(* ------------------------------------------------------------------------- *)
(* Cryptographic AES                                                         *)
(* ------------------------------------------------------------------------- *)
let arm_AESE = define
 `arm_AESE Rd Rn =
    \s:armstate.
        let d = read Rd s
        and n = read Rn s in
        let d' = aese d n in
        (Rd := d') s`;;

let arm_AESMC = define
 `arm_AESMC Rd Rn =
    \s:armstate.
        let n = read Rn s in
        let d' = aesmc n in
        (Rd := d') s`;;

let arm_AESD = define
  `arm_AESD Rd Rn =
     \s:armstate.
       let d = read Rd s
       and n = read Rn s in
       let d' = aesd d n in
       (Rd := d') s`;;

let arm_AESIMC = define
  `arm_AESIMC Rd Rn =
     \s:armstate.
       let n = read Rn s in
       let d' = aesimc n in
       (Rd := d') s`;;

(* ------------------------------------------------------------------------- *)
(* XAR : Exclusive-OR and Rotate                                             *)
(* ------------------------------------------------------------------------- *)

let arm_XAR = define
  `arm_XAR Rd Rn Rm imm6 =
    \s:armstate.
      let n:int128 = read Rn s
      and m:int128 = read Rm s in
      let tmp:int128 = word_xor n m in
      let hi:int64 = word_subword tmp (64,64)
      and lo:int64 = word_subword tmp (0,64) in
      let d':int128 = word_join (word_ror hi (val imm6)) (word_ror lo (val imm6)) in
      (Rd := d') s`;;

(* ------------------------------------------------------------------------- *)
(* Pseudo-instructions that are defined by ARM as aliases.                   *)
(* ------------------------------------------------------------------------- *)

let arm_BEQ = define `arm_BEQ = arm_Bcond Condition_EQ`;;
let arm_BNE = define `arm_BNE = arm_Bcond Condition_NE`;;
let arm_BCS = define `arm_BCS = arm_Bcond Condition_CS`;;
let arm_BHS = define `arm_BHS = arm_Bcond Condition_HS`;;
let arm_BCC = define `arm_BCC = arm_Bcond Condition_CC`;;
let arm_BLO = define `arm_BLO = arm_Bcond Condition_LO`;;
let arm_BMI = define `arm_BMI = arm_Bcond Condition_MI`;;
let arm_BPL = define `arm_BPL = arm_Bcond Condition_PL`;;
let arm_BVS = define `arm_BVS = arm_Bcond Condition_VS`;;
let arm_BVC = define `arm_BVC = arm_Bcond Condition_VC`;;
let arm_BHI = define `arm_BHI = arm_Bcond Condition_HI`;;
let arm_BLS = define `arm_BLS = arm_Bcond Condition_LS`;;
let arm_BGE = define `arm_BGE = arm_Bcond Condition_GE`;;
let arm_BLT = define `arm_BLT = arm_Bcond Condition_LT`;;
let arm_BGT = define `arm_BGT = arm_Bcond Condition_GT`;;
let arm_BLE = define `arm_BLE = arm_Bcond Condition_LE`;;
let arm_BAL = define `arm_BAL = arm_Bcond Condition_AL`;;
let arm_BNV = define `arm_BNV = arm_Bcond Condition_NV`;;

let arm_CINC = define
 `arm_CINC Rd Rn cc = arm_CSINC Rd Rn Rn (invert_condition cc)`;;

let arm_CINV = define
 `arm_CINV Rd Rn cc = arm_CSINV Rd Rn Rn (invert_condition cc)`;;

let arm_CNEG = define
 `arm_CNEG Rd Rn cc = arm_CSNEG Rd Rn Rn (invert_condition cc)`;;

let arm_CMN = define `arm_CMN Rm Rn = arm_ADDS ZR Rm Rn`;;
let arm_CMP = define `arm_CMP Rm Rn = arm_SUBS ZR Rm Rn`;;

let arm_CSET = define
  `arm_CSET Rd cc = arm_CSINC Rd ZR ZR (invert_condition cc)`;;

let arm_CSETM = define
  `arm_CSETM Rd cc = arm_CSINV Rd ZR ZR (invert_condition cc)`;;

let arm_MOV = define `arm_MOV Rd Rm = arm_ORR Rd ZR Rm`;;
let arm_MOV_VEC = define
 `arm_MOV_VEC Rd Rn datasize = arm_ORR_VEC Rd Rn Rn datasize`;;

let arm_MNEG = define `arm_MNEG Rd Rn Rm = arm_MSUB Rd Rn Rm ZR`;;
let arm_MUL = define `arm_MUL Rd Rn Rm = arm_MADD Rd Rn Rm ZR`;;

let arm_MVN = define `arm_MVN Rd Rm = arm_ORN Rd ZR Rm`;;

let arm_NEG = define `arm_NEG Rd Rm = arm_SUB Rd ZR Rm`;;
let arm_NEGS = define `arm_NEGS Rd Rm = arm_SUBS Rd ZR Rm`;;

let arm_NGC = define `arm_NGC Rd Rm = arm_SBC Rd ZR Rm`;;
let arm_NGCS = define `arm_NGCS Rd Rm = arm_SBCS Rd ZR Rm`;;

let arm_ROR = define `arm_ROR Rd Rs lsb = arm_EXTR Rd Rs Rs lsb`;;

let arm_TST = define `arm_TST Rm Rn = arm_ANDS ZR Rm Rn`;;

let arm_SMNEGL = define `arm_SMNEGL Rd Rn Rm = arm_SMSUBL Rd Rn Rm XZR`;;
let arm_SMULL = define `arm_SMULL Rd Rn Rm = arm_SMADDL Rd Rn Rm XZR`;;

let arm_UMNEGL = define `arm_UMNEGL Rd Rn Rm = arm_UMSUBL Rd Rn Rm XZR`;;
let arm_UMULL = define `arm_UMULL Rd Rn Rm = arm_UMADDL Rd Rn Rm XZR`;;

let ARM_INSTRUCTION_ALIASES =
 [arm_BEQ; arm_BNE; arm_BCS; arm_BHS; arm_BCC;
  arm_BLO; arm_BMI; arm_BPL; arm_BVS; arm_BVC;
  arm_BHI; arm_BLS; arm_BGE; arm_BLT; arm_BGT;
  arm_BLE; arm_BAL; arm_BNV; arm_CINC; arm_CINV;
  arm_CNEG; arm_CMN; arm_CMP;arm_CSET; arm_CSETM;
  arm_MOV; arm_MOV_VEC;
  arm_MNEG; arm_MUL; arm_MVN; arm_NEG;
  arm_NEGS; arm_NGC; arm_NGCS; arm_ROR; arm_TST;
  arm_SMNEGL; arm_SMULL; arm_UMNEGL; arm_UMULL];;

(* ------------------------------------------------------------------------- *)
(* These three are treated by ARM as aliases, but since they are such        *)
(* natural top-level operations we define them a priori then prove           *)
(* they are equivalent to their xBFM instances given some sideconditions.    *)
(* The decoder will return them directly instead of expanding to SBFM/UBFM.  *)
(*                                                                           *)
(* Note that you can't actually encode a left shift by zero bits; it         *)
(* is instead interpreted as a right shift by zero bits. However the alias   *)
(* arm_LSL with a zero shift does in fact mean the same thing anyway.        *)
(* ------------------------------------------------------------------------- *)

let arm_ASR = define
 `arm_ASR Rd Rn imm =
    \s. let x:N word = read Rn (s:armstate) in
        let y = word_ishr x imm in
        (Rd := y) s`;;

let arm_LSL = define
 `arm_LSL Rd Rn imm =
        \s. let x:N word = read Rn (s:armstate) in
            let y = word_shl x imm in
            (Rd := y) s`;;

let arm_LSR = define
 `arm_LSR Rd Rn imm =
       \s. let x:N word = read Rn (s:armstate) in
           let y = word_ushr x imm in
           (Rd := y) s`;;

let arm_ASR_ALIAS = prove
 (`immr < dimindex(:N) /\ imms = dimindex(:N) - 1
   ==> arm_SBFM (Rd:(armstate,N word)component) Rn immr imms =
       arm_ASR Rd Rn immr`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `s:armstate` THEN ASM_REWRITE_TAC[arm_ASR; arm_SBFM] THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `r < n ==> n - 1 >= r`] THEN
  REWRITE_TAC[word_sxfrom] THEN
  ASM_SIMP_TAC[ARITH_RULE `r < n ==> n - 1 - (n - 1 - r) = r`] THEN
  SIMP_TAC[WORD_EQ_BITS_ALT; BIT_WORD_ISHR; BIT_WORD_SHL;
           BIT_WORD_SUBWORD] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[ARITH_RULE `r < n ==> r + n - 1 - r = n - 1`] THEN
  REWRITE_TAC[ARITH_RULE `r + (i + r) - r:num = i + r`] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let arm_LSL_ALIAS = prove
 (`immr < dimindex(:N) /\ imms + 1 = immr
   ==> arm_UBFM (Rd:(armstate,N word)component) Rn immr imms =
       arm_LSL Rd Rn (dimindex(:N) - immr)`,
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `s:armstate` THEN ASM_REWRITE_TAC[arm_LSL; arm_UBFM] THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[ARITH_RULE `~(s >= s + 1)`] THEN
  ASM_SIMP_TAC[MOD_CASES; DIMINDEX_GE_1; ARITH_RULE `1 <= n ==> n - d < 2 * n`;
               ARITH_RULE `1 <= n ==> (n - d < n <=> ~(d = 0))`] THEN
  SIMP_TAC[COND_SWAP; SUB_0; SUB_REFL; GE] THEN
  ASM_CASES_TAC `imm = 0` THEN
  ASM_SIMP_TAC[LE_0; SUB_0; SUB_ADD; DIMINDEX_GE_1; GSYM WORD_ZX_SUBWORD;
               WORD_ZX_TRIVIAL; WORD_SHL_ZERO] THEN
  ASM_SIMP_TAC[ARITH_RULE `d < n ==> ~(n - d <= n - 1 - d)`] THEN
  ASM_SIMP_TAC[ARITH_RULE `d:num < n ==> n - (n - d) = d`] THEN
  ASM_SIMP_TAC[ARITH_RULE `d < n ==> n - 1 - d + 1 = n - d`] THEN
  MATCH_MP_TAC WORD_SHL_SUBWORD THEN ARITH_TAC);;

let arm_LSR_ALIAS = prove
 (`immr < dimindex(:N) /\ imms = dimindex(:N) - 1
   ==> arm_UBFM (Rd:(armstate,N word)component) Rn immr imms =
       arm_LSR Rd Rn immr`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `s:armstate` THEN ASM_REWRITE_TAC[arm_LSR; arm_UBFM] THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `d < n ==> n - 1 >= d`] THEN
  ASM_SIMP_TAC[ARITH_RULE `d < n ==> n - 1 - d + 1 = n - d`] THEN
  REWRITE_TAC[WORD_USHR_AS_SUBWORD]);;

(* ------------------------------------------------------------------------- *)
(* The ROR alias does amount to the same thing as the word_ror operation.    *)
(* ------------------------------------------------------------------------- *)

let arm_ROR_ALT = prove
 (`arm_ROR Rd Rs lsb =
    \s:armstate. (Rd := word_ror (read Rs s) lsb) s`,
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `s:armstate` THEN
  REWRITE_TAC[arm_ROR; arm_EXTR] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ONCE_REWRITE_TAC[WORD_ROR_MOD] THEN
  SIMP_TAC[WORD_SUBWORD_JOIN_SELF; LE_REFL; LT_IMP_LE; MOD_LT_EQ;
           DIMINDEX_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* The conditional comparison instructions expressed in another way.         *)
(* ------------------------------------------------------------------------- *)

let arm_CCMN_ALT = prove
 (`arm_CCMN Rm Rn nzcv cc s =
   if condition_semantics cc s then arm_CMN Rm Rn s else (flags := nzcv) s`,
  REWRITE_TAC[arm_CCMN; arm_CMN; arm_ADDS] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARM_ZERO_REGISTER; WRITE_RVALUE; seq; assign; UNWIND_THM1] THEN
  ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SPEC_TAC(`s:armstate`,`s:armstate`) THEN MATCH_MP_TAC armstate_INDUCT THEN
  REWRITE_TAC[NF; ZF; CF; VF; WRITE_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[armstate_COMPONENTS] THEN
  REPEAT GEN_TAC THEN REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN
  GEN_REWRITE_TAC I [WORD_EQ_BITS_ALT] THEN
  REWRITE_TAC[GSYM READ_BITELEMENT; READ_WRITE_BITELEMENT_GEN; DIMINDEX_4] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let arm_CCMP_ALT = prove
 (`arm_CCMP Rm Rn nzcv cc s =
   if condition_semantics cc s then arm_CMP Rm Rn s else (flags := nzcv) s`,
  REWRITE_TAC[arm_CCMP; arm_CMP; arm_SUBS] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARM_ZERO_REGISTER; WRITE_RVALUE; seq; assign; UNWIND_THM1] THEN
  ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SPEC_TAC(`s:armstate`,`s:armstate`) THEN MATCH_MP_TAC armstate_INDUCT THEN
  REWRITE_TAC[NF; ZF; CF; VF; WRITE_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[armstate_COMPONENTS] THEN
  REPEAT GEN_TAC THEN REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN
  GEN_REWRITE_TAC I [WORD_EQ_BITS_ALT] THEN
  REWRITE_TAC[GSYM READ_BITELEMENT; READ_WRITE_BITELEMENT_GEN; DIMINDEX_4] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Not true aliases, but this actually reflects how the ARM manual does      *)
(* it. I guess this inverted carry trick goes back to the System/360 if not  *)
(* before, and was also the way to do subtraction with borrow on the 6502.   *)
(* http://www.righto.com/2012/12/the-6502-overflow-flag-explained.html       *)
(* The same thing for SUBS and SUBS but they don't naturally look as tidy.   *)
(* ------------------------------------------------------------------------- *)

let ARM_SBC_ALT = prove
 (`!Rd Rm Rn:(armstate,N word)component.
        arm_SBC Rd Rm Rn = arm_ADC Rd Rm (Rn :> evaluate word_not)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  REWRITE_TAC[arm_ADC; arm_SBC; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_WRITE_EVALUATE] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[WORD_BITVAL_NOT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC WORD_RULE);;

let ARM_SBCS_ALT = prove
 (`!Rd Rm Rn:(armstate,N word)component.
        arm_SBCS Rd Rm Rn = arm_ADCS Rd Rm (Rn :> evaluate word_not)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  REWRITE_TAC[arm_ADCS; arm_SBCS; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_WRITE_EVALUATE] THEN
  MAP_EVERY ABBREV_TAC
   [`x = read (Rm:(armstate,N word)component) s`;
    `y = read (Rn:(armstate,N word)component) s`;
    `c = read CF s`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[NOCARRY_WORD_SBB; CARRY_WORD_ADC] THEN
  REWRITE_TAC[IVAL_WORD_NOT; VAL_WORD_NOT; INT_BITVAL_NOT] THEN
  REWRITE_TAC[WORD_BITVAL_NOT; WORD_NOT_AS_SUB] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add x (word_sub (word_neg y) d)) c =
    word_sub x (word_add y (word_sub d c))`] THEN
  REWRITE_TAC[GSYM WORD_BITVAL_NOT] THEN AP_THM_TAC THEN
  REPLICATE_TAC 3 AP_TERM_TAC THEN REWRITE_TAC[INT_ARITH
   `x + --(y + &1) + c:int = x - (y + &1 - c)`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  BOOL_CASES_TAC `c:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  MP_TAC(ISPEC `x:N word` VAL_BOUND) THEN
  MP_TAC(ISPEC `y:N word` VAL_BOUND) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* An integer-style variant more analogous to arm_MSUB                       *)
(* ------------------------------------------------------------------------- *)

let ARM_MADD_ALT = prove
 (`!Rd Rm Rn Ra:(armstate,N word)component.
        arm_MADD Rd Rn Rm Ra =
        \s. let n:N word = read Rn s
            and m:N word = read Rm s
            and a:N word = read Ra s in
            let d:N word = iword(ival a + ival n * ival m) in
            (Rd := d) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arm_MADD; WORD_IWORD] THEN
  ABS_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[IWORD_EQ; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(a:int == a') (mod x) /\ (n == n') (mod x) /\ (m == m') (mod x)
    ==> (a' + n' * m' == a + n * m) (mod x)`) THEN
  REWRITE_TAC[IVAL_VAL_CONG]);;

(* ------------------------------------------------------------------------- *)
(* Alternatives with more convenient carry propagation predicates.           *)
(* ------------------------------------------------------------------------- *)

let arm_ADCS_ALT = prove
 (`arm_ADCS Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s
        and c = bitval(read CF s) in
        let d:int64 = word_add (word_add m n) (word c) in
        (Rd := d ,,
         NF := (ival d < &0) ,,
         ZF := (val d = 0) ,,
         CF := (2 EXP 64 <= val m + val n + c) ,,
         VF := ~(ival m + ival n + &c = ival d)) s`,
  REWRITE_TAC[arm_ADCS] THEN ABS_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[CARRY64_ADC]);;

let arm_ADDS_ALT = prove
 (`arm_ADDS Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:int64 = word_add m n in
        (Rd := d ,,
         NF := (ival d < &0) ,,
         ZF := (val d = 0) ,,
         CF := (2 EXP 64 <= val m + val n) ,,
         VF := ~(ival m + ival n = ival d)) s`,
  REWRITE_TAC[arm_ADDS] THEN ABS_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[CARRY64_ADD]);;

let arm_SBCS_ALT = prove
 (`arm_SBCS Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s
        and c = bitval(~read CF s) in
        let d:int64 = word_sub m (word_add n (word c)) in
        (Rd := d ,,
         NF := (ival d < &0) ,,
         ZF := (val d = 0) ,,
         CF := ~(val m < val n + c) ,,
         VF := ~(ival m - (ival n + &c) = ival d)) s`,
  REWRITE_TAC[arm_SBCS] THEN ABS_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[NOCARRY64_SBB; NOT_LT]);;

let arm_SUBS_ALT = prove
 (`arm_SUBS Rd Rm Rn =
    \s. let m = read Rm s
        and n = read Rn s in
        let d:int64 = word_sub m n in
        (Rd := d ,,
         NF := (ival d < &0) ,,
         ZF := (val d = 0) ,,
         CF := ~(val m < val n) ,,
         VF := ~(ival m - ival n = ival d)) s`,
  REWRITE_TAC[arm_SUBS] THEN ABS_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[NOCARRY64_SUB; NOT_LT]);;

let arm_CBNZ_ALT = prove
 (`arm_CBNZ Rt (off:21 word) =
        \s. let taken = ~(val(read Rt s) = 0) in
            let pc_next = if taken
                   then word_add (word_sub (read PC s) (word 4)) (word_sx off)
                   else read PC s in
            (PC := pc_next ,,
             events := CONS (EventJump
                (word_sub (read PC s) (word 4),pc_next,taken))
                (read events s)) s`,
  REWRITE_TAC[VAL_EQ_0; arm_CBNZ] THEN
  CONV_TAC (DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

let arm_CBZ_ALT = prove
 (`arm_CBZ Rt (off:21 word) =
        \s. let taken = (val(read Rt s) = 0) in
            let pc_next = if taken
                   then word_add (word_sub (read PC s) (word 4)) (word_sx off)
                   else read PC s in
            (PC := pc_next ,,
             events := CONS (EventJump
                (word_sub (read PC s) (word 4),pc_next,taken))
                (read events s)) s`,
  REWRITE_TAC[VAL_EQ_0; arm_CBZ] THEN
  CONV_TAC (DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

let arm_TBNZ_ALT = prove
 (`arm_TBNZ Rt (n:num) (off:16 word) =
        \s. let taken = bit n (read Rt s) in
            let pc_next = if taken
                   then word_add (word_sub (read PC s) (word 4)) (word_sx off)
                   else read PC s in
            (PC := pc_next ,,
             events := CONS (EventJump
                (word_sub (read PC s) (word 4),pc_next,taken))
                (read events s)) s`,
  REWRITE_TAC[arm_TBNZ] THEN
  CONV_TAC (DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

let arm_TBZ_ALT = prove
 (`arm_TBZ Rt (n:num) (off:16 word) =
        \s. let taken = ~(bit n (read Rt s)) in
            let pc_next = if taken
                   then word_add (word_sub (read PC s) (word 4)) (word_sx off)
                   else read PC s in
            (PC := pc_next ,,
             events := CONS (EventJump
                (word_sub (read PC s) (word 4),pc_next,taken))
                (read events s)) s`,
  REWRITE_TAC[arm_TBZ] THEN
  CONV_TAC (DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* MOV is an alias of MOVZ when Rm is an immediate                           *)
(* ------------------------------------------------------------------------- *)

let arm_MOVZ_ALT = prove (`imm < 65536 ==>
   arm_MOV Rd (rvalue (word imm:N word)) = arm_MOVZ Rd (word imm) 0`,
  REWRITE_TAC [arm_MOVZ; arm_ORR; arm_MOV; ZR; rvalue; read] THEN
  CONV_TAC (DEPTH_CONV let_CONV) THEN
  REWRITE_TAC [WORD_OR_0; EXP; MULT_CLAUSES; WORD_VAL; ETA_AX] THEN
  DISCH_THEN (fun th -> IMP_REWRITE_TAC [VAL_WORD_EQ; DIMINDEX_16] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ACCEPT_TAC th));;

let arm_MOVK_ALT =
  REWRITE_RULE[assign; WRITE_COMPONENT_COMPOSE; read; write; subword]
    arm_MOVK;;

(* ------------------------------------------------------------------------- *)
(* Alternative definitions of NEON instructions that unfold simdN/usimdN.    *)
(* ------------------------------------------------------------------------- *)

(*** Compatibility with earlier definition ***)

let WORD_DUPLICATE_64_128 = prove
 (`(word_duplicate:int64->int128) x = word_join x x`,
  ONCE_REWRITE_TAC[GSYM WORD_DUPLICATE_DOUBLE] THEN
  REWRITE_TAC[WORD_DUPLICATE_REFL]);;

let all_simd_rules =
   [usimd16;usimd8;usimd4;usimd2;simd16;simd8;simd4;simd2;
    o_THM; masking;
    WORD_DUPLICATE_64_128;
    word_interleave16;
    word_interleave8;word_interleave4;word_interleave2;word_split_lohi;
    word_interleave_lo; word_interleave_hi;
    word_split_hi; word_split_lo;
    word_deinterleave2_x; word_deinterleave2_y;
    word_deinterleave4_x; word_deinterleave4_y;
    word_deinterleave8_x; word_deinterleave8_y;
    word_deinterleave16_x; word_deinterleave16_y];;

let EXPAND_SIMD_RULE =
  CONV_RULE (TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) o
  CONV_RULE (DEPTH_CONV DIMINDEX_CONV) o REWRITE_RULE all_simd_rules;;

let arm_ADD_VEC_ALT =    EXPAND_SIMD_RULE arm_ADD_VEC;;
let arm_ADDHN_ALT =      EXPAND_SIMD_RULE arm_ADDHN;;
let arm_ADDHN2_ALT =     EXPAND_SIMD_RULE arm_ADDHN2;;
let arm_ADDP_VEC_ALT =   EXPAND_SIMD_RULE arm_ADDP_VEC;;
let arm_ABS_VEC_ALT =    EXPAND_SIMD_RULE arm_ABS_VEC;;
let arm_NEG_VEC_ALT =    EXPAND_SIMD_RULE arm_NEG_VEC;;
let arm_CMGE_VEC_ALT =   EXPAND_SIMD_RULE arm_CMGE_VEC;;
let arm_CMGT_VEC_ALT =   EXPAND_SIMD_RULE arm_CMGT_VEC;;
let arm_CMHI_VEC_ALT =   EXPAND_SIMD_RULE arm_CMHI_VEC;;
let arm_CMHS_VEC_ALT =   EXPAND_SIMD_RULE arm_CMHS_VEC;;
let arm_CMTST_VEC_ALT =
  REWRITE_RULE[word_tst] (EXPAND_SIMD_RULE arm_CMTST_VEC);;
let arm_CMLE_VEC_ZERO_ALT = EXPAND_SIMD_RULE arm_CMLE_VEC_ZERO;;
let arm_CNT_ALT =        EXPAND_SIMD_RULE arm_CNT;;
let arm_DUP_ELEM_ALT =   EXPAND_SIMD_RULE arm_DUP_ELEM;;
let arm_DUP_GEN_ALT =    EXPAND_SIMD_RULE arm_DUP_GEN;;
let arm_MLS_VEC_ALT =    EXPAND_SIMD_RULE arm_MLS_VEC;;
let arm_MLA_VEC_ALT =    EXPAND_SIMD_RULE arm_MLA_VEC;;
let arm_MUL_VEC_ALT =    EXPAND_SIMD_RULE arm_MUL_VEC;;
let arm_PMUL_VEC_ALT =   EXPAND_SIMD_RULE arm_PMUL_VEC;;
let arm_PMULL_VEC_ALT =  EXPAND_SIMD_RULE arm_PMULL_VEC;;
let arm_PMULL2_VEC_ALT = EXPAND_SIMD_RULE arm_PMULL2_VEC;;
let arm_REV64_VEC_ALT =  EXPAND_SIMD_RULE arm_REV64_VEC;;
let arm_REV32_VEC_ALT =  EXPAND_SIMD_RULE arm_REV32_VEC;;
let arm_SHL_VEC_ALT =    EXPAND_SIMD_RULE arm_SHL_VEC;;
let arm_SSHR_VEC_ALT =   EXPAND_SIMD_RULE arm_SSHR_VEC;;
let arm_SHRN_ALT =       EXPAND_SIMD_RULE arm_SHRN;;
let arm_SHRN2_ALT =      EXPAND_SIMD_RULE arm_SHRN2;;
(* Unfold the per-lane helpers for symbolic execution and cosimulation. *)
let arm_SQSHRUN_ALT =    REWRITE_RULE[word_uqshrun] (EXPAND_SIMD_RULE arm_SQSHRUN);;
let arm_SQSHRUN2_ALT =   REWRITE_RULE[word_uqshrun] (EXPAND_SIMD_RULE arm_SQSHRUN2);;
let arm_SQRSHRUN_ALT =   REWRITE_RULE[word_uqrshrun] (EXPAND_SIMD_RULE arm_SQRSHRUN);;
let arm_SQRSHRUN2_ALT =  REWRITE_RULE[word_uqrshrun] (EXPAND_SIMD_RULE arm_SQRSHRUN2);;
let arm_RSHRN_ALT =      REWRITE_RULE[word_rshrn] (EXPAND_SIMD_RULE arm_RSHRN);;
let arm_RSHRN2_ALT =     REWRITE_RULE[word_rshrn] (EXPAND_SIMD_RULE arm_RSHRN2);;
let arm_RADDHN_ALT =     EXPAND_SIMD_RULE arm_RADDHN;;
let arm_RADDHN2_ALT =    EXPAND_SIMD_RULE arm_RADDHN2;;
let arm_SLI_VEC_ALT =    EXPAND_SIMD_RULE arm_SLI_VEC;;
let arm_SMLAL_VEC_ALT =  EXPAND_SIMD_RULE arm_SMLAL_VEC;;
let arm_SMLAL2_VEC_ALT = EXPAND_SIMD_RULE arm_SMLAL2_VEC;;
let arm_SMLSL_VEC_ALT =  EXPAND_SIMD_RULE arm_SMLSL_VEC;;
let arm_SMLSL2_VEC_ALT = EXPAND_SIMD_RULE arm_SMLSL2_VEC;;
let arm_SMULL_VEC_ALT =  EXPAND_SIMD_RULE arm_SMULL_VEC;;
let arm_SMULL2_VEC_ALT = EXPAND_SIMD_RULE arm_SMULL2_VEC;;
let arm_SADDW_ALT =      EXPAND_SIMD_RULE arm_SADDW;;
let arm_SADDW2_ALT =     EXPAND_SIMD_RULE arm_SADDW2;;
let arm_SSUBL_ALT =      EXPAND_SIMD_RULE arm_SSUBL;;
let arm_SSUBL2_ALT =     EXPAND_SIMD_RULE arm_SSUBL2;;
let arm_SSUBW_ALT =      EXPAND_SIMD_RULE arm_SSUBW;;
let arm_SSUBW2_ALT =     EXPAND_SIMD_RULE arm_SSUBW2;;
let arm_USUBL_ALT =      EXPAND_SIMD_RULE arm_USUBL;;
let arm_USUBL2_ALT =     EXPAND_SIMD_RULE arm_USUBL2;;
let arm_USUBW_ALT =      EXPAND_SIMD_RULE arm_USUBW;;
let arm_USUBW2_ALT =     EXPAND_SIMD_RULE arm_USUBW2;;
let arm_SRI_VEC_ALT =    EXPAND_SIMD_RULE arm_SRI_VEC;;
let arm_SUB_VEC_ALT =    EXPAND_SIMD_RULE arm_SUB_VEC;;
let arm_TBL_ALT =        EXPAND_SIMD_RULE arm_TBL;;
let arm_TBL2_ALT =       EXPAND_SIMD_RULE arm_TBL2;;
let arm_TBL3_ALT =       EXPAND_SIMD_RULE arm_TBL3;;
let arm_TBL4_ALT =       EXPAND_SIMD_RULE arm_TBL4;;
let arm_TRN1_ALT =       EXPAND_SIMD_RULE arm_TRN1;;
let arm_TRN2_ALT =       EXPAND_SIMD_RULE arm_TRN2;;
let arm_UADDLP_ALT =     EXPAND_SIMD_RULE arm_UADDLP;;
let arm_UMIN_VEC_ALT =   EXPAND_SIMD_RULE arm_UMIN_VEC;;
let arm_UMLAL_VEC_ALT =  EXPAND_SIMD_RULE arm_UMLAL_VEC;;
let arm_UMLAL2_VEC_ALT = EXPAND_SIMD_RULE arm_UMLAL2_VEC;;
let arm_UMLSL_VEC_ALT =  EXPAND_SIMD_RULE arm_UMLSL_VEC;;
let arm_UMLSL2_VEC_ALT = EXPAND_SIMD_RULE arm_UMLSL2_VEC;;
let arm_UMULL_VEC_ALT =  EXPAND_SIMD_RULE arm_UMULL_VEC;;
let arm_UMULL2_VEC_ALT = EXPAND_SIMD_RULE arm_UMULL2_VEC;;
let arm_USHL_VEC_ALT =
  REWRITE_RULE[word_ushl] (EXPAND_SIMD_RULE arm_USHL_VEC);;
let arm_USHLL_VEC_ALT =  EXPAND_SIMD_RULE arm_USHLL_VEC;;
let arm_USHLL2_VEC_ALT = EXPAND_SIMD_RULE arm_USHLL2_VEC;;
let arm_SSHLL_VEC_ALT =  EXPAND_SIMD_RULE arm_SSHLL_VEC;;
let arm_SSHLL2_VEC_ALT = EXPAND_SIMD_RULE arm_SSHLL2_VEC;;
let arm_URHADD_VEC_ALT =
  REWRITE_RULE[word_urhadd] (EXPAND_SIMD_RULE arm_URHADD_VEC);;
let arm_SMAX_VEC_ALT =    EXPAND_SIMD_RULE arm_SMAX_VEC;;
let arm_UMAX_VEC_ALT =    EXPAND_SIMD_RULE arm_UMAX_VEC;;
let arm_UADALP_ALT =      EXPAND_SIMD_RULE arm_UADALP;;
let arm_USHR_VEC_ALT =   EXPAND_SIMD_RULE arm_USHR_VEC;;
let arm_USRA_VEC_ALT =   EXPAND_SIMD_RULE arm_USRA_VEC;;
let arm_UZP1_ALT =       EXPAND_SIMD_RULE arm_UZP1;;
let arm_UZP2_ALT =       EXPAND_SIMD_RULE arm_UZP2;;
let arm_XTN_ALT =        EXPAND_SIMD_RULE arm_XTN;;
let arm_XTN2_ALT =       EXPAND_SIMD_RULE arm_XTN2;;
let arm_ZIP1_ALT =       EXPAND_SIMD_RULE arm_ZIP1;;
let arm_ZIP2_ALT =       EXPAND_SIMD_RULE arm_ZIP2;;
let arm_LD2_ALT =        EXPAND_SIMD_RULE arm_LD2;;
let arm_ST2_ALT =        EXPAND_SIMD_RULE arm_ST2;;

(*** Single-lane LD1/ST1: specialise the esize cascade to the forms
 *** actually decoded, leaving the lane index ix symbolic. LD1 is decoded
 *** for all four element sizes, ST1 only for the 32-bit (.s) form. ***)
let arm_LD1_LANE_ALT = end_itlist CONJ
 (map (CONV_RULE(TOP_DEPTH_CONV let_CONV) o
       CONV_RULE NUM_REDUCE_CONV o
       GEN_REWRITE_CONV I [arm_LD1_LANE])
      [`arm_LD1_LANE Rt Rn off 8 ix`; `arm_LD1_LANE Rt Rn off 16 ix`;
       `arm_LD1_LANE Rt Rn off 32 ix`; `arm_LD1_LANE Rt Rn off 64 ix`]);;
let arm_ST1_LANE_ALT = end_itlist CONJ
 (map (CONV_RULE(TOP_DEPTH_CONV let_CONV) o
       CONV_RULE NUM_REDUCE_CONV o
       GEN_REWRITE_CONV I [arm_ST1_LANE])
      [`arm_ST1_LANE Rt Rn off 8 ix`; `arm_ST1_LANE Rt Rn off 16 ix`;
       `arm_ST1_LANE Rt Rn off 32 ix`; `arm_ST1_LANE Rt Rn off 64 ix`]);;

let arm_SQDMULH_VEC_ALT =
  REWRITE_RULE[word_2smulh] (EXPAND_SIMD_RULE arm_SQDMULH_VEC);;

let arm_SQRDMULH_VEC_ALT =
  REWRITE_RULE[word_2smulh_round] (EXPAND_SIMD_RULE arm_SQRDMULH_VEC);;

let arm_SRSHR_VEC_ALT =
  REWRITE_RULE[word_ishr_round] (EXPAND_SIMD_RULE arm_SRSHR_VEC);;

let arm_URSHR_VEC_ALT =
  REWRITE_RULE[word_ushr_round] (EXPAND_SIMD_RULE arm_URSHR_VEC);;

let arm_UADDLV_ALT =
  (end_itlist CONJ o
   map (REWRITE_RULE[WORD_ADD; WORD_VAL] o
        CONV_RULE(TOP_DEPTH_CONV let_CONV) o
        CONV_RULE
         (NUM_REDUCE_CONV THENC
          ONCE_DEPTH_CONV EXPAND_NSUM_CONV THENC
          NUM_REDUCE_CONV) o
        GEN_REWRITE_CONV I [arm_UADDLV]))
  [`arm_UADDLV Rd Rn 8 8`;
   `arm_UADDLV Rd Rn 16 8`;
   `arm_UADDLV Rd Rn 4 16`;
   `arm_UADDLV Rd Rn 8 16`;
   `arm_UADDLV Rd Rn 4 32`];;

let arm_ADDV_ALT =
  (end_itlist CONJ o
   map (REWRITE_RULE[WORD_ADD; WORD_VAL] o
        CONV_RULE(TOP_DEPTH_CONV let_CONV) o
        CONV_RULE
         (NUM_REDUCE_CONV THENC
          ONCE_DEPTH_CONV EXPAND_NSUM_CONV THENC
          NUM_REDUCE_CONV) o
        GEN_REWRITE_CONV I [arm_ADDV]))
  [`arm_ADDV Rd Rn 8 8`;
   `arm_ADDV Rd Rn 16 8`;
   `arm_ADDV Rd Rn 4 16`;
   `arm_ADDV Rd Rn 8 16`;
   `arm_ADDV Rd Rn 4 32`];;

let arm_UMAXV_ALT =
  (end_itlist CONJ o
   map (REWRITE_RULE[WORD_ADD; WORD_VAL] o
        CONV_RULE(TOP_DEPTH_CONV let_CONV) o
        CONV_RULE
         (NUM_REDUCE_CONV THENC
          ONCE_DEPTH_CONV EXPAND_ITERATE_MAX_CONV THENC
          NUM_REDUCE_CONV) o
        GEN_REWRITE_CONV I [arm_UMAXV]))
  [`arm_UMAXV Rd Rn 8 8`;
   `arm_UMAXV Rd Rn 16 8`;
   `arm_UMAXV Rd Rn 4 16`;
   `arm_UMAXV Rd Rn 8 16`;
   `arm_UMAXV Rd Rn 4 32`];;

let ASSIGN_MEMORY_TRIPLES_SPLIT = prove
 (`(memory :> wbytes x) := (y:192 word) =
   (memory :> bytes64 (word_add x (word 16))) := word_subword y (128,64) ,,
   (memory :> bytes64 (word_add x (word 8))) := word_subword y (64,64) ,,
   (memory :> bytes64 x) := word_subword y (0,64) /\
   (memory :> wbytes x) := (z:384 word) =
   (memory :> bytes128 (word_add x (word 32))) := word_subword z (256,128) ,,
   (memory :> bytes128 (word_add x (word 16))) := word_subword z (128,128) ,,
   (memory :> bytes128 x) := word_subword z (0,128)`,
  REWRITE_TAC[FUN_EQ_THM; assign; seq; UNWIND_THM1] THEN
  SIMP_TAC[WRITE_MEMORY_TRIPLES_SPLIT;
           VALID_COMPONENT_CONV `valid_component memory`]);;

let arm_LD3_ALT = end_itlist CONJ
 (map (REWRITE_RULE[GSYM SEQ_ASSOC] o
       CONV_RULE(TOP_DEPTH_CONV let_CONV) o
       REWRITE_RULE[WORD_DEINTERLEAVE_CLAUSES; READ_MEMORY_TRIPLES_SPLIT] o
       CONV_RULE NUM_REDUCE_CONV o
       GEN_REWRITE_CONV I [arm_LD3])
      [`arm_LD3 [Rt1; Rt2; Rt3] Rn off 128 esize`;
       `arm_LD3 [Rt1; Rt2; Rt3] Rn off 64 esize`]);;

let arm_ST3_ALT = end_itlist CONJ
  (map (REWRITE_RULE[GSYM SEQ_ASSOC] o
        REWRITE_RULE[ASSIGN_MEMORY_TRIPLES_SPLIT] o
        CONV_RULE(TOP_DEPTH_CONV let_CONV) o
        CONV_RULE NUM_REDUCE_CONV o
        GEN_REWRITE_CONV I [arm_ST3])
      [`arm_ST3 [Rt1; Rt2; Rt3] Rn off 128 esize`;
       `arm_ST3 [Rt1; Rt2; Rt3] Rn off 64 esize`]);;

let WORD_DEINTERLEAVE_4 = prove
 (`(word_deinterleave:num->num->M word->(N word)list) 4 n z =
   [word_subdeinterleave 4 n z 0; word_subdeinterleave 4 n z 1;
    word_subdeinterleave 4 n z 2; word_subdeinterleave 4 n z 3]`,
  REWRITE_TAC[word_deinterleave; LIST_OF_SEQ_CLAUSES]);;

let READ_MEMORY_QUADS_SPLIT = prove
 (`(!m (x:A word) s:S.
        read (m :> wbytes x) s :256 word =
        word_join (word_join (read (m :> bytes64 (word_add x (word 24))) s)
                             (read (m :> bytes64 (word_add x (word 16))) s)
                             :int128)
                  (word_join (read (m :> bytes64 (word_add x (word 8))) s)
                             (read (m :> bytes64 x) s):int128)) /\
   (!m (x:A word) s:S.
        read (m :> wbytes x) s :512 word =
        word_join (word_join (read (m :> bytes128 (word_add x (word 48))) s)
                             (read (m :> bytes128 (word_add x (word 32))) s)
                             :int256)
                  (word_join (read (m :> bytes128 (word_add x (word 16))) s)
                             (read (m :> bytes128 x) s):int256))`,
  REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_64; DIMINDEX_128; DIMINDEX_256;
           ARITH; DIMINDEX_CONV `dimindex(:512)`] THEN
  REWRITE_TAC[BYTES64_WBYTES; BYTES128_WBYTES] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; VAL_READ_WBYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `32 = 8 + 8 + 8 + 8 /\ 64 = 16 + 16 + 16 + 16`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE; WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let WRITE_MEMORY_QUADS_SPLIT = prove
 (`(!m (x:A word) y s:S.
     valid_component m
      ==>  write (m :> wbytes x) (y:256 word) s =
           write (m :> bytes64 x) (word_subword y (0,64))
            (write (m :> bytes64 (word_add x (word 8)))
                   (word_subword y (64,64))
             (write (m :> bytes64 (word_add x (word 16)))
                    (word_subword y (128,64))
              (write (m :> bytes64 (word_add x (word 24)))
                     (word_subword y (192,64)) s)))) /\
   (!m (x:A word) y s:S.
     valid_component m
      ==>  write (m :> wbytes x) (y:512 word) s =
           write (m :> bytes128 x) (word_subword y (0,128))
            (write (m :> bytes128 (word_add x (word 16)))
                   (word_subword y (128,128))
             (write (m :> bytes128 (word_add x (word 32)))
                    (word_subword y (256,128))
              (write (m :> bytes128 (word_add x (word 48)))
                     (word_subword y (384,128)) s))))`,
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[valid_component] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[bytes128; bytes64; wbytes; WRITE_COMPONENT_COMPOSE;
                  asword; through; read; write] THEN
  REWRITE_TAC[GSYM WRITE_BYTES_COMBINE; ARITH_ADD; ARITH_SUC] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_DIV_CONV)) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[VAL_BOUND_64; VAL_BOUND_128; MOD_LT; ARITH_RULE
   `(h < 2 EXP 64 /\ l < 2 EXP 64 ==> l + 2 EXP 64 * h < 2 EXP 128) /\
    (h < 2 EXP 64 /\ l < 2 EXP 128 ==> l + 2 EXP 128 * h < 2 EXP 192) /\
    (h < 2 EXP 128 /\ l < 2 EXP 128 ==> l + 2 EXP 128 * h < 2 EXP 256) /\
    (h < 2 EXP 128 /\ l < 2 EXP 256 ==> l + 2 EXP 256 * h < 2 EXP 384)`] THEN
  CONV_TAC WORD_BLAST);;

let ASSIGN_MEMORY_QUADS_SPLIT = prove
 (`(memory :> wbytes x) := (y:256 word) =
   (memory :> bytes64 (word_add x (word 24))) := word_subword y (192,64) ,,
   (memory :> bytes64 (word_add x (word 16))) := word_subword y (128,64) ,,
   (memory :> bytes64 (word_add x (word 8))) := word_subword y (64,64) ,,
   (memory :> bytes64 x) := word_subword y (0,64) /\
   (memory :> wbytes x) := (z:512 word) =
   (memory :> bytes128 (word_add x (word 48))) := word_subword z (384,128) ,,
   (memory :> bytes128 (word_add x (word 32))) := word_subword z (256,128) ,,
   (memory :> bytes128 (word_add x (word 16))) := word_subword z (128,128) ,,
   (memory :> bytes128 x) := word_subword z (0,128)`,
  REWRITE_TAC[FUN_EQ_THM; assign; seq; UNWIND_THM1] THEN
  SIMP_TAC[WRITE_MEMORY_QUADS_SPLIT;
           VALID_COMPONENT_CONV `valid_component memory`]);;

let arm_LD4_ALT = end_itlist CONJ
 (map (REWRITE_RULE[GSYM SEQ_ASSOC] o
       CONV_RULE(TOP_DEPTH_CONV let_CONV) o
       REWRITE_RULE[WORD_DEINTERLEAVE_4; READ_MEMORY_QUADS_SPLIT] o
       CONV_RULE NUM_REDUCE_CONV o
       GEN_REWRITE_CONV I [arm_LD4])
      [`arm_LD4 [Rt1; Rt2; Rt3; Rt4] Rn off 128 esize`;
       `arm_LD4 [Rt1; Rt2; Rt3; Rt4] Rn off 64 esize`]);;

let arm_ST4_ALT = end_itlist CONJ
  (map (REWRITE_RULE[GSYM SEQ_ASSOC] o
        REWRITE_RULE[ASSIGN_MEMORY_QUADS_SPLIT] o
        CONV_RULE(TOP_DEPTH_CONV let_CONV) o
        CONV_RULE NUM_REDUCE_CONV o
        GEN_REWRITE_CONV I [arm_ST4])
      [`arm_ST4 [Rt1; Rt2; Rt3; Rt4] Rn off 128 esize`;
       `arm_ST4 [Rt1; Rt2; Rt3; Rt4] Rn off 64 esize`]);;

(* ------------------------------------------------------------------------- *)
(* Collection of standard forms of non-aliased instructions                  *)
(* We separate the load/store instructions for a different treatment.        *)
(* ------------------------------------------------------------------------- *)

let ARM_OPERATION_CLAUSES =
  map (CONV_RULE(TOP_DEPTH_CONV let_CONV) o SPEC_ALL)
    (*** Alphabetically sorted, new alphabet appears in the next line ***)
      [arm_ADC; arm_ADCS_ALT; arm_ADD; arm_ADD_VEC_ALT; arm_ADDHN_ALT; arm_ADDHN2_ALT; arm_ADDP_VEC_ALT; arm_ADDV_ALT; arm_ABS_VEC_ALT; arm_NEG_VEC_ALT; arm_ADDS_ALT; arm_ADR;
       arm_ADRP; arm_AND; arm_AND_VEC; arm_ANDS; arm_ASR; arm_ASRV;
       arm_B; arm_BCAX; arm_BFM; arm_BIC; arm_BIC_VEC; arm_BICS; arm_BIF; arm_BIT; arm_BSL;
       arm_BL; arm_BL_ABSOLUTE; arm_BR; arm_Bcond;
       arm_CBNZ_ALT; arm_CBZ_ALT; arm_CCMN; arm_CCMP; arm_CLZ;
       arm_CMGE_VEC_ALT; arm_CMGT_VEC_ALT; arm_CMHI_VEC_ALT; arm_CMHS_VEC_ALT; arm_CMLE_VEC_ZERO_ALT;
       arm_CMTST_VEC_ALT; arm_CNT_ALT;
       arm_CSEL; arm_CSINC; arm_CSINV; arm_CSNEG;
       arm_DUP_ELEM_ALT; arm_DUP_ELEM_SCALAR; arm_DUP_GEN_ALT;
       arm_EON; arm_EOR; arm_EOR_VEC; arm_EOR3; arm_EXT; arm_EXTR;
       arm_FCSEL; arm_FMOV_FtoI; arm_FMOV_ItoF; arm_INS; arm_INS_GEN;
       arm_LSL; arm_LSLV; arm_LSR; arm_LSRV;
       arm_MADD;
       arm_MLA_VEC_ALT;
       arm_MLS_VEC_ALT;
       arm_MOVI; arm_MOVK_ALT; arm_MOVN; arm_MOVZ; arm_MSUB;
       arm_MUL_VEC_ALT;
       arm_BTI;
       arm_NOP;
       arm_ORN; arm_ORR; arm_ORR_VEC;
       arm_PMUL_VEC_ALT;
       arm_PMULL_VEC_ALT; arm_PMULL2_VEC_ALT;
       arm_RET; arm_REV; arm_REV32_VEC_ALT; arm_REV64_VEC_ALT; arm_RORV;
       arm_RADDHN_ALT; arm_RADDHN2_ALT; arm_RSHRN_ALT; arm_RSHRN2_ALT;
       arm_SADDW_ALT; arm_SADDW2_ALT;
       arm_SBC; arm_SBCS_ALT; arm_SBFM; arm_SHL_VEC_ALT; arm_SHRN_ALT; arm_SHRN2_ALT;
       arm_SRSHR_VEC_ALT;
       arm_SSHR_VEC_ALT;
       arm_SLI_VEC_ALT; arm_SRI_VEC_ALT;
       arm_SMAX_VEC_ALT;
       arm_SMLAL_VEC_ALT; arm_SMLAL2_VEC_ALT;
       arm_SMLSL_VEC_ALT; arm_SMLSL2_VEC_ALT;
       arm_SMULL_VEC_ALT; arm_SMULL2_VEC_ALT;
       arm_SSHLL_VEC_ALT; arm_SSHLL2_VEC_ALT;
       arm_SMADDL; arm_SMSUBL; arm_SMULH;
       arm_SQDMULH_VEC_ALT;
       arm_SQRDMULH_VEC_ALT;
       arm_SQRSHRUN_ALT; arm_SQRSHRUN2_ALT;
       arm_SQSHRUN_ALT; arm_SQSHRUN2_ALT;
       arm_SSUBL_ALT; arm_SSUBL2_ALT; arm_SSUBW_ALT; arm_SSUBW2_ALT;
       arm_SUB; arm_SUB_VEC_ALT; arm_SUBS_ALT;
       arm_TBL_ALT; arm_TBL2_ALT; arm_TBL3_ALT; arm_TBL4_ALT; arm_TBNZ_ALT; arm_TBZ_ALT;
       arm_TRN1_ALT; arm_TRN2_ALT;
       arm_UADALP_ALT; arm_UADDLP_ALT; arm_UADDLV_ALT; arm_UMAX_VEC_ALT; arm_UMAXV_ALT; arm_UBFM; arm_UMOV; arm_UMADDL;
       arm_UMLAL_VEC_ALT; arm_UMLAL2_VEC_ALT;
       arm_UMLSL_VEC_ALT; arm_UMLSL2_VEC_ALT;
       arm_UMSUBL;
       arm_UMULL_VEC_ALT; arm_UMULL2_VEC_ALT;
       arm_UDIV;
       arm_UMULH;
       arm_UMIN_VEC_ALT;
       arm_URHADD_VEC_ALT; arm_URSHR_VEC_ALT;
       arm_USHL_VEC_ALT;
       arm_USHLL_VEC_ALT; arm_USHLL2_VEC_ALT;
       arm_USHR_VEC_ALT; arm_USRA_VEC_ALT;
       arm_USUBL_ALT; arm_USUBL2_ALT; arm_USUBW_ALT; arm_USUBW2_ALT;
       arm_UZP1_ALT;
       arm_UZP2_ALT;
       arm_XAR; arm_XTN_ALT; arm_XTN2_ALT;
       arm_ZIP1_ALT; arm_ZIP2_ALT;
    (*** 32-bit backups since the ALT forms are 64-bit only ***)
       INST_TYPE[`:32`,`:N`] arm_ADCS;
       INST_TYPE[`:32`,`:N`] arm_ADDS;
       INST_TYPE[`:32`,`:N`] arm_SBCS;
       INST_TYPE[`:32`,`:N`] arm_SUBS;
    (*** AES instructions ***)
       arm_AESE;
       arm_AESMC;
       arm_AESD;
       arm_AESIMC;
    (*** SHA256 & SHA512 instructions from Carl Kwan ***)
       arm_RAX1;
       arm_SHA256H;
       arm_SHA256H2;
       arm_SHA256SU0;
       arm_SHA256SU1;
       arm_SHA512H;
       arm_SHA512H2;
       arm_SHA512SU0;
       arm_SHA512SU1 ];;

let ARM_LOAD_STORE_CLAUSES =
  map (CONV_RULE(TOP_DEPTH_CONV let_CONV) o SPEC_ALL)
      [arm_LDR; arm_STR; arm_LDRB; arm_STRB;
       arm_LDRH; arm_STRH; arm_LDRSB; arm_LDRSH; arm_LDRSW;
       arm_LDP; arm_LDP_S; arm_LDPSW; arm_STP;
       arm_LDP3; arm_STP3;
       arm_LDP4; arm_STP4;
       arm_LD2_ALT; arm_ST2_ALT; arm_LD1R; arm_LD3_ALT; arm_ST3_ALT;
       arm_LD4_ALT; arm_ST4_ALT;
       arm_LD1_LANE_ALT; arm_ST1_LANE_ALT];;
