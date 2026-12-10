(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the NIST P-384 generator, using a precomputed    *)
(* table of affine multiples and Montgomery-Jacobian mixed additions.        *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/p384_montjmixadd.ml";;

(**** print_literal_relocs_from_elf "arm/p384/p384_montjscalarmulbase.o";;
 ****)

let p384_montjscalarmulbase_mc,p384_montjscalarmulbase_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "p384_montjscalarmulbase_table"
      | "_p384_montjscalarmulbase_table"
        -> "p384_montjscalarmulbase_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "p384_montjscalarmulbase_mc"
    "arm/p384/p384_montjscalarmulbase.o"
(fun w BL ADR ADRP ADD_rri64 -> [
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf73fb;         (* arm_STP X27 X28 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bfd;         (* arm_STP X29 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10603ff;         (* arm_SUB SP SP (rvalue (word 384)) *)
  w 0xaa0003f5;         (* arm_MOV X21 X0 *)
  w 0xa9401023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9422027;         (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&32))) *)
  w 0xd37ff876;         (* arm_LSL X22 X3 1 *)
  w 0x93c3fc97;         (* arm_EXTR X23 X4 X3 63 *)
  w 0x93c4fcb8;         (* arm_EXTR X24 X5 X4 63 *)
  w 0x93c5fcd9;         (* arm_EXTR X25 X6 X5 63 *)
  w 0x93c6fcfa;         (* arm_EXTR X26 X7 X6 63 *)
  w 0x93c7fd1b;         (* arm_EXTR X27 X8 X7 63 *)
  w 0xd37ffd1c;         (* arm_LSR X28 X8 63 *)
  w 0xa9007fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&0))) *)
  w 0xa9017fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&16))) *)
  w 0xa9027fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&32))) *)
  w 0xa9037fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&48))) *)
  w 0xa9047fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&64))) *)
  w 0xa9057fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&80))) *)
  w 0xa9067fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&96))) *)
  w 0xa9077fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&112))) *)
  w 0xa9087fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&128))) *)
  ADRP (mk_var("p384_montjscalarmulbase_table_data",`:num`),0,108,19);
  ADD_rri64 (mk_var("p384_montjscalarmulbase_table_data",`:num`),0,19,19);
  w 0xd28006f4;         (* arm_MOV X20 (rvalue (word 55)) *)
  w 0x92401ec0;         (* arm_AND X0 X22 (rvalue (word 255)) *)
  w 0xd347fc02;         (* arm_LSR X2 X0 7 *)
  w 0xcb0203e1;         (* arm_NEG X1 X2 *)
  w 0xca000021;         (* arm_EOR X1 X1 X0 *)
  w 0x92401c21;         (* arm_AND X1 X1 (rvalue (word 255)) *)
  w 0x91000421;         (* arm_ADD X1 X1 (rvalue (word 1)) *)
  w 0xd341fc3d;         (* arm_LSR X29 X1 1 *)
  w 0x93d61ef6;         (* arm_EXTR X22 X23 X22 7 *)
  w 0x93d71f17;         (* arm_EXTR X23 X24 X23 7 *)
  w 0x93d81f38;         (* arm_EXTR X24 X25 X24 7 *)
  w 0x93d91f59;         (* arm_EXTR X25 X26 X25 7 *)
  w 0x93da1f7a;         (* arm_EXTR X26 X27 X26 7 *)
  w 0x93db1f9b;         (* arm_EXTR X27 X28 X27 7 *)
  w 0xd347ff9c;         (* arm_LSR X28 X28 7 *)
  w 0x4e080fb8;         (* arm_DUP_GEN Q24 X29 64 128 *)
  w 0xd2800021;         (* arm_MOV X1 (rvalue (word 1)) *)
  w 0x4e080c39;         (* arm_DUP_GEN Q25 X1 64 128 *)
  w 0x4f00e417;         (* arm_MOVI Q23 (word 0) *)
  w 0x4f00e400;         (* arm_MOVI Q0 (word 0) *)
  w 0x4f00e401;         (* arm_MOVI Q1 (word 0) *)
  w 0x4f00e402;         (* arm_MOVI Q2 (word 0) *)
  w 0x4f00e403;         (* arm_MOVI Q3 (word 0) *)
  w 0x4f00e404;         (* arm_MOVI Q4 (word 0) *)
  w 0x4f00e405;         (* arm_MOVI Q5 (word 0) *)
  w 0xaa1303e0;         (* arm_MOV X0 X19 *)
  w 0xd2800803;         (* arm_MOV X3 (rvalue (word 64)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xad404410;         (* arm_LDP Q16 Q17 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad414c12;         (* arm_LDP Q18 Q19 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad425414;         (* arm_LDP Q20 Q21 X0 (Immediate_Offset (iword (&64))) *)
  w 0x91018000;         (* arm_ADD X0 X0 (rvalue (word 96)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x6eb61e84;         (* arm_BIT Q4 Q20 Q22 128 *)
  w 0x6eb61ea5;         (* arm_BIT Q5 Q21 Q22 128 *)
  w 0xf1000463;         (* arm_SUBS X3 X3 (rvalue (word 1)) *)
  w 0x54fffe61;         (* arm_BNE (word 2097100) *)
  w 0xad0907e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&288))) *)
  w 0xad0a0fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&320))) *)
  w 0xad0b17e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9551fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95627e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9572fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&368))) *)
  w 0xb2407fe0;         (* arm_MOV X0 (rvalue (word 4294967295)) *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0x92800023;         (* arm_MOVN X3 (word 1) 0 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x92800004;         (* arm_MOVN X4 (word 0) 0 *)
  w 0xfa090085;         (* arm_SBCS X5 X4 X9 *)
  w 0xfa0a008c;         (* arm_SBCS X12 X4 X10 *)
  w 0xda0b008d;         (* arm_SBC X13 X4 X11 *)
  w 0xeb1f005f;         (* arm_CMP X2 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a8910a9;         (* arm_CSEL X9 X5 X9 Condition_NE *)
  w 0x9a8a118a;         (* arm_CSEL X10 X12 X10 Condition_NE *)
  w 0x9a8b11ab;         (* arm_CSEL X11 X13 X11 Condition_NE *)
  w 0xa9151fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&336))) *)
  w 0xa91627e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9172fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&368))) *)
  w 0x910243e0;         (* arm_ADD X0 SP (rvalue (word 144)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x9400004d;         (* arm_BL (word 308) *)
  w 0xeb1f03bf;         (* arm_CMP X29 XZR *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9490fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90007e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94107e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94a0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90107e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94b0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90207e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94307e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94c0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90307e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94407e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94d0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90407e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94507e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94e0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90507e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94607e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94f0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90607e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94707e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9500fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&256))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90707e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94807e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9510fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&272))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90807e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0x91400673;         (* arm_ADD X19 X19 (rvalue (word 4096)) *)
  w 0x91200273;         (* arm_ADD X19 X19 (rvalue (word 2048)) *)
  w 0xf1000694;         (* arm_SUBS X20 X20 (rvalue (word 1)) *)
  w 0x54fff121;         (* arm_BNE (word 2096676) *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90006a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&0))) *)
  w 0xa94107e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90106a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&16))) *)
  w 0xa94207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90206a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&32))) *)
  w 0xa94307e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90306a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&48))) *)
  w 0xa94407e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90406a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&64))) *)
  w 0xa94507e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0xa90506a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&80))) *)
  w 0xa94607e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90606a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&96))) *)
  w 0xa94707e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&112))) *)
  w 0xa90706a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&112))) *)
  w 0xa94807e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90806a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&128))) *)
  w 0x910603ff;         (* arm_ADD SP SP (rvalue (word 384)) *)
  w 0xa8c17bfd;         (* arm_LDP X29 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c173fb;         (* arm_LDP X27 X28 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10483ff;         (* arm_SUB SP SP (rvalue (word 288)) *)
  w 0xaa0003f8;         (* arm_MOV X24 X0 *)
  w 0xaa0103f9;         (* arm_MOV X25 X1 *)
  w 0xaa0203fa;         (* arm_MOV X26 X2 *)
  w 0xa9460f22;         (* arm_LDP X2 X3 X25 (Immediate_Offset (iword (&96))) *)
  w 0xa9471724;         (* arm_LDP X4 X5 X25 (Immediate_Offset (iword (&112))) *)
  w 0xa9481f26;         (* arm_LDP X6 X7 X25 (Immediate_Offset (iword (&128))) *)
  w 0x9b037c4e;         (* arm_MUL X14 X2 X3 *)
  w 0x9b047c4f;         (* arm_MUL X15 X2 X4 *)
  w 0x9b047c70;         (* arm_MUL X16 X3 X4 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0x9b037c6a;         (* arm_MUL X10 X3 X3 *)
  w 0x9b047c8c;         (* arm_MUL X12 X4 X4 *)
  w 0x9bc37c51;         (* arm_UMULH X17 X2 X3 *)
  w 0xab1101ef;         (* arm_ADDS X15 X15 X17 *)
  w 0x9bc47c51;         (* arm_UMULH X17 X2 X4 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0x9bc47c71;         (* arm_UMULH X17 X3 X4 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0x9bc27c49;         (* arm_UMULH X9 X2 X2 *)
  w 0x9bc37c6b;         (* arm_UMULH X11 X3 X3 *)
  w 0x9bc47c8d;         (* arm_UMULH X13 X4 X4 *)
  w 0xab0e01ce;         (* arm_ADDS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xab0e0129;         (* arm_ADDS X9 X9 X14 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607d10;         (* arm_LSL X16 X8 32 *)
  w 0x8b080208;         (* arm_ADD X8 X16 X8 *)
  w 0xd360fd10;         (* arm_LSR X16 X8 32 *)
  w 0xeb080210;         (* arm_SUBS X16 X16 X8 *)
  w 0xda1f010f;         (* arm_SBC X15 X8 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0801ef;         (* arm_ADDS X15 X15 X8 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb100129;         (* arm_SUBS X9 X9 X16 *)
  w 0xfa0f014a;         (* arm_SBCS X10 X10 X15 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d30;         (* arm_LSL X16 X9 32 *)
  w 0x8b090209;         (* arm_ADD X9 X16 X9 *)
  w 0xd360fd30;         (* arm_LSR X16 X9 32 *)
  w 0xeb090210;         (* arm_SUBS X16 X16 X9 *)
  w 0xda1f012f;         (* arm_SBC X15 X9 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0901ef;         (* arm_ADDS X15 X15 X9 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10014a;         (* arm_SUBS X10 X10 X16 *)
  w 0xfa0f016b;         (* arm_SBCS X11 X11 X15 *)
  w 0xfa0e018c;         (* arm_SBCS X12 X12 X14 *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d50;         (* arm_LSL X16 X10 32 *)
  w 0x8b0a020a;         (* arm_ADD X10 X16 X10 *)
  w 0xd360fd50;         (* arm_LSR X16 X10 32 *)
  w 0xeb0a0210;         (* arm_SUBS X16 X16 X10 *)
  w 0xda1f014f;         (* arm_SBC X15 X10 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10016b;         (* arm_SUBS X11 X11 X16 *)
  w 0xfa0f018c;         (* arm_SBCS X12 X12 X15 *)
  w 0xfa0e01ad;         (* arm_SBCS X13 X13 X14 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0xa90033eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123ed;         (* arm_STP X13 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b057c48;         (* arm_MUL X8 X2 X5 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc57c50;         (* arm_UMULH X16 X2 X5 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0x9bc77c81;         (* arm_UMULH X1 X4 X7 *)
  w 0xab0e0210;         (* arm_ADDS X16 X16 X14 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab080209;         (* arm_ADDS X9 X16 X8 *)
  w 0xba10022a;         (* arm_ADCS X10 X17 X16 *)
  w 0xba11002b;         (* arm_ADCS X11 X1 X17 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xab08014a;         (* arm_ADDS X10 X10 X8 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x9a1f002d;         (* arm_ADC X13 X1 XZR *)
  w 0xeb030051;         (* arm_SUBS X17 X2 X3 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0500cf;         (* arm_SUBS X15 X6 X5 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xeb040051;         (* arm_SUBS X17 X2 X4 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0500ef;         (* arm_SUBS X15 X7 X5 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xeb040071;         (* arm_SUBS X17 X3 X4 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0600ef;         (* arm_SUBS X15 X7 X6 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xab080108;         (* arm_ADDS X8 X8 X8 *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0xa9400fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xab020108;         (* arm_ADDS X8 X8 X2 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0xba03016b;         (* arm_ADCS X11 X11 X3 *)
  w 0xa9420fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xba02018c;         (* arm_ADCS X12 X12 X2 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0x8b080088;         (* arm_ADD X8 X4 X8 *)
  w 0xd360fd04;         (* arm_LSR X4 X8 32 *)
  w 0xeb080084;         (* arm_SUBS X4 X4 X8 *)
  w 0xda1f0103;         (* arm_SBC X3 X8 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb040129;         (* arm_SUBS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa02016b;         (* arm_SBCS X11 X11 X2 *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x8b090089;         (* arm_ADD X9 X4 X9 *)
  w 0xd360fd24;         (* arm_LSR X4 X9 32 *)
  w 0xeb090084;         (* arm_SUBS X4 X4 X9 *)
  w 0xda1f0123;         (* arm_SBC X3 X9 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04014a;         (* arm_SUBS X10 X10 X4 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa02018c;         (* arm_SBCS X12 X12 X2 *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0x8b0a008a;         (* arm_ADD X10 X4 X10 *)
  w 0xd360fd44;         (* arm_LSR X4 X10 32 *)
  w 0xeb0a0084;         (* arm_SUBS X4 X4 X10 *)
  w 0xda1f0143;         (* arm_SBC X3 X10 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab0a0063;         (* arm_ADDS X3 X3 X10 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04016b;         (* arm_SUBS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xfa0201ad;         (* arm_SBCS X13 X13 X2 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0xab080231;         (* arm_ADDS X17 X17 X8 *)
  w 0xba1f0128;         (* arm_ADCS X8 X9 XZR *)
  w 0xba1f0149;         (* arm_ADCS X9 X10 XZR *)
  w 0xba1f03ea;         (* arm_ADCS X10 XZR XZR *)
  w 0x9b057ca1;         (* arm_MUL X1 X5 X5 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0x9bc57ca1;         (* arm_UMULH X1 X5 X5 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0x9bc67cc1;         (* arm_UMULH X1 X6 X6 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0xba010231;         (* arm_ADCS X17 X17 X1 *)
  w 0x9bc77ce1;         (* arm_UMULH X1 X7 X7 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x9b067ca1;         (* arm_MUL X1 X5 X6 *)
  w 0x9b077cae;         (* arm_MUL X14 X5 X7 *)
  w 0x9b077ccf;         (* arm_MUL X15 X6 X7 *)
  w 0x9bc67cb0;         (* arm_UMULH X16 X5 X6 *)
  w 0xab1001ce;         (* arm_ADDS X14 X14 X16 *)
  w 0x9bc77cb0;         (* arm_UMULH X16 X5 X7 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x9bc77cd0;         (* arm_UMULH X16 X6 X7 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0xab010021;         (* arm_ADDS X1 X1 X1 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0x9a1f03e5;         (* arm_ADC X5 XZR XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba050129;         (* arm_ADCS X9 X9 X5 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb26083e1;         (* arm_MOV X1 (rvalue (word 18446744069414584321)) *)
  w 0xb2407fee;         (* arm_MOV X14 (rvalue (word 4294967295)) *)
  w 0xd280002f;         (* arm_MOV X15 (rvalue (word 1)) *)
  w 0xab01017f;         (* arm_CMN X11 X1 *)
  w 0xba0e019f;         (* arm_ADCS XZR X12 X14 *)
  w 0xba0f01bf;         (* arm_ADCS XZR X13 X15 *)
  w 0xba1f023f;         (* arm_ADCS XZR X17 XZR *)
  w 0xba1f011f;         (* arm_ADCS XZR X8 XZR *)
  w 0xba1f013f;         (* arm_ADCS XZR X9 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0a03ea;         (* arm_NEG X10 X10 *)
  w 0x8a0a0021;         (* arm_AND X1 X1 X10 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x8a0a01ce;         (* arm_AND X14 X14 X10 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xa90033eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90147ed;         (* arm_STP X13 X17 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90227e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9461323;         (* arm_LDP X3 X4 X25 (Immediate_Offset (iword (&96))) *)
  w 0xa9471b25;         (* arm_LDP X5 X6 X25 (Immediate_Offset (iword (&112))) *)
  w 0xa9482327;         (* arm_LDP X7 X8 X25 (Immediate_Offset (iword (&128))) *)
  w 0xa9432b49;         (* arm_LDP X9 X10 X26 (Immediate_Offset (iword (&48))) *)
  w 0xa944334b;         (* arm_LDP X11 X12 X26 (Immediate_Offset (iword (&64))) *)
  w 0xa9453b4d;         (* arm_LDP X13 X14 X26 (Immediate_Offset (iword (&80))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90353f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9043fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90547f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa9435bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&48))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa9445bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&64))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa9455bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&80))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90343ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9044ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90507f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90353f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90427e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9052fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9402b49;         (* arm_LDP X9 X10 X26 (Immediate_Offset (iword (&0))) *)
  w 0xa941334b;         (* arm_LDP X11 X12 X26 (Immediate_Offset (iword (&16))) *)
  w 0xa9423b4d;         (* arm_LDP X13 X14 X26 (Immediate_Offset (iword (&32))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90653f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9073fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&112))) *)
  w 0xa90847f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa9465bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&96))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa9475bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&112))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa9485bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&128))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90643ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9074ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&112))) *)
  w 0xa90807f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90653f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90727e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9082fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9432be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94433eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9453bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90353f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9043fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90547f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa9435bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&48))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa9445bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&64))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa9455bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&80))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90343ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9044ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90507f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90353f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90427e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9052fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9400f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9410f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9420f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9431be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9430f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&48))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9440f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&64))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9450f24;         (* arm_LDP X4 X3 X25 (Immediate_Offset (iword (&80))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9031be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9052be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94f0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xa95017e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9511fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b037c4e;         (* arm_MUL X14 X2 X3 *)
  w 0x9b047c4f;         (* arm_MUL X15 X2 X4 *)
  w 0x9b047c70;         (* arm_MUL X16 X3 X4 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0x9b037c6a;         (* arm_MUL X10 X3 X3 *)
  w 0x9b047c8c;         (* arm_MUL X12 X4 X4 *)
  w 0x9bc37c51;         (* arm_UMULH X17 X2 X3 *)
  w 0xab1101ef;         (* arm_ADDS X15 X15 X17 *)
  w 0x9bc47c51;         (* arm_UMULH X17 X2 X4 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0x9bc47c71;         (* arm_UMULH X17 X3 X4 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0x9bc27c49;         (* arm_UMULH X9 X2 X2 *)
  w 0x9bc37c6b;         (* arm_UMULH X11 X3 X3 *)
  w 0x9bc47c8d;         (* arm_UMULH X13 X4 X4 *)
  w 0xab0e01ce;         (* arm_ADDS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xab0e0129;         (* arm_ADDS X9 X9 X14 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607d10;         (* arm_LSL X16 X8 32 *)
  w 0x8b080208;         (* arm_ADD X8 X16 X8 *)
  w 0xd360fd10;         (* arm_LSR X16 X8 32 *)
  w 0xeb080210;         (* arm_SUBS X16 X16 X8 *)
  w 0xda1f010f;         (* arm_SBC X15 X8 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0801ef;         (* arm_ADDS X15 X15 X8 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb100129;         (* arm_SUBS X9 X9 X16 *)
  w 0xfa0f014a;         (* arm_SBCS X10 X10 X15 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d30;         (* arm_LSL X16 X9 32 *)
  w 0x8b090209;         (* arm_ADD X9 X16 X9 *)
  w 0xd360fd30;         (* arm_LSR X16 X9 32 *)
  w 0xeb090210;         (* arm_SUBS X16 X16 X9 *)
  w 0xda1f012f;         (* arm_SBC X15 X9 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0901ef;         (* arm_ADDS X15 X15 X9 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10014a;         (* arm_SUBS X10 X10 X16 *)
  w 0xfa0f016b;         (* arm_SBCS X11 X11 X15 *)
  w 0xfa0e018c;         (* arm_SBCS X12 X12 X14 *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d50;         (* arm_LSL X16 X10 32 *)
  w 0x8b0a020a;         (* arm_ADD X10 X16 X10 *)
  w 0xd360fd50;         (* arm_LSR X16 X10 32 *)
  w 0xeb0a0210;         (* arm_SUBS X16 X16 X10 *)
  w 0xda1f014f;         (* arm_SBC X15 X10 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10016b;         (* arm_SUBS X11 X11 X16 *)
  w 0xfa0f018c;         (* arm_SBCS X12 X12 X15 *)
  w 0xfa0e01ad;         (* arm_SBCS X13 X13 X14 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0xa90933eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a23ed;         (* arm_STP X13 X8 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0x9b057c48;         (* arm_MUL X8 X2 X5 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc57c50;         (* arm_UMULH X16 X2 X5 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0x9bc77c81;         (* arm_UMULH X1 X4 X7 *)
  w 0xab0e0210;         (* arm_ADDS X16 X16 X14 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab080209;         (* arm_ADDS X9 X16 X8 *)
  w 0xba10022a;         (* arm_ADCS X10 X17 X16 *)
  w 0xba11002b;         (* arm_ADCS X11 X1 X17 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xab08014a;         (* arm_ADDS X10 X10 X8 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x9a1f002d;         (* arm_ADC X13 X1 XZR *)
  w 0xeb030051;         (* arm_SUBS X17 X2 X3 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0500cf;         (* arm_SUBS X15 X6 X5 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xeb040051;         (* arm_SUBS X17 X2 X4 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0500ef;         (* arm_SUBS X15 X7 X5 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xeb040071;         (* arm_SUBS X17 X3 X4 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0600ef;         (* arm_SUBS X15 X7 X6 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xab080108;         (* arm_ADDS X8 X8 X8 *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0xa9490fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xab020108;         (* arm_ADDS X8 X8 X2 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0xa94a0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0xba03016b;         (* arm_ADCS X11 X11 X3 *)
  w 0xa94b0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xba02018c;         (* arm_ADCS X12 X12 X2 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0x8b080088;         (* arm_ADD X8 X4 X8 *)
  w 0xd360fd04;         (* arm_LSR X4 X8 32 *)
  w 0xeb080084;         (* arm_SUBS X4 X4 X8 *)
  w 0xda1f0103;         (* arm_SBC X3 X8 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb040129;         (* arm_SUBS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa02016b;         (* arm_SBCS X11 X11 X2 *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x8b090089;         (* arm_ADD X9 X4 X9 *)
  w 0xd360fd24;         (* arm_LSR X4 X9 32 *)
  w 0xeb090084;         (* arm_SUBS X4 X4 X9 *)
  w 0xda1f0123;         (* arm_SBC X3 X9 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04014a;         (* arm_SUBS X10 X10 X4 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa02018c;         (* arm_SBCS X12 X12 X2 *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0x8b0a008a;         (* arm_ADD X10 X4 X10 *)
  w 0xd360fd44;         (* arm_LSR X4 X10 32 *)
  w 0xeb0a0084;         (* arm_SUBS X4 X4 X10 *)
  w 0xda1f0143;         (* arm_SBC X3 X10 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab0a0063;         (* arm_ADDS X3 X3 X10 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04016b;         (* arm_SUBS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xfa0201ad;         (* arm_SBCS X13 X13 X2 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0xab080231;         (* arm_ADDS X17 X17 X8 *)
  w 0xba1f0128;         (* arm_ADCS X8 X9 XZR *)
  w 0xba1f0149;         (* arm_ADCS X9 X10 XZR *)
  w 0xba1f03ea;         (* arm_ADCS X10 XZR XZR *)
  w 0x9b057ca1;         (* arm_MUL X1 X5 X5 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0x9bc57ca1;         (* arm_UMULH X1 X5 X5 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0x9bc67cc1;         (* arm_UMULH X1 X6 X6 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0xba010231;         (* arm_ADCS X17 X17 X1 *)
  w 0x9bc77ce1;         (* arm_UMULH X1 X7 X7 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x9b067ca1;         (* arm_MUL X1 X5 X6 *)
  w 0x9b077cae;         (* arm_MUL X14 X5 X7 *)
  w 0x9b077ccf;         (* arm_MUL X15 X6 X7 *)
  w 0x9bc67cb0;         (* arm_UMULH X16 X5 X6 *)
  w 0xab1001ce;         (* arm_ADDS X14 X14 X16 *)
  w 0x9bc77cb0;         (* arm_UMULH X16 X5 X7 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x9bc77cd0;         (* arm_UMULH X16 X6 X7 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0xab010021;         (* arm_ADDS X1 X1 X1 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0x9a1f03e5;         (* arm_ADC X5 XZR XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba050129;         (* arm_ADCS X9 X9 X5 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb26083e1;         (* arm_MOV X1 (rvalue (word 18446744069414584321)) *)
  w 0xb2407fee;         (* arm_MOV X14 (rvalue (word 4294967295)) *)
  w 0xd280002f;         (* arm_MOV X15 (rvalue (word 1)) *)
  w 0xab01017f;         (* arm_CMN X11 X1 *)
  w 0xba0e019f;         (* arm_ADCS XZR X12 X14 *)
  w 0xba0f01bf;         (* arm_ADCS XZR X13 X15 *)
  w 0xba1f023f;         (* arm_ADCS XZR X17 XZR *)
  w 0xba1f011f;         (* arm_ADCS XZR X8 XZR *)
  w 0xba1f013f;         (* arm_ADCS XZR X9 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0a03ea;         (* arm_NEG X10 X10 *)
  w 0x8a0a0021;         (* arm_AND X1 X1 X10 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x8a0a01ce;         (* arm_AND X14 X14 X10 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xa90933eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a47ed;         (* arm_STP X13 X17 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9430fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94417e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9451fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b037c4e;         (* arm_MUL X14 X2 X3 *)
  w 0x9b047c4f;         (* arm_MUL X15 X2 X4 *)
  w 0x9b047c70;         (* arm_MUL X16 X3 X4 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0x9b037c6a;         (* arm_MUL X10 X3 X3 *)
  w 0x9b047c8c;         (* arm_MUL X12 X4 X4 *)
  w 0x9bc37c51;         (* arm_UMULH X17 X2 X3 *)
  w 0xab1101ef;         (* arm_ADDS X15 X15 X17 *)
  w 0x9bc47c51;         (* arm_UMULH X17 X2 X4 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0x9bc47c71;         (* arm_UMULH X17 X3 X4 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0x9bc27c49;         (* arm_UMULH X9 X2 X2 *)
  w 0x9bc37c6b;         (* arm_UMULH X11 X3 X3 *)
  w 0x9bc47c8d;         (* arm_UMULH X13 X4 X4 *)
  w 0xab0e01ce;         (* arm_ADDS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xab0e0129;         (* arm_ADDS X9 X9 X14 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607d10;         (* arm_LSL X16 X8 32 *)
  w 0x8b080208;         (* arm_ADD X8 X16 X8 *)
  w 0xd360fd10;         (* arm_LSR X16 X8 32 *)
  w 0xeb080210;         (* arm_SUBS X16 X16 X8 *)
  w 0xda1f010f;         (* arm_SBC X15 X8 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0801ef;         (* arm_ADDS X15 X15 X8 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb100129;         (* arm_SUBS X9 X9 X16 *)
  w 0xfa0f014a;         (* arm_SBCS X10 X10 X15 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d30;         (* arm_LSL X16 X9 32 *)
  w 0x8b090209;         (* arm_ADD X9 X16 X9 *)
  w 0xd360fd30;         (* arm_LSR X16 X9 32 *)
  w 0xeb090210;         (* arm_SUBS X16 X16 X9 *)
  w 0xda1f012f;         (* arm_SBC X15 X9 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0901ef;         (* arm_ADDS X15 X15 X9 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10014a;         (* arm_SUBS X10 X10 X16 *)
  w 0xfa0f016b;         (* arm_SBCS X11 X11 X15 *)
  w 0xfa0e018c;         (* arm_SBCS X12 X12 X14 *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d50;         (* arm_LSL X16 X10 32 *)
  w 0x8b0a020a;         (* arm_ADD X10 X16 X10 *)
  w 0xd360fd50;         (* arm_LSR X16 X10 32 *)
  w 0xeb0a0210;         (* arm_SUBS X16 X16 X10 *)
  w 0xda1f014f;         (* arm_SBC X15 X10 XZR *)
  w 0x93d081f0;         (* arm_EXTR X16 X15 X16 32 *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0xab0a01ef;         (* arm_ADDS X15 X15 X10 *)
  w 0x9a1f03ee;         (* arm_ADC X14 XZR XZR *)
  w 0xeb10016b;         (* arm_SUBS X11 X11 X16 *)
  w 0xfa0f018c;         (* arm_SBCS X12 X12 X15 *)
  w 0xfa0e01ad;         (* arm_SBCS X13 X13 X14 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0xa90033eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123ed;         (* arm_STP X13 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b057c48;         (* arm_MUL X8 X2 X5 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0x9b077c8f;         (* arm_MUL X15 X4 X7 *)
  w 0x9bc57c50;         (* arm_UMULH X16 X2 X5 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0x9bc77c81;         (* arm_UMULH X1 X4 X7 *)
  w 0xab0e0210;         (* arm_ADDS X16 X16 X14 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab080209;         (* arm_ADDS X9 X16 X8 *)
  w 0xba10022a;         (* arm_ADCS X10 X17 X16 *)
  w 0xba11002b;         (* arm_ADCS X11 X1 X17 *)
  w 0x9a1f002c;         (* arm_ADC X12 X1 XZR *)
  w 0xab08014a;         (* arm_ADDS X10 X10 X8 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0x9a1f002d;         (* arm_ADC X13 X1 XZR *)
  w 0xeb030051;         (* arm_SUBS X17 X2 X3 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0500cf;         (* arm_SUBS X15 X6 X5 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xba0e016b;         (* arm_ADCS X11 X11 X14 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xeb040051;         (* arm_SUBS X17 X2 X4 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0500ef;         (* arm_SUBS X15 X7 X5 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xeb040071;         (* arm_SUBS X17 X3 X4 *)
  w 0xda912631;         (* arm_CNEG X17 X17 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb0600ef;         (* arm_SUBS X15 X7 X6 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x9b0f7e30;         (* arm_MUL X16 X17 X15 *)
  w 0x9bcf7e2f;         (* arm_UMULH X15 X17 X15 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0xba0f018c;         (* arm_ADCS X12 X12 X15 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0xab080108;         (* arm_ADDS X8 X8 X8 *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x9a1f03f1;         (* arm_ADC X17 XZR XZR *)
  w 0xa9400fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xab020108;         (* arm_ADDS X8 X8 X2 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0xba03016b;         (* arm_ADCS X11 X11 X3 *)
  w 0xa9420fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xba02018c;         (* arm_ADCS X12 X12 X2 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0x8b080088;         (* arm_ADD X8 X4 X8 *)
  w 0xd360fd04;         (* arm_LSR X4 X8 32 *)
  w 0xeb080084;         (* arm_SUBS X4 X4 X8 *)
  w 0xda1f0103;         (* arm_SBC X3 X8 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb040129;         (* arm_SUBS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa02016b;         (* arm_SBCS X11 X11 X2 *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x8b090089;         (* arm_ADD X9 X4 X9 *)
  w 0xd360fd24;         (* arm_LSR X4 X9 32 *)
  w 0xeb090084;         (* arm_SUBS X4 X4 X9 *)
  w 0xda1f0123;         (* arm_SBC X3 X9 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04014a;         (* arm_SUBS X10 X10 X4 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa02018c;         (* arm_SBCS X12 X12 X2 *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xda1f0129;         (* arm_SBC X9 X9 XZR *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0x8b0a008a;         (* arm_ADD X10 X4 X10 *)
  w 0xd360fd44;         (* arm_LSR X4 X10 32 *)
  w 0xeb0a0084;         (* arm_SUBS X4 X4 X10 *)
  w 0xda1f0143;         (* arm_SBC X3 X10 XZR *)
  w 0x93c48064;         (* arm_EXTR X4 X3 X4 32 *)
  w 0xd360fc63;         (* arm_LSR X3 X3 32 *)
  w 0xab0a0063;         (* arm_ADDS X3 X3 X10 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xeb04016b;         (* arm_SUBS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xfa0201ad;         (* arm_SBCS X13 X13 X2 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0xab080231;         (* arm_ADDS X17 X17 X8 *)
  w 0xba1f0128;         (* arm_ADCS X8 X9 XZR *)
  w 0xba1f0149;         (* arm_ADCS X9 X10 XZR *)
  w 0xba1f03ea;         (* arm_ADCS X10 XZR XZR *)
  w 0x9b057ca1;         (* arm_MUL X1 X5 X5 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0x9bc57ca1;         (* arm_UMULH X1 X5 X5 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0x9bc67cc1;         (* arm_UMULH X1 X6 X6 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0xba010231;         (* arm_ADCS X17 X17 X1 *)
  w 0x9bc77ce1;         (* arm_UMULH X1 X7 X7 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba010129;         (* arm_ADCS X9 X9 X1 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x9b067ca1;         (* arm_MUL X1 X5 X6 *)
  w 0x9b077cae;         (* arm_MUL X14 X5 X7 *)
  w 0x9b077ccf;         (* arm_MUL X15 X6 X7 *)
  w 0x9bc67cb0;         (* arm_UMULH X16 X5 X6 *)
  w 0xab1001ce;         (* arm_ADDS X14 X14 X16 *)
  w 0x9bc77cb0;         (* arm_UMULH X16 X5 X7 *)
  w 0xba1001ef;         (* arm_ADCS X15 X15 X16 *)
  w 0x9bc77cd0;         (* arm_UMULH X16 X6 X7 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0xab010021;         (* arm_ADDS X1 X1 X1 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0x9a1f03e5;         (* arm_ADC X5 XZR XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0xba0f0231;         (* arm_ADCS X17 X17 X15 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba050129;         (* arm_ADCS X9 X9 X5 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb26083e1;         (* arm_MOV X1 (rvalue (word 18446744069414584321)) *)
  w 0xb2407fee;         (* arm_MOV X14 (rvalue (word 4294967295)) *)
  w 0xd280002f;         (* arm_MOV X15 (rvalue (word 1)) *)
  w 0xab01017f;         (* arm_CMN X11 X1 *)
  w 0xba0e019f;         (* arm_ADCS XZR X12 X14 *)
  w 0xba0f01bf;         (* arm_ADCS XZR X13 X15 *)
  w 0xba1f023f;         (* arm_ADCS XZR X17 XZR *)
  w 0xba1f011f;         (* arm_ADCS XZR X8 XZR *)
  w 0xba1f013f;         (* arm_ADCS XZR X9 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0a03ea;         (* arm_NEG X10 X10 *)
  w 0x8a0a0021;         (* arm_AND X1 X1 X10 *)
  w 0xab01016b;         (* arm_ADDS X11 X11 X1 *)
  w 0x8a0a01ce;         (* arm_AND X14 X14 X10 *)
  w 0xba0e018c;         (* arm_ADCS X12 X12 X14 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0xba0f01ad;         (* arm_ADCS X13 X13 X15 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xa90033eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90147ed;         (* arm_STP X13 X17 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90227e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9402b29;         (* arm_LDP X9 X10 X25 (Immediate_Offset (iword (&0))) *)
  w 0xa941332b;         (* arm_LDP X11 X12 X25 (Immediate_Offset (iword (&16))) *)
  w 0xa9423b2d;         (* arm_LDP X13 X14 X25 (Immediate_Offset (iword (&32))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90c53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d3fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e47f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa94c5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&192))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa94d5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&208))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa94e5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&224))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90c43ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d4ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e07f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&224))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90c53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d27e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9462be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94733eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9483bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90653f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9073fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&112))) *)
  w 0xa90847f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa9465bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&96))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa9475bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&112))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa9485bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&128))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90643ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9074ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&112))) *)
  w 0xa90807f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90653f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90727e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9082fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9091be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9462b29;         (* arm_LDP X9 X10 X25 (Immediate_Offset (iword (&96))) *)
  w 0xa947332b;         (* arm_LDP X11 X12 X25 (Immediate_Offset (iword (&112))) *)
  w 0xa9483b2d;         (* arm_LDP X13 X14 X25 (Immediate_Offset (iword (&128))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90f53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9103fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91147f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa94f5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&240))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa9505bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&256))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa9515bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&272))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90f43ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9104ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91107f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90f53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91027e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9432b29;         (* arm_LDP X9 X10 X25 (Immediate_Offset (iword (&48))) *)
  w 0xa944332b;         (* arm_LDP X11 X12 X25 (Immediate_Offset (iword (&64))) *)
  w 0xa9453b2d;         (* arm_LDP X13 X14 X25 (Immediate_Offset (iword (&80))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90953f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a3fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b47f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa9495bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&144))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa94a5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&160))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa94b5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&176))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90943ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a4ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b07f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&176))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90953f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a27e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94c2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b097c6f;         (* arm_MUL X15 X3 X9 *)
  w 0x9b0a7c95;         (* arm_MUL X21 X4 X10 *)
  w 0x9b0b7cb6;         (* arm_MUL X22 X5 X11 *)
  w 0x9bc97c77;         (* arm_UMULH X23 X3 X9 *)
  w 0x9bca7c80;         (* arm_UMULH X0 X4 X10 *)
  w 0x9bcb7ca1;         (* arm_UMULH X1 X5 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb040060;         (* arm_SUBS X0 X3 X4 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050060;         (* arm_SUBS X0 X3 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb050080;         (* arm_SUBS X0 X4 X5 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xa90c53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d3fe1;         (* arm_STP X1 X15 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e47f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b0c7ccf;         (* arm_MUL X15 X6 X12 *)
  w 0x9b0d7cf5;         (* arm_MUL X21 X7 X13 *)
  w 0x9b0e7d16;         (* arm_MUL X22 X8 X14 *)
  w 0x9bcc7cd7;         (* arm_UMULH X23 X6 X12 *)
  w 0x9bcd7ce0;         (* arm_UMULH X0 X7 X13 *)
  w 0x9bce7d01;         (* arm_UMULH X1 X8 X14 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01b6;         (* arm_SUBS X22 X13 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0c01d6;         (* arm_SUBS X22 X14 X12 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0d01d6;         (* arm_SUBS X22 X14 X13 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0300c6;         (* arm_SUBS X6 X6 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa050108;         (* arm_SBCS X8 X8 X5 *)
  w 0xda1f03e3;         (* arm_NGC X3 XZR *)
  w 0xb100047f;         (* arm_CMN X3 (rvalue (word 1)) *)
  w 0xca0300c6;         (* arm_EOR X6 X6 X3 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xca0300e7;         (* arm_EOR X7 X7 X3 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca030108;         (* arm_EOR X8 X8 X3 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xfa0d014a;         (* arm_SBCS X10 X10 X13 *)
  w 0xfa0e016b;         (* arm_SBCS X11 X11 X14 *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e0129;         (* arm_EOR X9 X9 X14 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xca0e014a;         (* arm_EOR X10 X10 X14 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca0e016b;         (* arm_EOR X11 X11 X14 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xca0e006e;         (* arm_EOR X14 X3 X14 *)
  w 0xa94c5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&192))) *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa94d5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&208))) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa94e5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&224))) *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xa90c43ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d4ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e07f4;         (* arm_STP X20 X1 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b097ccf;         (* arm_MUL X15 X6 X9 *)
  w 0x9b0a7cf5;         (* arm_MUL X21 X7 X10 *)
  w 0x9b0b7d16;         (* arm_MUL X22 X8 X11 *)
  w 0x9bc97cd7;         (* arm_UMULH X23 X6 X9 *)
  w 0x9bca7ce0;         (* arm_UMULH X0 X7 X10 *)
  w 0x9bcb7d01;         (* arm_UMULH X1 X8 X11 *)
  w 0xab1502f7;         (* arm_ADDS X23 X23 X21 *)
  w 0xba160000;         (* arm_ADCS X0 X0 X22 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0f02f0;         (* arm_ADDS X16 X23 X15 *)
  w 0xba170011;         (* arm_ADCS X17 X0 X23 *)
  w 0xba000033;         (* arm_ADCS X19 X1 X0 *)
  w 0x9a1f0034;         (* arm_ADC X20 X1 XZR *)
  w 0xab0f0231;         (* arm_ADDS X17 X17 X15 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba000294;         (* arm_ADCS X20 X20 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0700c0;         (* arm_SUBS X0 X6 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800c0;         (* arm_SUBS X0 X6 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb090176;         (* arm_SUBS X22 X11 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xeb0800e0;         (* arm_SUBS X0 X7 X8 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb0a0176;         (* arm_SUBS X22 X11 X10 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167c15;         (* arm_MUL X21 X0 X22 *)
  w 0x9bd67c16;         (* arm_UMULH X22 X0 X22 *)
  w 0xda9722f7;         (* arm_CINV X23 X23 Condition_CC *)
  w 0xca1702b5;         (* arm_EOR X21 X21 X23 *)
  w 0xca1702d6;         (* arm_EOR X22 X22 X23 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9a170021;         (* arm_ADC X1 X1 X23 *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&224))) *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e01ef;         (* arm_EOR X15 X15 X14 *)
  w 0xba0301ef;         (* arm_ADCS X15 X15 X3 *)
  w 0xca0e0210;         (* arm_EOR X16 X16 X14 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xca0e0231;         (* arm_EOR X17 X17 X14 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xca0e0273;         (* arm_EOR X19 X19 X14 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0xca0e0294;         (* arm_EOR X20 X20 X14 *)
  w 0xba070294;         (* arm_ADCS X20 X20 X7 *)
  w 0xca0e0021;         (* arm_EOR X1 X1 X14 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba0201c9;         (* arm_ADCS X9 X14 X2 *)
  w 0xba1f01ca;         (* arm_ADCS X10 X14 XZR *)
  w 0xba1f01cb;         (* arm_ADCS X11 X14 XZR *)
  w 0x9a1f01cc;         (* arm_ADC X12 X14 XZR *)
  w 0xab030273;         (* arm_ADDS X19 X19 X3 *)
  w 0xba040294;         (* arm_ADCS X20 X20 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060129;         (* arm_ADCS X9 X9 X6 *)
  w 0xba07014a;         (* arm_ADCS X10 X10 X7 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0x9a02018c;         (* arm_ADC X12 X12 X2 *)
  w 0xd3607df7;         (* arm_LSL X23 X15 32 *)
  w 0x8b0f02ef;         (* arm_ADD X15 X23 X15 *)
  w 0xd360fdf7;         (* arm_LSR X23 X15 32 *)
  w 0xeb0f02f7;         (* arm_SUBS X23 X23 X15 *)
  w 0xda1f01f6;         (* arm_SBC X22 X15 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab0f02d6;         (* arm_ADDS X22 X22 X15 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa160231;         (* arm_SBCS X17 X17 X22 *)
  w 0xfa150273;         (* arm_SBCS X19 X19 X21 *)
  w 0xfa1f0294;         (* arm_SBCS X20 X20 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xda1f01ef;         (* arm_SBC X15 X15 XZR *)
  w 0xd3607e17;         (* arm_LSL X23 X16 32 *)
  w 0x8b1002f0;         (* arm_ADD X16 X23 X16 *)
  w 0xd360fe17;         (* arm_LSR X23 X16 32 *)
  w 0xeb1002f7;         (* arm_SUBS X23 X23 X16 *)
  w 0xda1f0216;         (* arm_SBC X22 X16 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1002d6;         (* arm_ADDS X22 X22 X16 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170231;         (* arm_SUBS X17 X17 X23 *)
  w 0xfa160273;         (* arm_SBCS X19 X19 X22 *)
  w 0xfa150294;         (* arm_SBCS X20 X20 X21 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xda1f0210;         (* arm_SBC X16 X16 XZR *)
  w 0xd3607e37;         (* arm_LSL X23 X17 32 *)
  w 0x8b1102f1;         (* arm_ADD X17 X23 X17 *)
  w 0xd360fe37;         (* arm_LSR X23 X17 32 *)
  w 0xeb1102f7;         (* arm_SUBS X23 X23 X17 *)
  w 0xda1f0236;         (* arm_SBC X22 X17 XZR *)
  w 0x93d782d7;         (* arm_EXTR X23 X22 X23 32 *)
  w 0xd360fed6;         (* arm_LSR X22 X22 32 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb170273;         (* arm_SUBS X19 X19 X23 *)
  w 0xfa160294;         (* arm_SBCS X20 X20 X22 *)
  w 0xfa150021;         (* arm_SBCS X1 X1 X21 *)
  w 0xfa1f01ef;         (* arm_SBCS X15 X15 XZR *)
  w 0xfa1f0210;         (* arm_SBCS X16 X16 XZR *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x91000596;         (* arm_ADD X22 X12 (rvalue (word 1)) *)
  w 0xd3607ed5;         (* arm_LSL X21 X22 32 *)
  w 0xeb1502c0;         (* arm_SUBS X0 X22 X21 *)
  w 0xda1f02b5;         (* arm_SBC X21 X21 XZR *)
  w 0xab000273;         (* arm_ADDS X19 X19 X0 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0xba160021;         (* arm_ADCS X1 X1 X22 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xb2407ff7;         (* arm_MOV X23 (rvalue (word 4294967295)) *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xab170273;         (* arm_ADDS X19 X19 X23 *)
  w 0xca1602f7;         (* arm_EOR X23 X23 X22 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x92800037;         (* arm_MOVN X23 (word 1) 0 *)
  w 0x8a1602f7;         (* arm_AND X23 X23 X22 *)
  w 0xba170021;         (* arm_ADCS X1 X1 X23 *)
  w 0xba160129;         (* arm_ADCS X9 X9 X22 *)
  w 0xba16014a;         (* arm_ADCS X10 X10 X22 *)
  w 0x9a16016b;         (* arm_ADC X11 X11 X22 *)
  w 0xa90c53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d27e1;         (* arm_STP X1 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94a0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94b0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9460720;         (* arm_LDP X0 X1 X25 (Immediate_Offset (iword (&96))) *)
  w 0xa9470f22;         (* arm_LDP X2 X3 X25 (Immediate_Offset (iword (&112))) *)
  w 0xa9481724;         (* arm_LDP X4 X5 X25 (Immediate_Offset (iword (&128))) *)
  w 0xaa010006;         (* arm_ORR X6 X0 X1 *)
  w 0xaa030047;         (* arm_ORR X7 X2 X3 *)
  w 0xaa050088;         (* arm_ORR X8 X4 X5 *)
  w 0xaa0700c6;         (* arm_ORR X6 X6 X7 *)
  w 0xaa0800c6;         (* arm_ORR X6 X6 X8 *)
  w 0xeb1f00df;         (* arm_CMP X6 XZR *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9405353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&0))) *)
  w 0x9a931000;         (* arm_CSEL X0 X0 X19 Condition_NE *)
  w 0x9a941021;         (* arm_CSEL X1 X1 X20 Condition_NE *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9415353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&16))) *)
  w 0x9a931042;         (* arm_CSEL X2 X2 X19 Condition_NE *)
  w 0x9a941063;         (* arm_CSEL X3 X3 X20 Condition_NE *)
  w 0xa94217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9425353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&32))) *)
  w 0x9a931084;         (* arm_CSEL X4 X4 X19 Condition_NE *)
  w 0x9a9410a5;         (* arm_CSEL X5 X5 X20 Condition_NE *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9435353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&48))) *)
  w 0x9a9310c6;         (* arm_CSEL X6 X6 X19 Condition_NE *)
  w 0x9a9410e7;         (* arm_CSEL X7 X7 X20 Condition_NE *)
  w 0xa94d27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9445353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&64))) *)
  w 0x9a931108;         (* arm_CSEL X8 X8 X19 Condition_NE *)
  w 0x9a941129;         (* arm_CSEL X9 X9 X20 Condition_NE *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9455353;         (* arm_LDP X19 X20 X26 (Immediate_Offset (iword (&80))) *)
  w 0x9a93114a;         (* arm_CSEL X10 X10 X19 Condition_NE *)
  w 0x9a94116b;         (* arm_CSEL X11 X11 X20 Condition_NE *)
  w 0xa94f37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
  w 0xb26083f3;         (* arm_MOV X19 (rvalue (word 18446744069414584321)) *)
  w 0xb2407ff4;         (* arm_MOV X20 (rvalue (word 4294967295)) *)
  w 0x9a93118c;         (* arm_CSEL X12 X12 X19 Condition_NE *)
  w 0x9a9411ad;         (* arm_CSEL X13 X13 X20 Condition_NE *)
  w 0xa9503fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&256))) *)
  w 0xd2800033;         (* arm_MOV X19 (rvalue (word 1)) *)
  w 0x9a9311ce;         (* arm_CSEL X14 X14 X19 Condition_NE *)
  w 0x9a9f11ef;         (* arm_CSEL X15 X15 XZR Condition_NE *)
  w 0xa95147f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&272))) *)
  w 0x9a9f1210;         (* arm_CSEL X16 X16 XZR Condition_NE *)
  w 0x9a9f1231;         (* arm_CSEL X17 X17 XZR Condition_NE *)
  w 0xa9000700;         (* arm_STP X0 X1 X24 (Immediate_Offset (iword (&0))) *)
  w 0xa9010f02;         (* arm_STP X2 X3 X24 (Immediate_Offset (iword (&16))) *)
  w 0xa9021704;         (* arm_STP X4 X5 X24 (Immediate_Offset (iword (&32))) *)
  w 0xa9031f06;         (* arm_STP X6 X7 X24 (Immediate_Offset (iword (&48))) *)
  w 0xa9042708;         (* arm_STP X8 X9 X24 (Immediate_Offset (iword (&64))) *)
  w 0xa9052f0a;         (* arm_STP X10 X11 X24 (Immediate_Offset (iword (&80))) *)
  w 0xa906370c;         (* arm_STP X12 X13 X24 (Immediate_Offset (iword (&96))) *)
  w 0xa9073f0e;         (* arm_STP X14 X15 X24 (Immediate_Offset (iword (&112))) *)
  w 0xa9084710;         (* arm_STP X16 X17 X24 (Immediate_Offset (iword (&128))) *)
  w 0x910483ff;         (* arm_ADD SP SP (rvalue (word 288)) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;
let p384_montjscalarmulbase_table_data =
  last p384_montjscalarmulbase_const_data_list;;

let P384_MONTJSCALARMULBASE_EXEC =
  ARM_MK_EXEC_RULE p384_montjscalarmulbase_mc;;
(* ------------------------------------------------------------------------- *)
(* Verification of the precomputed table. The table holds, for each row      *)
(* i < 55 and entry j < 64, the Montgomery-form affine coordinates of        *)
(* (j + 1) * 2^(7 * i) * G_384. Each entry is proved by a chain of chord     *)
(* additions starting from G and 2 * G; the chord congruences are checked    *)
(* with quotient witnesses computed outside the logic, so no field           *)
(* inversion or curve arithmetic is done inside HOL apart from 2 * G.        *)
(* ------------------------------------------------------------------------- *)

let ODD_P384 = prove
 (`ODD p_384`,
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let WEIERSTRASS_ADD_CHORD = prove
 (`!f a (b:A) x1 y1 x2 y2 l.
        field f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        l IN ring_carrier f /\ ~(x1 = x2) /\
        ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1
        ==> weierstrass_add (f,a,b) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(ring_sub f (ring_pow f l 2) (ring_add f x1 x2),
                 ring_sub f (ring_mul f l (ring_sub f x1
                   (ring_sub f (ring_pow f l 2) (ring_add f x1 x2)))) y1)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[weierstrass_add] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1):A = l`
   (fun th -> REWRITE_TAC[th]) THEN
  FIELD_TAC);;

let CONG_SCALE_LEMMA = INTEGER_RULE
 `!p i l a b c d:int.
    (l * (a - b) == c - d) (mod p)
    ==> (l * (i * a - i * b) == i * c - i * d) (mod p)`;;

let P384_MONTGOMERY_INVERSE = prove
 (`(&(inverse_mod p_384 (2 EXP 384)) * &2 pow 384 == &1:int) (mod &p_384)`,
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  REWRITE_TAC[COPRIME_LEXP; COPRIME_2; ODD_P384]);;

let CHORD_X_LEMMA = INTEGER_RULE
 `!p i r l a1 a2 a3:int.
    (i * r == &1) (mod p) /\ (a3 == r * l pow 2 - a1 - a2) (mod p)
    ==> (i * a3 == l pow 2 - (i * a1 + i * a2)) (mod p)`;;

let CHORD_Y_LEMMA = INTEGER_RULE
 `!p i r l a1 a2 a3 b1 b3:int.
    (i * r == &1) (mod p) /\ (a3 == r * l pow 2 - a1 - a2) (mod p) /\
    (b3 == l * (a1 - a3) - b1) (mod p)
    ==> (i * b3 == l * (i * a1 - (l pow 2 - (i * a1 + i * a2))) - i * b1)
        (mod p)`;;

let REPRESENTS2_P384_CHORD = prove
 (`!P1 P2 x1 y1 x2 y2 x3 y3 (l:int).
        represents2_p384 P1 (x1,y1) /\ represents2_p384 P2 (x2,y2) /\
        x3 < p_384 /\ y3 < p_384 /\ ~(x1 = x2) /\
        (l * (&x2 - &x1) == &y2 - &y1) (mod &p_384) /\
        (&x3 == &2 pow 384 * l pow 2 - &x1 - &x2) (mod &p_384) /\
        (&y3 == l * (&x1 - &x3) - &y1) (mod &p_384)
        ==> represents2_p384 (group_mul p384_group P1 P2) (x3,y3)`,
  REWRITE_TAC[represents2_p384; paired] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(rand(concl th))))) THEN
  REWRITE_TAC[P384_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_384`; `ring_neg (integer_mod_ring p_384) (&3)`;
    `&b_384:int`;
    `montgomery_decode(384,p_384) x1`; `montgomery_decode(384,p_384) y1`;
    `montgomery_decode(384,p_384) x2`; `montgomery_decode(384,p_384) y2`;
    `l rem &p_384`] WEIERSTRASS_ADD_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
              IN_INTEGER_MOD_RING_CARRIER] THEN
  SIMP_TAC[MONTGOMERY_DECODE; ODD_P384] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM p_384] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `montgomery_encode(384,p_384)`) THEN
      ASM_SIMP_TAC[MONTGOMERY_ENCODE_DECODE; ODD_P384];
      REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode] THEN
      CONV_TAC INT_REM_DOWN_CONV THEN
      REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
      MATCH_MP_TAC CONG_SCALE_LEMMA THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CHORD_X_LEMMA; MATCH_MP_TAC CHORD_Y_LEMMA] THEN
  EXISTS_TAC `(&2:int) pow 384` THEN
  ASM_REWRITE_TAC[P384_MONTGOMERY_INVERSE] THEN
  EXISTS_TAC `&x3:int` THEN ASM_REWRITE_TAC[]);;

let REPRESENTS2_P384_POW_CHORD = prove
 (`!m1 m2 x1 y1 x2 y2 x3 y3 (l:int).
        represents2_p384 (group_pow p384_group G_384 m1) (x1,y1) /\
        represents2_p384 (group_pow p384_group G_384 m2) (x2,y2) /\
        x3 < p_384 /\ y3 < p_384 /\ ~(x1 = x2) /\
        (l * (&x2 - &x1) == &y2 - &y1) (mod &p_384) /\
        (&x3 == &2 pow 384 * l pow 2 - &x1 - &x2) (mod &p_384) /\
        (&y3 == l * (&x1 - &x3) - &y1) (mod &p_384)
        ==> represents2_p384 (group_pow p384_group G_384 (m1 + m2)) (x3,y3)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GROUP_POW_ADD; GENERATOR_IN_GROUP_CARRIER_384] THEN
  MATCH_MP_TAC REPRESENTS2_P384_CHORD THEN
  MAP_EVERY EXISTS_TAC [`x1:num`; `y1:num`; `x2:num`; `y2:num`; `l:int`] THEN
  ASM_REWRITE_TAC[]);;

let CONG_WITNESS = prove
 (`!a b n d:int. a - b = n * d ==> (a == b) (mod n)`,
  REWRITE_TAC[int_congruent] THEN MESON_TAC[]);;

(* Arithmetic outside the logic, used only to find the chord slopes and the *)
(* quotient witnesses; every result is checked by inference.               *)

let bm_p = dest_numeral(rand(concl p_384));;
let bm_r = power_num (num 2) (num 384);;
let bm_mod a = let r = mod_num a bm_p in if r </ num 0 then r +/ bm_p else r;;
let bm_inv a =
  let rec gcdex(m,n) =
    if n </ m then let (x,y) = gcdex(n,m) in (y,x)
    else if m =/ num 0 then (num 0,num 1) else
    let q = quo_num n m in
    let r = n -/ q */ m in
    let (x,y) = gcdex(r,m) in (y -/ q */ x,x) in
  let (x,_) = gcdex(bm_mod a,bm_p) in bm_mod x;;

let bm_mk_int n =
  if n </ num 0
  then mk_comb(`(--):int->int`,mk_comb(`(&):num->int`,mk_numeral(minus_num n)))
  else mk_comb(`(&):num->int`,mk_numeral n);;

let bm_p_tm = `&p_384:int`;;
let bm_isub = mk_binop `(-):int->int->int`
and bm_imul = mk_binop `( * ):int->int->int`;;

let BM_P384_RED = REWRITE_CONV[p_384] THENC INT_REDUCE_CONV;;

(* Prove (a == b) (mod &p_384) given the values va and vb of a and b. *)

let bm_cong a b va vb =
  let d = quo_num (va -/ vb) bm_p in
  if not (va -/ vb =/ d */ bm_p) then failwith "bm_cong: not congruent" else
  let tm = mk_eq(bm_isub a b,bm_imul bm_p_tm (bm_mk_int d)) in
  MATCH_MP CONG_WITNESS (EQT_ELIM(BM_P384_RED tm));;

let BM_NUM_P384_RED = REWRITE_CONV[p_384] THENC NUM_REDUCE_CONV;;

(* One chord step: from represents2_p384 facts for m1 * G and m2 * G with
   numeral coordinates, derive the one for (m1 + m2) * G. *)

let bm_chord th1 th2 =
  let pt1 = rand(concl th1) and pt2 = rand(concl th2) in
  let x1t,y1t = dest_pair pt1 and x2t,y2t = dest_pair pt2 in
  let x1 = dest_numeral x1t and y1 = dest_numeral y1t
  and x2 = dest_numeral x2t and y2 = dest_numeral y2t in
  let l = bm_mod ((y2 -/ y1) */ bm_inv (x2 -/ x1)) in
  let x3 = bm_mod (bm_r */ l */ l -/ x1 -/ x2) in
  let y3 = bm_mod (l */ (x1 -/ x3) -/ y1) in
  let x3t = mk_numeral x3 and y3t = mk_numeral y3 and lt = bm_mk_int l in
  let ix1 = mk_comb(`(&):num->int`,x1t) and iy1 = mk_comb(`(&):num->int`,y1t)
  and ix2 = mk_comb(`(&):num->int`,x2t) and iy2 = mk_comb(`(&):num->int`,y2t)
  and ix3 = mk_comb(`(&):num->int`,x3t) and iy3 = mk_comb(`(&):num->int`,y3t) in
  let c1 = bm_cong (bm_imul lt (bm_isub ix2 ix1)) (bm_isub iy2 iy1)
                   (l */ (x2 -/ x1)) (y2 -/ y1)
  and c2 = bm_cong ix3
             (bm_isub (bm_isub (bm_imul `(&2:int) pow 384`
                (mk_binop `(pow):int->num->int` lt `2`)) ix1) ix2)
             x3 (bm_r */ l */ l -/ x1 -/ x2)
  and c3 = bm_cong iy3 (bm_isub (bm_imul lt (bm_isub ix1 ix3)) iy1)
             y3 (l */ (x1 -/ x3) -/ y1) in
  let lt_p t = mk_binop `(<):num->num->bool` t `p_384` in
  let b3x = EQT_ELIM(BM_NUM_P384_RED (lt_p x3t))
  and b3y = EQT_ELIM(BM_NUM_P384_RED (lt_p y3t))
  and ne = EQT_ELIM(NUM_REDUCE_CONV (mk_neg(mk_eq(x1t,x2t)))) in
  let th = MATCH_MP REPRESENTS2_P384_POW_CHORD
    (end_itlist CONJ [th1;th2;b3x;b3y;ne;c1;c2;c3]) in
  CONV_RULE (LAND_CONV(RAND_CONV NUM_ADD_CONV)) th;;

(* The starting points G and 2 * G (the latter by explicit group arithmetic). *)

let bm_mk_represents2 n thg =
  let pt = rand(rand(concl thg)) in
  let gx = dest_numeral(rand(fst(dest_pair pt)))
  and gy = dest_numeral(rand(snd(dest_pair pt))) in
  let xg = bm_mod (bm_r */ gx) and yg = bm_mod (bm_r */ gy) in
  let tm = vsubst [mk_numeral xg,`xg:num`; mk_numeral yg,`yg:num`;
                   mk_small_numeral n,`n:num`]
    `represents2_p384 (group_pow p384_group G_384 n) (xg,yg)` in
  prove(tm,
    REWRITE_TAC[thg] THEN
    REWRITE_TAC[represents2_p384; paired; montgomery_decode; p_384] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    CONV_TAC INT_REDUCE_CONV);;

let REPRESENTS2_P384_G1 =
  bm_mk_represents2 1
   ((REWRITE_CONV[G_384] THENC ECGROUP_POW_CONV)
    `group_pow p384_group G_384 1`);;

let REPRESENTS2_P384_G2 =
  bm_mk_represents2 2
   ((REWRITE_CONV[G_384] THENC ECGROUP_POW_CONV)
    `group_pow p384_group G_384 2`);;

(* Row 0: (k + 1) * G = k * G + G for k = 2, ..., 63. *)

let bm_row0_thms =
  let rec loop i acc =
    if i > 63 then rev acc else
    loop (i + 1) (bm_chord (hd acc) REPRESENTS2_P384_G1 :: acc) in
  loop 2 [REPRESENTS2_P384_G2; REPRESENTS2_P384_G1];;

(* Row i + 1 from row i, with B = 2^(7 * i) * G: 127B = 64B + 63B,
   128B = 127B + B, 255B = 127B + 128B, 256B = 255B + B, then
   (k + 1) 128B = k 128B + 128B. *)

let bm_next_row row =
  let a = el 0 row in
  let i127 = bm_chord (el 63 row) (el 62 row) in
  let n0 = bm_chord i127 a in
  let i255 = bm_chord i127 n0 in
  let n1 = bm_chord i255 a in
  let rec loop i acc =
    if i > 63 then rev acc else loop (i + 1) (bm_chord (hd acc) n0 :: acc) in
  loop 2 [n1; n0];;

let bm_tab_rows =
  let rec loop k acc =
    if k >= 55 then rev acc else
    loop (k + 1) (bm_next_row (hd acc) :: acc) in
  loop 1 [bm_row0_thms];;

(* ------------------------------------------------------------------------- *)
(* The table in memory.                                                      *)
(* ------------------------------------------------------------------------- *)

let P384_BASEMUL_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p384_montjscalarmulbase_table_data <=>
   read (memory :> bytes(tab,337920)) s =
   num_of_bytelist p384_montjscalarmulbase_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num`
              p384_montjscalarmulbase_table_data)]);;

(* Rewriting with the 42240 read facts by REWRITE_TAC is quadratic here, so
   the reads are resolved by a hash table keyed on the read term. *)

let bm_read_tbl : (string, thm) Hashtbl.t = Hashtbl.create 50000;;

let bm_is_read64 tm =
  match tm with
    Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                   Comb(Const("bytes64",_),_))),_) -> true
  | _ -> false;;

let BM_READ_CONV tm =
  if bm_is_read64 tm then
    try Hashtbl.find bm_read_tbl (string_of_term tm)
    with Not_found -> failwith "BM_READ_CONV: not found"
  else failwith "BM_READ_CONV";;

let BM_FILL_READ_TABLE_TAC (asl,w) =
  Hashtbl.clear bm_read_tbl;
  List.iter
   (fun c -> Hashtbl.replace bm_read_tbl (string_of_term(lhs(concl c))) c)
   (CONJUNCTS(snd(hd asl)));
  ALL_TAC (asl,w);;

let P384_BASEMUL_TABLE_LEMMA = prove
 (`read (memory :> bytes(wpc,337920)) s =
   num_of_bytelist p384_montjscalarmulbase_table_data
   ==> !i. i < 55
           ==> !j. j < 64
                   ==> represents2_p384
                        (group_pow p384_group G_384 (2 EXP (7 * i) * (j + 1)))
                        (bignum_from_memory
                          (word_add wpc (word(6144 * i + 96 * j)),6) s,
                         bignum_from_memory
                          (word_add wpc (word(6144 * i + 96 * j + 48)),6) s)`,
  REWRITE_TAC[GSYM P384_BASEMUL_BYTES_LOADED_DATA;
              p384_montjscalarmulbase_table_data] THEN
  SUBST1_TAC(WORD_RULE `wpc:int64 = word(val wpc + 0)`) THEN
  SPEC_TAC(`val(wpc:int64)`,`pc:num`) THEN GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  BM_FILL_READ_TABLE_TAC THEN
  CONV_TAC(BINDER_CONV (RAND_CONV EXPAND_CASES_CONV)) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV BM_READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC(List.concat bm_tab_rows));;

(* ------------------------------------------------------------------------- *)
(* Booth recoding of the scalar and the exceptional cases.                   *)
(* ------------------------------------------------------------------------- *)

let bm_booth_S = new_definition
 `bm_booth_S k j:int =
    &(k MOD 2 EXP (7 * j)) -
    &2 pow (7 * j) * &(((2 * k) DIV 2 EXP (7 * j)) MOD 2)`;;

let bm_booth_d = new_definition
 `bm_booth_d k j:int =
    &((((2 * k) DIV 2 EXP (7 * j)) MOD 256) DIV 2) +
    &(((2 * k) DIV 2 EXP (7 * j)) MOD 2) -
    &128 * &((((2 * k) DIV 2 EXP (7 * j)) MOD 256) DIV 128)`;;

let BM_DIV_SPLIT = prove
 (`!k P. ~(P = 0) ==> (2 * k) DIV P = 2 * (k DIV P) + (2 * (k MOD P)) DIV P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 * k = (2 * (k DIV P)) * P + 2 * (k MOD P)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
  THENL
   [MP_TAC(SPECL [`k:num`; `P:num`] (CONJUNCT1 DIVISION_SIMP)) THEN ARITH_TAC;
    ASM_SIMP_TAC[DIV_MULT_ADD]]);;

let BM_DIV2_COND = prove
 (`!r P. r < P ==> (2 * r) DIV P = if P <= 2 * r then 1 else 0`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN MATCH_MP_TAC DIV_UNIQ THENL
   [EXISTS_TAC `2 * r - P`; EXISTS_TAC `2 * r`] THEN ASM_ARITH_TAC);;

let BM_BIT_LEMMA = prove
 (`!k n. ((2 * k) DIV 2 EXP n) MOD 2 = (2 * k MOD 2 EXP n) DIV 2 EXP n`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`k:num`; `2 EXP n`] BM_DIV_SPLIT) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `k DIV 2 EXP n` THEN
  MP_TAC(SPECL [`k MOD 2 EXP n`; `2 EXP n`] BM_DIV2_COND) THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let BM_BOOTH_S_0 = prove
 (`!k. bm_booth_S k 0 = &0`,
  GEN_TAC THEN REWRITE_TAC[bm_booth_S; MULT_CLAUSES; EXP] THEN
  REWRITE_TAC[MOD_1; DIV_1] THEN
  SUBGOAL_THEN `(2 * k) MOD 2 = 0` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `k:num` THEN ARITH_TAC;
    INT_ARITH_TAC]);;

let BM_BOOTH_S_55 = prove
 (`!k. k < 2 EXP 384 ==> bm_booth_S k 55 = &k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bm_booth_S] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  SUBGOAL_THEN `k MOD 2 EXP 385 = k /\ (2 * k) DIV 2 EXP 385 = 0`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL [MATCH_MP_TAC MOD_LT; MATCH_MP_TAC DIV_LT] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[MOD_0] THEN INT_ARITH_TAC]);;

let BM_BOOTH_STEP = prove
 (`!k j. bm_booth_S k (j + 1) =
         bm_booth_S k j + bm_booth_d k j * &2 pow (7 * j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bm_booth_S; bm_booth_d] THEN
  REWRITE_TAC[ARITH_RULE `7 * (j + 1) = 7 * j + 7`; EXP_ADD; INT_POW_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; GSYM DIV_DIV] THEN
  SUBGOAL_THEN `k DIV 2 EXP (7 * j) = ((2 * k) DIV 2 EXP (7 * j)) DIV 2`
   SUBST1_TAC THENL
   [REWRITE_TAC[DIV_DIV] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [MULT_SYM] THEN
    SIMP_TAC[DIV_MULT2; ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `v = (2 * k) DIV 2 EXP (7 * j)` THEN
  SUBGOAL_THEN `(v DIV 2) MOD 2 EXP 7 = (v MOD 256) DIV 2 /\
                (v DIV 2 EXP 7) MOD 2 = (v MOD 256) DIV 128`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[DIV_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_POW] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let BM_BOOTH_D_BOUND = prove
 (`!k j. abs(bm_booth_d k j) <= &64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bm_booth_d] THEN
  ABBREV_TAC `v = (2 * k) DIV 2 EXP (7 * j)` THEN
  SUBGOAL_THEN `v MOD 2 = (v MOD 256) MOD 2` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `256 = 2 * 128`; MOD_MOD]; ALL_TAC] THEN
  SUBGOAL_THEN `v MOD 256 < 256` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`v MOD 256`,`u:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

let BM_BOOTH_S_BOUNDS = prove
 (`!k j. --(&2 pow (7 * j)) <= &2 * bm_booth_S k j /\
         &2 * bm_booth_S k j < &2 pow (7 * j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bm_booth_S; BM_BIT_LEMMA; INT_OF_NUM_POW] THEN
  ABBREV_TAC `P = 2 EXP (7 * j)` THEN
  SUBGOAL_THEN `~(P = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `k MOD P < P` MP_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  SPEC_TAC(`k MOD P`,`r:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BM_DIV2_COND] THEN
  COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[NOT_LE; GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE;
              GSYM INT_OF_NUM_MUL] THEN
  INT_ARITH_TAC);;

let BM_NO_DOUBLING_LOW = prove
 (`!k j. j <= 53 /\ ~(bm_booth_d k j = &0)
         ==> ~((bm_booth_S k j == bm_booth_d k j * &2 pow (7 * j))
               (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `j:num`] BM_BOOTH_S_BOUNDS) THEN
  MP_TAC(SPECL [`k:num`; `j:num`] BM_BOOTH_D_BOUND) THEN
  SUBGOAL_THEN `(&2:int) pow (7 * j) <= &2 pow 371` MP_TAC THENL
   [MATCH_MP_TAC INT_POW_MONO THEN
    CONJ_TAC THENL [INT_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < &2 pow (7 * j)` MP_TAC THENL
   [MATCH_MP_TAC INT_POW_LT THEN INT_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(bm_booth_d k j = &0)` THEN
  SPEC_TAC(`(&2:int) pow (7 * j)`,`P:int`) THEN
  SPEC_TAC(`bm_booth_d k j`,`D:int`) THEN
  SPEC_TAC(`bm_booth_S k j`,`S:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `abs(D * P) <= &64 * P /\ P <= abs(D * P:int)`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_ABS_MUL] THEN
    SUBGOAL_THEN `abs P:int = P` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INT_LE_RMUL THEN ASM_INT_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_LID] THEN
      MATCH_MP_TAC INT_LE_RMUL THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `S:int = D * P` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n_384:int` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[n_384] THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC]);;

let BM_NO_DOUBLING_TOP = prove
 (`!k. k < 2 EXP 384 /\ ~(bm_booth_d k 54 = &0)
       ==> ~((bm_booth_S k 54 == bm_booth_d k 54 * &2 pow (7 * 54))
             (mod &n_384))`,
  GEN_TAC THEN REWRITE_TAC[bm_booth_S; bm_booth_d] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  MP_TAC(SPECL [`k:num`; `2 EXP 378`] BM_DIV_SPLIT) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `k DIV 2 EXP 378 < 64 /\ k MOD 2 EXP 378 < 2 EXP 378`
  MP_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    UNDISCH_TAC `k < 2 EXP 384` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`k MOD 2 EXP 378`,`r:num`) THEN
  SPEC_TAC(`k DIV 2 EXP 378`,`q:num`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[BM_DIV2_COND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ADD_CLAUSES] THENL
   [SUBGOAL_THEN `(2 * q + 1) MOD 256 = 2 * q + 1 /\ (2 * q + 1) DIV 2 = q /\
                  (2 * q + 1) MOD 2 = 1 /\ (2 * q + 1) DIV 128 = 0`
     (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `1` THEN ARITH_TAC;
        MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q:num` THEN ARITH_TAC;
        MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC];
      ALL_TAC];
    SUBGOAL_THEN `(2 * q) MOD 256 = 2 * q /\ (2 * q) DIV 2 = q /\
                  (2 * q) MOD 2 = 0 /\ (2 * q) DIV 128 = 0`
     (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN ARITH_TAC;
        MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q:num` THEN ARITH_TAC;
        MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC];
      ALL_TAC]] THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LE; GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE;
                              GSYM INT_OF_NUM_MUL]) THEN
  REWRITE_TAC[n_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[int_congruent; NOT_EXISTS_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `m:int` THEN DISCH_TAC THENL
   [SUBGOAL_THEN `-- &2:int < m /\ m < &0` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `m:int = -- &1` SUBST_ALL_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&62:int < &q /\ &q < &63` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC];
    SUBGOAL_THEN `-- &1:int < m /\ m < &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `m:int = &0` SUBST_ALL_TAC THENL
     [ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]]);;

let BM_NO_DOUBLING = prove
 (`!k j. k < 2 EXP 384 /\ j < 55 /\ ~(bm_booth_d k j = &0)
         ==> ~((bm_booth_S k j == bm_booth_d k j * &2 pow (7 * j))
               (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `j <= 53` THENL
   [MATCH_MP_TAC BM_NO_DOUBLING_LOW THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `j = 54` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC BM_NO_DOUBLING_TOP THEN ASM_REWRITE_TAC[]]);;

let BM_NO_DOUBLING_GROUP = prove
 (`!k j. k < 2 EXP 384 /\ j < 55 /\ ~(bm_booth_d k j = &0)
         ==> ~(group_zpow p384_group G_384 (bm_booth_S k j) =
               group_zpow p384_group G_384 (bm_booth_d k j * &2 pow (7 * j)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[GROUP_ZPOW_EQ; GENERATOR_IN_GROUP_CARRIER_384;
           GROUP_ELEMENT_ORDER_G384] THEN
  MATCH_MP_TAC BM_NO_DOUBLING THEN ASM_REWRITE_TAC[]);;

(* The digit computation in the code (and/lsr/neg/eor/and/add/lsr) on the
   window n = v MOD 256: sign = n DIV 128, magnitude bf <= 64, and the signed
   value is the Booth digit. *)

let BM_DIGIT_WORD = prove
 (`!n. n < 256
       ==> val(word_ushr (word n:int64) 7) = n DIV 128 /\
           val(word_ushr (word_add (word_and (word_xor
                 (word_neg (word_ushr (word n:int64) 7)) (word n)) (word 255))
                 (word 1)) 1) <= 64 /\
           (if n DIV 128 = 1
            then --(&(val(word_ushr (word_add (word_and (word_xor
                 (word_neg (word_ushr (word n:int64) 7)) (word n)) (word 255))
                 (word 1)) 1)))
            else &(val(word_ushr (word_add (word_and (word_xor
                 (word_neg (word_ushr (word n:int64) 7)) (word n)) (word 255))
                 (word 1)) 1))):int =
           &(n DIV 2) + &(n MOD 2) - &128 * &(n DIV 128)`,
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC INT_REDUCE_CONV));;

(* ------------------------------------------------------------------------- *)
(* The constant-time row selection loop (pc + 0xe0 .. pc + 0x118).           *)
(* ------------------------------------------------------------------------- *)

let bm_sel_entry = new_definition
 `bm_sel_entry (tab:int64) e c s =
    read (memory :> bytes128 (word_add tab (word(96 * (e - 1) + 16 * c)))) s`;;

let bm_sel_inv = `\i s.
   read X0 s = word_add tab (word(96 * i)) /\
   read X3 s = word(64 - i) /\
   read Q23 s = word_duplicate (word i:int64) /\
   read Q24 s = word_duplicate (bf:int64) /\
   read Q25 s = word_duplicate (word 1:int64) /\
   read Q0 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 0 s) /\
   read Q1 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 1 s) /\
   read Q2 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 2 s) /\
   read Q3 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 3 s) /\
   read Q4 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 4 s) /\
   read Q5 s = (if MIN (val bf) i = 0 then word 0
                else bm_sel_entry tab (MIN (val bf) i) 5 s) /\
   (0 < i ==> (read ZF s <=> i = 64))`;;

let BM_DUP0 = prove
 (`word_duplicate (word 0:int64):int128 = word 0`, CONV_TAC WORD_BLAST);;

let BM_DUP_JOIN = prove
 (`!x:int64. (word_duplicate x:int128) = word_join x x`, CONV_TAC WORD_BLAST);;

let BM_SUBWORD_JOIN_HI = prove
 (`!x y:int64. word_subword (word_join x y:int128) (64,64):int64 = x`,
  CONV_TAC WORD_BLAST);;

let BM_SUBWORD_JOIN_LO = prove
 (`!x y:int64. word_subword (word_join x y:int128) (0,64):int64 = y`,
  CONV_TAC WORD_BLAST);;

let BM_BIT_MASK = prove
 (`!b (d:int128) (n:int128).
     word_or (word_and d
               (word_not (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))))
             (word_and n (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))) =
     if b then n else d`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_BLAST);;

(* Abbreviate the six 128-bit reads of entry i in state s0. *)

let BM_SEL_ABBREV_TAC prefix =
  MAP_EVERY (fun c ->
    let v = mk_var(prefix ^ string_of_int c, `:int128`) in
    let rhs =
      if c = 0 then
        `read (memory :> bytes128 (word_add tab (word (96 * i)):int64)) s0`
      else subst [mk_small_numeral(16 * c),`ofs:num`]
        `read (memory :> bytes128
                (word_add tab (word (96 * i + ofs)):int64)) s0` in
    ABBREV_TAC (mk_eq(v,rhs))) (0--5);;

let bm_sel_goal = `!pc tables tab bf.
     val bf <= 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_montjscalarmulbase_mc pc tables) /\
               read PC s = word(pc + 0xe0) /\
               read X0 s = tab /\ read X3 s = word 64 /\
               read Q23 s = word 0 /\
               read Q24 s = word_duplicate (bf:int64) /\
               read Q25 s = word_duplicate (word 1:int64) /\
               read Q0 s = word 0 /\ read Q1 s = word 0 /\ read Q2 s = word 0 /\
               read Q3 s = word 0 /\ read Q4 s = word 0 /\ read Q5 s = word 0)
          (\s. read PC s = word(pc + 0x118) /\
               read Q0 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 0 s) /\
               read Q1 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 1 s) /\
               read Q2 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 2 s) /\
               read Q3 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 3 s) /\
               read Q4 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 4 s) /\
               read Q5 s = (if val bf = 0 then word 0
                            else bm_sel_entry tab (val bf) 5 s))
          (MAYCHANGE [PC; X0; X3] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q16; Q17; Q18; Q19; Q20; Q21;
                      Q22; Q23] ,,
           MAYCHANGE [NF; ZF; CF; VF] ,, MAYCHANGE [events])`;;

(* Abbreviate the six 128-bit reads at word_add tab (word (base + 16 * c))
   in state s0 (the form used in the invariant). *)

let BM_SEL_OLD_ABBREV_TAC prefix base =
  MAP_EVERY (fun c ->
    let v = mk_var(prefix ^ string_of_int c, `:int128`) in
    let rhs = subst [base,`b:num`; mk_small_numeral c,`c:num`]
      `read (memory :> bytes128 (word_add tab (word (b + 16 * c)):int64)) s0` in
    ABBREV_TAC (mk_eq(v,rhs))) (0--5);;

let BM_MASK_TAC =
  REWRITE_TAC[BM_DUP_JOIN; BM_SUBWORD_JOIN_HI; BM_SUBWORD_JOIN_LO] THEN
  REWRITE_TAC[BM_BIT_MASK];;

let BM_SEL_CASE_TAC =
  ASM_CASES_TAC `i < val(bf:int64)` THENL
   [SUBGOAL_THEN `MIN (val(bf:int64)) (i + 1) = i + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN BM_MASK_TAC THEN ASM_REWRITE_TAC[WORD_UGT; GT];
    SUBGOAL_THEN `MIN (val(bf:int64)) (i + 1) = MIN (val bf) i` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN BM_MASK_TAC THEN ASM_REWRITE_TAC[WORD_UGT; GT]];;

let BM_SEL = time prove
 (bm_sel_goal,
  REPEAT STRIP_TAC THEN
  ENSURES_WHILE_UP_TAC `64` `pc + 0xe0` `pc + 0x114` bm_sel_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; LT_REFL;
                ARITH_RULE `MIN m 0 = 0`; BM_DUP0];

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[bm_sel_entry] THEN
    ENSURES_INIT_TAC "s0" THEN BM_SEL_ABBREV_TAC "t" THEN
    BM_SEL_OLD_ABBREV_TAC "m" `96 * (MIN (val(bf:int64)) i - 1)` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--13) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `word_sub (word (64 - i)) (word 1):int64 = word(64 - (i + 1))`
     SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `64 - (i + 1) = (64 - i) - 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 64 ==> 1 <= 64 - i`];
      REWRITE_TAC[]] THEN
    SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 64` THEN ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC WORD_RULE;
      REWRITE_TAC[BM_DUP_JOIN; BM_SUBWORD_JOIN_HI; BM_SUBWORD_JOIN_LO;
                  WORD_ADD];
      BM_SEL_CASE_TAC; BM_SEL_CASE_TAC; BM_SEL_CASE_TAC;
      BM_SEL_CASE_TAC; BM_SEL_CASE_TAC; BM_SEL_CASE_TAC;
      SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64;
               ARITH_RULE `64 - (i + 1) < 2 EXP 64`] THEN
      UNDISCH_TAC `i < 64` THEN ARITH_TAC];

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[bm_sel_entry] THEN
    SUBGOAL_THEN `~(i = 64)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    BM_SEL_OLD_ABBREV_TAC "m" `96 * (MIN (val(bf:int64)) i - 1)` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    REWRITE_TAC[bm_sel_entry] THEN
    SUBGOAL_THEN `MIN (val(bf:int64)) 64 = val bf` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    BM_SEL_OLD_ABBREV_TAC "m" `96 * (val(bf:int64) - 1)` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas for the main loop.                                       *)
(* ------------------------------------------------------------------------- *)

(* The scalar doubled into seven words by lsl/extr/lsr at the start.      *)

let BM_SHIFT_INIT = prove
 (`!x0 x1 x2 x3 x4 x5:int64.
     bignum_of_wordlist
      [word_shl x0 1;
       word_subword (word_join x1 x0:int128) (63,64);
       word_subword (word_join x2 x1:int128) (63,64);
       word_subword (word_join x3 x2:int128) (63,64);
       word_subword (word_join x4 x3:int128) (63,64);
       word_subword (word_join x5 x4:int128) (63,64);
       word_ushr x5 63] =
     2 * bignum_of_wordlist [x0; x1; x2; x3; x4; x5]`,
  REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST);;

(* The seven-word shift right by 7 (extr/lsr) at each iteration.          *)

let BM_SHIFT7 = prove
 (`!s0 s1 s2 s3 s4 s5 s6:int64.
     bignum_of_wordlist
      [word_subword (word_join s1 s0:int128) (7,64);
       word_subword (word_join s2 s1:int128) (7,64);
       word_subword (word_join s3 s2:int128) (7,64);
       word_subword (word_join s4 s3:int128) (7,64);
       word_subword (word_join s5 s4:int128) (7,64);
       word_subword (word_join s6 s5:int128) (7,64);
       word_ushr s6 7] =
     bignum_of_wordlist [s0; s1; s2; s3; s4; s5; s6] DIV 2 EXP 7`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `val(s0:int64) MOD 2 EXP 7` THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST);;

(* The low byte of the shifted scalar is the Booth window.                *)

let BM_WINDOW = prove
 (`!h0 h1 h2 h3 h4 h5 h6:int64.
     word_and h0 (word 255) =
     word(bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6] MOD 256)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 * x = 256 * (2 EXP 56 * x)`] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN CONV_TAC WORD_BLAST);;

(* Negation of an affine point in Montgomery form.                        *)

let REPRESENTS2_P384_NEG = prove
 (`!P x y. represents2_p384 P (x,y) /\ ~(y = 0)
           ==> represents2_p384 (group_inv p384_group P) (x,p_384 - y)`,
  REWRITE_TAC[represents2_p384; paired] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[P384_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

(* No table entry has y = 0 (there are no points of order 2).             *)

let BM_NOT_DIVIDES = prove
 (`!j b. 0 < b /\ b <= 64 ==> ~(n_384 divides 2 * 2 EXP (7 * j) * b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n_384 divides 2) /\ ~(n_384 divides b)` MP_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    REWRITE_TAC[n_384] THEN ASM_ARITH_TAC;
    SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; PRIME_N384] THEN
    CONV_TAC TAUT]);;

let BM_TABLE_Y_NONZERO = prove
 (`!m x y. ~(n_384 divides 2 * m) /\
           represents2_p384 (group_pow p384_group G_384 m) (x,y)
           ==> ~(y = 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_inv p384_group (group_pow p384_group G_384 m) =
    group_pow p384_group G_384 m`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o last o CONJUNCTS o
      GEN_REWRITE_RULE I [represents2_p384]) THEN
    ASM_REWRITE_TAC[paired; P384_GROUP; weierstrass_neg; option_INJ;
                    PAIR_EQ] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode; MULT_CLAUSES] THEN
    REWRITE_TAC[INT_REM_ZERO; INT_NEG_0];
    ALL_TAC] THEN
  SIMP_TAC[GSYM GROUP_NPOW; GSYM GROUP_ZPOW_NEG;
           GENERATOR_IN_GROUP_CARRIER_384] THEN
  SIMP_TAC[GROUP_ZPOW_EQ; GENERATOR_IN_GROUP_CARRIER_384;
           GROUP_ELEMENT_ORDER_G384] THEN
  REWRITE_TAC[num_divides; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INTEGER_RULE);;

(* Splitting a conditionally-zeroed 128-bit join into its halves.         *)

let BM_COND_JOIN = prove
 (`!b (h:int64) (l:int64).
     (if b then word 0 else word_join h l):int128 =
     word_join (if b then word 0 else h) (if b then word 0 else l)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_BLAST);;

(* The selected table entry, optionally negated, represents the signed     *)
(* multiple of the generator given by the digit.                         *)

let BM_ENTRY_SIGNED = prove
 (`!j b s x y.
     0 < b /\ b <= 64 /\
     represents2_p384 (group_pow p384_group G_384 (2 EXP (7 * j) * b)) (x,y)
     ==> represents2_p384
          (group_zpow p384_group G_384
            ((if s then --(&b) else &b) * &2 pow (7 * j)))
          (x,if s then p_384 - y else y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_zpow p384_group G_384 (&b * &2 pow (7 * j)) =
    group_pow p384_group G_384 (2 EXP (7 * j) * b)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM GROUP_NPOW] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_MUL_LNEG] THEN
  SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_384] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REPRESENTS2_P384_NEG THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BM_TABLE_Y_NONZERO THEN
  MAP_EVERY EXISTS_TAC
   [`2 EXP (7 * j) * b`; `x:num`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BM_NOT_DIVIDES THEN
  ASM_REWRITE_TAC[]);;

(* One accumulation step with a nonzero digit, via the mixed addition.    *)

let BM_ACC_STEP = prove
 (`!n j t1 t2 t3.
     n < 2 EXP 384 /\ j < 55 /\ ~(bm_booth_d n j = &0) /\
     represents_p384 (group_zpow p384_group G_384 (bm_booth_S n j)) t1 /\
     represents2_p384
      (group_zpow p384_group G_384 (bm_booth_d n j * &2 pow (7 * j))) t2 /\
     (!P1 P2. represents_p384 P1 t1 /\ represents2_p384 P2 t2 /\ ~(P1 = P2)
              ==> represents_p384 (group_mul p384_group P1 P2) t3)
     ==> represents_p384
          (group_zpow p384_group G_384 (bm_booth_S n (j + 1))) t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[BM_BOOTH_STEP] THEN
  SIMP_TAC[GROUP_ZPOW_ADD; GENERATOR_IN_GROUP_CARRIER_384] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BM_NO_DOUBLING_GROUP THEN ASM_REWRITE_TAC[]);;

(* A zero digit leaves the partial sum unchanged.                         *)

let BM_ACC_ZERO = prove
 (`!n j. bm_booth_d n j = &0 ==> bm_booth_S n (j + 1) = bm_booth_S n j`,
  SIMP_TAC[BM_BOOTH_STEP; INT_MUL_LZERO; INT_ADD_RID]);;

(* The zeroed accumulator represents the identity, i.e. 0 * G.            *)

let BM_INIT_ACC = prove
 (`!n. represents_p384 (group_zpow p384_group G_384 (bm_booth_S n 0)) (0,0,0)`,
  GEN_TAC THEN REWRITE_TAC[BM_BOOTH_S_0; GROUP_ZPOW_0] THEN
  REWRITE_TAC[represents_p384; P384_GROUP; tripled; montgomery_decode] THEN
  REWRITE_TAC[MULT_CLAUSES; INT_REM_ZERO; weierstrass_of_jacobian] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

(* After all 55 digits the partial sum is the scalar itself.              *)

let BM_FINAL_REP = prove
 (`!n t. n < 2 EXP 384 /\
         represents_p384 (group_zpow p384_group G_384 (bm_booth_S n 55)) t
         ==> represents_p384 (group_pow p384_group G_384 n) t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[BM_BOOTH_S_55] THEN REWRITE_TAC[GROUP_NPOW]);;

let BM_DUP1 = prove
 (`word_duplicate (word 1:int64):int128 = word 18446744073709551617`,
  REWRITE_TAC[BM_DUP_JOIN] THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The main loop invariant and tactics.                                      *)
(* ------------------------------------------------------------------------- *)

let bm_mc' = SPECL [`pc:num`; `tables:num`] p384_montjscalarmulbase_mc;;

let LOCAL_JMIXADD_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory]
       P384_MONTJMIXADD_SUBROUTINE_CORRECT) in
  ARM_SUBROUTINE_SIM_TAC
   (bm_mc',P384_MONTJSCALARMULBASE_EXEC,0x2c0,p384_montjmixadd_mc,th)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
   `read X2 s`;
   `read(memory :> bytes(read X2 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X2 s) (word 48),8 * 6)) s`;
   `pc + 0x2c0`; `read SP s`; `read X30 s`];;

let bm_main_inv = `\j s.
   read (memory :> bytes(word tables,337920)) s =
   num_of_bytelist p384_montjscalarmulbase_table_data /\
   read SP s = word_add stackpointer (word 352) /\
   read X19 s = word_add (word tables) (word(6144 * j)) /\
   read X20 s = word(55 - j) /\
   read X21 s = res /\
   bignum_of_wordlist [read X22 s; read X23 s; read X24 s; read X25 s;
                       read X26 s; read X27 s; read X28 s] =
   (2 * n) DIV 2 EXP (7 * j) /\
   represents_p384 (group_zpow p384_group G_384 (bm_booth_S n j))
    (read (memory :> bytes(word_add stackpointer (word 352),8 * 6)) s,
     read (memory :> bytes(word_add stackpointer (word 400),8 * 6)) s,
     read (memory :> bytes(word_add stackpointer (word 448),8 * 6)) s)`;;

let bm_main_flag = `\j s. read ZF s <=> j = 55`;;

(* Abbreviate the state-dependent parts of the invariant at state s0.    *)

let BM_ABBREV_INV_TAC =
  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),r)))
   [("h0",`read X22 s0`); ("h1",`read X23 s0`); ("h2",`read X24 s0`);
    ("h3",`read X25 s0`); ("h4",`read X26 s0`); ("h5",`read X27 s0`);
    ("h6",`read X28 s0`)] THEN
  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:num`),r)))
   [("XA",`read (memory :> bytes(word_add stackpointer (word 352),8 * 6)) s0`);
    ("YA",`read (memory :> bytes(word_add stackpointer (word 400),8 * 6)) s0`);
    ("ZA",
     `read (memory :> bytes(word_add stackpointer (word 448),8 * 6)) s0`)];;

(* The combined loop invariant in the form ENSURES_WHILE_PUP_TAC expects:
   the main invariant as the first conjunct, the ZF flag as the second. *)

let bm_main_pq =
  let jv = `j:num` and sv = `s:armstate` in
  let bod t =
    rhs(concl(BETA_CONV(mk_comb(rhs(concl(BETA_CONV(mk_comb(t,jv)))),sv)))) in
  list_mk_abs([jv;sv],mk_conj(bod bm_main_inv,bod bm_main_flag));;

(* Rewrite the assumptions satisfying p: first by the conversion cnv, then
   with rws and the other assumptions. The goal is left alone. *)

let BM_ASM_FIX_TAC (p:term->bool) cnv (rws:thm list) (asl,w) =
  let others = map snd (filter (fun (_,th) -> not(p(concl th))) asl) in
  let rule th = REWRITE_RULE (rws @ others) (CONV_RULE cnv th) in
  RULE_ASSUM_TAC (fun th -> if p(concl th) then rule th else th) (asl,w);;

let bm_is_read_of name sname tm =
  is_eq tm &&
  (match lhs tm with
     Comb(Comb(Const("read",_),Const(c,_)),Var(s,_)) -> c = name && s = sname
   | _ -> false);;

let bm_is_qread sname tm =
  is_eq tm &&
  (match lhs tm with
     Comb(Comb(Const("read",_),Const(c,_)),Var(s,_)) ->
       String.length c >= 2 && c.[0] = 'Q' && s = sname
   | _ -> false);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the main body (from after the register pushes and stack   *)
(* allocation to just before the stack deallocation).                       *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x6c)) /\
        ALL (nonoverlapping (stackpointer,736))
            [(word pc,0x4214); (word tables,337920); (res,144); (scalar,48)] /\
        nonoverlapping (res,144) (word pc,0x4214)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_mc pc tables) /\
                  read PC s = word(pc + 0x1c) /\
                  bytes_loaded s (word tables)
                    p384_montjscalarmulbase_table_data /\
                  read SP s = word_add stackpointer (word 352) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read PC s = word (pc + 0x2a0) /\
                  represents_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,736)])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; P384_BASEMUL_BYTES_LOADED_DATA] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  BIGNUM_TERMRANGE_TAC `6` `n:num` THEN

  (*** The main loop over the 55 rows of the table ***)

  ENSURES_WHILE_PUP_TAC `55` `pc + 0x78` `pc + 0x254` bm_main_pq THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization: the doubled scalar and the zero accumulator ***)

    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 6)) s0` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--22) THEN
    FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (23--23) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; BM_SHIFT_INIT; EXP; DIV_1] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[BM_INIT_ACC];

    (*** The loop body ***)

    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ABBREV_TAC `w = ((2 * n) DIV 2 EXP (7 * j)) MOD 256` THEN
    SUBGOAL_THEN `w < 256` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `bf:int64 = word_ushr (word_add (word_and (word_xor
                   (word_neg (word_ushr (word w:int64) 7)) (word w)) (word 255))
                   (word 1)) 1` THEN
    MP_TAC(SPEC `w:num` BM_DIGIT_WORD) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `bm_booth_d n j =
                  if w DIV 128 = 1 then --(&(val(bf:int64))) else &(val bf)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[bm_booth_d] THEN
      SUBGOAL_THEN `((2 * n) DIV 2 EXP (7 * j)) MOD 2 = w MOD 2`
      SUBST1_TAC THENL
       [EXPAND_TAC "w" THEN REWRITE_TAC[ARITH_RULE `256 = 2 * 128`] THEN
        SIMP_TAC[MOD_MOD; ARITH_EQ; MULT_EQ_0];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN BM_ABBREV_INV_TAC THEN
    SUBGOAL_THEN `word_and h0 (word 255):int64 = word w` ASSUME_TAC THENL
     [MP_TAC(SPECL [`h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`;
                    `h4:int64`; `h5:int64`; `h6:int64`] BM_WINDOW) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN

    (*** The table entry for this digit, from the table lemma ***)

    FIRST_ASSUM(MP_TAC o MATCH_MP P384_BASEMUL_TABLE_LEMMA) THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `val(bf:int64) - 1`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `val(bf:int64) <= 64` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    ABBREV_TAC `ent:int64 =
      word_add (word tables) (word (6144 * j + 96 * (val(bf:int64) - 1)))` THEN
    SUBGOAL_THEN
     `word_add (word tables)
        (word (6144 * j + 96 * (val(bf:int64) - 1) + 48)):int64 =
      word_add ent (word 48)`
    SUBST1_TAC THENL [EXPAND_TAC "ent" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    DISCH_TAC THEN
    BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes(ent,8 * 6)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "y_"
     `read (memory :> bytes(word_add ent (word 48),8 * 6)) s0` THEN
    FIRST_X_ASSUM(K ALL_TAC o
      check (fun th -> is_eq(concl th) && is_cond(lhs(concl th)))) THEN

    (*** The digit computation and setup for the selection ***)

    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--1) THEN
    BM_ASM_FIX_TAC (bm_is_read_of "X0" "s1") ALL_CONV
      [ASSUME `word_and h0 (word 255):int64 = word w`] THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (2--26) THEN
    BM_ASM_FIX_TAC (bm_is_read_of "X29" "s26")
      (REWRITE_CONV[WORD_SUB_LZERO]) [] THEN
    BM_ASM_FIX_TAC (bm_is_read_of "Q24" "s26")
      (REWRITE_CONV[WORD_SUB_LZERO]) [GSYM BM_DUP_JOIN] THEN
    BM_ASM_FIX_TAC (bm_is_read_of "Q25" "s26") ALL_CONV [GSYM BM_DUP1] THEN

    (*** The constant-time selection loop as a single step ***)

    MP_TAC(MP (SPECL [`pc:num`; `tables:num`;
                      `word_add (word tables) (word (6144 * j)):int64`;
                      `bf:int64`] BM_SEL)
              (ASSUME `val(bf:int64) <= 64`)) THEN
    ARM_BIGSTEP_TAC P384_MONTJSCALARMULBASE_EXEC "s27" THEN

    (*** The selected entry in terms of the table words ***)

    SUBGOAL_THEN
     `!c. word_add (word_add (word tables) (word (6144 * j)))
                   (word (96 * (val(bf:int64) - 1) + 16 * c)):int64 =
          word_add ent (word (16 * c))`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "ent" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    BM_ASM_FIX_TAC (bm_is_qread "s27") (REWRITE_CONV[bm_sel_entry]) [] THEN
    BM_ASM_FIX_TAC (bm_is_qread "s27")
     (ONCE_DEPTH_CONV NUM_MULT_CONV THENC
      REWRITE_CONV[WORD_ADD_0; el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)]
      THENC ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) [] THEN
    BM_ASM_FIX_TAC (bm_is_qread "s27") (REWRITE_CONV[BM_COND_JOIN]) [] THEN
    MAP_EVERY (fun (v,x) ->
      ABBREV_TAC (mk_eq(mk_var(v,`:int64`),
        mk_cond(`val(bf:int64) = 0`,`word 0:int64`,mk_var(x,`:int64`)))))
     [("t0","x_0"); ("t1","x_1"); ("t2","x_2"); ("t3","x_3"); ("t4","x_4");
      ("t5","x_5"); ("t6","y_0"); ("t7","y_1"); ("t8","y_2"); ("t9","y_3");
      ("t10","y_4"); ("t11","y_5")] THEN

    (*** Store the entry and optionally negate its y coordinate ***)

    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (28--30) THEN
    MEMORY_SPLIT_TAC 1 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[BM_SUBWORD_JOIN_LO; BM_SUBWORD_JOIN_HI]) THEN
    ARM_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_EXEC
      [35;37;39;41;42;43] (31--56) THEN
    MAP_EVERY ABBREV_TAC
     [`Xt = read (memory :> bytes(word_add stackpointer (word 640),8 * 6)) s56`;
      `Yt = read (memory :> bytes(word_add stackpointer (word 688),8 * 6)) s56`
     ] THEN
    SUBGOAL_THEN `~(w DIV 128 = 0) <=> w DIV 128 = 1` ASSUME_TAC THENL
     [SUBGOAL_THEN `w DIV 128 < 2` MP_TAC THENL
       [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(val(bf:int64) = 0)
      ==> represents2_p384
           (group_zpow p384_group G_384 (bm_booth_d n j * &2 pow (7 * j)))
           (Xt,Yt)`
    ASSUME_TAC THENL
     [DISCH_THEN(fun th ->
        RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
      MAP_EVERY EXPAND_TAC ["Xt"; "Yt"] THEN
      CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[WORD_SUB_0] THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o
        check (can (term_match [] `represents2_p384 P (x,y)`) o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `val(bf:int64) - 1 + 1 = val bf` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [represents2_p384]) THEN
      MP_TAC(SPECL [`j:num`; `val(bf:int64)`; `w DIV 128 = 1`;
                    `bignum_of_wordlist [t0;t1;t2;t3;t4;t5]`;
                    `bignum_of_wordlist [t6;t7;t8;t9;t10;t11]`]
                   BM_ENTRY_SIGNED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CONG_IMP_EQ THEN
      EXISTS_TAC `2 EXP 384` THEN
      CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
      REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
      REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
      REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
      REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
      ALL_TAC] THEN

    (*** The mixed addition of the entry to the accumulator ***)

    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (57--57) THEN
    LOCAL_JMIXADD_TAC 58 THEN

    (*** Keep the old accumulator if the digit was zero ***)

    BIGNUM_LDIGITIZE_TAC "xa_"
     `read (memory :> bytes(word_add stackpointer (word 352),8 * 6)) s58` THEN
    BIGNUM_LDIGITIZE_TAC "ya_"
     `read (memory :> bytes(word_add stackpointer (word 400),8 * 6)) s58` THEN
    BIGNUM_LDIGITIZE_TAC "za_"
     `read (memory :> bytes(word_add stackpointer (word 448),8 * 6)) s58` THEN
    BIGNUM_LDIGITIZE_TAC "xb_"
     `read (memory :> bytes(word_add stackpointer (word 496),8 * 6)) s58` THEN
    BIGNUM_LDIGITIZE_TAC "yb_"
     `read (memory :> bytes(word_add stackpointer (word 544),8 * 6)) s58` THEN
    BIGNUM_LDIGITIZE_TAC "zb_"
     `read (memory :> bytes(word_add stackpointer (word 592),8 * 6)) s58` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (59--107) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `n < 2 EXP 384` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `384 = 64 * 6`]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC WORD_RULE;

      REWRITE_TAC[ARITH_RULE `55 - (j + 1) = (55 - j) - 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `j < 55 ==> 1 <= 55 - j`];

      REWRITE_TAC[BM_SHIFT7; ARITH_RULE `7 * (j + 1) = 7 * j + 7`; EXP_ADD;
                  GSYM DIV_DIV] THEN
      ASM_REWRITE_TAC[];

      CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
      ASM_REWRITE_TAC[WORD_SUB_0] THEN
      ASM_CASES_TAC `val(bf:int64) = 0` THEN ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `bm_booth_d n j = &0`
         (fun th -> REWRITE_TAC[MATCH_MP BM_ACC_ZERO th]) THENL
         [ASM_REWRITE_TAC[INT_NEG_0; COND_ID]; ASM_REWRITE_TAC[]];
        SUBGOAL_THEN `~(bm_booth_d n j = &0)` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
          ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ];
          ALL_TAC] THEN
        MATCH_MP_TAC BM_ACC_STEP THEN
        MAP_EVERY EXISTS_TAC [`(XA,YA,ZA):num#num#num`; `(Xt,Yt):num#num`] THEN
        ASM_SIMP_TAC[]];

      SUBGOAL_THEN `word_sub (word (55 - j)) (word 1):int64 = word (55 - j - 1)`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
        ASM_SIMP_TAC[ARITH_RULE `j < 55 ==> 1 <= 55 - j`];
        ALL_TAC] THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      SUBGOAL_THEN `55 - j - 1 < 2 EXP 64`
       (fun th -> SIMP_TAC[MOD_LT; th]) THENL
       [CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ASM_ARITH_TAC]];

    (*** The loop back-edge ***)

    X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN BM_ABBREV_INV_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** Copying the final accumulator to the output ***)

    SUBGOAL_THEN `n < 2 EXP 384` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `384 = 64 * 6`]; ALL_TAC] THEN
    REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "a_"
     `read (memory :> bytes(word_add stackpointer (word 352),8 * 6)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "b_"
     `read (memory :> bytes(word_add stackpointer (word 400),8 * 6)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "c_"
     `read (memory :> bytes(word_add stackpointer (word 448),8 * 6)) s0` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--19) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BM_FINAL_REP THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_triple_from_memory] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x6c)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 832),832))
            [(word pc,0x4214); (word tables,337920); (res,144); (scalar,48)] /\
        nonoverlapping (res,144) (word pc,0x4214)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p384_montjscalarmulbase_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read PC s = returnaddress /\
                  represents_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(word_sub stackpointer (word 832),832)])`,
  REWRITE_TAC[P384_BASEMUL_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_BASEMUL_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_EXEC]
      P384_MONTJSCALARMULBASE_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 832);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let LOCAL_JMIXADD_SAFETY_TAC (assump_name:string) (n:int) =
  REMOVE_THEN assump_name (fun safety_th ->
    let th =
      CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
        (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory]
        safety_th) in
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
        (bm_mc',P384_MONTJSCALARMULBASE_EXEC,
          0x2c0,p384_montjmixadd_mc,th)
        [`e:(uarch_event)list`; `read X0 s`; `read X1 s`; `read X2 s`;
         `pc + 0x2c0`; `read SP s`; `read X30 s`] n THENL [
      EXISTS_E2_TAC(ref
        [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`;
         `stackpointer:int64`;
         (* inside the loop... *)
         `i:num`;
         `f_ev_bpost:int64->int64->num->num->int64->num->(uarch_event)list`;
         `f_ev_sel:int64->int64->num->num->int64->num->num->
                   (uarch_event)list`]);

      LABEL_TAC assump_name safety_th
    ]);;

let BM_APPEND_REASSOC = prove
 (`!a b l p:(A)list.
    APPEND (APPEND (APPEND a b) l) p = APPEND (APPEND a b) (APPEND l p)`,
  REWRITE_TAC[APPEND_ASSOC]);;

(* The PC after the conditional branch closing a loop counted down in a
   register from k (= 55 or 64): back to the start unless i + 1 = k. *)

let BM_LOOP_PC_TAC k =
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

let BM_COUNTER_TAC =
  IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];;

let full_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`337920`]
    ~keep_maychanges:true
    (assoc "p384_montjscalarmulbase" subroutine_signatures)
    P384_MONTJSCALARMULBASE_CORRECT
    P384_MONTJSCALARMULBASE_EXEC;;

let P384_MONTJSCALARMULBASE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word (pc + 108)) /\
           ALL (nonoverlapping (stackpointer,736))
           [word pc,16916; word tables,337920; res,144; scalar,48] /\
           nonoverlapping (res,144) (word pc,16916)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_mc pc tables) /\
                    read PC s = word (pc + 28) /\
                    bytes_loaded s (word tables)
                    p384_montjscalarmulbase_table_data /\
                    read SP s = word_add stackpointer (word 352) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 672) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                         [scalar,48; res,144; stackpointer,736;
                          word tables,337920]
                         [res,144; stackpointer,736]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30] ,,
                MAYCHANGE
                [memory :> bytes (res,144);
                 memory :> bytes (stackpointer,736)])`,
  ASSERT_CONCL_TAC full_spec THEN

  (* Prepare the safety theorem of the subroutine, to keep the introduction
     of metavariables in the right order. *)

  ASSUME_CALLEE_SAFETY_TAILED_TAC P384_MONTJMIXADD_SUBROUTINE_SAFE
      "H_JMIXADD_SAFE" THEN

  (*** The events: an outer loop over the 55 rows, with the 64-entry
   *** selection loop nested inside each iteration
   ***)

  CONCRETIZE_F_EVENTS_TAC
    `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_post scalar res tables pc stackpointer)
        (APPEND
          (ENUMERATEL 55 (\i.
            APPEND (f_ev_bpost scalar res tables pc stackpointer i)
              (APPEND
                (ENUMERATEL 64 (\j.
                   f_ev_sel scalar res tables pc stackpointer i j))
                (f_ev_bpre scalar res tables pc stackpointer i))))
          (f_ev_pre scalar res tables pc stackpointer))
      :(uarch_event)list` THEN

  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL;
              SOME_FLAGS; fst P384_MONTJSCALARMULBASE_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; P384_BASEMUL_BYTES_LOADED_DATA] THEN

  (*** The outer loop over the rows ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `55` `pc + 0x78` `pc + 0x258`
   `\i s. read SP s = word_add stackpointer (word 352) /\
          read X19 s = word_add (word tables) (word(6144 * i)) /\
          read X20 s = word(55 - i) /\
          read X21 s = res` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--22) THEN
    FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (23--23) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body is done below ***)

    ALL_TAC;

    (*** The final copy of the accumulator to the output ***)

    REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--18) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC] THEN

  (*** The body of the outer loop, with the selection loop inside ***)

  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[ENUMERATEL_ADD1] THEN ONCE_REWRITE_TAC[BM_APPEND_REASSOC] THEN

  ENSURES_EVENTS_WHILE_UP2_TAC `64` `pc + 0xe0` `pc + 0x118`
   `\j s. read SP s = word_add stackpointer (word 352) /\
          read X19 s = word_add (word tables) (word(6144 * i)) /\
          read X20 s = word(55 - i) /\
          read X21 s = res /\
          read X0 s = word_add (word tables) (word(6144 * i + 96 * j)) /\
          read X3 s = word(64 - j)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** The digit computation and the setup of the selection ***)

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--26) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** One step of the selection loop: every entry is loaded ***)

    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--14) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [BM_LOOP_PC_TAC `64` `j:num`; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL [BM_COUNTER_TAC; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The negation, the mixed addition and the multiplexing ***)

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (1--30) THEN
    LOCAL_JMIXADD_SAFETY_TAC "H_JMIXADD_SAFE" 31 THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULBASE_EXEC (32--81) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [BM_LOOP_PC_TAC `55` `i:num`; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL [BM_COUNTER_TAC; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

let full_subr_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`337920`]
    ~keep_maychanges:true
    (assoc "p384_montjscalarmulbase" subroutine_signatures)
    P384_MONTJSCALARMULBASE_SUBROUTINE_CORRECT
    P384_MONTJSCALARMULBASE_EXEC;;

let P384_MONTJSCALARMULBASE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word (pc + 108)) /\
           ALL (nonoverlapping (word_sub stackpointer (word 832),832))
           [word pc,16916; word tables,337920; res,144; scalar,48] /\
           nonoverlapping (res,144) (word pc,16916)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_mc pc tables) /\
                    read PC s = word pc /\
                    bytes_loaded s (word tables)
                    p384_montjscalarmulbase_table_data /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events scalar res tables pc
                         (word_sub stackpointer (word 832))
                         returnaddress /\
                         memaccess_inbounds e2
                         [scalar,48; res,144;
                          word_sub stackpointer (word 832),832;
                          word tables,337920]
                         [res,144; word_sub stackpointer (word 832),832]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (res,144);
                 memory :> bytes (word_sub stackpointer (word 832),832)])`,
  ASSERT_CONCL_TAC full_subr_spec THEN
  REWRITE_TAC[P384_BASEMUL_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_BASEMUL_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_EXEC]
    P384_MONTJSCALARMULBASE_SAFE)
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 832 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
