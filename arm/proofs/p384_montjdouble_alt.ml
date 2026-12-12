(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Point doubling in Montgomery-Jacobian coordinates for NIST P-384 curve.   *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/bignum_montsqr_p384_alt.ml";;
needs "arm/proofs/bignum_montmul_p384_alt.ml";;

(**** print_literal_from_elf "arm/p384/p384_montjdouble_alt.o";;
 ****)

let p384_montjdouble_alt_mc = define_assert_from_elf
  "p384_montjdouble_alt_mc" "arm/p384/p384_montjdouble_alt.o"
[
  0xd106c3ff;       (* arm_SUB SP SP (rvalue (word 432)) *)
  0xa91553f3;       (* arm_STP X19 X20 SP (Immediate_Offset (iword (&336))) *)
  0xa9165bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&352))) *)
  0xa91763f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&368))) *)
  0xa9186bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&384))) *)
  0xa91973fb;       (* arm_STP X27 X28 SP (Immediate_Offset (iword (&400))) *)
  0xa91a7bfd;       (* arm_STP X29 X30 SP (Immediate_Offset (iword (&416))) *)
  0xaa0003fd;       (* arm_MOV X29 X0 *)
  0xaa0103fe;       (* arm_MOV X30 X1 *)
  0xa94613c3;       (* arm_LDP X3 X4 X30 (Immediate_Offset (iword (&96))) *)
  0xa9471bc5;       (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&112))) *)
  0xa9481fc1;       (* arm_LDP X1 X7 X30 (Immediate_Offset (iword (&128))) *)
  0xb2407fe8;       (* arm_MOV X8 (rvalue (word 4294967295)) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0x9b047c6a;       (* arm_MUL X10 X3 X4 *)
  0x9b037c6b;       (* arm_MUL X11 X3 X3 *)
  0x9bc47c6c;       (* arm_UMULH X12 X3 X4 *)
  0x9bc37c6d;       (* arm_UMULH X13 X3 X3 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x9bc57c6f;       (* arm_UMULH X15 X3 X5 *)
  0xd3607d70;       (* arm_LSL X16 X11 32 *)
  0xab0c01cc;       (* arm_ADDS X12 X14 X12 *)
  0x9b067c6e;       (* arm_MUL X14 X3 X6 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9b017c6f;       (* arm_MUL X15 X3 X1 *)
  0x9bc67c71;       (* arm_UMULH X17 X3 X6 *)
  0xba1101ef;       (* arm_ADCS X15 X15 X17 *)
  0x9b077c71;       (* arm_MUL X17 X3 X7 *)
  0x9bc17c73;       (* arm_UMULH X19 X3 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9bc77c63;       (* arm_UMULH X3 X3 X7 *)
  0x9a1f0063;       (* arm_ADC X3 X3 XZR *)
  0x9b057c93;       (* arm_MUL X19 X4 X5 *)
  0xab1301ce;       (* arm_ADDS X14 X14 X19 *)
  0x9b067c93;       (* arm_MUL X19 X4 X6 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0x9b017c93;       (* arm_MUL X19 X4 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9b077c93;       (* arm_MUL X19 X4 X7 *)
  0xba130063;       (* arm_ADCS X3 X3 X19 *)
  0x9a1f03f3;       (* arm_ADC X19 XZR XZR *)
  0x9bc57c94;       (* arm_UMULH X20 X4 X5 *)
  0xab1401ef;       (* arm_ADDS X15 X15 X20 *)
  0x9bc67c94;       (* arm_UMULH X20 X4 X6 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9bc17c94;       (* arm_UMULH X20 X4 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9bc77c94;       (* arm_UMULH X20 X4 X7 *)
  0x9a140273;       (* arm_ADC X19 X19 X20 *)
  0x9b067cb4;       (* arm_MUL X20 X5 X6 *)
  0xab140231;       (* arm_ADDS X17 X17 X20 *)
  0x9b017cb4;       (* arm_MUL X20 X5 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9b077cb4;       (* arm_MUL X20 X5 X7 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc67cb5;       (* arm_UMULH X21 X5 X6 *)
  0xab150063;       (* arm_ADDS X3 X3 X21 *)
  0x9bc17cb5;       (* arm_UMULH X21 X5 X1 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9bc77cb5;       (* arm_UMULH X21 X5 X7 *)
  0x9a150294;       (* arm_ADC X20 X20 X21 *)
  0x9b017cd5;       (* arm_MUL X21 X6 X1 *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0x9b077cd5;       (* arm_MUL X21 X6 X7 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0x9bc17cd6;       (* arm_UMULH X22 X6 X1 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9bc77cd6;       (* arm_UMULH X22 X6 X7 *)
  0x9a1602b5;       (* arm_ADC X21 X21 X22 *)
  0x9b077c36;       (* arm_MUL X22 X1 X7 *)
  0xab1602b5;       (* arm_ADDS X21 X21 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0a014a;       (* arm_ADDS X10 X10 X10 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0xba0e01ce;       (* arm_ADCS X14 X14 X14 *)
  0xba0f01ef;       (* arm_ADCS X15 X15 X15 *)
  0xba110231;       (* arm_ADCS X17 X17 X17 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0xba130273;       (* arm_ADCS X19 X19 X19 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0xba1502b5;       (* arm_ADCS X21 X21 X21 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0x8b1702d6;       (* arm_ADD X22 X22 X23 *)
  0xba1602d6;       (* arm_ADCS X22 X22 X22 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9b047c98;       (* arm_MUL X24 X4 X4 *)
  0xab10016b;       (* arm_ADDS X11 X11 X16 *)
  0xd360fd79;       (* arm_LSR X25 X11 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xab0d014a;       (* arm_ADDS X10 X10 X13 *)
  0xba18018c;       (* arm_ADCS X12 X12 X24 *)
  0xba0401c4;       (* arm_ADCS X4 X14 X4 *)
  0x9b057cad;       (* arm_MUL X13 X5 X5 *)
  0xba0d01ed;       (* arm_ADCS X13 X15 X13 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0xba050225;       (* arm_ADCS X5 X17 X5 *)
  0x9b067cce;       (* arm_MUL X14 X6 X6 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xba060266;       (* arm_ADCS X6 X19 X6 *)
  0x9b017c2e;       (* arm_MUL X14 X1 X1 *)
  0xba0e028e;       (* arm_ADCS X14 X20 X14 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xba0102a1;       (* arm_ADCS X1 X21 X1 *)
  0x9b077cef;       (* arm_MUL X15 X7 X7 *)
  0xba0f02cf;       (* arm_ADCS X15 X22 X15 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x9a0702e7;       (* arm_ADC X7 X23 X7 *)
  0xcb100151;       (* arm_SUB X17 X10 X16 *)
  0x8b1a0231;       (* arm_ADD X17 X17 X26 *)
  0xeb1a0210;       (* arm_SUBS X16 X16 X26 *)
  0xda1f0333;       (* arm_SBC X19 X25 XZR *)
  0xd3607e34;       (* arm_LSL X20 X17 32 *)
  0xab0b0273;       (* arm_ADDS X19 X19 X11 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0xeb10015f;       (* arm_CMP X10 X16 *)
  0xfa13018a;       (* arm_SBCS X10 X12 X19 *)
  0xfa150084;       (* arm_SBCS X4 X4 X21 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab140230;       (* arm_ADDS X16 X17 X20 *)
  0xd360fe11;       (* arm_LSR X17 X16 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140155;       (* arm_SUB X21 X10 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab100231;       (* arm_ADDS X17 X17 X16 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13015f;       (* arm_CMP X10 X19 *)
  0xfa110084;       (* arm_SBCS X4 X4 X17 *)
  0xfa0c01aa;       (* arm_SBCS X10 X13 X12 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab1402ad;       (* arm_ADDS X13 X21 X20 *)
  0xd360fdb1;       (* arm_LSR X17 X13 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0d0231;       (* arm_ADDS X17 X17 X13 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110144;       (* arm_SBCS X4 X10 X17 *)
  0xfa0c00a5;       (* arm_SBCS X5 X5 X12 *)
  0x9a9f27ea;       (* arm_CSET X10 Condition_CC *)
  0xab1402ac;       (* arm_ADDS X12 X21 X20 *)
  0xd360fd91;       (* arm_LSR X17 X12 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0c0231;       (* arm_ADDS X17 X17 X12 *)
  0x9a1f014a;       (* arm_ADC X10 X10 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa1100a4;       (* arm_SBCS X4 X5 X17 *)
  0xfa0a0063;       (* arm_SBCS X3 X3 X10 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402aa;       (* arm_ADDS X10 X21 X20 *)
  0xd360fd51;       (* arm_LSR X17 X10 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0a0231;       (* arm_ADDS X17 X17 X10 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110063;       (* arm_SBCS X3 X3 X17 *)
  0xfa0500c4;       (* arm_SBCS X4 X6 X5 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402a6;       (* arm_ADDS X6 X21 X20 *)
  0xd360fcd1;       (* arm_LSR X17 X6 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140075;       (* arm_SUB X21 X3 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xab060231;       (* arm_ADDS X17 X17 X6 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13007f;       (* arm_CMP X3 X19 *)
  0xfa110083;       (* arm_SBCS X3 X4 X17 *)
  0xfa0501c4;       (* arm_SBCS X4 X14 X5 *)
  0xfa1f0021;       (* arm_SBCS X1 X1 XZR *)
  0xfa1f01e5;       (* arm_SBCS X5 X15 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f03ee;       (* arm_NGC X14 XZR *)
  0xab0b02ab;       (* arm_ADDS X11 X21 X11 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba0d0084;       (* arm_ADCS X4 X4 X13 *)
  0xba0c0021;       (* arm_ADCS X1 X1 X12 *)
  0xba0a00a5;       (* arm_ADCS X5 X5 X10 *)
  0xba0600e6;       (* arm_ADCS X6 X7 X6 *)
  0x9a1f01c7;       (* arm_ADC X7 X14 XZR *)
  0xeb08016a;       (* arm_SUBS X10 X11 X8 *)
  0xba080068;       (* arm_ADCS X8 X3 X8 *)
  0xba090089;       (* arm_ADCS X9 X4 X9 *)
  0xba1f002c;       (* arm_ADCS X12 X1 XZR *)
  0xba1f00ad;       (* arm_ADCS X13 X5 XZR *)
  0xba1f00ce;       (* arm_ADCS X14 X6 XZR *)
  0xfa1f00ff;       (* arm_SBCS XZR X7 XZR *)
  0x9a8a3167;       (* arm_CSEL X7 X11 X10 Condition_CC *)
  0x9a883063;       (* arm_CSEL X3 X3 X8 Condition_CC *)
  0x9a893084;       (* arm_CSEL X4 X4 X9 Condition_CC *)
  0x9a8c3021;       (* arm_CSEL X1 X1 X12 Condition_CC *)
  0x9a8d30a5;       (* arm_CSEL X5 X5 X13 Condition_CC *)
  0x9a8e30c6;       (* arm_CSEL X6 X6 X14 Condition_CC *)
  0xa9000fe7;       (* arm_STP X7 X3 SP (Immediate_Offset (iword (&0))) *)
  0xa90107e4;       (* arm_STP X4 X1 SP (Immediate_Offset (iword (&16))) *)
  0xa9021be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  0xa9431bc5;       (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&48))) *)
  0xa9460fc4;       (* arm_LDP X4 X3 X30 (Immediate_Offset (iword (&96))) *)
  0xab0400a5;       (* arm_ADDS X5 X5 X4 *)
  0xba0300c6;       (* arm_ADCS X6 X6 X3 *)
  0xa94423c7;       (* arm_LDP X7 X8 X30 (Immediate_Offset (iword (&64))) *)
  0xa9470fc4;       (* arm_LDP X4 X3 X30 (Immediate_Offset (iword (&112))) *)
  0xba0400e7;       (* arm_ADCS X7 X7 X4 *)
  0xba030108;       (* arm_ADCS X8 X8 X3 *)
  0xa9452bc9;       (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&80))) *)
  0xa9480fc4;       (* arm_LDP X4 X3 X30 (Immediate_Offset (iword (&128))) *)
  0xba040129;       (* arm_ADCS X9 X9 X4 *)
  0xba03014a;       (* arm_ADCS X10 X10 X3 *)
  0x9a1f03e3;       (* arm_ADC X3 XZR XZR *)
  0xb2407fe4;       (* arm_MOV X4 (rvalue (word 4294967295)) *)
  0xeb0400bf;       (* arm_CMP X5 X4 *)
  0xb2607fe4;       (* arm_MOV X4 (rvalue (word 18446744069414584320)) *)
  0xfa0400df;       (* arm_SBCS XZR X6 X4 *)
  0x92800024;       (* arm_MOVN X4 (word 1) 0 *)
  0xfa0400ff;       (* arm_SBCS XZR X7 X4 *)
  0xba1f011f;       (* arm_ADCS XZR X8 XZR *)
  0xba1f013f;       (* arm_ADCS XZR X9 XZR *)
  0xba1f015f;       (* arm_ADCS XZR X10 XZR *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xda9f03e3;       (* arm_CSETM X3 Condition_NE *)
  0xb2407fe4;       (* arm_MOV X4 (rvalue (word 4294967295)) *)
  0x8a030084;       (* arm_AND X4 X4 X3 *)
  0xeb0400a5;       (* arm_SUBS X5 X5 X4 *)
  0xca030084;       (* arm_EOR X4 X4 X3 *)
  0xfa0400c6;       (* arm_SBCS X6 X6 X4 *)
  0x92800024;       (* arm_MOVN X4 (word 1) 0 *)
  0x8a030084;       (* arm_AND X4 X4 X3 *)
  0xfa0400e7;       (* arm_SBCS X7 X7 X4 *)
  0xfa030108;       (* arm_SBCS X8 X8 X3 *)
  0xfa030129;       (* arm_SBCS X9 X9 X3 *)
  0xda03014a;       (* arm_SBC X10 X10 X3 *)
  0xa9031be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  0xa90423e7;       (* arm_STP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  0xa9052be9;       (* arm_STP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  0xa9401bc5;       (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&0))) *)
  0xa9400fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  0xab0400a5;       (* arm_ADDS X5 X5 X4 *)
  0xba0300c6;       (* arm_ADCS X6 X6 X3 *)
  0xa94123c7;       (* arm_LDP X7 X8 X30 (Immediate_Offset (iword (&16))) *)
  0xa9410fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  0xba0400e7;       (* arm_ADCS X7 X7 X4 *)
  0xba030108;       (* arm_ADCS X8 X8 X3 *)
  0xa9422bc9;       (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&32))) *)
  0xa9420fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  0xba040129;       (* arm_ADCS X9 X9 X4 *)
  0xba03014a;       (* arm_ADCS X10 X10 X3 *)
  0xda9f33e3;       (* arm_CSETM X3 Condition_CS *)
  0xb2407fe4;       (* arm_MOV X4 (rvalue (word 4294967295)) *)
  0x8a030084;       (* arm_AND X4 X4 X3 *)
  0xeb0400a5;       (* arm_SUBS X5 X5 X4 *)
  0xca030084;       (* arm_EOR X4 X4 X3 *)
  0xfa0400c6;       (* arm_SBCS X6 X6 X4 *)
  0x92800024;       (* arm_MOVN X4 (word 1) 0 *)
  0x8a030084;       (* arm_AND X4 X4 X3 *)
  0xfa0400e7;       (* arm_SBCS X7 X7 X4 *)
  0xfa030108;       (* arm_SBCS X8 X8 X3 *)
  0xfa030129;       (* arm_SBCS X9 X9 X3 *)
  0xda03014a;       (* arm_SBC X10 X10 X3 *)
  0xa9061be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  0xa90723e7;       (* arm_STP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  0xa9082be9;       (* arm_STP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  0xa9401bc5;       (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&0))) *)
  0xa9400fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  0xeb0400a5;       (* arm_SUBS X5 X5 X4 *)
  0xfa0300c6;       (* arm_SBCS X6 X6 X3 *)
  0xa94123c7;       (* arm_LDP X7 X8 X30 (Immediate_Offset (iword (&16))) *)
  0xa9410fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  0xfa0400e7;       (* arm_SBCS X7 X7 X4 *)
  0xfa030108;       (* arm_SBCS X8 X8 X3 *)
  0xa9422bc9;       (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&32))) *)
  0xa9420fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  0xfa040129;       (* arm_SBCS X9 X9 X4 *)
  0xfa03014a;       (* arm_SBCS X10 X10 X3 *)
  0xda9f23e3;       (* arm_CSETM X3 Condition_CC *)
  0xb2407fe4;       (* arm_MOV X4 (rvalue (word 4294967295)) *)
  0x8a030084;       (* arm_AND X4 X4 X3 *)
  0xab0400a5;       (* arm_ADDS X5 X5 X4 *)
  0xca030084;       (* arm_EOR X4 X4 X3 *)
  0xba0400c6;       (* arm_ADCS X6 X6 X4 *)
  0x92800024;       (* arm_MOVN X4 (word 1) 0 *)
  0x8a030084;       (* arm_AND X4 X4 X3 *)
  0xba0400e7;       (* arm_ADCS X7 X7 X4 *)
  0xba030108;       (* arm_ADCS X8 X8 X3 *)
  0xba030129;       (* arm_ADCS X9 X9 X3 *)
  0x9a03014a;       (* arm_ADC X10 X10 X3 *)
  0xa9091be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  0xa90a23e7;       (* arm_STP X7 X8 SP (Immediate_Offset (iword (&160))) *)
  0xa90b2be9;       (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  0xa94313c3;       (* arm_LDP X3 X4 X30 (Immediate_Offset (iword (&48))) *)
  0xa9441bc5;       (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&64))) *)
  0xa9451fc1;       (* arm_LDP X1 X7 X30 (Immediate_Offset (iword (&80))) *)
  0xb2407fe8;       (* arm_MOV X8 (rvalue (word 4294967295)) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0x9b047c6a;       (* arm_MUL X10 X3 X4 *)
  0x9b037c6b;       (* arm_MUL X11 X3 X3 *)
  0x9bc47c6c;       (* arm_UMULH X12 X3 X4 *)
  0x9bc37c6d;       (* arm_UMULH X13 X3 X3 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x9bc57c6f;       (* arm_UMULH X15 X3 X5 *)
  0xd3607d70;       (* arm_LSL X16 X11 32 *)
  0xab0c01cc;       (* arm_ADDS X12 X14 X12 *)
  0x9b067c6e;       (* arm_MUL X14 X3 X6 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9b017c6f;       (* arm_MUL X15 X3 X1 *)
  0x9bc67c71;       (* arm_UMULH X17 X3 X6 *)
  0xba1101ef;       (* arm_ADCS X15 X15 X17 *)
  0x9b077c71;       (* arm_MUL X17 X3 X7 *)
  0x9bc17c73;       (* arm_UMULH X19 X3 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9bc77c63;       (* arm_UMULH X3 X3 X7 *)
  0x9a1f0063;       (* arm_ADC X3 X3 XZR *)
  0x9b057c93;       (* arm_MUL X19 X4 X5 *)
  0xab1301ce;       (* arm_ADDS X14 X14 X19 *)
  0x9b067c93;       (* arm_MUL X19 X4 X6 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0x9b017c93;       (* arm_MUL X19 X4 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9b077c93;       (* arm_MUL X19 X4 X7 *)
  0xba130063;       (* arm_ADCS X3 X3 X19 *)
  0x9a1f03f3;       (* arm_ADC X19 XZR XZR *)
  0x9bc57c94;       (* arm_UMULH X20 X4 X5 *)
  0xab1401ef;       (* arm_ADDS X15 X15 X20 *)
  0x9bc67c94;       (* arm_UMULH X20 X4 X6 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9bc17c94;       (* arm_UMULH X20 X4 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9bc77c94;       (* arm_UMULH X20 X4 X7 *)
  0x9a140273;       (* arm_ADC X19 X19 X20 *)
  0x9b067cb4;       (* arm_MUL X20 X5 X6 *)
  0xab140231;       (* arm_ADDS X17 X17 X20 *)
  0x9b017cb4;       (* arm_MUL X20 X5 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9b077cb4;       (* arm_MUL X20 X5 X7 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc67cb5;       (* arm_UMULH X21 X5 X6 *)
  0xab150063;       (* arm_ADDS X3 X3 X21 *)
  0x9bc17cb5;       (* arm_UMULH X21 X5 X1 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9bc77cb5;       (* arm_UMULH X21 X5 X7 *)
  0x9a150294;       (* arm_ADC X20 X20 X21 *)
  0x9b017cd5;       (* arm_MUL X21 X6 X1 *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0x9b077cd5;       (* arm_MUL X21 X6 X7 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0x9bc17cd6;       (* arm_UMULH X22 X6 X1 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9bc77cd6;       (* arm_UMULH X22 X6 X7 *)
  0x9a1602b5;       (* arm_ADC X21 X21 X22 *)
  0x9b077c36;       (* arm_MUL X22 X1 X7 *)
  0xab1602b5;       (* arm_ADDS X21 X21 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0a014a;       (* arm_ADDS X10 X10 X10 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0xba0e01ce;       (* arm_ADCS X14 X14 X14 *)
  0xba0f01ef;       (* arm_ADCS X15 X15 X15 *)
  0xba110231;       (* arm_ADCS X17 X17 X17 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0xba130273;       (* arm_ADCS X19 X19 X19 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0xba1502b5;       (* arm_ADCS X21 X21 X21 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0x8b1702d6;       (* arm_ADD X22 X22 X23 *)
  0xba1602d6;       (* arm_ADCS X22 X22 X22 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9b047c98;       (* arm_MUL X24 X4 X4 *)
  0xab10016b;       (* arm_ADDS X11 X11 X16 *)
  0xd360fd79;       (* arm_LSR X25 X11 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xab0d014a;       (* arm_ADDS X10 X10 X13 *)
  0xba18018c;       (* arm_ADCS X12 X12 X24 *)
  0xba0401c4;       (* arm_ADCS X4 X14 X4 *)
  0x9b057cad;       (* arm_MUL X13 X5 X5 *)
  0xba0d01ed;       (* arm_ADCS X13 X15 X13 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0xba050225;       (* arm_ADCS X5 X17 X5 *)
  0x9b067cce;       (* arm_MUL X14 X6 X6 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xba060266;       (* arm_ADCS X6 X19 X6 *)
  0x9b017c2e;       (* arm_MUL X14 X1 X1 *)
  0xba0e028e;       (* arm_ADCS X14 X20 X14 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xba0102a1;       (* arm_ADCS X1 X21 X1 *)
  0x9b077cef;       (* arm_MUL X15 X7 X7 *)
  0xba0f02cf;       (* arm_ADCS X15 X22 X15 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x9a0702e7;       (* arm_ADC X7 X23 X7 *)
  0xcb100151;       (* arm_SUB X17 X10 X16 *)
  0x8b1a0231;       (* arm_ADD X17 X17 X26 *)
  0xeb1a0210;       (* arm_SUBS X16 X16 X26 *)
  0xda1f0333;       (* arm_SBC X19 X25 XZR *)
  0xd3607e34;       (* arm_LSL X20 X17 32 *)
  0xab0b0273;       (* arm_ADDS X19 X19 X11 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0xeb10015f;       (* arm_CMP X10 X16 *)
  0xfa13018a;       (* arm_SBCS X10 X12 X19 *)
  0xfa150084;       (* arm_SBCS X4 X4 X21 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab140230;       (* arm_ADDS X16 X17 X20 *)
  0xd360fe11;       (* arm_LSR X17 X16 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140155;       (* arm_SUB X21 X10 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab100231;       (* arm_ADDS X17 X17 X16 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13015f;       (* arm_CMP X10 X19 *)
  0xfa110084;       (* arm_SBCS X4 X4 X17 *)
  0xfa0c01aa;       (* arm_SBCS X10 X13 X12 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab1402ad;       (* arm_ADDS X13 X21 X20 *)
  0xd360fdb1;       (* arm_LSR X17 X13 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0d0231;       (* arm_ADDS X17 X17 X13 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110144;       (* arm_SBCS X4 X10 X17 *)
  0xfa0c00a5;       (* arm_SBCS X5 X5 X12 *)
  0x9a9f27ea;       (* arm_CSET X10 Condition_CC *)
  0xab1402ac;       (* arm_ADDS X12 X21 X20 *)
  0xd360fd91;       (* arm_LSR X17 X12 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0c0231;       (* arm_ADDS X17 X17 X12 *)
  0x9a1f014a;       (* arm_ADC X10 X10 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa1100a4;       (* arm_SBCS X4 X5 X17 *)
  0xfa0a0063;       (* arm_SBCS X3 X3 X10 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402aa;       (* arm_ADDS X10 X21 X20 *)
  0xd360fd51;       (* arm_LSR X17 X10 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0a0231;       (* arm_ADDS X17 X17 X10 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110063;       (* arm_SBCS X3 X3 X17 *)
  0xfa0500c4;       (* arm_SBCS X4 X6 X5 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402a6;       (* arm_ADDS X6 X21 X20 *)
  0xd360fcd1;       (* arm_LSR X17 X6 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140075;       (* arm_SUB X21 X3 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xab060231;       (* arm_ADDS X17 X17 X6 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13007f;       (* arm_CMP X3 X19 *)
  0xfa110083;       (* arm_SBCS X3 X4 X17 *)
  0xfa0501c4;       (* arm_SBCS X4 X14 X5 *)
  0xfa1f0021;       (* arm_SBCS X1 X1 XZR *)
  0xfa1f01e5;       (* arm_SBCS X5 X15 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f03ee;       (* arm_NGC X14 XZR *)
  0xab0b02ab;       (* arm_ADDS X11 X21 X11 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba0d0084;       (* arm_ADCS X4 X4 X13 *)
  0xba0c0021;       (* arm_ADCS X1 X1 X12 *)
  0xba0a00a5;       (* arm_ADCS X5 X5 X10 *)
  0xba0600e6;       (* arm_ADCS X6 X7 X6 *)
  0x9a1f01c7;       (* arm_ADC X7 X14 XZR *)
  0xeb08016a;       (* arm_SUBS X10 X11 X8 *)
  0xba080068;       (* arm_ADCS X8 X3 X8 *)
  0xba090089;       (* arm_ADCS X9 X4 X9 *)
  0xba1f002c;       (* arm_ADCS X12 X1 XZR *)
  0xba1f00ad;       (* arm_ADCS X13 X5 XZR *)
  0xba1f00ce;       (* arm_ADCS X14 X6 XZR *)
  0xfa1f00ff;       (* arm_SBCS XZR X7 XZR *)
  0x9a8a3167;       (* arm_CSEL X7 X11 X10 Condition_CC *)
  0x9a883063;       (* arm_CSEL X3 X3 X8 Condition_CC *)
  0x9a893084;       (* arm_CSEL X4 X4 X9 Condition_CC *)
  0x9a8c3021;       (* arm_CSEL X1 X1 X12 Condition_CC *)
  0x9a8d30a5;       (* arm_CSEL X5 X5 X13 Condition_CC *)
  0x9a8e30c6;       (* arm_CSEL X6 X6 X14 Condition_CC *)
  0xa90c0fe7;       (* arm_STP X7 X3 SP (Immediate_Offset (iword (&192))) *)
  0xa90d07e4;       (* arm_STP X4 X1 SP (Immediate_Offset (iword (&208))) *)
  0xa90e1be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  0xa94613e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  0xf9404be5;       (* arm_LDR X5 SP (Immediate_Offset (word 144)) *)
  0xf9404fe6;       (* arm_LDR X6 SP (Immediate_Offset (word 152)) *)
  0xb2407fe7;       (* arm_MOV X7 (rvalue (word 4294967295)) *)
  0xd2800028;       (* arm_MOV X8 (rvalue (word 1)) *)
  0xa9472be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&112))) *)
  0xa9482fe1;       (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&128))) *)
  0xf94053ec;       (* arm_LDR X12 SP (Immediate_Offset (word 160)) *)
  0xf94057ed;       (* arm_LDR X13 SP (Immediate_Offset (word 168)) *)
  0xf9405bee;       (* arm_LDR X14 SP (Immediate_Offset (word 176)) *)
  0xf9405fe2;       (* arm_LDR X2 SP (Immediate_Offset (word 184)) *)
  0x9b057c6f;       (* arm_MUL X15 X3 X5 *)
  0x9bc57c70;       (* arm_UMULH X16 X3 X5 *)
  0x9b057c91;       (* arm_MUL X17 X4 X5 *)
  0x9bc57c93;       (* arm_UMULH X19 X4 X5 *)
  0x9b057d34;       (* arm_MUL X20 X9 X5 *)
  0xd3607df5;       (* arm_LSL X21 X15 32 *)
  0x9b067c76;       (* arm_MUL X22 X3 X6 *)
  0x9bc57d37;       (* arm_UMULH X23 X9 X5 *)
  0x9b067c98;       (* arm_MUL X24 X4 X6 *)
  0xab100230;       (* arm_ADDS X16 X17 X16 *)
  0xba130291;       (* arm_ADCS X17 X20 X19 *)
  0x9b057d53;       (* arm_MUL X19 X10 X5 *)
  0xba170273;       (* arm_ADCS X19 X19 X23 *)
  0x9b057c34;       (* arm_MUL X20 X1 X5 *)
  0x9bc57d57;       (* arm_UMULH X23 X10 X5 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9b057d77;       (* arm_MUL X23 X11 X5 *)
  0x9bc57c39;       (* arm_UMULH X25 X1 X5 *)
  0xba1902f7;       (* arm_ADCS X23 X23 X25 *)
  0x9bc57d65;       (* arm_UMULH X5 X11 X5 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xab1501ef;       (* arm_ADDS X15 X15 X21 *)
  0xd360fdf9;       (* arm_LSR X25 X15 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc67c7b;       (* arm_UMULH X27 X3 X6 *)
  0xcb15021c;       (* arm_SUB X28 X16 X21 *)
  0xeb1a02b5;       (* arm_SUBS X21 X21 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a039a;       (* arm_ADD X26 X28 X26 *)
  0xab0f0339;       (* arm_ADDS X25 X25 X15 *)
  0x9a1f03fc;       (* arm_ADC X28 XZR XZR *)
  0xeb15021f;       (* arm_CMP X16 X21 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1c0271;       (* arm_SBCS X17 X19 X28 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0xab160355;       (* arm_ADDS X21 X26 X22 *)
  0xba180210;       (* arm_ADCS X16 X16 X24 *)
  0x9b067d36;       (* arm_MUL X22 X9 X6 *)
  0xba160231;       (* arm_ADCS X17 X17 X22 *)
  0x9b067d56;       (* arm_MUL X22 X10 X6 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b067c36;       (* arm_MUL X22 X1 X6 *)
  0xba1602f6;       (* arm_ADCS X22 X23 X22 *)
  0x9b067d77;       (* arm_MUL X23 X11 X6 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9bc67c98;       (* arm_UMULH X24 X4 X6 *)
  0x9b0c7c79;       (* arm_MUL X25 X3 X12 *)
  0xab1b0210;       (* arm_ADDS X16 X16 X27 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9bc67d38;       (* arm_UMULH X24 X9 X6 *)
  0xba180294;       (* arm_ADCS X20 X20 X24 *)
  0x9bc67d58;       (* arm_UMULH X24 X10 X6 *)
  0xba1802d6;       (* arm_ADCS X22 X22 X24 *)
  0x9bc67c38;       (* arm_UMULH X24 X1 X6 *)
  0xba1800a5;       (* arm_ADCS X5 X5 X24 *)
  0x9bc67d66;       (* arm_UMULH X6 X11 X6 *)
  0x9a0602e6;       (* arm_ADC X6 X23 X6 *)
  0x9b0c7c97;       (* arm_MUL X23 X4 X12 *)
  0xd3607eb8;       (* arm_LSL X24 X21 32 *)
  0xab1802b5;       (* arm_ADDS X21 X21 X24 *)
  0xd360feba;       (* arm_LSR X26 X21 32 *)
  0x9a9a375b;       (* arm_CINC X27 X26 Condition_CS *)
  0xcb18021c;       (* arm_SUB X28 X16 X24 *)
  0xeb1b0318;       (* arm_SUBS X24 X24 X27 *)
  0xda1f035a;       (* arm_SBC X26 X26 XZR *)
  0x8b1b039b;       (* arm_ADD X27 X28 X27 *)
  0xab15035a;       (* arm_ADDS X26 X26 X21 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa1a0230;       (* arm_SBCS X16 X17 X26 *)
  0xfa130291;       (* arm_SBCS X17 X20 X19 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0xab190374;       (* arm_ADDS X20 X27 X25 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0c7d37;       (* arm_MUL X23 X9 X12 *)
  0xba170231;       (* arm_ADCS X17 X17 X23 *)
  0x9b0c7d57;       (* arm_MUL X23 X10 X12 *)
  0xba1702d6;       (* arm_ADCS X22 X22 X23 *)
  0x9b0c7c37;       (* arm_MUL X23 X1 X12 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0c7d77;       (* arm_MUL X23 X11 X12 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e98;       (* arm_LSL X24 X20 32 *)
  0xab180294;       (* arm_ADDS X20 X20 X24 *)
  0xd360fe99;       (* arm_LSR X25 X20 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bcc7c7b;       (* arm_UMULH X27 X3 X12 *)
  0xab1b0210;       (* arm_ADDS X16 X16 X27 *)
  0x9bcc7c9b;       (* arm_UMULH X27 X4 X12 *)
  0xba1b0231;       (* arm_ADCS X17 X17 X27 *)
  0x9bcc7d3b;       (* arm_UMULH X27 X9 X12 *)
  0xba1b02d6;       (* arm_ADCS X22 X22 X27 *)
  0x9bcc7d5b;       (* arm_UMULH X27 X10 X12 *)
  0xba1b00a5;       (* arm_ADCS X5 X5 X27 *)
  0x9bcc7c3b;       (* arm_UMULH X27 X1 X12 *)
  0xba1b00c6;       (* arm_ADCS X6 X6 X27 *)
  0x9bcc7d6c;       (* arm_UMULH X12 X11 X12 *)
  0x9a0c02ec;       (* arm_ADC X12 X23 X12 *)
  0xcb180217;       (* arm_SUB X23 X16 X24 *)
  0xeb1a0318;       (* arm_SUBS X24 X24 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a02f7;       (* arm_ADD X23 X23 X26 *)
  0xab140339;       (* arm_ADDS X25 X25 X20 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1302d1;       (* arm_SBCS X17 X22 X19 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0x9b0d7c76;       (* arm_MUL X22 X3 X13 *)
  0xab1602f6;       (* arm_ADDS X22 X23 X22 *)
  0x9b0d7c97;       (* arm_MUL X23 X4 X13 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0d7d37;       (* arm_MUL X23 X9 X13 *)
  0xba170231;       (* arm_ADCS X17 X17 X23 *)
  0x9b0d7d57;       (* arm_MUL X23 X10 X13 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0d7c37;       (* arm_MUL X23 X1 X13 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b0d7d77;       (* arm_MUL X23 X11 X13 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9b0e7c78;       (* arm_MUL X24 X3 X14 *)
  0x9bcd7c79;       (* arm_UMULH X25 X3 X13 *)
  0xab190210;       (* arm_ADDS X16 X16 X25 *)
  0x9bcd7c99;       (* arm_UMULH X25 X4 X13 *)
  0xba190231;       (* arm_ADCS X17 X17 X25 *)
  0x9bcd7d39;       (* arm_UMULH X25 X9 X13 *)
  0xba1900a5;       (* arm_ADCS X5 X5 X25 *)
  0x9bcd7d59;       (* arm_UMULH X25 X10 X13 *)
  0xba1900c6;       (* arm_ADCS X6 X6 X25 *)
  0x9bcd7c39;       (* arm_UMULH X25 X1 X13 *)
  0xba19018c;       (* arm_ADCS X12 X12 X25 *)
  0x9bcd7d6d;       (* arm_UMULH X13 X11 X13 *)
  0x9a0d02ed;       (* arm_ADC X13 X23 X13 *)
  0xd3607ed7;       (* arm_LSL X23 X22 32 *)
  0xab1702d6;       (* arm_ADDS X22 X22 X23 *)
  0xd360fed9;       (* arm_LSR X25 X22 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0xcb17021b;       (* arm_SUB X27 X16 X23 *)
  0xeb1a02f7;       (* arm_SUBS X23 X23 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a037a;       (* arm_ADD X26 X27 X26 *)
  0xab160339;       (* arm_ADDS X25 X25 X22 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb17021f;       (* arm_CMP X16 X23 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1300a5;       (* arm_SBCS X5 X5 X19 *)
  0x9a9f27f1;       (* arm_CSET X17 Condition_CC *)
  0xab180353;       (* arm_ADDS X19 X26 X24 *)
  0x9b0e7c97;       (* arm_MUL X23 X4 X14 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0e7d37;       (* arm_MUL X23 X9 X14 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0e7d57;       (* arm_MUL X23 X10 X14 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b0e7c37;       (* arm_MUL X23 X1 X14 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9b0e7d77;       (* arm_MUL X23 X11 X14 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e78;       (* arm_LSL X24 X19 32 *)
  0xab180273;       (* arm_ADDS X19 X19 X24 *)
  0xd360fe79;       (* arm_LSR X25 X19 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9b027c7b;       (* arm_MUL X27 X3 X2 *)
  0x9bce7c7c;       (* arm_UMULH X28 X3 X14 *)
  0x9bc27c63;       (* arm_UMULH X3 X3 X2 *)
  0xab1c0210;       (* arm_ADDS X16 X16 X28 *)
  0x9bce7c9c;       (* arm_UMULH X28 X4 X14 *)
  0xba1c00a5;       (* arm_ADCS X5 X5 X28 *)
  0x9bce7d3c;       (* arm_UMULH X28 X9 X14 *)
  0xba1c00c6;       (* arm_ADCS X6 X6 X28 *)
  0x9bce7d5c;       (* arm_UMULH X28 X10 X14 *)
  0xba1c018c;       (* arm_ADCS X12 X12 X28 *)
  0x9bce7c3c;       (* arm_UMULH X28 X1 X14 *)
  0xba1c01ad;       (* arm_ADCS X13 X13 X28 *)
  0x9bce7d6e;       (* arm_UMULH X14 X11 X14 *)
  0x9a0e02ee;       (* arm_ADC X14 X23 X14 *)
  0xcb180217;       (* arm_SUB X23 X16 X24 *)
  0xeb1a0318;       (* arm_SUBS X24 X24 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a02f7;       (* arm_ADD X23 X23 X26 *)
  0xab130339;       (* arm_ADDS X25 X25 X19 *)
  0x9a1f0231;       (* arm_ADC X17 X17 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa1900a5;       (* arm_SBCS X5 X5 X25 *)
  0xfa1100c6;       (* arm_SBCS X6 X6 X17 *)
  0x9a9f27f0;       (* arm_CSET X16 Condition_CC *)
  0xab1b02f1;       (* arm_ADDS X17 X23 X27 *)
  0x9b027c97;       (* arm_MUL X23 X4 X2 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b027d37;       (* arm_MUL X23 X9 X2 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b027d57;       (* arm_MUL X23 X10 X2 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9b027c37;       (* arm_MUL X23 X1 X2 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9b027d77;       (* arm_MUL X23 X11 X2 *)
  0xba1701ce;       (* arm_ADCS X14 X14 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e38;       (* arm_LSL X24 X17 32 *)
  0xab180231;       (* arm_ADDS X17 X17 X24 *)
  0xd360fe39;       (* arm_LSR X25 X17 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0xab0300a3;       (* arm_ADDS X3 X5 X3 *)
  0xba0400c4;       (* arm_ADCS X4 X6 X4 *)
  0x9bc27d25;       (* arm_UMULH X5 X9 X2 *)
  0xba050185;       (* arm_ADCS X5 X12 X5 *)
  0x9bc27d46;       (* arm_UMULH X6 X10 X2 *)
  0xba0601a6;       (* arm_ADCS X6 X13 X6 *)
  0x9bc27c21;       (* arm_UMULH X1 X1 X2 *)
  0xba0101c1;       (* arm_ADCS X1 X14 X1 *)
  0x9bc27d62;       (* arm_UMULH X2 X11 X2 *)
  0x9a0202e2;       (* arm_ADC X2 X23 X2 *)
  0xcb180069;       (* arm_SUB X9 X3 X24 *)
  0xeb1a030a;       (* arm_SUBS X10 X24 X26 *)
  0xda1f032b;       (* arm_SBC X11 X25 XZR *)
  0x8b1a0129;       (* arm_ADD X9 X9 X26 *)
  0xab11016b;       (* arm_ADDS X11 X11 X17 *)
  0x9a1f020c;       (* arm_ADC X12 X16 XZR *)
  0xeb0a007f;       (* arm_CMP X3 X10 *)
  0xfa0b0083;       (* arm_SBCS X3 X4 X11 *)
  0xfa0c00a4;       (* arm_SBCS X4 X5 X12 *)
  0xfa1f00c5;       (* arm_SBCS X5 X6 XZR *)
  0xfa1f0021;       (* arm_SBCS X1 X1 XZR *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f03e6;       (* arm_NGC X6 XZR *)
  0xab0f0129;       (* arm_ADDS X9 X9 X15 *)
  0xba150063;       (* arm_ADCS X3 X3 X21 *)
  0xba140084;       (* arm_ADCS X4 X4 X20 *)
  0xba1600a5;       (* arm_ADCS X5 X5 X22 *)
  0xba130021;       (* arm_ADCS X1 X1 X19 *)
  0xba110042;       (* arm_ADCS X2 X2 X17 *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0xeb07012a;       (* arm_SUBS X10 X9 X7 *)
  0xba070067;       (* arm_ADCS X7 X3 X7 *)
  0xba080088;       (* arm_ADCS X8 X4 X8 *)
  0xba1f00ab;       (* arm_ADCS X11 X5 XZR *)
  0xba1f002c;       (* arm_ADCS X12 X1 XZR *)
  0xba1f004d;       (* arm_ADCS X13 X2 XZR *)
  0xfa1f00df;       (* arm_SBCS XZR X6 XZR *)
  0x9a8a3126;       (* arm_CSEL X6 X9 X10 Condition_CC *)
  0x9a873063;       (* arm_CSEL X3 X3 X7 Condition_CC *)
  0x9a883084;       (* arm_CSEL X4 X4 X8 Condition_CC *)
  0x9a8b30a5;       (* arm_CSEL X5 X5 X11 Condition_CC *)
  0x9a8c3021;       (* arm_CSEL X1 X1 X12 Condition_CC *)
  0x9a8d3042;       (* arm_CSEL X2 X2 X13 Condition_CC *)
  0xa90f0fe6;       (* arm_STP X6 X3 SP (Immediate_Offset (iword (&240))) *)
  0xa91017e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  0xa9110be1;       (* arm_STP X1 X2 SP (Immediate_Offset (iword (&272))) *)
  0xa94013c3;       (* arm_LDP X3 X4 X30 (Immediate_Offset (iword (&0))) *)
  0xf94063e5;       (* arm_LDR X5 SP (Immediate_Offset (word 192)) *)
  0xf94067e6;       (* arm_LDR X6 SP (Immediate_Offset (word 200)) *)
  0xb2407fe7;       (* arm_MOV X7 (rvalue (word 4294967295)) *)
  0xd2800028;       (* arm_MOV X8 (rvalue (word 1)) *)
  0xa9412bc9;       (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&16))) *)
  0xa9422fc1;       (* arm_LDP X1 X11 X30 (Immediate_Offset (iword (&32))) *)
  0xf9406bec;       (* arm_LDR X12 SP (Immediate_Offset (word 208)) *)
  0xf9406fed;       (* arm_LDR X13 SP (Immediate_Offset (word 216)) *)
  0xf94073ee;       (* arm_LDR X14 SP (Immediate_Offset (word 224)) *)
  0xf94077e2;       (* arm_LDR X2 SP (Immediate_Offset (word 232)) *)
  0x9b057c6f;       (* arm_MUL X15 X3 X5 *)
  0x9bc57c70;       (* arm_UMULH X16 X3 X5 *)
  0x9b057c91;       (* arm_MUL X17 X4 X5 *)
  0x9bc57c93;       (* arm_UMULH X19 X4 X5 *)
  0x9b057d34;       (* arm_MUL X20 X9 X5 *)
  0xd3607df5;       (* arm_LSL X21 X15 32 *)
  0x9b067c76;       (* arm_MUL X22 X3 X6 *)
  0x9bc57d37;       (* arm_UMULH X23 X9 X5 *)
  0x9b067c98;       (* arm_MUL X24 X4 X6 *)
  0xab100230;       (* arm_ADDS X16 X17 X16 *)
  0xba130291;       (* arm_ADCS X17 X20 X19 *)
  0x9b057d53;       (* arm_MUL X19 X10 X5 *)
  0xba170273;       (* arm_ADCS X19 X19 X23 *)
  0x9b057c34;       (* arm_MUL X20 X1 X5 *)
  0x9bc57d57;       (* arm_UMULH X23 X10 X5 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9b057d77;       (* arm_MUL X23 X11 X5 *)
  0x9bc57c39;       (* arm_UMULH X25 X1 X5 *)
  0xba1902f7;       (* arm_ADCS X23 X23 X25 *)
  0x9bc57d65;       (* arm_UMULH X5 X11 X5 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xab1501ef;       (* arm_ADDS X15 X15 X21 *)
  0xd360fdf9;       (* arm_LSR X25 X15 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc67c7b;       (* arm_UMULH X27 X3 X6 *)
  0xcb15021c;       (* arm_SUB X28 X16 X21 *)
  0xeb1a02b5;       (* arm_SUBS X21 X21 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a039a;       (* arm_ADD X26 X28 X26 *)
  0xab0f0339;       (* arm_ADDS X25 X25 X15 *)
  0x9a1f03fc;       (* arm_ADC X28 XZR XZR *)
  0xeb15021f;       (* arm_CMP X16 X21 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1c0271;       (* arm_SBCS X17 X19 X28 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0xab160355;       (* arm_ADDS X21 X26 X22 *)
  0xba180210;       (* arm_ADCS X16 X16 X24 *)
  0x9b067d36;       (* arm_MUL X22 X9 X6 *)
  0xba160231;       (* arm_ADCS X17 X17 X22 *)
  0x9b067d56;       (* arm_MUL X22 X10 X6 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b067c36;       (* arm_MUL X22 X1 X6 *)
  0xba1602f6;       (* arm_ADCS X22 X23 X22 *)
  0x9b067d77;       (* arm_MUL X23 X11 X6 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9bc67c98;       (* arm_UMULH X24 X4 X6 *)
  0x9b0c7c79;       (* arm_MUL X25 X3 X12 *)
  0xab1b0210;       (* arm_ADDS X16 X16 X27 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9bc67d38;       (* arm_UMULH X24 X9 X6 *)
  0xba180294;       (* arm_ADCS X20 X20 X24 *)
  0x9bc67d58;       (* arm_UMULH X24 X10 X6 *)
  0xba1802d6;       (* arm_ADCS X22 X22 X24 *)
  0x9bc67c38;       (* arm_UMULH X24 X1 X6 *)
  0xba1800a5;       (* arm_ADCS X5 X5 X24 *)
  0x9bc67d66;       (* arm_UMULH X6 X11 X6 *)
  0x9a0602e6;       (* arm_ADC X6 X23 X6 *)
  0x9b0c7c97;       (* arm_MUL X23 X4 X12 *)
  0xd3607eb8;       (* arm_LSL X24 X21 32 *)
  0xab1802b5;       (* arm_ADDS X21 X21 X24 *)
  0xd360feba;       (* arm_LSR X26 X21 32 *)
  0x9a9a375b;       (* arm_CINC X27 X26 Condition_CS *)
  0xcb18021c;       (* arm_SUB X28 X16 X24 *)
  0xeb1b0318;       (* arm_SUBS X24 X24 X27 *)
  0xda1f035a;       (* arm_SBC X26 X26 XZR *)
  0x8b1b039b;       (* arm_ADD X27 X28 X27 *)
  0xab15035a;       (* arm_ADDS X26 X26 X21 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa1a0230;       (* arm_SBCS X16 X17 X26 *)
  0xfa130291;       (* arm_SBCS X17 X20 X19 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0xab190374;       (* arm_ADDS X20 X27 X25 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0c7d37;       (* arm_MUL X23 X9 X12 *)
  0xba170231;       (* arm_ADCS X17 X17 X23 *)
  0x9b0c7d57;       (* arm_MUL X23 X10 X12 *)
  0xba1702d6;       (* arm_ADCS X22 X22 X23 *)
  0x9b0c7c37;       (* arm_MUL X23 X1 X12 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0c7d77;       (* arm_MUL X23 X11 X12 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e98;       (* arm_LSL X24 X20 32 *)
  0xab180294;       (* arm_ADDS X20 X20 X24 *)
  0xd360fe99;       (* arm_LSR X25 X20 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bcc7c7b;       (* arm_UMULH X27 X3 X12 *)
  0xab1b0210;       (* arm_ADDS X16 X16 X27 *)
  0x9bcc7c9b;       (* arm_UMULH X27 X4 X12 *)
  0xba1b0231;       (* arm_ADCS X17 X17 X27 *)
  0x9bcc7d3b;       (* arm_UMULH X27 X9 X12 *)
  0xba1b02d6;       (* arm_ADCS X22 X22 X27 *)
  0x9bcc7d5b;       (* arm_UMULH X27 X10 X12 *)
  0xba1b00a5;       (* arm_ADCS X5 X5 X27 *)
  0x9bcc7c3b;       (* arm_UMULH X27 X1 X12 *)
  0xba1b00c6;       (* arm_ADCS X6 X6 X27 *)
  0x9bcc7d6c;       (* arm_UMULH X12 X11 X12 *)
  0x9a0c02ec;       (* arm_ADC X12 X23 X12 *)
  0xcb180217;       (* arm_SUB X23 X16 X24 *)
  0xeb1a0318;       (* arm_SUBS X24 X24 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a02f7;       (* arm_ADD X23 X23 X26 *)
  0xab140339;       (* arm_ADDS X25 X25 X20 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1302d1;       (* arm_SBCS X17 X22 X19 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0x9b0d7c76;       (* arm_MUL X22 X3 X13 *)
  0xab1602f6;       (* arm_ADDS X22 X23 X22 *)
  0x9b0d7c97;       (* arm_MUL X23 X4 X13 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0d7d37;       (* arm_MUL X23 X9 X13 *)
  0xba170231;       (* arm_ADCS X17 X17 X23 *)
  0x9b0d7d57;       (* arm_MUL X23 X10 X13 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0d7c37;       (* arm_MUL X23 X1 X13 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b0d7d77;       (* arm_MUL X23 X11 X13 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9b0e7c78;       (* arm_MUL X24 X3 X14 *)
  0x9bcd7c79;       (* arm_UMULH X25 X3 X13 *)
  0xab190210;       (* arm_ADDS X16 X16 X25 *)
  0x9bcd7c99;       (* arm_UMULH X25 X4 X13 *)
  0xba190231;       (* arm_ADCS X17 X17 X25 *)
  0x9bcd7d39;       (* arm_UMULH X25 X9 X13 *)
  0xba1900a5;       (* arm_ADCS X5 X5 X25 *)
  0x9bcd7d59;       (* arm_UMULH X25 X10 X13 *)
  0xba1900c6;       (* arm_ADCS X6 X6 X25 *)
  0x9bcd7c39;       (* arm_UMULH X25 X1 X13 *)
  0xba19018c;       (* arm_ADCS X12 X12 X25 *)
  0x9bcd7d6d;       (* arm_UMULH X13 X11 X13 *)
  0x9a0d02ed;       (* arm_ADC X13 X23 X13 *)
  0xd3607ed7;       (* arm_LSL X23 X22 32 *)
  0xab1702d6;       (* arm_ADDS X22 X22 X23 *)
  0xd360fed9;       (* arm_LSR X25 X22 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0xcb17021b;       (* arm_SUB X27 X16 X23 *)
  0xeb1a02f7;       (* arm_SUBS X23 X23 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a037a;       (* arm_ADD X26 X27 X26 *)
  0xab160339;       (* arm_ADDS X25 X25 X22 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb17021f;       (* arm_CMP X16 X23 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1300a5;       (* arm_SBCS X5 X5 X19 *)
  0x9a9f27f1;       (* arm_CSET X17 Condition_CC *)
  0xab180353;       (* arm_ADDS X19 X26 X24 *)
  0x9b0e7c97;       (* arm_MUL X23 X4 X14 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0e7d37;       (* arm_MUL X23 X9 X14 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0e7d57;       (* arm_MUL X23 X10 X14 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b0e7c37;       (* arm_MUL X23 X1 X14 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9b0e7d77;       (* arm_MUL X23 X11 X14 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e78;       (* arm_LSL X24 X19 32 *)
  0xab180273;       (* arm_ADDS X19 X19 X24 *)
  0xd360fe79;       (* arm_LSR X25 X19 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9b027c7b;       (* arm_MUL X27 X3 X2 *)
  0x9bce7c7c;       (* arm_UMULH X28 X3 X14 *)
  0x9bc27c63;       (* arm_UMULH X3 X3 X2 *)
  0xab1c0210;       (* arm_ADDS X16 X16 X28 *)
  0x9bce7c9c;       (* arm_UMULH X28 X4 X14 *)
  0xba1c00a5;       (* arm_ADCS X5 X5 X28 *)
  0x9bce7d3c;       (* arm_UMULH X28 X9 X14 *)
  0xba1c00c6;       (* arm_ADCS X6 X6 X28 *)
  0x9bce7d5c;       (* arm_UMULH X28 X10 X14 *)
  0xba1c018c;       (* arm_ADCS X12 X12 X28 *)
  0x9bce7c3c;       (* arm_UMULH X28 X1 X14 *)
  0xba1c01ad;       (* arm_ADCS X13 X13 X28 *)
  0x9bce7d6e;       (* arm_UMULH X14 X11 X14 *)
  0x9a0e02ee;       (* arm_ADC X14 X23 X14 *)
  0xcb180217;       (* arm_SUB X23 X16 X24 *)
  0xeb1a0318;       (* arm_SUBS X24 X24 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a02f7;       (* arm_ADD X23 X23 X26 *)
  0xab130339;       (* arm_ADDS X25 X25 X19 *)
  0x9a1f0231;       (* arm_ADC X17 X17 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa1900a5;       (* arm_SBCS X5 X5 X25 *)
  0xfa1100c6;       (* arm_SBCS X6 X6 X17 *)
  0x9a9f27f0;       (* arm_CSET X16 Condition_CC *)
  0xab1b02f1;       (* arm_ADDS X17 X23 X27 *)
  0x9b027c97;       (* arm_MUL X23 X4 X2 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b027d37;       (* arm_MUL X23 X9 X2 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b027d57;       (* arm_MUL X23 X10 X2 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9b027c37;       (* arm_MUL X23 X1 X2 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9b027d77;       (* arm_MUL X23 X11 X2 *)
  0xba1701ce;       (* arm_ADCS X14 X14 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e38;       (* arm_LSL X24 X17 32 *)
  0xab180231;       (* arm_ADDS X17 X17 X24 *)
  0xd360fe39;       (* arm_LSR X25 X17 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0xab0300a3;       (* arm_ADDS X3 X5 X3 *)
  0xba0400c4;       (* arm_ADCS X4 X6 X4 *)
  0x9bc27d25;       (* arm_UMULH X5 X9 X2 *)
  0xba050185;       (* arm_ADCS X5 X12 X5 *)
  0x9bc27d46;       (* arm_UMULH X6 X10 X2 *)
  0xba0601a6;       (* arm_ADCS X6 X13 X6 *)
  0x9bc27c21;       (* arm_UMULH X1 X1 X2 *)
  0xba0101c1;       (* arm_ADCS X1 X14 X1 *)
  0x9bc27d62;       (* arm_UMULH X2 X11 X2 *)
  0x9a0202e2;       (* arm_ADC X2 X23 X2 *)
  0xcb180069;       (* arm_SUB X9 X3 X24 *)
  0xeb1a030a;       (* arm_SUBS X10 X24 X26 *)
  0xda1f032b;       (* arm_SBC X11 X25 XZR *)
  0x8b1a0129;       (* arm_ADD X9 X9 X26 *)
  0xab11016b;       (* arm_ADDS X11 X11 X17 *)
  0x9a1f020c;       (* arm_ADC X12 X16 XZR *)
  0xeb0a007f;       (* arm_CMP X3 X10 *)
  0xfa0b0083;       (* arm_SBCS X3 X4 X11 *)
  0xfa0c00a4;       (* arm_SBCS X4 X5 X12 *)
  0xfa1f00c5;       (* arm_SBCS X5 X6 XZR *)
  0xfa1f0021;       (* arm_SBCS X1 X1 XZR *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f03e6;       (* arm_NGC X6 XZR *)
  0xab0f0129;       (* arm_ADDS X9 X9 X15 *)
  0xba150063;       (* arm_ADCS X3 X3 X21 *)
  0xba140084;       (* arm_ADCS X4 X4 X20 *)
  0xba1600a5;       (* arm_ADCS X5 X5 X22 *)
  0xba130021;       (* arm_ADCS X1 X1 X19 *)
  0xba110042;       (* arm_ADCS X2 X2 X17 *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0xeb07012a;       (* arm_SUBS X10 X9 X7 *)
  0xba070067;       (* arm_ADCS X7 X3 X7 *)
  0xba080088;       (* arm_ADCS X8 X4 X8 *)
  0xba1f00ab;       (* arm_ADCS X11 X5 XZR *)
  0xba1f002c;       (* arm_ADCS X12 X1 XZR *)
  0xba1f004d;       (* arm_ADCS X13 X2 XZR *)
  0xfa1f00df;       (* arm_SBCS XZR X6 XZR *)
  0x9a8a3126;       (* arm_CSEL X6 X9 X10 Condition_CC *)
  0x9a873063;       (* arm_CSEL X3 X3 X7 Condition_CC *)
  0x9a883084;       (* arm_CSEL X4 X4 X8 Condition_CC *)
  0x9a8b30a5;       (* arm_CSEL X5 X5 X11 Condition_CC *)
  0x9a8c3021;       (* arm_CSEL X1 X1 X12 Condition_CC *)
  0x9a8d3042;       (* arm_CSEL X2 X2 X13 Condition_CC *)
  0xa9090fe6;       (* arm_STP X6 X3 SP (Immediate_Offset (iword (&144))) *)
  0xa90a17e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&160))) *)
  0xa90b0be1;       (* arm_STP X1 X2 SP (Immediate_Offset (iword (&176))) *)
  0xa94f13e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  0xa9501be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  0xa9511fe1;       (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&272))) *)
  0xb2407fe8;       (* arm_MOV X8 (rvalue (word 4294967295)) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0x9b047c6a;       (* arm_MUL X10 X3 X4 *)
  0x9b037c6b;       (* arm_MUL X11 X3 X3 *)
  0x9bc47c6c;       (* arm_UMULH X12 X3 X4 *)
  0x9bc37c6d;       (* arm_UMULH X13 X3 X3 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x9bc57c6f;       (* arm_UMULH X15 X3 X5 *)
  0xd3607d70;       (* arm_LSL X16 X11 32 *)
  0xab0c01cc;       (* arm_ADDS X12 X14 X12 *)
  0x9b067c6e;       (* arm_MUL X14 X3 X6 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9b017c6f;       (* arm_MUL X15 X3 X1 *)
  0x9bc67c71;       (* arm_UMULH X17 X3 X6 *)
  0xba1101ef;       (* arm_ADCS X15 X15 X17 *)
  0x9b077c71;       (* arm_MUL X17 X3 X7 *)
  0x9bc17c73;       (* arm_UMULH X19 X3 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9bc77c63;       (* arm_UMULH X3 X3 X7 *)
  0x9a1f0063;       (* arm_ADC X3 X3 XZR *)
  0x9b057c93;       (* arm_MUL X19 X4 X5 *)
  0xab1301ce;       (* arm_ADDS X14 X14 X19 *)
  0x9b067c93;       (* arm_MUL X19 X4 X6 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0x9b017c93;       (* arm_MUL X19 X4 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9b077c93;       (* arm_MUL X19 X4 X7 *)
  0xba130063;       (* arm_ADCS X3 X3 X19 *)
  0x9a1f03f3;       (* arm_ADC X19 XZR XZR *)
  0x9bc57c94;       (* arm_UMULH X20 X4 X5 *)
  0xab1401ef;       (* arm_ADDS X15 X15 X20 *)
  0x9bc67c94;       (* arm_UMULH X20 X4 X6 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9bc17c94;       (* arm_UMULH X20 X4 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9bc77c94;       (* arm_UMULH X20 X4 X7 *)
  0x9a140273;       (* arm_ADC X19 X19 X20 *)
  0x9b067cb4;       (* arm_MUL X20 X5 X6 *)
  0xab140231;       (* arm_ADDS X17 X17 X20 *)
  0x9b017cb4;       (* arm_MUL X20 X5 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9b077cb4;       (* arm_MUL X20 X5 X7 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc67cb5;       (* arm_UMULH X21 X5 X6 *)
  0xab150063;       (* arm_ADDS X3 X3 X21 *)
  0x9bc17cb5;       (* arm_UMULH X21 X5 X1 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9bc77cb5;       (* arm_UMULH X21 X5 X7 *)
  0x9a150294;       (* arm_ADC X20 X20 X21 *)
  0x9b017cd5;       (* arm_MUL X21 X6 X1 *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0x9b077cd5;       (* arm_MUL X21 X6 X7 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0x9bc17cd6;       (* arm_UMULH X22 X6 X1 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9bc77cd6;       (* arm_UMULH X22 X6 X7 *)
  0x9a1602b5;       (* arm_ADC X21 X21 X22 *)
  0x9b077c36;       (* arm_MUL X22 X1 X7 *)
  0xab1602b5;       (* arm_ADDS X21 X21 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0a014a;       (* arm_ADDS X10 X10 X10 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0xba0e01ce;       (* arm_ADCS X14 X14 X14 *)
  0xba0f01ef;       (* arm_ADCS X15 X15 X15 *)
  0xba110231;       (* arm_ADCS X17 X17 X17 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0xba130273;       (* arm_ADCS X19 X19 X19 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0xba1502b5;       (* arm_ADCS X21 X21 X21 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0x8b1702d6;       (* arm_ADD X22 X22 X23 *)
  0xba1602d6;       (* arm_ADCS X22 X22 X22 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9b047c98;       (* arm_MUL X24 X4 X4 *)
  0xab10016b;       (* arm_ADDS X11 X11 X16 *)
  0xd360fd79;       (* arm_LSR X25 X11 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xab0d014a;       (* arm_ADDS X10 X10 X13 *)
  0xba18018c;       (* arm_ADCS X12 X12 X24 *)
  0xba0401c4;       (* arm_ADCS X4 X14 X4 *)
  0x9b057cad;       (* arm_MUL X13 X5 X5 *)
  0xba0d01ed;       (* arm_ADCS X13 X15 X13 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0xba050225;       (* arm_ADCS X5 X17 X5 *)
  0x9b067cce;       (* arm_MUL X14 X6 X6 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xba060266;       (* arm_ADCS X6 X19 X6 *)
  0x9b017c2e;       (* arm_MUL X14 X1 X1 *)
  0xba0e028e;       (* arm_ADCS X14 X20 X14 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xba0102a1;       (* arm_ADCS X1 X21 X1 *)
  0x9b077cef;       (* arm_MUL X15 X7 X7 *)
  0xba0f02cf;       (* arm_ADCS X15 X22 X15 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x9a0702e7;       (* arm_ADC X7 X23 X7 *)
  0xcb100151;       (* arm_SUB X17 X10 X16 *)
  0x8b1a0231;       (* arm_ADD X17 X17 X26 *)
  0xeb1a0210;       (* arm_SUBS X16 X16 X26 *)
  0xda1f0333;       (* arm_SBC X19 X25 XZR *)
  0xd3607e34;       (* arm_LSL X20 X17 32 *)
  0xab0b0273;       (* arm_ADDS X19 X19 X11 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0xeb10015f;       (* arm_CMP X10 X16 *)
  0xfa13018a;       (* arm_SBCS X10 X12 X19 *)
  0xfa150084;       (* arm_SBCS X4 X4 X21 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab140230;       (* arm_ADDS X16 X17 X20 *)
  0xd360fe11;       (* arm_LSR X17 X16 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140155;       (* arm_SUB X21 X10 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab100231;       (* arm_ADDS X17 X17 X16 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13015f;       (* arm_CMP X10 X19 *)
  0xfa110084;       (* arm_SBCS X4 X4 X17 *)
  0xfa0c01aa;       (* arm_SBCS X10 X13 X12 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab1402ad;       (* arm_ADDS X13 X21 X20 *)
  0xd360fdb1;       (* arm_LSR X17 X13 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0d0231;       (* arm_ADDS X17 X17 X13 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110144;       (* arm_SBCS X4 X10 X17 *)
  0xfa0c00a5;       (* arm_SBCS X5 X5 X12 *)
  0x9a9f27ea;       (* arm_CSET X10 Condition_CC *)
  0xab1402ac;       (* arm_ADDS X12 X21 X20 *)
  0xd360fd91;       (* arm_LSR X17 X12 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0c0231;       (* arm_ADDS X17 X17 X12 *)
  0x9a1f014a;       (* arm_ADC X10 X10 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa1100a4;       (* arm_SBCS X4 X5 X17 *)
  0xfa0a0063;       (* arm_SBCS X3 X3 X10 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402aa;       (* arm_ADDS X10 X21 X20 *)
  0xd360fd51;       (* arm_LSR X17 X10 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0a0231;       (* arm_ADDS X17 X17 X10 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110063;       (* arm_SBCS X3 X3 X17 *)
  0xfa0500c4;       (* arm_SBCS X4 X6 X5 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402a6;       (* arm_ADDS X6 X21 X20 *)
  0xd360fcd1;       (* arm_LSR X17 X6 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140075;       (* arm_SUB X21 X3 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xab060231;       (* arm_ADDS X17 X17 X6 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13007f;       (* arm_CMP X3 X19 *)
  0xfa110083;       (* arm_SBCS X3 X4 X17 *)
  0xfa0501c4;       (* arm_SBCS X4 X14 X5 *)
  0xfa1f0021;       (* arm_SBCS X1 X1 XZR *)
  0xfa1f01e5;       (* arm_SBCS X5 X15 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f03ee;       (* arm_NGC X14 XZR *)
  0xab0b02ab;       (* arm_ADDS X11 X21 X11 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba0d0084;       (* arm_ADCS X4 X4 X13 *)
  0xba0c0021;       (* arm_ADCS X1 X1 X12 *)
  0xba0a00a5;       (* arm_ADCS X5 X5 X10 *)
  0xba0600e6;       (* arm_ADCS X6 X7 X6 *)
  0x9a1f01c7;       (* arm_ADC X7 X14 XZR *)
  0xeb08016a;       (* arm_SUBS X10 X11 X8 *)
  0xba080068;       (* arm_ADCS X8 X3 X8 *)
  0xba090089;       (* arm_ADCS X9 X4 X9 *)
  0xba1f002c;       (* arm_ADCS X12 X1 XZR *)
  0xba1f00ad;       (* arm_ADCS X13 X5 XZR *)
  0xba1f00ce;       (* arm_ADCS X14 X6 XZR *)
  0xfa1f00ff;       (* arm_SBCS XZR X7 XZR *)
  0x9a8a3167;       (* arm_CSEL X7 X11 X10 Condition_CC *)
  0x9a883063;       (* arm_CSEL X3 X3 X8 Condition_CC *)
  0x9a893084;       (* arm_CSEL X4 X4 X9 Condition_CC *)
  0x9a8c3021;       (* arm_CSEL X1 X1 X12 Condition_CC *)
  0x9a8d30a5;       (* arm_CSEL X5 X5 X13 Condition_CC *)
  0x9a8e30c6;       (* arm_CSEL X6 X6 X14 Condition_CC *)
  0xa9060fe7;       (* arm_STP X7 X3 SP (Immediate_Offset (iword (&96))) *)
  0xa90707e4;       (* arm_STP X4 X1 SP (Immediate_Offset (iword (&112))) *)
  0xa9081be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  0xa94313e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  0xa9441be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  0xa9451fe1;       (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&80))) *)
  0xb2407fe8;       (* arm_MOV X8 (rvalue (word 4294967295)) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0x9b047c6a;       (* arm_MUL X10 X3 X4 *)
  0x9b037c6b;       (* arm_MUL X11 X3 X3 *)
  0x9bc47c6c;       (* arm_UMULH X12 X3 X4 *)
  0x9bc37c6d;       (* arm_UMULH X13 X3 X3 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x9bc57c6f;       (* arm_UMULH X15 X3 X5 *)
  0xd3607d70;       (* arm_LSL X16 X11 32 *)
  0xab0c01cc;       (* arm_ADDS X12 X14 X12 *)
  0x9b067c6e;       (* arm_MUL X14 X3 X6 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9b017c6f;       (* arm_MUL X15 X3 X1 *)
  0x9bc67c71;       (* arm_UMULH X17 X3 X6 *)
  0xba1101ef;       (* arm_ADCS X15 X15 X17 *)
  0x9b077c71;       (* arm_MUL X17 X3 X7 *)
  0x9bc17c73;       (* arm_UMULH X19 X3 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9bc77c63;       (* arm_UMULH X3 X3 X7 *)
  0x9a1f0063;       (* arm_ADC X3 X3 XZR *)
  0x9b057c93;       (* arm_MUL X19 X4 X5 *)
  0xab1301ce;       (* arm_ADDS X14 X14 X19 *)
  0x9b067c93;       (* arm_MUL X19 X4 X6 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0x9b017c93;       (* arm_MUL X19 X4 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9b077c93;       (* arm_MUL X19 X4 X7 *)
  0xba130063;       (* arm_ADCS X3 X3 X19 *)
  0x9a1f03f3;       (* arm_ADC X19 XZR XZR *)
  0x9bc57c94;       (* arm_UMULH X20 X4 X5 *)
  0xab1401ef;       (* arm_ADDS X15 X15 X20 *)
  0x9bc67c94;       (* arm_UMULH X20 X4 X6 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9bc17c94;       (* arm_UMULH X20 X4 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9bc77c94;       (* arm_UMULH X20 X4 X7 *)
  0x9a140273;       (* arm_ADC X19 X19 X20 *)
  0x9b067cb4;       (* arm_MUL X20 X5 X6 *)
  0xab140231;       (* arm_ADDS X17 X17 X20 *)
  0x9b017cb4;       (* arm_MUL X20 X5 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9b077cb4;       (* arm_MUL X20 X5 X7 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc67cb5;       (* arm_UMULH X21 X5 X6 *)
  0xab150063;       (* arm_ADDS X3 X3 X21 *)
  0x9bc17cb5;       (* arm_UMULH X21 X5 X1 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9bc77cb5;       (* arm_UMULH X21 X5 X7 *)
  0x9a150294;       (* arm_ADC X20 X20 X21 *)
  0x9b017cd5;       (* arm_MUL X21 X6 X1 *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0x9b077cd5;       (* arm_MUL X21 X6 X7 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0x9bc17cd6;       (* arm_UMULH X22 X6 X1 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9bc77cd6;       (* arm_UMULH X22 X6 X7 *)
  0x9a1602b5;       (* arm_ADC X21 X21 X22 *)
  0x9b077c36;       (* arm_MUL X22 X1 X7 *)
  0xab1602b5;       (* arm_ADDS X21 X21 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0a014a;       (* arm_ADDS X10 X10 X10 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0xba0e01ce;       (* arm_ADCS X14 X14 X14 *)
  0xba0f01ef;       (* arm_ADCS X15 X15 X15 *)
  0xba110231;       (* arm_ADCS X17 X17 X17 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0xba130273;       (* arm_ADCS X19 X19 X19 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0xba1502b5;       (* arm_ADCS X21 X21 X21 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0x8b1702d6;       (* arm_ADD X22 X22 X23 *)
  0xba1602d6;       (* arm_ADCS X22 X22 X22 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9b047c98;       (* arm_MUL X24 X4 X4 *)
  0xab10016b;       (* arm_ADDS X11 X11 X16 *)
  0xd360fd79;       (* arm_LSR X25 X11 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xab0d014a;       (* arm_ADDS X10 X10 X13 *)
  0xba18018c;       (* arm_ADCS X12 X12 X24 *)
  0xba0401c4;       (* arm_ADCS X4 X14 X4 *)
  0x9b057cad;       (* arm_MUL X13 X5 X5 *)
  0xba0d01ed;       (* arm_ADCS X13 X15 X13 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0xba050225;       (* arm_ADCS X5 X17 X5 *)
  0x9b067cce;       (* arm_MUL X14 X6 X6 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xba060266;       (* arm_ADCS X6 X19 X6 *)
  0x9b017c2e;       (* arm_MUL X14 X1 X1 *)
  0xba0e028e;       (* arm_ADCS X14 X20 X14 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xba0102a1;       (* arm_ADCS X1 X21 X1 *)
  0x9b077cef;       (* arm_MUL X15 X7 X7 *)
  0xba0f02cf;       (* arm_ADCS X15 X22 X15 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x9a0702e7;       (* arm_ADC X7 X23 X7 *)
  0xcb100151;       (* arm_SUB X17 X10 X16 *)
  0x8b1a0231;       (* arm_ADD X17 X17 X26 *)
  0xeb1a0210;       (* arm_SUBS X16 X16 X26 *)
  0xda1f0333;       (* arm_SBC X19 X25 XZR *)
  0xd3607e34;       (* arm_LSL X20 X17 32 *)
  0xab0b0273;       (* arm_ADDS X19 X19 X11 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0xeb10015f;       (* arm_CMP X10 X16 *)
  0xfa13018a;       (* arm_SBCS X10 X12 X19 *)
  0xfa150084;       (* arm_SBCS X4 X4 X21 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab140230;       (* arm_ADDS X16 X17 X20 *)
  0xd360fe11;       (* arm_LSR X17 X16 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140155;       (* arm_SUB X21 X10 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab100231;       (* arm_ADDS X17 X17 X16 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13015f;       (* arm_CMP X10 X19 *)
  0xfa110084;       (* arm_SBCS X4 X4 X17 *)
  0xfa0c01aa;       (* arm_SBCS X10 X13 X12 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab1402ad;       (* arm_ADDS X13 X21 X20 *)
  0xd360fdb1;       (* arm_LSR X17 X13 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0d0231;       (* arm_ADDS X17 X17 X13 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110144;       (* arm_SBCS X4 X10 X17 *)
  0xfa0c00a5;       (* arm_SBCS X5 X5 X12 *)
  0x9a9f27ea;       (* arm_CSET X10 Condition_CC *)
  0xab1402ac;       (* arm_ADDS X12 X21 X20 *)
  0xd360fd91;       (* arm_LSR X17 X12 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0c0231;       (* arm_ADDS X17 X17 X12 *)
  0x9a1f014a;       (* arm_ADC X10 X10 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa1100a4;       (* arm_SBCS X4 X5 X17 *)
  0xfa0a0063;       (* arm_SBCS X3 X3 X10 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402aa;       (* arm_ADDS X10 X21 X20 *)
  0xd360fd51;       (* arm_LSR X17 X10 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0a0231;       (* arm_ADDS X17 X17 X10 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110063;       (* arm_SBCS X3 X3 X17 *)
  0xfa0500c4;       (* arm_SBCS X4 X6 X5 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402a6;       (* arm_ADDS X6 X21 X20 *)
  0xd360fcd1;       (* arm_LSR X17 X6 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140075;       (* arm_SUB X21 X3 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xab060231;       (* arm_ADDS X17 X17 X6 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13007f;       (* arm_CMP X3 X19 *)
  0xfa110083;       (* arm_SBCS X3 X4 X17 *)
  0xfa0501c4;       (* arm_SBCS X4 X14 X5 *)
  0xfa1f0021;       (* arm_SBCS X1 X1 XZR *)
  0xfa1f01e5;       (* arm_SBCS X5 X15 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f03ee;       (* arm_NGC X14 XZR *)
  0xab0b02ab;       (* arm_ADDS X11 X21 X11 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba0d0084;       (* arm_ADCS X4 X4 X13 *)
  0xba0c0021;       (* arm_ADCS X1 X1 X12 *)
  0xba0a00a5;       (* arm_ADCS X5 X5 X10 *)
  0xba0600e6;       (* arm_ADCS X6 X7 X6 *)
  0x9a1f01c7;       (* arm_ADC X7 X14 XZR *)
  0xeb08016a;       (* arm_SUBS X10 X11 X8 *)
  0xba080068;       (* arm_ADCS X8 X3 X8 *)
  0xba090089;       (* arm_ADCS X9 X4 X9 *)
  0xba1f002c;       (* arm_ADCS X12 X1 XZR *)
  0xba1f00ad;       (* arm_ADCS X13 X5 XZR *)
  0xba1f00ce;       (* arm_ADCS X14 X6 XZR *)
  0xfa1f00ff;       (* arm_SBCS XZR X7 XZR *)
  0x9a8a3167;       (* arm_CSEL X7 X11 X10 Condition_CC *)
  0x9a883063;       (* arm_CSEL X3 X3 X8 Condition_CC *)
  0x9a893084;       (* arm_CSEL X4 X4 X9 Condition_CC *)
  0x9a8c3021;       (* arm_CSEL X1 X1 X12 Condition_CC *)
  0x9a8d30a5;       (* arm_CSEL X5 X5 X13 Condition_CC *)
  0x9a8e30c6;       (* arm_CSEL X6 X6 X14 Condition_CC *)
  0xa9120fe7;       (* arm_STP X7 X3 SP (Immediate_Offset (iword (&288))) *)
  0xa91307e4;       (* arm_STP X4 X1 SP (Immediate_Offset (iword (&304))) *)
  0xa9141be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  0xa94607e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  0xb2407fe6;       (* arm_MOV X6 (rvalue (word 4294967295)) *)
  0xeb0000c6;       (* arm_SUBS X6 X6 X0 *)
  0xb2607fe7;       (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  0xfa0100e7;       (* arm_SBCS X7 X7 X1 *)
  0xa94707e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&112))) *)
  0x92800028;       (* arm_MOVN X8 (word 1) 0 *)
  0xfa000108;       (* arm_SBCS X8 X8 X0 *)
  0x9280000d;       (* arm_MOVN X13 (word 0) 0 *)
  0xfa0101a9;       (* arm_SBCS X9 X13 X1 *)
  0xa94807e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  0xfa0001aa;       (* arm_SBCS X10 X13 X0 *)
  0xda0101ab;       (* arm_SBC X11 X13 X1 *)
  0xd280012c;       (* arm_MOV X12 (rvalue (word 9)) *)
  0x9b067d80;       (* arm_MUL X0 X12 X6 *)
  0x9b077d81;       (* arm_MUL X1 X12 X7 *)
  0x9b087d82;       (* arm_MUL X2 X12 X8 *)
  0x9b097d83;       (* arm_MUL X3 X12 X9 *)
  0x9b0a7d84;       (* arm_MUL X4 X12 X10 *)
  0x9b0b7d85;       (* arm_MUL X5 X12 X11 *)
  0x9bc67d86;       (* arm_UMULH X6 X12 X6 *)
  0x9bc77d87;       (* arm_UMULH X7 X12 X7 *)
  0x9bc87d88;       (* arm_UMULH X8 X12 X8 *)
  0x9bc97d89;       (* arm_UMULH X9 X12 X9 *)
  0x9bca7d8a;       (* arm_UMULH X10 X12 X10 *)
  0x9bcb7d8c;       (* arm_UMULH X12 X12 X11 *)
  0xab060021;       (* arm_ADDS X1 X1 X6 *)
  0xba070042;       (* arm_ADCS X2 X2 X7 *)
  0xba080063;       (* arm_ADCS X3 X3 X8 *)
  0xba090084;       (* arm_ADCS X4 X4 X9 *)
  0xba0a00a5;       (* arm_ADCS X5 X5 X10 *)
  0xd2800026;       (* arm_MOV X6 (rvalue (word 1)) *)
  0x9a060186;       (* arm_ADC X6 X12 X6 *)
  0xa94927e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  0xa94a2fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&160))) *)
  0xa94b37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&176))) *)
  0xd280018e;       (* arm_MOV X14 (rvalue (word 12)) *)
  0x9b087dcf;       (* arm_MUL X15 X14 X8 *)
  0x9bc87dc8;       (* arm_UMULH X8 X14 X8 *)
  0xab0f0000;       (* arm_ADDS X0 X0 X15 *)
  0x9b097dcf;       (* arm_MUL X15 X14 X9 *)
  0x9bc97dc9;       (* arm_UMULH X9 X14 X9 *)
  0xba0f0021;       (* arm_ADCS X1 X1 X15 *)
  0x9b0a7dcf;       (* arm_MUL X15 X14 X10 *)
  0x9bca7dca;       (* arm_UMULH X10 X14 X10 *)
  0xba0f0042;       (* arm_ADCS X2 X2 X15 *)
  0x9b0b7dcf;       (* arm_MUL X15 X14 X11 *)
  0x9bcb7dcb;       (* arm_UMULH X11 X14 X11 *)
  0xba0f0063;       (* arm_ADCS X3 X3 X15 *)
  0x9b0c7dcf;       (* arm_MUL X15 X14 X12 *)
  0x9bcc7dcc;       (* arm_UMULH X12 X14 X12 *)
  0xba0f0084;       (* arm_ADCS X4 X4 X15 *)
  0x9b0d7dcf;       (* arm_MUL X15 X14 X13 *)
  0x9bcd7dcd;       (* arm_UMULH X13 X14 X13 *)
  0xba0f00a5;       (* arm_ADCS X5 X5 X15 *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0xab080021;       (* arm_ADDS X1 X1 X8 *)
  0xba090042;       (* arm_ADCS X2 X2 X9 *)
  0xba0a0063;       (* arm_ADCS X3 X3 X10 *)
  0xba0b0084;       (* arm_ADCS X4 X4 X11 *)
  0xba0c00a5;       (* arm_ADCS X5 X5 X12 *)
  0xba0d00c6;       (* arm_ADCS X6 X6 X13 *)
  0xd3607cc7;       (* arm_LSL X7 X6 32 *)
  0xeb0700c8;       (* arm_SUBS X8 X6 X7 *)
  0xda1f00e7;       (* arm_SBC X7 X7 XZR *)
  0xab080000;       (* arm_ADDS X0 X0 X8 *)
  0xba070021;       (* arm_ADCS X1 X1 X7 *)
  0xba060042;       (* arm_ADCS X2 X2 X6 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0xda9f23e6;       (* arm_CSETM X6 Condition_CC *)
  0xb2407fe7;       (* arm_MOV X7 (rvalue (word 4294967295)) *)
  0x8a0600e7;       (* arm_AND X7 X7 X6 *)
  0xab070000;       (* arm_ADDS X0 X0 X7 *)
  0xca0600e7;       (* arm_EOR X7 X7 X6 *)
  0xba070021;       (* arm_ADCS X1 X1 X7 *)
  0x92800027;       (* arm_MOVN X7 (word 1) 0 *)
  0x8a0600e7;       (* arm_AND X7 X7 X6 *)
  0xba070042;       (* arm_ADCS X2 X2 X7 *)
  0xba060063;       (* arm_ADCS X3 X3 X6 *)
  0xba060084;       (* arm_ADCS X4 X4 X6 *)
  0x9a0600a5;       (* arm_ADC X5 X5 X6 *)
  0xa90307e0;       (* arm_STP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  0xa9040fe2;       (* arm_STP X2 X3 SP (Immediate_Offset (iword (&64))) *)
  0xa90517e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&80))) *)
  0xa9521be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  0xa9400fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  0xeb0400a5;       (* arm_SUBS X5 X5 X4 *)
  0xfa0300c6;       (* arm_SBCS X6 X6 X3 *)
  0xa95323e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  0xa9410fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  0xfa0400e7;       (* arm_SBCS X7 X7 X4 *)
  0xfa030108;       (* arm_SBCS X8 X8 X3 *)
  0xa9542be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&320))) *)
  0xa9420fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  0xfa040129;       (* arm_SBCS X9 X9 X4 *)
  0xfa03014a;       (* arm_SBCS X10 X10 X3 *)
  0xda9f23e3;       (* arm_CSETM X3 Condition_CC *)
  0xb2407fe4;       (* arm_MOV X4 (rvalue (word 4294967295)) *)
  0x8a030084;       (* arm_AND X4 X4 X3 *)
  0xab0400a5;       (* arm_ADDS X5 X5 X4 *)
  0xca030084;       (* arm_EOR X4 X4 X3 *)
  0xba0400c6;       (* arm_ADCS X6 X6 X4 *)
  0x92800024;       (* arm_MOVN X4 (word 1) 0 *)
  0x8a030084;       (* arm_AND X4 X4 X3 *)
  0xba0400e7;       (* arm_ADCS X7 X7 X4 *)
  0xba030108;       (* arm_ADCS X8 X8 X3 *)
  0xba030129;       (* arm_ADCS X9 X9 X3 *)
  0x9a03014a;       (* arm_ADC X10 X10 X3 *)
  0xa9061be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  0xa90723e7;       (* arm_STP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  0xa9082be9;       (* arm_STP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  0xa94c13e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  0xa94d1be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  0xa94e1fe1;       (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&224))) *)
  0xb2407fe8;       (* arm_MOV X8 (rvalue (word 4294967295)) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0x9b047c6a;       (* arm_MUL X10 X3 X4 *)
  0x9b037c6b;       (* arm_MUL X11 X3 X3 *)
  0x9bc47c6c;       (* arm_UMULH X12 X3 X4 *)
  0x9bc37c6d;       (* arm_UMULH X13 X3 X3 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x9bc57c6f;       (* arm_UMULH X15 X3 X5 *)
  0xd3607d70;       (* arm_LSL X16 X11 32 *)
  0xab0c01cc;       (* arm_ADDS X12 X14 X12 *)
  0x9b067c6e;       (* arm_MUL X14 X3 X6 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9b017c6f;       (* arm_MUL X15 X3 X1 *)
  0x9bc67c71;       (* arm_UMULH X17 X3 X6 *)
  0xba1101ef;       (* arm_ADCS X15 X15 X17 *)
  0x9b077c71;       (* arm_MUL X17 X3 X7 *)
  0x9bc17c73;       (* arm_UMULH X19 X3 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9bc77c63;       (* arm_UMULH X3 X3 X7 *)
  0x9a1f0063;       (* arm_ADC X3 X3 XZR *)
  0x9b057c93;       (* arm_MUL X19 X4 X5 *)
  0xab1301ce;       (* arm_ADDS X14 X14 X19 *)
  0x9b067c93;       (* arm_MUL X19 X4 X6 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0x9b017c93;       (* arm_MUL X19 X4 X1 *)
  0xba130231;       (* arm_ADCS X17 X17 X19 *)
  0x9b077c93;       (* arm_MUL X19 X4 X7 *)
  0xba130063;       (* arm_ADCS X3 X3 X19 *)
  0x9a1f03f3;       (* arm_ADC X19 XZR XZR *)
  0x9bc57c94;       (* arm_UMULH X20 X4 X5 *)
  0xab1401ef;       (* arm_ADDS X15 X15 X20 *)
  0x9bc67c94;       (* arm_UMULH X20 X4 X6 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9bc17c94;       (* arm_UMULH X20 X4 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9bc77c94;       (* arm_UMULH X20 X4 X7 *)
  0x9a140273;       (* arm_ADC X19 X19 X20 *)
  0x9b067cb4;       (* arm_MUL X20 X5 X6 *)
  0xab140231;       (* arm_ADDS X17 X17 X20 *)
  0x9b017cb4;       (* arm_MUL X20 X5 X1 *)
  0xba140063;       (* arm_ADCS X3 X3 X20 *)
  0x9b077cb4;       (* arm_MUL X20 X5 X7 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc67cb5;       (* arm_UMULH X21 X5 X6 *)
  0xab150063;       (* arm_ADDS X3 X3 X21 *)
  0x9bc17cb5;       (* arm_UMULH X21 X5 X1 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9bc77cb5;       (* arm_UMULH X21 X5 X7 *)
  0x9a150294;       (* arm_ADC X20 X20 X21 *)
  0x9b017cd5;       (* arm_MUL X21 X6 X1 *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0x9b077cd5;       (* arm_MUL X21 X6 X7 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0x9bc17cd6;       (* arm_UMULH X22 X6 X1 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9bc77cd6;       (* arm_UMULH X22 X6 X7 *)
  0x9a1602b5;       (* arm_ADC X21 X21 X22 *)
  0x9b077c36;       (* arm_MUL X22 X1 X7 *)
  0xab1602b5;       (* arm_ADDS X21 X21 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0a014a;       (* arm_ADDS X10 X10 X10 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0xba0e01ce;       (* arm_ADCS X14 X14 X14 *)
  0xba0f01ef;       (* arm_ADCS X15 X15 X15 *)
  0xba110231;       (* arm_ADCS X17 X17 X17 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0xba130273;       (* arm_ADCS X19 X19 X19 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0xba1502b5;       (* arm_ADCS X21 X21 X21 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0x8b1702d6;       (* arm_ADD X22 X22 X23 *)
  0xba1602d6;       (* arm_ADCS X22 X22 X22 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9b047c98;       (* arm_MUL X24 X4 X4 *)
  0xab10016b;       (* arm_ADDS X11 X11 X16 *)
  0xd360fd79;       (* arm_LSR X25 X11 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xab0d014a;       (* arm_ADDS X10 X10 X13 *)
  0xba18018c;       (* arm_ADCS X12 X12 X24 *)
  0xba0401c4;       (* arm_ADCS X4 X14 X4 *)
  0x9b057cad;       (* arm_MUL X13 X5 X5 *)
  0xba0d01ed;       (* arm_ADCS X13 X15 X13 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0xba050225;       (* arm_ADCS X5 X17 X5 *)
  0x9b067cce;       (* arm_MUL X14 X6 X6 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xba060266;       (* arm_ADCS X6 X19 X6 *)
  0x9b017c2e;       (* arm_MUL X14 X1 X1 *)
  0xba0e028e;       (* arm_ADCS X14 X20 X14 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xba0102a1;       (* arm_ADCS X1 X21 X1 *)
  0x9b077cef;       (* arm_MUL X15 X7 X7 *)
  0xba0f02cf;       (* arm_ADCS X15 X22 X15 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x9a0702e7;       (* arm_ADC X7 X23 X7 *)
  0xcb100151;       (* arm_SUB X17 X10 X16 *)
  0x8b1a0231;       (* arm_ADD X17 X17 X26 *)
  0xeb1a0210;       (* arm_SUBS X16 X16 X26 *)
  0xda1f0333;       (* arm_SBC X19 X25 XZR *)
  0xd3607e34;       (* arm_LSL X20 X17 32 *)
  0xab0b0273;       (* arm_ADDS X19 X19 X11 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0xeb10015f;       (* arm_CMP X10 X16 *)
  0xfa13018a;       (* arm_SBCS X10 X12 X19 *)
  0xfa150084;       (* arm_SBCS X4 X4 X21 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab140230;       (* arm_ADDS X16 X17 X20 *)
  0xd360fe11;       (* arm_LSR X17 X16 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140155;       (* arm_SUB X21 X10 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab100231;       (* arm_ADDS X17 X17 X16 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13015f;       (* arm_CMP X10 X19 *)
  0xfa110084;       (* arm_SBCS X4 X4 X17 *)
  0xfa0c01aa;       (* arm_SBCS X10 X13 X12 *)
  0x9a9f27ec;       (* arm_CSET X12 Condition_CC *)
  0xab1402ad;       (* arm_ADDS X13 X21 X20 *)
  0xd360fdb1;       (* arm_LSR X17 X13 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0d0231;       (* arm_ADDS X17 X17 X13 *)
  0x9a1f018c;       (* arm_ADC X12 X12 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110144;       (* arm_SBCS X4 X10 X17 *)
  0xfa0c00a5;       (* arm_SBCS X5 X5 X12 *)
  0x9a9f27ea;       (* arm_CSET X10 Condition_CC *)
  0xab1402ac;       (* arm_ADDS X12 X21 X20 *)
  0xd360fd91;       (* arm_LSR X17 X12 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0c0231;       (* arm_ADDS X17 X17 X12 *)
  0x9a1f014a;       (* arm_ADC X10 X10 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa1100a4;       (* arm_SBCS X4 X5 X17 *)
  0xfa0a0063;       (* arm_SBCS X3 X3 X10 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402aa;       (* arm_ADDS X10 X21 X20 *)
  0xd360fd51;       (* arm_LSR X17 X10 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140095;       (* arm_SUB X21 X4 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xd3607eb4;       (* arm_LSL X20 X21 32 *)
  0xab0a0231;       (* arm_ADDS X17 X17 X10 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13009f;       (* arm_CMP X4 X19 *)
  0xfa110063;       (* arm_SBCS X3 X3 X17 *)
  0xfa0500c4;       (* arm_SBCS X4 X6 X5 *)
  0x9a9f27e5;       (* arm_CSET X5 Condition_CC *)
  0xab1402a6;       (* arm_ADDS X6 X21 X20 *)
  0xd360fcd1;       (* arm_LSR X17 X6 32 *)
  0x9a913633;       (* arm_CINC X19 X17 Condition_CS *)
  0xcb140075;       (* arm_SUB X21 X3 X20 *)
  0x8b1302b5;       (* arm_ADD X21 X21 X19 *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda1f0231;       (* arm_SBC X17 X17 XZR *)
  0xab060231;       (* arm_ADDS X17 X17 X6 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xeb13007f;       (* arm_CMP X3 X19 *)
  0xfa110083;       (* arm_SBCS X3 X4 X17 *)
  0xfa0501c4;       (* arm_SBCS X4 X14 X5 *)
  0xfa1f0021;       (* arm_SBCS X1 X1 XZR *)
  0xfa1f01e5;       (* arm_SBCS X5 X15 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f03ee;       (* arm_NGC X14 XZR *)
  0xab0b02ab;       (* arm_ADDS X11 X21 X11 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba0d0084;       (* arm_ADCS X4 X4 X13 *)
  0xba0c0021;       (* arm_ADCS X1 X1 X12 *)
  0xba0a00a5;       (* arm_ADCS X5 X5 X10 *)
  0xba0600e6;       (* arm_ADCS X6 X7 X6 *)
  0x9a1f01c7;       (* arm_ADC X7 X14 XZR *)
  0xeb08016a;       (* arm_SUBS X10 X11 X8 *)
  0xba080068;       (* arm_ADCS X8 X3 X8 *)
  0xba090089;       (* arm_ADCS X9 X4 X9 *)
  0xba1f002c;       (* arm_ADCS X12 X1 XZR *)
  0xba1f00ad;       (* arm_ADCS X13 X5 XZR *)
  0xba1f00ce;       (* arm_ADCS X14 X6 XZR *)
  0xfa1f00ff;       (* arm_SBCS XZR X7 XZR *)
  0x9a8a3167;       (* arm_CSEL X7 X11 X10 Condition_CC *)
  0x9a883063;       (* arm_CSEL X3 X3 X8 Condition_CC *)
  0x9a893084;       (* arm_CSEL X4 X4 X9 Condition_CC *)
  0x9a8c3021;       (* arm_CSEL X1 X1 X12 Condition_CC *)
  0x9a8d30a5;       (* arm_CSEL X5 X5 X13 Condition_CC *)
  0x9a8e30c6;       (* arm_CSEL X6 X6 X14 Condition_CC *)
  0xa9000fe7;       (* arm_STP X7 X3 SP (Immediate_Offset (iword (&0))) *)
  0xa90107e4;       (* arm_STP X4 X1 SP (Immediate_Offset (iword (&16))) *)
  0xa9021be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  0xa94313e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  0xf9407be5;       (* arm_LDR X5 SP (Immediate_Offset (word 240)) *)
  0xf9407fe6;       (* arm_LDR X6 SP (Immediate_Offset (word 248)) *)
  0xb2407fe7;       (* arm_MOV X7 (rvalue (word 4294967295)) *)
  0xd2800028;       (* arm_MOV X8 (rvalue (word 1)) *)
  0xa9442be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&64))) *)
  0xa9452fe1;       (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&80))) *)
  0xf94083ec;       (* arm_LDR X12 SP (Immediate_Offset (word 256)) *)
  0xf94087ed;       (* arm_LDR X13 SP (Immediate_Offset (word 264)) *)
  0xf9408bee;       (* arm_LDR X14 SP (Immediate_Offset (word 272)) *)
  0xf9408fe2;       (* arm_LDR X2 SP (Immediate_Offset (word 280)) *)
  0x9b057c6f;       (* arm_MUL X15 X3 X5 *)
  0x9bc57c70;       (* arm_UMULH X16 X3 X5 *)
  0x9b057c91;       (* arm_MUL X17 X4 X5 *)
  0x9bc57c93;       (* arm_UMULH X19 X4 X5 *)
  0x9b057d34;       (* arm_MUL X20 X9 X5 *)
  0xd3607df5;       (* arm_LSL X21 X15 32 *)
  0x9b067c76;       (* arm_MUL X22 X3 X6 *)
  0x9bc57d37;       (* arm_UMULH X23 X9 X5 *)
  0x9b067c98;       (* arm_MUL X24 X4 X6 *)
  0xab100230;       (* arm_ADDS X16 X17 X16 *)
  0xba130291;       (* arm_ADCS X17 X20 X19 *)
  0x9b057d53;       (* arm_MUL X19 X10 X5 *)
  0xba170273;       (* arm_ADCS X19 X19 X23 *)
  0x9b057c34;       (* arm_MUL X20 X1 X5 *)
  0x9bc57d57;       (* arm_UMULH X23 X10 X5 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9b057d77;       (* arm_MUL X23 X11 X5 *)
  0x9bc57c39;       (* arm_UMULH X25 X1 X5 *)
  0xba1902f7;       (* arm_ADCS X23 X23 X25 *)
  0x9bc57d65;       (* arm_UMULH X5 X11 X5 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xab1501ef;       (* arm_ADDS X15 X15 X21 *)
  0xd360fdf9;       (* arm_LSR X25 X15 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc67c7b;       (* arm_UMULH X27 X3 X6 *)
  0xcb15021c;       (* arm_SUB X28 X16 X21 *)
  0xeb1a02b5;       (* arm_SUBS X21 X21 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a039a;       (* arm_ADD X26 X28 X26 *)
  0xab0f0339;       (* arm_ADDS X25 X25 X15 *)
  0x9a1f03fc;       (* arm_ADC X28 XZR XZR *)
  0xeb15021f;       (* arm_CMP X16 X21 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1c0271;       (* arm_SBCS X17 X19 X28 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0xab160355;       (* arm_ADDS X21 X26 X22 *)
  0xba180210;       (* arm_ADCS X16 X16 X24 *)
  0x9b067d36;       (* arm_MUL X22 X9 X6 *)
  0xba160231;       (* arm_ADCS X17 X17 X22 *)
  0x9b067d56;       (* arm_MUL X22 X10 X6 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b067c36;       (* arm_MUL X22 X1 X6 *)
  0xba1602f6;       (* arm_ADCS X22 X23 X22 *)
  0x9b067d77;       (* arm_MUL X23 X11 X6 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9bc67c98;       (* arm_UMULH X24 X4 X6 *)
  0x9b0c7c79;       (* arm_MUL X25 X3 X12 *)
  0xab1b0210;       (* arm_ADDS X16 X16 X27 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9bc67d38;       (* arm_UMULH X24 X9 X6 *)
  0xba180294;       (* arm_ADCS X20 X20 X24 *)
  0x9bc67d58;       (* arm_UMULH X24 X10 X6 *)
  0xba1802d6;       (* arm_ADCS X22 X22 X24 *)
  0x9bc67c38;       (* arm_UMULH X24 X1 X6 *)
  0xba1800a5;       (* arm_ADCS X5 X5 X24 *)
  0x9bc67d66;       (* arm_UMULH X6 X11 X6 *)
  0x9a0602e6;       (* arm_ADC X6 X23 X6 *)
  0x9b0c7c97;       (* arm_MUL X23 X4 X12 *)
  0xd3607eb8;       (* arm_LSL X24 X21 32 *)
  0xab1802b5;       (* arm_ADDS X21 X21 X24 *)
  0xd360feba;       (* arm_LSR X26 X21 32 *)
  0x9a9a375b;       (* arm_CINC X27 X26 Condition_CS *)
  0xcb18021c;       (* arm_SUB X28 X16 X24 *)
  0xeb1b0318;       (* arm_SUBS X24 X24 X27 *)
  0xda1f035a;       (* arm_SBC X26 X26 XZR *)
  0x8b1b039b;       (* arm_ADD X27 X28 X27 *)
  0xab15035a;       (* arm_ADDS X26 X26 X21 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa1a0230;       (* arm_SBCS X16 X17 X26 *)
  0xfa130291;       (* arm_SBCS X17 X20 X19 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0xab190374;       (* arm_ADDS X20 X27 X25 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0c7d37;       (* arm_MUL X23 X9 X12 *)
  0xba170231;       (* arm_ADCS X17 X17 X23 *)
  0x9b0c7d57;       (* arm_MUL X23 X10 X12 *)
  0xba1702d6;       (* arm_ADCS X22 X22 X23 *)
  0x9b0c7c37;       (* arm_MUL X23 X1 X12 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0c7d77;       (* arm_MUL X23 X11 X12 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e98;       (* arm_LSL X24 X20 32 *)
  0xab180294;       (* arm_ADDS X20 X20 X24 *)
  0xd360fe99;       (* arm_LSR X25 X20 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bcc7c7b;       (* arm_UMULH X27 X3 X12 *)
  0xab1b0210;       (* arm_ADDS X16 X16 X27 *)
  0x9bcc7c9b;       (* arm_UMULH X27 X4 X12 *)
  0xba1b0231;       (* arm_ADCS X17 X17 X27 *)
  0x9bcc7d3b;       (* arm_UMULH X27 X9 X12 *)
  0xba1b02d6;       (* arm_ADCS X22 X22 X27 *)
  0x9bcc7d5b;       (* arm_UMULH X27 X10 X12 *)
  0xba1b00a5;       (* arm_ADCS X5 X5 X27 *)
  0x9bcc7c3b;       (* arm_UMULH X27 X1 X12 *)
  0xba1b00c6;       (* arm_ADCS X6 X6 X27 *)
  0x9bcc7d6c;       (* arm_UMULH X12 X11 X12 *)
  0x9a0c02ec;       (* arm_ADC X12 X23 X12 *)
  0xcb180217;       (* arm_SUB X23 X16 X24 *)
  0xeb1a0318;       (* arm_SUBS X24 X24 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a02f7;       (* arm_ADD X23 X23 X26 *)
  0xab140339;       (* arm_ADDS X25 X25 X20 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1302d1;       (* arm_SBCS X17 X22 X19 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0x9b0d7c76;       (* arm_MUL X22 X3 X13 *)
  0xab1602f6;       (* arm_ADDS X22 X23 X22 *)
  0x9b0d7c97;       (* arm_MUL X23 X4 X13 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0d7d37;       (* arm_MUL X23 X9 X13 *)
  0xba170231;       (* arm_ADCS X17 X17 X23 *)
  0x9b0d7d57;       (* arm_MUL X23 X10 X13 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0d7c37;       (* arm_MUL X23 X1 X13 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b0d7d77;       (* arm_MUL X23 X11 X13 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9b0e7c78;       (* arm_MUL X24 X3 X14 *)
  0x9bcd7c79;       (* arm_UMULH X25 X3 X13 *)
  0xab190210;       (* arm_ADDS X16 X16 X25 *)
  0x9bcd7c99;       (* arm_UMULH X25 X4 X13 *)
  0xba190231;       (* arm_ADCS X17 X17 X25 *)
  0x9bcd7d39;       (* arm_UMULH X25 X9 X13 *)
  0xba1900a5;       (* arm_ADCS X5 X5 X25 *)
  0x9bcd7d59;       (* arm_UMULH X25 X10 X13 *)
  0xba1900c6;       (* arm_ADCS X6 X6 X25 *)
  0x9bcd7c39;       (* arm_UMULH X25 X1 X13 *)
  0xba19018c;       (* arm_ADCS X12 X12 X25 *)
  0x9bcd7d6d;       (* arm_UMULH X13 X11 X13 *)
  0x9a0d02ed;       (* arm_ADC X13 X23 X13 *)
  0xd3607ed7;       (* arm_LSL X23 X22 32 *)
  0xab1702d6;       (* arm_ADDS X22 X22 X23 *)
  0xd360fed9;       (* arm_LSR X25 X22 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0xcb17021b;       (* arm_SUB X27 X16 X23 *)
  0xeb1a02f7;       (* arm_SUBS X23 X23 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a037a;       (* arm_ADD X26 X27 X26 *)
  0xab160339;       (* arm_ADDS X25 X25 X22 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb17021f;       (* arm_CMP X16 X23 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1300a5;       (* arm_SBCS X5 X5 X19 *)
  0x9a9f27f1;       (* arm_CSET X17 Condition_CC *)
  0xab180353;       (* arm_ADDS X19 X26 X24 *)
  0x9b0e7c97;       (* arm_MUL X23 X4 X14 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0e7d37;       (* arm_MUL X23 X9 X14 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0e7d57;       (* arm_MUL X23 X10 X14 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b0e7c37;       (* arm_MUL X23 X1 X14 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9b0e7d77;       (* arm_MUL X23 X11 X14 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e78;       (* arm_LSL X24 X19 32 *)
  0xab180273;       (* arm_ADDS X19 X19 X24 *)
  0xd360fe79;       (* arm_LSR X25 X19 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9b027c7b;       (* arm_MUL X27 X3 X2 *)
  0x9bce7c7c;       (* arm_UMULH X28 X3 X14 *)
  0x9bc27c63;       (* arm_UMULH X3 X3 X2 *)
  0xab1c0210;       (* arm_ADDS X16 X16 X28 *)
  0x9bce7c9c;       (* arm_UMULH X28 X4 X14 *)
  0xba1c00a5;       (* arm_ADCS X5 X5 X28 *)
  0x9bce7d3c;       (* arm_UMULH X28 X9 X14 *)
  0xba1c00c6;       (* arm_ADCS X6 X6 X28 *)
  0x9bce7d5c;       (* arm_UMULH X28 X10 X14 *)
  0xba1c018c;       (* arm_ADCS X12 X12 X28 *)
  0x9bce7c3c;       (* arm_UMULH X28 X1 X14 *)
  0xba1c01ad;       (* arm_ADCS X13 X13 X28 *)
  0x9bce7d6e;       (* arm_UMULH X14 X11 X14 *)
  0x9a0e02ee;       (* arm_ADC X14 X23 X14 *)
  0xcb180217;       (* arm_SUB X23 X16 X24 *)
  0xeb1a0318;       (* arm_SUBS X24 X24 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a02f7;       (* arm_ADD X23 X23 X26 *)
  0xab130339;       (* arm_ADDS X25 X25 X19 *)
  0x9a1f0231;       (* arm_ADC X17 X17 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa1900a5;       (* arm_SBCS X5 X5 X25 *)
  0xfa1100c6;       (* arm_SBCS X6 X6 X17 *)
  0x9a9f27f0;       (* arm_CSET X16 Condition_CC *)
  0xab1b02f1;       (* arm_ADDS X17 X23 X27 *)
  0x9b027c97;       (* arm_MUL X23 X4 X2 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b027d37;       (* arm_MUL X23 X9 X2 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b027d57;       (* arm_MUL X23 X10 X2 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9b027c37;       (* arm_MUL X23 X1 X2 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9b027d77;       (* arm_MUL X23 X11 X2 *)
  0xba1701ce;       (* arm_ADCS X14 X14 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e38;       (* arm_LSL X24 X17 32 *)
  0xab180231;       (* arm_ADDS X17 X17 X24 *)
  0xd360fe39;       (* arm_LSR X25 X17 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0xab0300a3;       (* arm_ADDS X3 X5 X3 *)
  0xba0400c4;       (* arm_ADCS X4 X6 X4 *)
  0x9bc27d25;       (* arm_UMULH X5 X9 X2 *)
  0xba050185;       (* arm_ADCS X5 X12 X5 *)
  0x9bc27d46;       (* arm_UMULH X6 X10 X2 *)
  0xba0601a6;       (* arm_ADCS X6 X13 X6 *)
  0x9bc27c21;       (* arm_UMULH X1 X1 X2 *)
  0xba0101c1;       (* arm_ADCS X1 X14 X1 *)
  0x9bc27d62;       (* arm_UMULH X2 X11 X2 *)
  0x9a0202e2;       (* arm_ADC X2 X23 X2 *)
  0xcb180069;       (* arm_SUB X9 X3 X24 *)
  0xeb1a030a;       (* arm_SUBS X10 X24 X26 *)
  0xda1f032b;       (* arm_SBC X11 X25 XZR *)
  0x8b1a0129;       (* arm_ADD X9 X9 X26 *)
  0xab11016b;       (* arm_ADDS X11 X11 X17 *)
  0x9a1f020c;       (* arm_ADC X12 X16 XZR *)
  0xeb0a007f;       (* arm_CMP X3 X10 *)
  0xfa0b0083;       (* arm_SBCS X3 X4 X11 *)
  0xfa0c00a4;       (* arm_SBCS X4 X5 X12 *)
  0xfa1f00c5;       (* arm_SBCS X5 X6 XZR *)
  0xfa1f0021;       (* arm_SBCS X1 X1 XZR *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f03e6;       (* arm_NGC X6 XZR *)
  0xab0f0129;       (* arm_ADDS X9 X9 X15 *)
  0xba150063;       (* arm_ADCS X3 X3 X21 *)
  0xba140084;       (* arm_ADCS X4 X4 X20 *)
  0xba1600a5;       (* arm_ADCS X5 X5 X22 *)
  0xba130021;       (* arm_ADCS X1 X1 X19 *)
  0xba110042;       (* arm_ADCS X2 X2 X17 *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0xeb07012a;       (* arm_SUBS X10 X9 X7 *)
  0xba070067;       (* arm_ADCS X7 X3 X7 *)
  0xba080088;       (* arm_ADCS X8 X4 X8 *)
  0xba1f00ab;       (* arm_ADCS X11 X5 XZR *)
  0xba1f002c;       (* arm_ADCS X12 X1 XZR *)
  0xba1f004d;       (* arm_ADCS X13 X2 XZR *)
  0xfa1f00df;       (* arm_SBCS XZR X6 XZR *)
  0x9a8a3126;       (* arm_CSEL X6 X9 X10 Condition_CC *)
  0x9a873063;       (* arm_CSEL X3 X3 X7 Condition_CC *)
  0x9a883084;       (* arm_CSEL X4 X4 X8 Condition_CC *)
  0x9a8b30a5;       (* arm_CSEL X5 X5 X11 Condition_CC *)
  0x9a8c3021;       (* arm_CSEL X1 X1 X12 Condition_CC *)
  0x9a8d3042;       (* arm_CSEL X2 X2 X13 Condition_CC *)
  0xa9120fe6;       (* arm_STP X6 X3 SP (Immediate_Offset (iword (&288))) *)
  0xa91317e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&304))) *)
  0xa9140be1;       (* arm_STP X1 X2 SP (Immediate_Offset (iword (&320))) *)
  0xa9461be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  0xa94c0fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  0xeb0400a5;       (* arm_SUBS X5 X5 X4 *)
  0xfa0300c6;       (* arm_SBCS X6 X6 X3 *)
  0xa94723e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  0xa94d0fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  0xfa0400e7;       (* arm_SBCS X7 X7 X4 *)
  0xfa030108;       (* arm_SBCS X8 X8 X3 *)
  0xa9482be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  0xa94e0fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  0xfa040129;       (* arm_SBCS X9 X9 X4 *)
  0xfa03014a;       (* arm_SBCS X10 X10 X3 *)
  0xda9f23e3;       (* arm_CSETM X3 Condition_CC *)
  0xb2407fe4;       (* arm_MOV X4 (rvalue (word 4294967295)) *)
  0x8a030084;       (* arm_AND X4 X4 X3 *)
  0xab0400a5;       (* arm_ADDS X5 X5 X4 *)
  0xca030084;       (* arm_EOR X4 X4 X3 *)
  0xba0400c6;       (* arm_ADCS X6 X6 X4 *)
  0x92800024;       (* arm_MOVN X4 (word 1) 0 *)
  0x8a030084;       (* arm_AND X4 X4 X3 *)
  0xba0400e7;       (* arm_ADCS X7 X7 X4 *)
  0xba030108;       (* arm_ADCS X8 X8 X3 *)
  0xba030129;       (* arm_ADCS X9 X9 X3 *)
  0x9a03014a;       (* arm_ADC X10 X10 X3 *)
  0xa9061ba5;       (* arm_STP X5 X6 X29 (Immediate_Offset (iword (&96))) *)
  0xa90723a7;       (* arm_STP X7 X8 X29 (Immediate_Offset (iword (&112))) *)
  0xa9082ba9;       (* arm_STP X9 X10 X29 (Immediate_Offset (iword (&128))) *)
  0xa9490be1;       (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&144))) *)
  0xa94a13e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  0xa94b1be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  0xd37ef420;       (* arm_LSL X0 X1 2 *)
  0xa94323e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  0xeb070000;       (* arm_SUBS X0 X0 X7 *)
  0x93c1f841;       (* arm_EXTR X1 X2 X1 62 *)
  0xfa080021;       (* arm_SBCS X1 X1 X8 *)
  0xa94423e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  0x93c2f862;       (* arm_EXTR X2 X3 X2 62 *)
  0xfa070042;       (* arm_SBCS X2 X2 X7 *)
  0x93c3f883;       (* arm_EXTR X3 X4 X3 62 *)
  0xfa080063;       (* arm_SBCS X3 X3 X8 *)
  0x93c4f8a4;       (* arm_EXTR X4 X5 X4 62 *)
  0xa94523e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  0xfa070084;       (* arm_SBCS X4 X4 X7 *)
  0x93c5f8c5;       (* arm_EXTR X5 X6 X5 62 *)
  0xfa0800a5;       (* arm_SBCS X5 X5 X8 *)
  0xd37efcc6;       (* arm_LSR X6 X6 62 *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0xd3607cc7;       (* arm_LSL X7 X6 32 *)
  0xeb0700c8;       (* arm_SUBS X8 X6 X7 *)
  0xda1f00e7;       (* arm_SBC X7 X7 XZR *)
  0xab080000;       (* arm_ADDS X0 X0 X8 *)
  0xba070021;       (* arm_ADCS X1 X1 X7 *)
  0xba060042;       (* arm_ADCS X2 X2 X6 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0xda9f23e8;       (* arm_CSETM X8 Condition_CC *)
  0xb2407fe9;       (* arm_MOV X9 (rvalue (word 4294967295)) *)
  0x8a080129;       (* arm_AND X9 X9 X8 *)
  0xab090000;       (* arm_ADDS X0 X0 X9 *)
  0xca080129;       (* arm_EOR X9 X9 X8 *)
  0xba090021;       (* arm_ADCS X1 X1 X9 *)
  0x92800029;       (* arm_MOVN X9 (word 1) 0 *)
  0x8a080129;       (* arm_AND X9 X9 X8 *)
  0xba090042;       (* arm_ADCS X2 X2 X9 *)
  0xba080063;       (* arm_ADCS X3 X3 X8 *)
  0xba080084;       (* arm_ADCS X4 X4 X8 *)
  0x9a0800a5;       (* arm_ADC X5 X5 X8 *)
  0xa90007a0;       (* arm_STP X0 X1 X29 (Immediate_Offset (iword (&0))) *)
  0xa9010fa2;       (* arm_STP X2 X3 X29 (Immediate_Offset (iword (&16))) *)
  0xa90217a4;       (* arm_STP X4 X5 X29 (Immediate_Offset (iword (&32))) *)
  0xa94007e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  0xb2407fe6;       (* arm_MOV X6 (rvalue (word 4294967295)) *)
  0xeb0000c6;       (* arm_SUBS X6 X6 X0 *)
  0xb2607fe7;       (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  0xfa0100e7;       (* arm_SBCS X7 X7 X1 *)
  0xa94107e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  0x92800028;       (* arm_MOVN X8 (word 1) 0 *)
  0xfa000108;       (* arm_SBCS X8 X8 X0 *)
  0x9280000d;       (* arm_MOVN X13 (word 0) 0 *)
  0xfa0101a9;       (* arm_SBCS X9 X13 X1 *)
  0xa94207e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  0xfa0001aa;       (* arm_SBCS X10 X13 X0 *)
  0xda0101ab;       (* arm_SBC X11 X13 X1 *)
  0xd37df0c0;       (* arm_LSL X0 X6 3 *)
  0x93c6f4e1;       (* arm_EXTR X1 X7 X6 61 *)
  0x93c7f502;       (* arm_EXTR X2 X8 X7 61 *)
  0x93c8f523;       (* arm_EXTR X3 X9 X8 61 *)
  0x93c9f544;       (* arm_EXTR X4 X10 X9 61 *)
  0x93caf565;       (* arm_EXTR X5 X11 X10 61 *)
  0xd37dfd66;       (* arm_LSR X6 X11 61 *)
  0x910004c6;       (* arm_ADD X6 X6 (rvalue (word 1)) *)
  0xa95227e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&288))) *)
  0xa9532fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&304))) *)
  0xa95437ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&320))) *)
  0xd280006e;       (* arm_MOV X14 (rvalue (word 3)) *)
  0x9b087dcf;       (* arm_MUL X15 X14 X8 *)
  0x9bc87dc8;       (* arm_UMULH X8 X14 X8 *)
  0xab0f0000;       (* arm_ADDS X0 X0 X15 *)
  0x9b097dcf;       (* arm_MUL X15 X14 X9 *)
  0x9bc97dc9;       (* arm_UMULH X9 X14 X9 *)
  0xba0f0021;       (* arm_ADCS X1 X1 X15 *)
  0x9b0a7dcf;       (* arm_MUL X15 X14 X10 *)
  0x9bca7dca;       (* arm_UMULH X10 X14 X10 *)
  0xba0f0042;       (* arm_ADCS X2 X2 X15 *)
  0x9b0b7dcf;       (* arm_MUL X15 X14 X11 *)
  0x9bcb7dcb;       (* arm_UMULH X11 X14 X11 *)
  0xba0f0063;       (* arm_ADCS X3 X3 X15 *)
  0x9b0c7dcf;       (* arm_MUL X15 X14 X12 *)
  0x9bcc7dcc;       (* arm_UMULH X12 X14 X12 *)
  0xba0f0084;       (* arm_ADCS X4 X4 X15 *)
  0x9b0d7dcf;       (* arm_MUL X15 X14 X13 *)
  0x9bcd7dcd;       (* arm_UMULH X13 X14 X13 *)
  0xba0f00a5;       (* arm_ADCS X5 X5 X15 *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0xab080021;       (* arm_ADDS X1 X1 X8 *)
  0xba090042;       (* arm_ADCS X2 X2 X9 *)
  0xba0a0063;       (* arm_ADCS X3 X3 X10 *)
  0xba0b0084;       (* arm_ADCS X4 X4 X11 *)
  0xba0c00a5;       (* arm_ADCS X5 X5 X12 *)
  0xba0d00c6;       (* arm_ADCS X6 X6 X13 *)
  0xd3607cc7;       (* arm_LSL X7 X6 32 *)
  0xeb0700c8;       (* arm_SUBS X8 X6 X7 *)
  0xda1f00e7;       (* arm_SBC X7 X7 XZR *)
  0xab080000;       (* arm_ADDS X0 X0 X8 *)
  0xba070021;       (* arm_ADCS X1 X1 X7 *)
  0xba060042;       (* arm_ADCS X2 X2 X6 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0xda9f23e6;       (* arm_CSETM X6 Condition_CC *)
  0xb2407fe7;       (* arm_MOV X7 (rvalue (word 4294967295)) *)
  0x8a0600e7;       (* arm_AND X7 X7 X6 *)
  0xab070000;       (* arm_ADDS X0 X0 X7 *)
  0xca0600e7;       (* arm_EOR X7 X7 X6 *)
  0xba070021;       (* arm_ADCS X1 X1 X7 *)
  0x92800027;       (* arm_MOVN X7 (word 1) 0 *)
  0x8a0600e7;       (* arm_AND X7 X7 X6 *)
  0xba070042;       (* arm_ADCS X2 X2 X7 *)
  0xba060063;       (* arm_ADCS X3 X3 X6 *)
  0xba060084;       (* arm_ADCS X4 X4 X6 *)
  0x9a0600a5;       (* arm_ADC X5 X5 X6 *)
  0xa90307a0;       (* arm_STP X0 X1 X29 (Immediate_Offset (iword (&48))) *)
  0xa9040fa2;       (* arm_STP X2 X3 X29 (Immediate_Offset (iword (&64))) *)
  0xa90517a4;       (* arm_STP X4 X5 X29 (Immediate_Offset (iword (&80))) *)
  0xa95553f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&336))) *)
  0xa9565bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&352))) *)
  0xa95763f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&368))) *)
  0xa9586bf9;       (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&384))) *)
  0xa95973fb;       (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&400))) *)
  0xa95a7bfd;       (* arm_LDP X29 X30 SP (Immediate_Offset (iword (&416))) *)
  0x9106c3ff;       (* arm_ADD SP SP (rvalue (word 432)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let P384_MONTJDOUBLE_ALT_EXEC = ARM_MK_EXEC_RULE p384_montjdouble_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* Common supporting definitions and lemmas for component proofs.            *)
(* ------------------------------------------------------------------------- *)

let p384shortishredlemma = prove
 (`!n. n <= 24 * (p_384 - 1)
       ==> let q = n DIV 2 EXP 384 + 1 in
           q < 25 /\
           q < 2 EXP 64 /\
           q * p_384 <= n + p_384 /\
           n < q * p_384 + p_384`,
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[p_384] THEN ARITH_TAC);;

let FORALL_INT_CASES' = prove
 (`!P. (!x:int. P x) <=> (!n. P(&n)) /\ (!n. ~(n = 0) ==> P(-- &n))`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [FORALL_INT_CASES] THEN
  MESON_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ]);;

let p384shortintredlemma = prove
 (`!n. --(&p_384) <= n /\ n <= &5 * &p_384
       ==> let q = (&2 pow 384 + n) div &2 pow 384 in
           &0 <= q /\ q < &25 /\
           q < &2 pow 64 /\
           q * &p_384 <= n + &p_384 /\
           n < q * &p_384 + &p_384`,
  ONCE_REWRITE_TAC[INT_ARITH `&2 pow 384 + n:int = &1 * &2 pow 384 + n`] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[FORALL_INT_CASES'; INT_DIV_LNEG] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_DIV; INT_OF_NUM_REM] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[INT_LE_NEG2; INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `n < 2 EXP 384` ASSUME_TAC THENL
   [UNDISCH_TAC `n <= p_384` THEN REWRITE_TAC[p_384] THEN ARITH_TAC;
    ASM_SIMP_TAC[DIV_LT; MOD_LT]] THEN
  UNDISCH_TAC `n <= p_384` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[p_384] THEN INT_ARITH_TAC);;

let lvs =
 ["x_1",[`X30`; `0`];
  "y_1",[`X30`; `48`];
  "z_1",[`X30`; `96`];
  "x_3",[`X29`; `0`];
  "y_3",[`X29`; `48`];
  "z_3",[`X29`; `96`];
  "z2",[`SP`; `0`];
  "y4",[`SP`; `0`];
  "t3",[`SP`; `48`];
  "d",[`SP`; `48`];
  "t1",[`SP`; `96`];
  "x4p",[`SP`; `96`];
  "t2",[`SP`; `144`];
  "xy2",[`SP`; `144`];
  "y2",[`SP`; `192`];
  "x2p",[`SP`; `240`];
  "t4",[`SP`; `288`];
  "dx2",[`SP`; `288`]];;

let DESUM_RULE' = cache DESUM_RULE and DECARRY_RULE' = cache DECARRY_RULE;;

(* ------------------------------------------------------------------------- *)
(* Instances of montsqr.                                                     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MONTSQR_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_MONTJDOUBLE_ALT_EXEC
    p384_montjdouble_alt_mc 208 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = a
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x225c) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X29 s = read X29 t /\
              read X30 s = read X30 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              a)
             (\s. read PC s = pcout /\
                  (a EXP 2 <= 2 EXP 384 * p_384
                   ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 6)) s =
                       (inverse_mod p_384 (2 EXP 384) * a EXP 2) MOD p_384))
           (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10;
                       X11; X12; X13; X14; X15; X16; X17; X19; X20;
                       X21; X22; X23; X24; X25; X26] ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_MONTSQR_P384_ALT_TAC P384_MONTJDOUBLE_ALT_EXEC);;

(* ------------------------------------------------------------------------- *)
(* Instances of montmul.                                                     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MONTMUL_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_MONTJDOUBLE_ALT_EXEC
    p384_montjdouble_alt_mc 264 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = a
    ==>
    !b. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = b
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x225c) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X29 s = read X29 t /\
              read X30 s = read X30 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              a /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              b)
             (\s. read PC s = pcout /\
                  (a * b <= 2 EXP 384 * p_384
                   ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s =
                       (inverse_mod p_384 (2 EXP 384) * a * b) MOD p_384))
            (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                        X10; X11; X12; X13; X14; X15; X16; X17; X19;
                        X20; X21; X22; X23; X24; X25; X26; X27; X28] ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_MONTMUL_P384_ALT_TAC P384_MONTJDOUBLE_ALT_EXEC);;

(* ------------------------------------------------------------------------- *)
(* Instances of sub.                                                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_SUB_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_MONTJDOUBLE_ALT_EXEC
    p384_montjdouble_alt_mc 27 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x225c) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X29 s = read X29 t /\
              read X30 s = read X30 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  (m < p_384 /\ n < p_384
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s) = (&m - &n) rem &p_384))
            (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  ARM_STEPS_TAC P384_MONTJDOUBLE_ALT_EXEC [13] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC (14--27) (14--27) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s27" THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC `--(&(bitval(m < n))):int` THEN REWRITE_TAC[INT_ABS_NUM] THEN
  REWRITE_TAC[INT_ARITH `m - n:int = --b * p + z <=> z = b * p + m - n`] THEN
  REWRITE_TAC[int_eq; int_le; int_lt] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_sub_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(REAL_ARITH
  `!t:real. p < t /\
            (&0 <= a /\ a < p) /\
            (&0 <= z /\ z < t) /\
            ((&0 <= z /\ z < t) /\ (&0 <= a /\ a < t) ==> z = a)
            ==> z = a /\ &0 <= z /\ z < p`) THEN
  EXISTS_TAC `(&2:real) pow 384` THEN

  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_384`; `n < p_384`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    ASM_CASES_TAC `&m:real < &n` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[p_384] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN

  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Instances of weakadd                                                      *)
(* ------------------------------------------------------------------------- *)

let LOCAL_WEAKADD_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_MONTJDOUBLE_ALT_EXEC
    p384_montjdouble_alt_mc 27 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x225c) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X29 s = read X29 t /\
              read X30 s = read X30 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  (m + n < 2 EXP 384 + p_384
                   ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s < 2 EXP 384 /\
                       (&(read(memory :> bytes(word_add (read p3 t) (word n3),
                               8 * 6)) s):int == &m + &n) (mod &p_384)))
            (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC (1--12) (1--12) THEN
  SUBGOAL_THEN `carry_s12 <=> 2 EXP 384 <= m + n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC P384_MONTJDOUBLE_ALT_EXEC [13] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN
  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC (14--27) (14--27) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `!x. (x < 2 EXP 384 /\ P x) /\ y = x ==> y < 2 EXP 384 /\ P y`) THEN
  EXISTS_TAC `if m + n < 2 EXP 384 then m + n else (m + n) - p_384` THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `m + n < 2 EXP 384 + p_384` THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; INT_CONG_REFL] THEN
    MATCH_MP_TAC(INTEGER_RULE `y - p:int = x ==> (x == y) (mod p)`) THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN MATCH_MP_TAC INT_OF_NUM_SUB THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_LT]) THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SYM(NUM_REDUCE_CONV `2 EXP 384`)]) THEN
  ABBREV_TAC `b <=> 2 EXP 384 <= m + n` THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[GSYM NOT_LE] THEN DISCARD_STATE_TAC "s27" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; COND_SWAP] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    UNDISCH_TAC `m + n < 2 EXP 384 + p_384` THEN
    EXPAND_TAC "b" THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  SUBGOAL_THEN
   `&(if b then (m + n) - p_384 else m + n):real =
    if b then (&m + &n) - &p_384 else &m + &n`
  SUBST1_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN
    UNDISCH_TAC `b:bool` THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Instances of add.                                                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ADD_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_MONTJDOUBLE_ALT_EXEC
    p384_montjdouble_alt_mc 38 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x225c) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X29 s = read X29 t /\
              read X30 s = read X30 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
         (\s. read PC s = pcout /\
              (m < p_384 /\ n < p_384
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 6)) s = (m + n) MOD p_384))
         (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10] ,,
          MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC (1--13) (1--13) THEN

  SUBGOAL_THEN
   `2 EXP 384 * bitval carry_s12 +
    bignum_of_wordlist [sum_s3; sum_s4; sum_s7; sum_s8; sum_s11; sum_s12] =
    m + n`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
                GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC (14--22) (14--22) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_BITVAL_NOT]) THEN

  SUBGOAL_THEN
   `carry_s22 <=>
    p_384 <=
    bignum_of_wordlist [sum_s3; sum_s4; sum_s7; sum_s8; sum_s11; sum_s12]`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_384;
                GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  ARM_STEPS_TAC P384_MONTJDOUBLE_ALT_EXEC [23;24] THEN

  FIRST_X_ASSUM(MP_TAC o
    SPEC `word_neg(word(bitval(p_384 <= m + n))):int64` o
    MATCH_MP (MESON[] `read X3 s = z ==> !a. z = a ==> read X3 s = a`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; VAL_WORD; DIMINDEX_64] THEN
    SIMP_TAC[BITVAL_BOUND; MOD_LT; ADD_EQ_0; BITVAL_EQ_0;
             ARITH_RULE `a <= 1 /\ b <= 1 ==> a + b <  2 EXP 64`] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (funpow 5 RAND_CONV) [SYM th]) THEN
    BOOL_CASES_TAC `carry_s12:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES; ADD_CLAUSES; COND_SWAP; MULT_CLAUSES;
                ADD_CLAUSES; WORD_MASK] THEN
    CONV_TAC WORD_REDUCE_CONV THEN
    ONCE_REWRITE_TAC[COND_RAND] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    DISCH_TAC] THEN

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC (25--38) (25--38) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s38" THEN

  ASM_SIMP_TAC[MOD_CASES; ARITH_RULE `m < p /\ n < p ==> m + n < 2 * p`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN ONCE_REWRITE_TAC[COND_RAND] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM NOT_LT] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_384`; `n < p_384`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[p_384] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (MESON[REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]
   `a:num = m + n ==> &m + &n = &a`)) THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK] THEN REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
  REWRITE_TAC[WORD_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Instance (12,9) of cmsub (the only one used in this code).                *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CMSUBC9_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_MONTJDOUBLE_ALT_EXEC
    p384_montjdouble_alt_mc 86 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x225c) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X29 s = read X29 t /\
              read X30 s = read X30 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  (n <= p_384
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s) = (&12 * &m - &9 * &n) rem &p_384))
            (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                        X10; X11; X12; X13; X14; X15] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  ASM_CASES_TAC `n <= p_384` THENL
   [ASM_REWRITE_TAC[]; ARM_SIM_TAC P384_MONTJDOUBLE_ALT_EXEC (1--86)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  SUBGOAL_THEN
   `(&12 * &m - &9 * &n) rem &p_384 =
    (&12 * &m + &9 * (&p_384 - &n)) rem &p_384`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** Initial negation of n ***)

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC (1--13) (1--13) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
           [sum_s3; sum_s5; sum_s8; sum_s10; sum_s12; sum_s13]` THEN
  SUBGOAL_THEN `p_384 - n = n'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_384` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES]] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; p_384]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Instantiate the quotient approximation lemma ***)

  MP_TAC(SPEC `12 * m + 9 * n'` p384shortishredlemma) THEN ANTS_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN REWRITE_TAC[p_384] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE
   `x DIV 2 EXP 384 + 1 = (2 EXP 384 + x) DIV 2 EXP 384`]) THEN

  (*** Main sum of products computation +1 ***)

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC (14--62) (14--62) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s40; sum_s57; sum_s58; sum_s59; sum_s60; sum_s61; sum_s62]` THEN
  SUBGOAL_THEN `2 EXP 384 + 12 * m + 9 * n'= ca` MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n'"; "ca"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN
       SUBST_ALL_TAC th THEN ASSUME_TAC th THEN DISCH_TAC) THEN
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s62` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s46:int64` o concl))) THEN
  SUBGOAL_THEN `ca DIV 2 EXP 384 = val(q:int64)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC
    [64;65;66;67;68;69;70;71; 75;77;80;81;82;83]
    (63--86) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`val(q:int64)`; `384`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN

  (*** Explicitly observe that the small quotient mul works ***)

  SUBGOAL_THEN `&(val (word_shl q 32)):real = &2 pow 32 * &(val(q:int64))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_SHL; DIMINDEX_64] THEN
    MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN ASM BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN `12 * m + 9 * n' < val(q:int64) * p_384 <=> ~carry_s71`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `a < b <=> 2 EXP 384 + a < b + 2 EXP 384`] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
    EXISTS_TAC `384` THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ONCE_REWRITE_TAC[REAL_ARITH
     `&(12 * m + 9 * n'):real =
      (&2 pow 384 + &(12 * m + 9 * n')) - &2 pow 384`] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[WORD_AND_MASK; WORD_XOR_MASK] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `carry_s71:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Instance of cmsub41_p384 (actually there is only one).                    *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CMSUB41_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_MONTJDOUBLE_ALT_EXEC
    p384_montjdouble_alt_mc 44 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x225c) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X29 s = read X29 t /\
              read X30 s = read X30 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
         (\s. read PC s = pcout /\
              (n <= p_384
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                          8 * 6)) s) = (&4 * &m - &n) rem &p_384))
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9] ,,
          MAYCHANGE
            [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the n <= p_384 assumption ***)

  ASM_CASES_TAC `n <= p_384` THENL
   [ASM_REWRITE_TAC[]; ARM_SIM_TAC P384_MONTJDOUBLE_ALT_EXEC (1--44)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  (*** Instantiate the (integer) quotient approximation lemma ***)

  MP_TAC(SPEC `&4 * &m - &n:int` p384shortintredlemma) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_384` THEN REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
      INT_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[p_384] THEN
      CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[]];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN

  (*** Main shift-subtract block ***)

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC [6;8;11;13;16;18;20] (1--20) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s6; sum_s8; sum_s11; sum_s13; sum_s16; sum_s18; sum_s20]` THEN
  SUBGOAL_THEN `&2 pow 384 + &4 * &m - &n:int = &ca`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
  THENL
   [REWRITE_TAC[int_eq; int_add_th; int_sub_th; int_pow_th;
                int_mul_th; int_of_num_th] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REPLICATE_TAC 2
     (CONJ_TAC THENL
       [MAP_EVERY EXPAND_TAC ["m"; "n"; "ca"] THEN
        REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
        BOUNDER_TAC[];
        ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&4 * &m:real =
      &(bignum_of_wordlist
         [word_shl m_0 2;
          word_subword ((word_join:int64->int64->int128) m_1 m_0) (62,64);
          word_subword ((word_join:int64->int64->int128) m_2 m_1) (62,64);
          word_subword ((word_join:int64->int64->int128) m_3 m_2) (62,64);
          word_subword ((word_join:int64->int64->int128) m_4 m_3) (62,64);
          word_subword ((word_join:int64->int64->int128) m_5 m_4) (62,64);
          word_ushr m_5 62])`
    SUBST1_TAC THENL
     [EXPAND_TAC "m" THEN
      REWRITE_TAC[bignum_of_wordlist; REAL_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
      REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
      REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
      REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR;
                  BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_RING;
      MAP_EVERY EXPAND_TAC ["n"; "ca"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s20` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s20:int64` o concl))) THEN
  SUBGOAL_THEN `&ca div &2 pow 384 = &(val(q:int64))` SUBST_ALL_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_DIV] THEN
    EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC
    [22;23;24;25;26;27;28;29; 33;35;38;39;40;41]
    (21--44) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ_BALANCED_MOD THEN
  MAP_EVERY EXISTS_TAC [`&(val(q:int64)):int`; `384`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES; p_384] THEN BOUNDER_TAC[]; ALL_TAC]) THEN
  ONCE_REWRITE_TAC[INT_ARITH
   `&4 * m - n:int = (&2 pow 384 + &4 * m - n) - &2 pow 384`] THEN
  ASM_REWRITE_TAC[] THEN

  (*** Explicitly observe that the small quotient mul works ***)

  SUBGOAL_THEN `&(val (word_shl q 32)):real = &2 pow 32 * &(val(q:int64))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_SHL; DIMINDEX_64] THEN
    MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN ASM BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN
    `(&ca - &2 pow 384):int < &(val(q:int64)) * &p_384 <=> ~carry_s29`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_LT_SUB_RADD; INT_OF_NUM_CLAUSES] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
    EXISTS_TAC `384` THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    REWRITE_TAC[INTEGER_RULE
     `(a:int == b + c - p) (mod p) <=> (a == b + c) (mod p)`] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
    REWRITE_TAC[REAL_CONGRUENCE; EXP_EQ_0; ARITH_EQ] THEN
    EXPAND_TAC "ca" THEN REWRITE_TAC[REAL_BITVAL_NOT] THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[WORD_AND_MASK; WORD_XOR_MASK] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `carry_s29:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Instance of cmsub38 (there is only one).                                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CMSUB38_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_MONTJDOUBLE_ALT_EXEC
    p384_montjdouble_alt_mc 74 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x225c) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X29 s = read X29 t /\
              read X30 s = read X30 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  (n <= p_384
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s) = (&3 * &m - &8 * &n) rem &p_384))
            (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                        X10; X11; X12; X13; X14; X15] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  ASM_CASES_TAC `n <= p_384` THENL
   [ASM_REWRITE_TAC[]; ARM_SIM_TAC P384_MONTJDOUBLE_ALT_EXEC (1--74)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  SUBGOAL_THEN
   `(&3 * &m - &8 * &n) rem &p_384 =
    (&3 * &m + &8 * (&p_384 - &n)) rem &p_384`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** Initial negation of n ***)

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC (1--13) (1--13) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
           [sum_s3; sum_s5; sum_s8; sum_s10; sum_s12; sum_s13]` THEN
  SUBGOAL_THEN `p_384 - n = n'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_384` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES]] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; p_384]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Instantiate the quotient approximation lemma ***)

  MP_TAC(SPEC `3 * m + 8 * n'` p384shortishredlemma) THEN ANTS_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN REWRITE_TAC[p_384] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE
   `x DIV 2 EXP 384 + 1 = (2 EXP 384 + x) DIV 2 EXP 384`]) THEN

  (*** Main sum of products computation +1 ***)

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC
   [21; 26; 28; 29; 31; 32; 34; 35; 37; 38;
    40; 41; 43; 44; 45; 46; 47; 48; 49; 50]
   (14--50) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s28; sum_s45; sum_s46; sum_s47; sum_s48; sum_s49; sum_s50]` THEN
  SUBGOAL_THEN `2 EXP 384 + 3 * m + 8 * n'= ca` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REPLICATE_TAC 2
     (CONJ_TAC THENL
       [MAP_EVERY EXPAND_TAC ["m"; "n'"; "ca"] THEN
        REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
        BOUNDER_TAC[];
        ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&8 * &n':real =
      &(bignum_of_wordlist
      [word_shl sum_s3 3;
       word_subword ((word_join:int64->int64->int128) sum_s5 sum_s3) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s8 sum_s5) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s10 sum_s8) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s12 sum_s10) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s13 sum_s12) (61,64);
       word_ushr sum_s13 61])`
    SUBST1_TAC THENL
     [EXPAND_TAC "n'" THEN
      REWRITE_TAC[bignum_of_wordlist; REAL_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
      REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
      REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
      REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR;
                  BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_RING;
      MAP_EVERY EXPAND_TAC ["m"; "ca"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN REAL_INTEGER_TAC];
      DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN
        SUBST_ALL_TAC th THEN ASSUME_TAC th THEN DISCH_TAC) THEN
      ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s50` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s50:int64` o concl))) THEN
  SUBGOAL_THEN `ca DIV 2 EXP 384 = val(q:int64)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  ARM_ACCSTEPS_TAC P384_MONTJDOUBLE_ALT_EXEC
   [52; 53; 54; 55; 56; 57; 58; 59;  63; 65; 68; 69; 70; 71]
   (51--74) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`val(q:int64)`; `384`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN

  (*** Explicitly observe that the small quotient mul works ***)

  SUBGOAL_THEN `&(val (word_shl q 32)):real = &2 pow 32 * &(val(q:int64))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_SHL; DIMINDEX_64] THEN
    MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN ASM BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN `3 * m + 8 * n' < val(q:int64) * p_384 <=> ~carry_s59`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `a < b <=> 2 EXP 384 + a < b + 2 EXP 384`] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
    EXISTS_TAC `384` THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ONCE_REWRITE_TAC[REAL_ARITH
     `&(3 * m + 8 * n'):real =
      (&2 pow 384 + &(3 * m + 8 * n')) - &2 pow 384`] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[WORD_AND_MASK; WORD_XOR_MASK] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `carry_s59:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Overall point operation proof.                                            *)
(* ------------------------------------------------------------------------- *)

let unilemma0 = prove
 (`x = a MOD p_384 ==> x < p_384 /\ &x = &a rem &p_384`,
  REWRITE_TAC[INT_OF_NUM_REM; p_384] THEN ARITH_TAC);;

let unilemma1 = prove
 (`&x = a rem &p_384 ==> x < p_384 /\ &x = a rem &p_384`,
  SIMP_TAC[GSYM INT_OF_NUM_LT; INT_LT_REM_EQ; p_384] THEN INT_ARITH_TAC);;

let lemont = prove
 (`(&i * x * y) rem &p_384 = (&i * x rem &p_384 * y rem &p_384) rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let demont = prove
 (`(&(NUMERAL n) * &x) rem &p_384 = (&(NUMERAL n) * &x rem &p_384) rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let pumont = prove
 (`(&(inverse_mod p_384 (2 EXP 384)) *
    (&2 pow 384 * x) rem &p_384 * (&2 pow 384 * y) rem &p_384) rem &p_384 =
   (&2 pow 384 * x * y) rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(i * t:int == &1) (mod p)
    ==> (i * (t * x) * (t * y) == t * x * y) (mod p)`) THEN
  REWRITE_TAC[GSYM num_congruent; INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let dismont = prove
 (`((&2 pow 384 * x) rem &p_384 + (&2 pow 384 * y) rem &p_384) rem &p_384 =
   (&2 pow 384 * (x + y)) rem &p_384 /\
   ((&2 pow 384 * x) rem &p_384 - (&2 pow 384 * y) rem &p_384) rem &p_384 =
   (&2 pow 384 * (x - y)) rem &p_384 /\
  (&(NUMERAL n) * (&2 pow 384 * x) rem &p_384) rem &p_384 =
   (&2 pow 384 * (&(NUMERAL n) * x)) rem &p_384`,
  REPEAT CONJ_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let unmont = prove
 (`(&(inverse_mod p_384 (2 EXP 384)) * (&2 pow 384 * x) rem &p_384) rem &p_384 =
   x rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(i * e:int == &1) (mod p) ==> (i * e * x == x) (mod p)`) THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent; INVERSE_MOD_LMUL_EQ] THEN
  REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let unreplemma = prove
 (`!x. x < p_384
         ==> x =
             (2 EXP 384 * (inverse_mod p_384 (2 EXP 384) * x) MOD p_384) MOD
             p_384`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_REWRITE_TAC[MOD_UNIQUE] THEN
  REWRITE_TAC[CONG] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
   `(i * e == 1) (mod p) ==> (i * e * x == x) (mod p)`) THEN
  REWRITE_TAC[INVERSE_MOD_RMUL_EQ] THEN
  REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let weierstrass_of_jacobian_p384_double = prove
 (`!P1 P2 x1 y1 z1 x3 y3 z3.
        jacobian_double_unexceptional nistp384
         (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384) =
        (x3 rem &p_384,y3 rem &p_384,z3 rem &p_384)
       ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384) = P1
            ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                  (x3 rem &p_384,y3 rem &p_384,z3 rem &p_384) =
                group_mul p384_group P1 P1`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[nistp384; P384_GROUP] THEN
  MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384] THEN
  ASM_REWRITE_TAC[jacobian_point; INTEGER_MOD_RING_CHAR;
                  INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p_384; b_384] THEN CONV_TAC INT_REDUCE_CONV);;

let represents_p384 = new_definition
 `represents_p384 P (x,y,z) <=>
        x < p_384 /\ y < p_384 /\ z < p_384 /\
        weierstrass_of_jacobian (integer_mod_ring p_384)
         (tripled (montgomery_decode (384,p_384)) (x,y,z)) = P`;;

let P384_MONTJDOUBLE_ALT_CORRECT = time prove
 (`!p3 p1 t1 pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,336))
            [(word pc,0x225c); (p1,144); (p3,144)] /\
        nonoverlapping (p3,144) (word pc,0x225c)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
                  read PC s = word(pc + 0x1c) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1] s /\
                  bignum_triple_from_memory (p1,6) s = t1)
             (\s. read PC s = word (pc + 0x223c) /\
                  !P. represents_p384 P t1
                      ==> represents_p384 (group_mul p384_group P P)
                            (bignum_triple_from_memory(p3,6) s))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20;
                      X21; X22; X23; X24; X25; X26; X27; X28; X29; X30] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(stackpointer,336)])`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`;
    `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN

  LOCAL_MONTSQR_P384_TAC 2 ["z2";"z_1"] THEN
  LOCAL_ADD_P384_TAC 0 ["t3";"y_1";"z_1"] THEN
  LOCAL_WEAKADD_P384_TAC 0 ["t1";"x_1";"z2"] THEN
  LOCAL_SUB_P384_TAC 0 ["t2";"x_1";"z2"] THEN
  LOCAL_MONTSQR_P384_TAC 0 ["y2";"y_1"] THEN
  LOCAL_MONTMUL_P384_TAC 0 ["x2p";"t1";"t2"] THEN
  LOCAL_MONTMUL_P384_TAC 0 ["xy2";"x_1";"y2"] THEN
  LOCAL_MONTSQR_P384_TAC 0 ["x4p";"x2p"] THEN
  LOCAL_MONTSQR_P384_TAC 0 ["t4";"t3"] THEN
  LOCAL_CMSUBC9_P384_TAC 0 ["d";"xy2";"x4p"] THEN
  LOCAL_SUB_P384_TAC 0 ["t1";"t4";"z2"] THEN
  LOCAL_MONTSQR_P384_TAC 0 ["y4";"y2"] THEN
  LOCAL_MONTMUL_P384_TAC 0 ["dx2";"d";"x2p"] THEN
  LOCAL_SUB_P384_TAC 0 ["z_3";"t1";"y2"] THEN
  LOCAL_CMSUB41_P384_TAC 0 ["x_3";"xy2";"d"] THEN
  LOCAL_CMSUB38_P384_TAC 0 ["y_3";"dx2";"y4"] THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s18" THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  X_GEN_TAC `P:(int#int)option` THEN
  REWRITE_TAC[represents_p384; tripled] THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (MP_TAC o C SPEC unreplemma) [`z1:num`; `y1:num`; `x1:num`] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN POP_ASSUM(K ALL_TAC))
   [`x1d = inverse_mod p_384 (2 EXP 384) * x1`;
    `y1d = inverse_mod p_384 (2 EXP 384) * y1`;
    `z1d = inverse_mod p_384 (2 EXP 384) * z1`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[lemont; demont]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_REM] THEN
  REWRITE_TAC[pumont; dismont; unmont] THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_double THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_double_unexceptional; nistp384;
                  INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let P384_MONTJDOUBLE_ALT_SUBROUTINE_CORRECT = time prove
 (`!p3 p1 t1 pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 432),432))
            [(word pc,0x225c); (p1,144); (p3,144)] /\
        nonoverlapping (p3,144) (word pc,0x225c)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [p3; p1] s /\
                  bignum_triple_from_memory (p1,6) s = t1)
             (\s. read PC s = returnaddress /\
                  !P. represents_p384 P t1
                      ==> represents_p384 (group_mul p384_group P P)
                            (bignum_triple_from_memory(p3,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(word_sub stackpointer (word 432),432)])`,
  ARM_ADD_RETURN_STACK_TAC P384_MONTJDOUBLE_ALT_EXEC
   P384_MONTJDOUBLE_ALT_CORRECT
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 432);;


(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "p384_montjdouble_alt" subroutine_signatures)
    P384_MONTJDOUBLE_ALT_CORRECT
    P384_MONTJDOUBLE_ALT_EXEC;;

let P384_MONTJDOUBLE_ALT_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,336))
           [word pc,8796; p1,144; p3,144] /\
           nonoverlapping (p3,144) (word pc,8796)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
                    read PC s = word (pc + 28) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 8764) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p3 pc stackpointer /\
                         memaccess_inbounds e2
                         [p1,144; p3,144; stackpointer,336]
                         [p3,144; stackpointer,336]))
               (MAYCHANGE
                [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                 X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25;
                 X26; X27; X28; X29; X30] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE
                [memory :> bytes (p3,144); memory :> bytes (stackpointer,336)])`,
  ASSERT_CONCL_TAC full_spec THEN
  REWRITE_TAC[MODIFIABLE_SIMD_REGS;SOME_FLAGS] THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars P384_MONTJDOUBLE_ALT_EXEC);;

let P384_MONTJDOUBLE_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 432),432))
              [(word pc,0x225c); (p1,144); (p3,144)] /\
          nonoverlapping (p3,144) (word pc,0x225c)
          ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) p384_montjdouble_alt_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [p3; p1] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p3 pc
                            (word_sub stackpointer (word 432)) returnaddress /\
                         memaccess_inbounds e2
                         [p1,144; p3,144;
                          word_sub stackpointer (word 432),432]
                         [p3,144;
                          word_sub stackpointer (word 432),432]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(p3,144);
                            memory :> bytes(word_sub stackpointer (word 432),432)])`,
  REWRITE_TAC[fst P384_MONTJDOUBLE_ALT_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_MONTJDOUBLE_ALT_EXEC
   P384_MONTJDOUBLE_ALT_SAFE
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 432 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;