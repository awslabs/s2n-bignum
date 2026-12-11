(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Point doubling in Jacobian coordinates for NIST P-384 curve.              *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/bignum_sqr_p384_alt.ml";;
needs "arm/proofs/bignum_mul_p384_alt.ml";;

(**** print_literal_from_elf "arm/p384/p384_jdouble_alt.o";;
 ****)

let p384_jdouble_alt_mc = define_assert_from_elf
  "p384_jdouble_alt_mc" "arm/p384/p384_jdouble_alt.o"
[
  0xd105c3ff;       (* arm_SUB SP SP (rvalue (word 368)) *)
  0xa91253f3;       (* arm_STP X19 X20 SP (Immediate_Offset (iword (&288))) *)
  0xa9135bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&304))) *)
  0xa91463f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&320))) *)
  0xa9156bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&336))) *)
  0xa9167ffb;       (* arm_STP X27 XZR SP (Immediate_Offset (iword (&352))) *)
  0xaa0003fa;       (* arm_MOV X26 X0 *)
  0xaa0103fb;       (* arm_MOV X27 X1 *)
  0xa9461363;       (* arm_LDP X3 X4 X27 (Immediate_Offset (iword (&96))) *)
  0xa9471b65;       (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&112))) *)
  0xa9481f61;       (* arm_LDP X1 X7 X27 (Immediate_Offset (iword (&128))) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0x9b057c6a;       (* arm_MUL X10 X3 X5 *)
  0x9bc47c6b;       (* arm_UMULH X11 X3 X4 *)
  0x9b067c6c;       (* arm_MUL X12 X3 X6 *)
  0x9bc57c6d;       (* arm_UMULH X13 X3 X5 *)
  0x9b017c6e;       (* arm_MUL X14 X3 X1 *)
  0x9bc67c6f;       (* arm_UMULH X15 X3 X6 *)
  0x9bc17c70;       (* arm_UMULH X16 X3 X1 *)
  0x9b057c91;       (* arm_MUL X17 X4 X5 *)
  0xab0b014a;       (* arm_ADDS X10 X10 X11 *)
  0xba0d018b;       (* arm_ADCS X11 X12 X13 *)
  0xba0f01cc;       (* arm_ADCS X12 X14 X15 *)
  0x9b077c6d;       (* arm_MUL X13 X3 X7 *)
  0xba1001ad;       (* arm_ADCS X13 X13 X16 *)
  0x9bc77c6e;       (* arm_UMULH X14 X3 X7 *)
  0x9a1f01ce;       (* arm_ADC X14 X14 XZR *)
  0x9b067c8f;       (* arm_MUL X15 X4 X6 *)
  0x9bc57c90;       (* arm_UMULH X16 X4 X5 *)
  0xab11016b;       (* arm_ADDS X11 X11 X17 *)
  0xba0f018c;       (* arm_ADCS X12 X12 X15 *)
  0x9b017c8f;       (* arm_MUL X15 X4 X1 *)
  0xba0f01ad;       (* arm_ADCS X13 X13 X15 *)
  0x9b077c8f;       (* arm_MUL X15 X4 X7 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9a1f03ef;       (* arm_ADC X15 XZR XZR *)
  0x9bc67c91;       (* arm_UMULH X17 X4 X6 *)
  0x9bc17c93;       (* arm_UMULH X19 X4 X1 *)
  0x9bc77c94;       (* arm_UMULH X20 X4 X7 *)
  0x9b067cb5;       (* arm_MUL X21 X5 X6 *)
  0xab10018c;       (* arm_ADDS X12 X12 X16 *)
  0xba1101ad;       (* arm_ADCS X13 X13 X17 *)
  0xba1301ce;       (* arm_ADCS X14 X14 X19 *)
  0x9a1401ef;       (* arm_ADC X15 X15 X20 *)
  0x9b017cb0;       (* arm_MUL X16 X5 X1 *)
  0x9bc67cb1;       (* arm_UMULH X17 X5 X6 *)
  0x9b047c73;       (* arm_MUL X19 X3 X4 *)
  0x9b077cb4;       (* arm_MUL X20 X5 X7 *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0xba1001ce;       (* arm_ADCS X14 X14 X16 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0x9bc17cb4;       (* arm_UMULH X20 X5 X1 *)
  0x9bc37c75;       (* arm_UMULH X21 X3 X3 *)
  0x9bc77cb6;       (* arm_UMULH X22 X5 X7 *)
  0x9b017cd7;       (* arm_MUL X23 X6 X1 *)
  0xab1101ce;       (* arm_ADDS X14 X14 X17 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a160210;       (* arm_ADC X16 X16 X22 *)
  0x9b047c91;       (* arm_MUL X17 X4 X4 *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xab1701ef;       (* arm_ADDS X15 X15 X23 *)
  0x9b077cd4;       (* arm_MUL X20 X6 X7 *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc17cd6;       (* arm_UMULH X22 X6 X1 *)
  0xab160210;       (* arm_ADDS X16 X16 X22 *)
  0x9bc77cd6;       (* arm_UMULH X22 X6 X7 *)
  0x9a160294;       (* arm_ADC X20 X20 X22 *)
  0x9b077c36;       (* arm_MUL X22 X1 X7 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab130273;       (* arm_ADDS X19 X19 X19 *)
  0xba0a014a;       (* arm_ADCS X10 X10 X10 *)
  0xba0b016b;       (* arm_ADCS X11 X11 X11 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0xba0d01ad;       (* arm_ADCS X13 X13 X13 *)
  0xba0e01ce;       (* arm_ADCS X14 X14 X14 *)
  0xba0f01ef;       (* arm_ADCS X15 X15 X15 *)
  0xba100210;       (* arm_ADCS X16 X16 X16 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0x8b1702d6;       (* arm_ADD X22 X22 X23 *)
  0xba1602d6;       (* arm_ADCS X22 X22 X22 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0xba11014a;       (* arm_ADCS X10 X10 X17 *)
  0xba040164;       (* arm_ADCS X4 X11 X4 *)
  0x9b057cab;       (* arm_MUL X11 X5 X5 *)
  0xba0b018b;       (* arm_ADCS X11 X12 X11 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0xba0501a5;       (* arm_ADCS X5 X13 X5 *)
  0x9b067ccc;       (* arm_MUL X12 X6 X6 *)
  0xba0c01cc;       (* arm_ADCS X12 X14 X12 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xba0601e6;       (* arm_ADCS X6 X15 X6 *)
  0x9b017c2d;       (* arm_MUL X13 X1 X1 *)
  0xba0d020d;       (* arm_ADCS X13 X16 X13 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xba010281;       (* arm_ADCS X1 X20 X1 *)
  0x9b077cee;       (* arm_MUL X14 X7 X7 *)
  0xba0e02ce;       (* arm_ADCS X14 X22 X14 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x9a0702e7;       (* arm_ADC X7 X23 X7 *)
  0x9b037c63;       (* arm_MUL X3 X3 X3 *)
  0xd3607d8f;       (* arm_LSL X15 X12 32 *)
  0x93cc80d0;       (* arm_EXTR X16 X6 X12 32 *)
  0x93c681b1;       (* arm_EXTR X17 X13 X6 32 *)
  0xab0c0063;       (* arm_ADDS X3 X3 X12 *)
  0xba060273;       (* arm_ADCS X19 X19 X6 *)
  0xba0d014a;       (* arm_ADCS X10 X10 X13 *)
  0xba010084;       (* arm_ADCS X4 X4 X1 *)
  0xba0e016b;       (* arm_ADCS X11 X11 X14 *)
  0xba0700a5;       (* arm_ADCS X5 X5 X7 *)
  0x9a1f0134;       (* arm_ADC X20 X9 XZR *)
  0xeb0f0063;       (* arm_SUBS X3 X3 X15 *)
  0xfa100273;       (* arm_SBCS X19 X19 X16 *)
  0xfa11014a;       (* arm_SBCS X10 X10 X17 *)
  0x93cd8035;       (* arm_EXTR X21 X1 X13 32 *)
  0xfa150084;       (* arm_SBCS X4 X4 X21 *)
  0x93c181d6;       (* arm_EXTR X22 X14 X1 32 *)
  0xfa16016b;       (* arm_SBCS X11 X11 X22 *)
  0x93ce80f7;       (* arm_EXTR X23 X7 X14 32 *)
  0xfa1700a5;       (* arm_SBCS X5 X5 X23 *)
  0xd360fcf8;       (* arm_LSR X24 X7 32 *)
  0xfa180294;       (* arm_SBCS X20 X20 X24 *)
  0xda1f03f9;       (* arm_NGC X25 XZR *)
  0xab0c020c;       (* arm_ADDS X12 X16 X12 *)
  0xba060226;       (* arm_ADCS X6 X17 X6 *)
  0xba0d02ad;       (* arm_ADCS X13 X21 X13 *)
  0xba0102c1;       (* arm_ADCS X1 X22 X1 *)
  0xba0e02ee;       (* arm_ADCS X14 X23 X14 *)
  0xba070307;       (* arm_ADCS X7 X24 X7 *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0xab0f026f;       (* arm_ADDS X15 X19 X15 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0xba060084;       (* arm_ADCS X4 X4 X6 *)
  0xba0d0166;       (* arm_ADCS X6 X11 X13 *)
  0xba0100a1;       (* arm_ADCS X1 X5 X1 *)
  0xba0e0285;       (* arm_ADCS X5 X20 X14 *)
  0xba070327;       (* arm_ADCS X7 X25 X7 *)
  0x9a10032b;       (* arm_ADC X11 X25 X16 *)
  0xd3607cac;       (* arm_LSL X12 X5 32 *)
  0x93c580ed;       (* arm_EXTR X13 X7 X5 32 *)
  0xab0c00ee;       (* arm_ADDS X14 X7 X12 *)
  0xba0d00b0;       (* arm_ADCS X16 X5 X13 *)
  0x93c78171;       (* arm_EXTR X17 X11 X7 32 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0x9a1f0173;       (* arm_ADC X19 X11 XZR *)
  0xeb0c00a5;       (* arm_SUBS X5 X5 X12 *)
  0xfa0d01cc;       (* arm_SBCS X12 X14 X13 *)
  0xcb0b022b;       (* arm_SUB X11 X17 X11 *)
  0xfa0b020b;       (* arm_SBCS X11 X16 X11 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f026d;       (* arm_SBC X13 X19 XZR *)
  0xab050063;       (* arm_ADDS X3 X3 X5 *)
  0xba0c01e5;       (* arm_ADCS X5 X15 X12 *)
  0xba0b014a;       (* arm_ADCS X10 X10 X11 *)
  0xba070084;       (* arm_ADCS X4 X4 X7 *)
  0xba0d00c6;       (* arm_ADCS X6 X6 X13 *)
  0xba1f0021;       (* arm_ADCS X1 X1 XZR *)
  0xda9f23e8;       (* arm_CSETM X8 Condition_CC *)
  0x92407d09;       (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  0x92607d0b;       (* arm_AND X11 X8 (rvalue (word 18446744069414584320)) *)
  0x927ff90c;       (* arm_AND X12 X8 (rvalue (word 18446744073709551614)) *)
  0xab090063;       (* arm_ADDS X3 X3 X9 *)
  0xba0b00a5;       (* arm_ADCS X5 X5 X11 *)
  0xba0c0147;       (* arm_ADCS X7 X10 X12 *)
  0xba080084;       (* arm_ADCS X4 X4 X8 *)
  0xba0800c6;       (* arm_ADCS X6 X6 X8 *)
  0x9a080021;       (* arm_ADC X1 X1 X8 *)
  0xa90017e3;       (* arm_STP X3 X5 SP (Immediate_Offset (iword (&0))) *)
  0xa90113e7;       (* arm_STP X7 X4 SP (Immediate_Offset (iword (&16))) *)
  0xa90207e6;       (* arm_STP X6 X1 SP (Immediate_Offset (iword (&32))) *)
  0xa9460b61;       (* arm_LDP X1 X2 X27 (Immediate_Offset (iword (&96))) *)
  0xa9471363;       (* arm_LDP X3 X4 X27 (Immediate_Offset (iword (&112))) *)
  0xa9481b65;       (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&128))) *)
  0xb2407fe7;       (* arm_MOV X7 (rvalue (word 4294967295)) *)
  0xb2607fe8;       (* arm_MOV X8 (rvalue (word 18446744069414584320)) *)
  0x92800029;       (* arm_MOVN X9 (word 1) 0 *)
  0x9280000a;       (* arm_MOVN X10 (word 0) 0 *)
  0xeb0100e1;       (* arm_SUBS X1 X7 X1 *)
  0xfa020102;       (* arm_SBCS X2 X8 X2 *)
  0xfa030123;       (* arm_SBCS X3 X9 X3 *)
  0xfa040144;       (* arm_SBCS X4 X10 X4 *)
  0xfa050145;       (* arm_SBCS X5 X10 X5 *)
  0xda060146;       (* arm_SBC X6 X10 X6 *)
  0xa9030be1;       (* arm_STP X1 X2 SP (Immediate_Offset (iword (&48))) *)
  0xa90413e3;       (* arm_STP X3 X4 SP (Immediate_Offset (iword (&64))) *)
  0xa9051be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&80))) *)
  0xa9400b61;       (* arm_LDP X1 X2 X27 (Immediate_Offset (iword (&0))) *)
  0xa9411363;       (* arm_LDP X3 X4 X27 (Immediate_Offset (iword (&16))) *)
  0xa9421b65;       (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&32))) *)
  0xb2407fe7;       (* arm_MOV X7 (rvalue (word 4294967295)) *)
  0xb2607fe8;       (* arm_MOV X8 (rvalue (word 18446744069414584320)) *)
  0x92800029;       (* arm_MOVN X9 (word 1) 0 *)
  0x9280000a;       (* arm_MOVN X10 (word 0) 0 *)
  0xeb0100e1;       (* arm_SUBS X1 X7 X1 *)
  0xfa020102;       (* arm_SBCS X2 X8 X2 *)
  0xfa030123;       (* arm_SBCS X3 X9 X3 *)
  0xfa040144;       (* arm_SBCS X4 X10 X4 *)
  0xfa050145;       (* arm_SBCS X5 X10 X5 *)
  0xda060146;       (* arm_SBC X6 X10 X6 *)
  0xa9060be1;       (* arm_STP X1 X2 SP (Immediate_Offset (iword (&96))) *)
  0xa90713e3;       (* arm_STP X3 X4 SP (Immediate_Offset (iword (&112))) *)
  0xa9081be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  0xa9401b65;       (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&0))) *)
  0xa9400fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  0xab0400a5;       (* arm_ADDS X5 X5 X4 *)
  0xba0300c6;       (* arm_ADCS X6 X6 X3 *)
  0xa9412367;       (* arm_LDP X7 X8 X27 (Immediate_Offset (iword (&16))) *)
  0xa9410fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  0xba0400e7;       (* arm_ADCS X7 X7 X4 *)
  0xba030108;       (* arm_ADCS X8 X8 X3 *)
  0xa9422b69;       (* arm_LDP X9 X10 X27 (Immediate_Offset (iword (&32))) *)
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
  0xa9091be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  0xa90a23e7;       (* arm_STP X7 X8 SP (Immediate_Offset (iword (&160))) *)
  0xa90b2be9;       (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  0xa9401b65;       (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&0))) *)
  0xa9400fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  0xeb0400a5;       (* arm_SUBS X5 X5 X4 *)
  0xfa0300c6;       (* arm_SBCS X6 X6 X3 *)
  0xa9412367;       (* arm_LDP X7 X8 X27 (Immediate_Offset (iword (&16))) *)
  0xa9410fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  0xfa0400e7;       (* arm_SBCS X7 X7 X4 *)
  0xfa030108;       (* arm_SBCS X8 X8 X3 *)
  0xa9422b69;       (* arm_LDP X9 X10 X27 (Immediate_Offset (iword (&32))) *)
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
  0xa90c1be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  0xa90d23e7;       (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  0xa90e2be9;       (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  0xa9431363;       (* arm_LDP X3 X4 X27 (Immediate_Offset (iword (&48))) *)
  0xa9441b65;       (* arm_LDP X5 X6 X27 (Immediate_Offset (iword (&64))) *)
  0xa9451f61;       (* arm_LDP X1 X7 X27 (Immediate_Offset (iword (&80))) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0x9b057c6a;       (* arm_MUL X10 X3 X5 *)
  0x9bc47c6b;       (* arm_UMULH X11 X3 X4 *)
  0x9b067c6c;       (* arm_MUL X12 X3 X6 *)
  0x9bc57c6d;       (* arm_UMULH X13 X3 X5 *)
  0x9b017c6e;       (* arm_MUL X14 X3 X1 *)
  0x9bc67c6f;       (* arm_UMULH X15 X3 X6 *)
  0x9bc17c70;       (* arm_UMULH X16 X3 X1 *)
  0x9b057c91;       (* arm_MUL X17 X4 X5 *)
  0xab0b014a;       (* arm_ADDS X10 X10 X11 *)
  0xba0d018b;       (* arm_ADCS X11 X12 X13 *)
  0xba0f01cc;       (* arm_ADCS X12 X14 X15 *)
  0x9b077c6d;       (* arm_MUL X13 X3 X7 *)
  0xba1001ad;       (* arm_ADCS X13 X13 X16 *)
  0x9bc77c6e;       (* arm_UMULH X14 X3 X7 *)
  0x9a1f01ce;       (* arm_ADC X14 X14 XZR *)
  0x9b067c8f;       (* arm_MUL X15 X4 X6 *)
  0x9bc57c90;       (* arm_UMULH X16 X4 X5 *)
  0xab11016b;       (* arm_ADDS X11 X11 X17 *)
  0xba0f018c;       (* arm_ADCS X12 X12 X15 *)
  0x9b017c8f;       (* arm_MUL X15 X4 X1 *)
  0xba0f01ad;       (* arm_ADCS X13 X13 X15 *)
  0x9b077c8f;       (* arm_MUL X15 X4 X7 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9a1f03ef;       (* arm_ADC X15 XZR XZR *)
  0x9bc67c91;       (* arm_UMULH X17 X4 X6 *)
  0x9bc17c93;       (* arm_UMULH X19 X4 X1 *)
  0x9bc77c94;       (* arm_UMULH X20 X4 X7 *)
  0x9b067cb5;       (* arm_MUL X21 X5 X6 *)
  0xab10018c;       (* arm_ADDS X12 X12 X16 *)
  0xba1101ad;       (* arm_ADCS X13 X13 X17 *)
  0xba1301ce;       (* arm_ADCS X14 X14 X19 *)
  0x9a1401ef;       (* arm_ADC X15 X15 X20 *)
  0x9b017cb0;       (* arm_MUL X16 X5 X1 *)
  0x9bc67cb1;       (* arm_UMULH X17 X5 X6 *)
  0x9b047c73;       (* arm_MUL X19 X3 X4 *)
  0x9b077cb4;       (* arm_MUL X20 X5 X7 *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0xba1001ce;       (* arm_ADCS X14 X14 X16 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0x9bc17cb4;       (* arm_UMULH X20 X5 X1 *)
  0x9bc37c75;       (* arm_UMULH X21 X3 X3 *)
  0x9bc77cb6;       (* arm_UMULH X22 X5 X7 *)
  0x9b017cd7;       (* arm_MUL X23 X6 X1 *)
  0xab1101ce;       (* arm_ADDS X14 X14 X17 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a160210;       (* arm_ADC X16 X16 X22 *)
  0x9b047c91;       (* arm_MUL X17 X4 X4 *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xab1701ef;       (* arm_ADDS X15 X15 X23 *)
  0x9b077cd4;       (* arm_MUL X20 X6 X7 *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc17cd6;       (* arm_UMULH X22 X6 X1 *)
  0xab160210;       (* arm_ADDS X16 X16 X22 *)
  0x9bc77cd6;       (* arm_UMULH X22 X6 X7 *)
  0x9a160294;       (* arm_ADC X20 X20 X22 *)
  0x9b077c36;       (* arm_MUL X22 X1 X7 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab130273;       (* arm_ADDS X19 X19 X19 *)
  0xba0a014a;       (* arm_ADCS X10 X10 X10 *)
  0xba0b016b;       (* arm_ADCS X11 X11 X11 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0xba0d01ad;       (* arm_ADCS X13 X13 X13 *)
  0xba0e01ce;       (* arm_ADCS X14 X14 X14 *)
  0xba0f01ef;       (* arm_ADCS X15 X15 X15 *)
  0xba100210;       (* arm_ADCS X16 X16 X16 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0x8b1702d6;       (* arm_ADD X22 X22 X23 *)
  0xba1602d6;       (* arm_ADCS X22 X22 X22 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0xba11014a;       (* arm_ADCS X10 X10 X17 *)
  0xba040164;       (* arm_ADCS X4 X11 X4 *)
  0x9b057cab;       (* arm_MUL X11 X5 X5 *)
  0xba0b018b;       (* arm_ADCS X11 X12 X11 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0xba0501a5;       (* arm_ADCS X5 X13 X5 *)
  0x9b067ccc;       (* arm_MUL X12 X6 X6 *)
  0xba0c01cc;       (* arm_ADCS X12 X14 X12 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xba0601e6;       (* arm_ADCS X6 X15 X6 *)
  0x9b017c2d;       (* arm_MUL X13 X1 X1 *)
  0xba0d020d;       (* arm_ADCS X13 X16 X13 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xba010281;       (* arm_ADCS X1 X20 X1 *)
  0x9b077cee;       (* arm_MUL X14 X7 X7 *)
  0xba0e02ce;       (* arm_ADCS X14 X22 X14 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x9a0702e7;       (* arm_ADC X7 X23 X7 *)
  0x9b037c63;       (* arm_MUL X3 X3 X3 *)
  0xd3607d8f;       (* arm_LSL X15 X12 32 *)
  0x93cc80d0;       (* arm_EXTR X16 X6 X12 32 *)
  0x93c681b1;       (* arm_EXTR X17 X13 X6 32 *)
  0xab0c0063;       (* arm_ADDS X3 X3 X12 *)
  0xba060273;       (* arm_ADCS X19 X19 X6 *)
  0xba0d014a;       (* arm_ADCS X10 X10 X13 *)
  0xba010084;       (* arm_ADCS X4 X4 X1 *)
  0xba0e016b;       (* arm_ADCS X11 X11 X14 *)
  0xba0700a5;       (* arm_ADCS X5 X5 X7 *)
  0x9a1f0134;       (* arm_ADC X20 X9 XZR *)
  0xeb0f0063;       (* arm_SUBS X3 X3 X15 *)
  0xfa100273;       (* arm_SBCS X19 X19 X16 *)
  0xfa11014a;       (* arm_SBCS X10 X10 X17 *)
  0x93cd8035;       (* arm_EXTR X21 X1 X13 32 *)
  0xfa150084;       (* arm_SBCS X4 X4 X21 *)
  0x93c181d6;       (* arm_EXTR X22 X14 X1 32 *)
  0xfa16016b;       (* arm_SBCS X11 X11 X22 *)
  0x93ce80f7;       (* arm_EXTR X23 X7 X14 32 *)
  0xfa1700a5;       (* arm_SBCS X5 X5 X23 *)
  0xd360fcf8;       (* arm_LSR X24 X7 32 *)
  0xfa180294;       (* arm_SBCS X20 X20 X24 *)
  0xda1f03f9;       (* arm_NGC X25 XZR *)
  0xab0c020c;       (* arm_ADDS X12 X16 X12 *)
  0xba060226;       (* arm_ADCS X6 X17 X6 *)
  0xba0d02ad;       (* arm_ADCS X13 X21 X13 *)
  0xba0102c1;       (* arm_ADCS X1 X22 X1 *)
  0xba0e02ee;       (* arm_ADCS X14 X23 X14 *)
  0xba070307;       (* arm_ADCS X7 X24 X7 *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0xab0f026f;       (* arm_ADDS X15 X19 X15 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0xba060084;       (* arm_ADCS X4 X4 X6 *)
  0xba0d0166;       (* arm_ADCS X6 X11 X13 *)
  0xba0100a1;       (* arm_ADCS X1 X5 X1 *)
  0xba0e0285;       (* arm_ADCS X5 X20 X14 *)
  0xba070327;       (* arm_ADCS X7 X25 X7 *)
  0x9a10032b;       (* arm_ADC X11 X25 X16 *)
  0xd3607cac;       (* arm_LSL X12 X5 32 *)
  0x93c580ed;       (* arm_EXTR X13 X7 X5 32 *)
  0xab0c00ee;       (* arm_ADDS X14 X7 X12 *)
  0xba0d00b0;       (* arm_ADCS X16 X5 X13 *)
  0x93c78171;       (* arm_EXTR X17 X11 X7 32 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0x9a1f0173;       (* arm_ADC X19 X11 XZR *)
  0xeb0c00a5;       (* arm_SUBS X5 X5 X12 *)
  0xfa0d01cc;       (* arm_SBCS X12 X14 X13 *)
  0xcb0b022b;       (* arm_SUB X11 X17 X11 *)
  0xfa0b020b;       (* arm_SBCS X11 X16 X11 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f026d;       (* arm_SBC X13 X19 XZR *)
  0xab050063;       (* arm_ADDS X3 X3 X5 *)
  0xba0c01e5;       (* arm_ADCS X5 X15 X12 *)
  0xba0b014a;       (* arm_ADCS X10 X10 X11 *)
  0xba070084;       (* arm_ADCS X4 X4 X7 *)
  0xba0d00c6;       (* arm_ADCS X6 X6 X13 *)
  0xba1f0021;       (* arm_ADCS X1 X1 XZR *)
  0xda9f23e8;       (* arm_CSETM X8 Condition_CC *)
  0x92407d09;       (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  0x92607d0b;       (* arm_AND X11 X8 (rvalue (word 18446744069414584320)) *)
  0x927ff90c;       (* arm_AND X12 X8 (rvalue (word 18446744073709551614)) *)
  0xab090063;       (* arm_ADDS X3 X3 X9 *)
  0xba0b00a5;       (* arm_ADCS X5 X5 X11 *)
  0xba0c0147;       (* arm_ADCS X7 X10 X12 *)
  0xba080084;       (* arm_ADCS X4 X4 X8 *)
  0xba0800c6;       (* arm_ADCS X6 X6 X8 *)
  0x9a080021;       (* arm_ADC X1 X1 X8 *)
  0xa90017e3;       (* arm_STP X3 X5 SP (Immediate_Offset (iword (&0))) *)
  0xa90113e7;       (* arm_STP X7 X4 SP (Immediate_Offset (iword (&16))) *)
  0xa90207e6;       (* arm_STP X6 X1 SP (Immediate_Offset (iword (&32))) *)
  0xa94c13e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  0xa94d1be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  0xa94923e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  0xd280002a;       (* arm_MOV X10 (rvalue (word 1)) *)
  0xa94e2fe1;       (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&224))) *)
  0xa94a37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&160))) *)
  0xa94b3be2;       (* arm_LDP X2 X14 SP (Immediate_Offset (iword (&176))) *)
  0x9b077c8f;       (* arm_MUL X15 X4 X7 *)
  0x9bc77c70;       (* arm_UMULH X16 X3 X7 *)
  0x9b077cb1;       (* arm_MUL X17 X5 X7 *)
  0x9bc77c93;       (* arm_UMULH X19 X4 X7 *)
  0x9bc77cb4;       (* arm_UMULH X20 X5 X7 *)
  0x9b087c75;       (* arm_MUL X21 X3 X8 *)
  0x9b087c96;       (* arm_MUL X22 X4 X8 *)
  0xab1001ef;       (* arm_ADDS X15 X15 X16 *)
  0xba130230;       (* arm_ADCS X16 X17 X19 *)
  0x9b077cd1;       (* arm_MUL X17 X6 X7 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9b077c33;       (* arm_MUL X19 X1 X7 *)
  0x9bc77cd4;       (* arm_UMULH X20 X6 X7 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x9b077d74;       (* arm_MUL X20 X11 X7 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9bc77d77;       (* arm_UMULH X23 X11 X7 *)
  0x9a1f02f7;       (* arm_ADC X23 X23 XZR *)
  0x9b087cb8;       (* arm_MUL X24 X5 X8 *)
  0xab1501ef;       (* arm_ADDS X15 X15 X21 *)
  0xba160210;       (* arm_ADCS X16 X16 X22 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9b087cd5;       (* arm_MUL X21 X6 X8 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9b087c35;       (* arm_MUL X21 X1 X8 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0x9b087d75;       (* arm_MUL X21 X11 X8 *)
  0xba1502f5;       (* arm_ADCS X21 X23 X21 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b0c7c77;       (* arm_MUL X23 X3 X12 *)
  0x9b0c7c98;       (* arm_MUL X24 X4 X12 *)
  0x9bc87c79;       (* arm_UMULH X25 X3 X8 *)
  0xab190210;       (* arm_ADDS X16 X16 X25 *)
  0x9bc87c99;       (* arm_UMULH X25 X4 X8 *)
  0xba190231;       (* arm_ADCS X17 X17 X25 *)
  0x9bc87cb9;       (* arm_UMULH X25 X5 X8 *)
  0xba190273;       (* arm_ADCS X19 X19 X25 *)
  0x9bc87cd9;       (* arm_UMULH X25 X6 X8 *)
  0xba190294;       (* arm_ADCS X20 X20 X25 *)
  0x9bc87c39;       (* arm_UMULH X25 X1 X8 *)
  0xba1902b5;       (* arm_ADCS X21 X21 X25 *)
  0x9bc87d68;       (* arm_UMULH X8 X11 X8 *)
  0x9a0802c8;       (* arm_ADC X8 X22 X8 *)
  0xab170210;       (* arm_ADDS X16 X16 X23 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9b0c7cb6;       (* arm_MUL X22 X5 X12 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9b0c7cd6;       (* arm_MUL X22 X6 X12 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b0c7c36;       (* arm_MUL X22 X1 X12 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0c7d76;       (* arm_MUL X22 X11 X12 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b0d7c77;       (* arm_MUL X23 X3 X13 *)
  0x9b077c67;       (* arm_MUL X7 X3 X7 *)
  0x9bcc7c78;       (* arm_UMULH X24 X3 X12 *)
  0xab180231;       (* arm_ADDS X17 X17 X24 *)
  0x9bcc7c98;       (* arm_UMULH X24 X4 X12 *)
  0xba180273;       (* arm_ADCS X19 X19 X24 *)
  0x9bcc7cb8;       (* arm_UMULH X24 X5 X12 *)
  0xba180294;       (* arm_ADCS X20 X20 X24 *)
  0x9bcc7cd8;       (* arm_UMULH X24 X6 X12 *)
  0xba1802b5;       (* arm_ADCS X21 X21 X24 *)
  0x9bcc7c38;       (* arm_UMULH X24 X1 X12 *)
  0xba180108;       (* arm_ADCS X8 X8 X24 *)
  0x9bcc7d6c;       (* arm_UMULH X12 X11 X12 *)
  0x9a0c02cc;       (* arm_ADC X12 X22 X12 *)
  0xab170231;       (* arm_ADDS X17 X17 X23 *)
  0x9b0d7c96;       (* arm_MUL X22 X4 X13 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9b0d7cb6;       (* arm_MUL X22 X5 X13 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b0d7cd6;       (* arm_MUL X22 X6 X13 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0d7c36;       (* arm_MUL X22 X1 X13 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b0d7d76;       (* arm_MUL X22 X11 X13 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bcd7c77;       (* arm_UMULH X23 X3 X13 *)
  0xab170273;       (* arm_ADDS X19 X19 X23 *)
  0x9bcd7c97;       (* arm_UMULH X23 X4 X13 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9bcd7cb7;       (* arm_UMULH X23 X5 X13 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9bcd7cd7;       (* arm_UMULH X23 X6 X13 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0x9bcd7c37;       (* arm_UMULH X23 X1 X13 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9bcd7d6d;       (* arm_UMULH X13 X11 X13 *)
  0x9a0d02cd;       (* arm_ADC X13 X22 X13 *)
  0x9b027c76;       (* arm_MUL X22 X3 X2 *)
  0xab160273;       (* arm_ADDS X19 X19 X22 *)
  0x9b027c96;       (* arm_MUL X22 X4 X2 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b027cb6;       (* arm_MUL X22 X5 X2 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b027cd6;       (* arm_MUL X22 X6 X2 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b027c36;       (* arm_MUL X22 X1 X2 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9b027d76;       (* arm_MUL X22 X11 X2 *)
  0xba1601ad;       (* arm_ADCS X13 X13 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bc27c77;       (* arm_UMULH X23 X3 X2 *)
  0xab170294;       (* arm_ADDS X20 X20 X23 *)
  0x9bc27c97;       (* arm_UMULH X23 X4 X2 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9bc27cb7;       (* arm_UMULH X23 X5 X2 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0x9bc27cd7;       (* arm_UMULH X23 X6 X2 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9bc27c37;       (* arm_UMULH X23 X1 X2 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9bc27d62;       (* arm_UMULH X2 X11 X2 *)
  0x9a0202c2;       (* arm_ADC X2 X22 X2 *)
  0x9b0e7c76;       (* arm_MUL X22 X3 X14 *)
  0x9bce7c63;       (* arm_UMULH X3 X3 X14 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9b0e7c96;       (* arm_MUL X22 X4 X14 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0e7cb6;       (* arm_MUL X22 X5 X14 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b0e7cd6;       (* arm_MUL X22 X6 X14 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9b0e7c36;       (* arm_MUL X22 X1 X14 *)
  0xba1601ad;       (* arm_ADCS X13 X13 X22 *)
  0x9b0e7d76;       (* arm_MUL X22 X11 X14 *)
  0xba160042;       (* arm_ADCS X2 X2 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bce7c84;       (* arm_UMULH X4 X4 X14 *)
  0xab0302a3;       (* arm_ADDS X3 X21 X3 *)
  0xba040104;       (* arm_ADCS X4 X8 X4 *)
  0x9bce7ca5;       (* arm_UMULH X5 X5 X14 *)
  0xba050185;       (* arm_ADCS X5 X12 X5 *)
  0x9bce7cc6;       (* arm_UMULH X6 X6 X14 *)
  0xba0601a6;       (* arm_ADCS X6 X13 X6 *)
  0x9bce7c21;       (* arm_UMULH X1 X1 X14 *)
  0xba010041;       (* arm_ADCS X1 X2 X1 *)
  0x9bce7d62;       (* arm_UMULH X2 X11 X14 *)
  0x9a0202c2;       (* arm_ADC X2 X22 X2 *)
  0xab0300e7;       (* arm_ADDS X7 X7 X3 *)
  0xba0401e8;       (* arm_ADCS X8 X15 X4 *)
  0xba05020b;       (* arm_ADCS X11 X16 X5 *)
  0xba06022c;       (* arm_ADCS X12 X17 X6 *)
  0xba01026d;       (* arm_ADCS X13 X19 X1 *)
  0xba02028e;       (* arm_ADCS X14 X20 X2 *)
  0x9a1f014f;       (* arm_ADC X15 X10 XZR *)
  0xd3607c70;       (* arm_LSL X16 X3 32 *)
  0x93c38091;       (* arm_EXTR X17 X4 X3 32 *)
  0xab030223;       (* arm_ADDS X3 X17 X3 *)
  0x93c480b3;       (* arm_EXTR X19 X5 X4 32 *)
  0xba040264;       (* arm_ADCS X4 X19 X4 *)
  0x93c580d4;       (* arm_EXTR X20 X6 X5 32 *)
  0xba050285;       (* arm_ADCS X5 X20 X5 *)
  0x93c68035;       (* arm_EXTR X21 X1 X6 32 *)
  0xba0602a6;       (* arm_ADCS X6 X21 X6 *)
  0x93c18056;       (* arm_EXTR X22 X2 X1 32 *)
  0xba0102c1;       (* arm_ADCS X1 X22 X1 *)
  0xd360fc57;       (* arm_LSR X23 X2 32 *)
  0xba0202e2;       (* arm_ADCS X2 X23 X2 *)
  0x9a1f03f8;       (* arm_ADC X24 XZR XZR *)
  0xab100108;       (* arm_ADDS X8 X8 X16 *)
  0xba030163;       (* arm_ADCS X3 X11 X3 *)
  0xba040184;       (* arm_ADCS X4 X12 X4 *)
  0xba0501a5;       (* arm_ADCS X5 X13 X5 *)
  0xba0601c6;       (* arm_ADCS X6 X14 X6 *)
  0xba0101e1;       (* arm_ADCS X1 X15 X1 *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0x9a1f030b;       (* arm_ADC X11 X24 XZR *)
  0xeb1000e7;       (* arm_SUBS X7 X7 X16 *)
  0xfa110108;       (* arm_SBCS X8 X8 X17 *)
  0xfa130063;       (* arm_SBCS X3 X3 X19 *)
  0xfa140084;       (* arm_SBCS X4 X4 X20 *)
  0xfa1500a5;       (* arm_SBCS X5 X5 X21 *)
  0xfa1600c6;       (* arm_SBCS X6 X6 X22 *)
  0xfa170021;       (* arm_SBCS X1 X1 X23 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f016b;       (* arm_SBC X11 X11 XZR *)
  0xd3607c2c;       (* arm_LSL X12 X1 32 *)
  0x93c1804d;       (* arm_EXTR X13 X2 X1 32 *)
  0xab0c004e;       (* arm_ADDS X14 X2 X12 *)
  0xba0d002f;       (* arm_ADCS X15 X1 X13 *)
  0x93c28170;       (* arm_EXTR X16 X11 X2 32 *)
  0xba100042;       (* arm_ADCS X2 X2 X16 *)
  0x9a1f0171;       (* arm_ADC X17 X11 XZR *)
  0xeb0c0021;       (* arm_SUBS X1 X1 X12 *)
  0xfa0d01cc;       (* arm_SBCS X12 X14 X13 *)
  0xcb0b020b;       (* arm_SUB X11 X16 X11 *)
  0xfa0b01eb;       (* arm_SBCS X11 X15 X11 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f022d;       (* arm_SBC X13 X17 XZR *)
  0xab0100e1;       (* arm_ADDS X1 X7 X1 *)
  0xba0c0107;       (* arm_ADCS X7 X8 X12 *)
  0xba0b0063;       (* arm_ADCS X3 X3 X11 *)
  0xba020082;       (* arm_ADCS X2 X4 X2 *)
  0xba0d00a4;       (* arm_ADCS X4 X5 X13 *)
  0xba1f00c5;       (* arm_ADCS X5 X6 XZR *)
  0xda9f23e8;       (* arm_CSETM X8 Condition_CC *)
  0x92407d09;       (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  0x92607d0a;       (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  0x927ff90b;       (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  0xab090021;       (* arm_ADDS X1 X1 X9 *)
  0xba0a00e6;       (* arm_ADCS X6 X7 X10 *)
  0xba0b0063;       (* arm_ADCS X3 X3 X11 *)
  0xba080042;       (* arm_ADCS X2 X2 X8 *)
  0xba080084;       (* arm_ADCS X4 X4 X8 *)
  0x9a0800a5;       (* arm_ADC X5 X5 X8 *)
  0xa90f1be1;       (* arm_STP X1 X6 SP (Immediate_Offset (iword (&240))) *)
  0xa9100be3;       (* arm_STP X3 X2 SP (Immediate_Offset (iword (&256))) *)
  0xa91117e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  0xa94313e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  0xa9441be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  0xa9432367;       (* arm_LDP X7 X8 X27 (Immediate_Offset (iword (&48))) *)
  0xd280002a;       (* arm_MOV X10 (rvalue (word 1)) *)
  0xa9452fe1;       (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&80))) *)
  0xa944376c;       (* arm_LDP X12 X13 X27 (Immediate_Offset (iword (&64))) *)
  0xa9453b62;       (* arm_LDP X2 X14 X27 (Immediate_Offset (iword (&80))) *)
  0x9b077c8f;       (* arm_MUL X15 X4 X7 *)
  0x9bc77c70;       (* arm_UMULH X16 X3 X7 *)
  0x9b077cb1;       (* arm_MUL X17 X5 X7 *)
  0x9bc77c93;       (* arm_UMULH X19 X4 X7 *)
  0x9bc77cb4;       (* arm_UMULH X20 X5 X7 *)
  0x9b087c75;       (* arm_MUL X21 X3 X8 *)
  0x9b087c96;       (* arm_MUL X22 X4 X8 *)
  0xab1001ef;       (* arm_ADDS X15 X15 X16 *)
  0xba130230;       (* arm_ADCS X16 X17 X19 *)
  0x9b077cd1;       (* arm_MUL X17 X6 X7 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9b077c33;       (* arm_MUL X19 X1 X7 *)
  0x9bc77cd4;       (* arm_UMULH X20 X6 X7 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x9b077d74;       (* arm_MUL X20 X11 X7 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9bc77d77;       (* arm_UMULH X23 X11 X7 *)
  0x9a1f02f7;       (* arm_ADC X23 X23 XZR *)
  0x9b087cb8;       (* arm_MUL X24 X5 X8 *)
  0xab1501ef;       (* arm_ADDS X15 X15 X21 *)
  0xba160210;       (* arm_ADCS X16 X16 X22 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9b087cd5;       (* arm_MUL X21 X6 X8 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9b087c35;       (* arm_MUL X21 X1 X8 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0x9b087d75;       (* arm_MUL X21 X11 X8 *)
  0xba1502f5;       (* arm_ADCS X21 X23 X21 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b0c7c77;       (* arm_MUL X23 X3 X12 *)
  0x9b0c7c98;       (* arm_MUL X24 X4 X12 *)
  0x9bc87c79;       (* arm_UMULH X25 X3 X8 *)
  0xab190210;       (* arm_ADDS X16 X16 X25 *)
  0x9bc87c99;       (* arm_UMULH X25 X4 X8 *)
  0xba190231;       (* arm_ADCS X17 X17 X25 *)
  0x9bc87cb9;       (* arm_UMULH X25 X5 X8 *)
  0xba190273;       (* arm_ADCS X19 X19 X25 *)
  0x9bc87cd9;       (* arm_UMULH X25 X6 X8 *)
  0xba190294;       (* arm_ADCS X20 X20 X25 *)
  0x9bc87c39;       (* arm_UMULH X25 X1 X8 *)
  0xba1902b5;       (* arm_ADCS X21 X21 X25 *)
  0x9bc87d68;       (* arm_UMULH X8 X11 X8 *)
  0x9a0802c8;       (* arm_ADC X8 X22 X8 *)
  0xab170210;       (* arm_ADDS X16 X16 X23 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9b0c7cb6;       (* arm_MUL X22 X5 X12 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9b0c7cd6;       (* arm_MUL X22 X6 X12 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b0c7c36;       (* arm_MUL X22 X1 X12 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0c7d76;       (* arm_MUL X22 X11 X12 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b0d7c77;       (* arm_MUL X23 X3 X13 *)
  0x9b077c67;       (* arm_MUL X7 X3 X7 *)
  0x9bcc7c78;       (* arm_UMULH X24 X3 X12 *)
  0xab180231;       (* arm_ADDS X17 X17 X24 *)
  0x9bcc7c98;       (* arm_UMULH X24 X4 X12 *)
  0xba180273;       (* arm_ADCS X19 X19 X24 *)
  0x9bcc7cb8;       (* arm_UMULH X24 X5 X12 *)
  0xba180294;       (* arm_ADCS X20 X20 X24 *)
  0x9bcc7cd8;       (* arm_UMULH X24 X6 X12 *)
  0xba1802b5;       (* arm_ADCS X21 X21 X24 *)
  0x9bcc7c38;       (* arm_UMULH X24 X1 X12 *)
  0xba180108;       (* arm_ADCS X8 X8 X24 *)
  0x9bcc7d6c;       (* arm_UMULH X12 X11 X12 *)
  0x9a0c02cc;       (* arm_ADC X12 X22 X12 *)
  0xab170231;       (* arm_ADDS X17 X17 X23 *)
  0x9b0d7c96;       (* arm_MUL X22 X4 X13 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9b0d7cb6;       (* arm_MUL X22 X5 X13 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b0d7cd6;       (* arm_MUL X22 X6 X13 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0d7c36;       (* arm_MUL X22 X1 X13 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b0d7d76;       (* arm_MUL X22 X11 X13 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bcd7c77;       (* arm_UMULH X23 X3 X13 *)
  0xab170273;       (* arm_ADDS X19 X19 X23 *)
  0x9bcd7c97;       (* arm_UMULH X23 X4 X13 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9bcd7cb7;       (* arm_UMULH X23 X5 X13 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9bcd7cd7;       (* arm_UMULH X23 X6 X13 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0x9bcd7c37;       (* arm_UMULH X23 X1 X13 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9bcd7d6d;       (* arm_UMULH X13 X11 X13 *)
  0x9a0d02cd;       (* arm_ADC X13 X22 X13 *)
  0x9b027c76;       (* arm_MUL X22 X3 X2 *)
  0xab160273;       (* arm_ADDS X19 X19 X22 *)
  0x9b027c96;       (* arm_MUL X22 X4 X2 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b027cb6;       (* arm_MUL X22 X5 X2 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b027cd6;       (* arm_MUL X22 X6 X2 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b027c36;       (* arm_MUL X22 X1 X2 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9b027d76;       (* arm_MUL X22 X11 X2 *)
  0xba1601ad;       (* arm_ADCS X13 X13 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bc27c77;       (* arm_UMULH X23 X3 X2 *)
  0xab170294;       (* arm_ADDS X20 X20 X23 *)
  0x9bc27c97;       (* arm_UMULH X23 X4 X2 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9bc27cb7;       (* arm_UMULH X23 X5 X2 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0x9bc27cd7;       (* arm_UMULH X23 X6 X2 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9bc27c37;       (* arm_UMULH X23 X1 X2 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9bc27d62;       (* arm_UMULH X2 X11 X2 *)
  0x9a0202c2;       (* arm_ADC X2 X22 X2 *)
  0x9b0e7c76;       (* arm_MUL X22 X3 X14 *)
  0x9bce7c63;       (* arm_UMULH X3 X3 X14 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9b0e7c96;       (* arm_MUL X22 X4 X14 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0e7cb6;       (* arm_MUL X22 X5 X14 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b0e7cd6;       (* arm_MUL X22 X6 X14 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9b0e7c36;       (* arm_MUL X22 X1 X14 *)
  0xba1601ad;       (* arm_ADCS X13 X13 X22 *)
  0x9b0e7d76;       (* arm_MUL X22 X11 X14 *)
  0xba160042;       (* arm_ADCS X2 X2 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bce7c84;       (* arm_UMULH X4 X4 X14 *)
  0xab0302a3;       (* arm_ADDS X3 X21 X3 *)
  0xba040104;       (* arm_ADCS X4 X8 X4 *)
  0x9bce7ca5;       (* arm_UMULH X5 X5 X14 *)
  0xba050185;       (* arm_ADCS X5 X12 X5 *)
  0x9bce7cc6;       (* arm_UMULH X6 X6 X14 *)
  0xba0601a6;       (* arm_ADCS X6 X13 X6 *)
  0x9bce7c21;       (* arm_UMULH X1 X1 X14 *)
  0xba010041;       (* arm_ADCS X1 X2 X1 *)
  0x9bce7d62;       (* arm_UMULH X2 X11 X14 *)
  0x9a0202c2;       (* arm_ADC X2 X22 X2 *)
  0xab0300e7;       (* arm_ADDS X7 X7 X3 *)
  0xba0401e8;       (* arm_ADCS X8 X15 X4 *)
  0xba05020b;       (* arm_ADCS X11 X16 X5 *)
  0xba06022c;       (* arm_ADCS X12 X17 X6 *)
  0xba01026d;       (* arm_ADCS X13 X19 X1 *)
  0xba02028e;       (* arm_ADCS X14 X20 X2 *)
  0x9a1f014f;       (* arm_ADC X15 X10 XZR *)
  0xd3607c70;       (* arm_LSL X16 X3 32 *)
  0x93c38091;       (* arm_EXTR X17 X4 X3 32 *)
  0xab030223;       (* arm_ADDS X3 X17 X3 *)
  0x93c480b3;       (* arm_EXTR X19 X5 X4 32 *)
  0xba040264;       (* arm_ADCS X4 X19 X4 *)
  0x93c580d4;       (* arm_EXTR X20 X6 X5 32 *)
  0xba050285;       (* arm_ADCS X5 X20 X5 *)
  0x93c68035;       (* arm_EXTR X21 X1 X6 32 *)
  0xba0602a6;       (* arm_ADCS X6 X21 X6 *)
  0x93c18056;       (* arm_EXTR X22 X2 X1 32 *)
  0xba0102c1;       (* arm_ADCS X1 X22 X1 *)
  0xd360fc57;       (* arm_LSR X23 X2 32 *)
  0xba0202e2;       (* arm_ADCS X2 X23 X2 *)
  0x9a1f03f8;       (* arm_ADC X24 XZR XZR *)
  0xab100108;       (* arm_ADDS X8 X8 X16 *)
  0xba030163;       (* arm_ADCS X3 X11 X3 *)
  0xba040184;       (* arm_ADCS X4 X12 X4 *)
  0xba0501a5;       (* arm_ADCS X5 X13 X5 *)
  0xba0601c6;       (* arm_ADCS X6 X14 X6 *)
  0xba0101e1;       (* arm_ADCS X1 X15 X1 *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0x9a1f030b;       (* arm_ADC X11 X24 XZR *)
  0xeb1000e7;       (* arm_SUBS X7 X7 X16 *)
  0xfa110108;       (* arm_SBCS X8 X8 X17 *)
  0xfa130063;       (* arm_SBCS X3 X3 X19 *)
  0xfa140084;       (* arm_SBCS X4 X4 X20 *)
  0xfa1500a5;       (* arm_SBCS X5 X5 X21 *)
  0xfa1600c6;       (* arm_SBCS X6 X6 X22 *)
  0xfa170021;       (* arm_SBCS X1 X1 X23 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f016b;       (* arm_SBC X11 X11 XZR *)
  0xd3607c2c;       (* arm_LSL X12 X1 32 *)
  0x93c1804d;       (* arm_EXTR X13 X2 X1 32 *)
  0xab0c004e;       (* arm_ADDS X14 X2 X12 *)
  0xba0d002f;       (* arm_ADCS X15 X1 X13 *)
  0x93c28170;       (* arm_EXTR X16 X11 X2 32 *)
  0xba100042;       (* arm_ADCS X2 X2 X16 *)
  0x9a1f0171;       (* arm_ADC X17 X11 XZR *)
  0xeb0c0021;       (* arm_SUBS X1 X1 X12 *)
  0xfa0d01cc;       (* arm_SBCS X12 X14 X13 *)
  0xcb0b020b;       (* arm_SUB X11 X16 X11 *)
  0xfa0b01eb;       (* arm_SBCS X11 X15 X11 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f022d;       (* arm_SBC X13 X17 XZR *)
  0xab0100e1;       (* arm_ADDS X1 X7 X1 *)
  0xba0c0107;       (* arm_ADCS X7 X8 X12 *)
  0xba0b0063;       (* arm_ADCS X3 X3 X11 *)
  0xba020082;       (* arm_ADCS X2 X4 X2 *)
  0xba0d00a4;       (* arm_ADCS X4 X5 X13 *)
  0xba1f00c5;       (* arm_ADCS X5 X6 XZR *)
  0xda9f23e8;       (* arm_CSETM X8 Condition_CC *)
  0x92407d09;       (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  0x92607d0a;       (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  0x927ff90b;       (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  0xab090021;       (* arm_ADDS X1 X1 X9 *)
  0xba0a00e6;       (* arm_ADCS X6 X7 X10 *)
  0xba0b0063;       (* arm_ADCS X3 X3 X11 *)
  0xba080042;       (* arm_ADCS X2 X2 X8 *)
  0xba080084;       (* arm_ADCS X4 X4 X8 *)
  0x9a0800a5;       (* arm_ADC X5 X5 X8 *)
  0xa9061b41;       (* arm_STP X1 X6 X26 (Immediate_Offset (iword (&96))) *)
  0xa9070b43;       (* arm_STP X3 X2 X26 (Immediate_Offset (iword (&112))) *)
  0xa9081744;       (* arm_STP X4 X5 X26 (Immediate_Offset (iword (&128))) *)
  0xa94f07e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&240))) *)
  0xa9500fe2;       (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&256))) *)
  0xa95117e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  0x9240000c;       (* arm_AND X12 X0 (rvalue (word 1)) *)
  0xcb0c03ec;       (* arm_NEG X12 X12 *)
  0x92407d8d;       (* arm_AND X13 X12 (rvalue (word 4294967295)) *)
  0xab0d0006;       (* arm_ADDS X6 X0 X13 *)
  0x92607d8d;       (* arm_AND X13 X12 (rvalue (word 18446744069414584320)) *)
  0xba0d0027;       (* arm_ADCS X7 X1 X13 *)
  0x927ff98d;       (* arm_AND X13 X12 (rvalue (word 18446744073709551614)) *)
  0xba0d0048;       (* arm_ADCS X8 X2 X13 *)
  0xba0c0069;       (* arm_ADCS X9 X3 X12 *)
  0xba0c008a;       (* arm_ADCS X10 X4 X12 *)
  0xba0c00ab;       (* arm_ADCS X11 X5 X12 *)
  0x9a1f03ec;       (* arm_ADC X12 XZR XZR *)
  0x93c604e6;       (* arm_EXTR X6 X7 X6 1 *)
  0x93c70507;       (* arm_EXTR X7 X8 X7 1 *)
  0x93c80528;       (* arm_EXTR X8 X9 X8 1 *)
  0x93c90549;       (* arm_EXTR X9 X10 X9 1 *)
  0x93ca056a;       (* arm_EXTR X10 X11 X10 1 *)
  0x93cb058b;       (* arm_EXTR X11 X12 X11 1 *)
  0xab060000;       (* arm_ADDS X0 X0 X6 *)
  0xba070021;       (* arm_ADCS X1 X1 X7 *)
  0xba080042;       (* arm_ADCS X2 X2 X8 *)
  0xba090063;       (* arm_ADCS X3 X3 X9 *)
  0xba0a0084;       (* arm_ADCS X4 X4 X10 *)
  0xba0b00a5;       (* arm_ADCS X5 X5 X11 *)
  0x9a1f03e6;       (* arm_ADC X6 XZR XZR *)
  0xb2407fe7;       (* arm_MOV X7 (rvalue (word 4294967295)) *)
  0xeb070007;       (* arm_SUBS X7 X0 X7 *)
  0xb2607fe8;       (* arm_MOV X8 (rvalue (word 18446744069414584320)) *)
  0xfa080028;       (* arm_SBCS X8 X1 X8 *)
  0x92800029;       (* arm_MOVN X9 (word 1) 0 *)
  0xfa090049;       (* arm_SBCS X9 X2 X9 *)
  0xba1f006a;       (* arm_ADCS X10 X3 XZR *)
  0xba1f008b;       (* arm_ADCS X11 X4 XZR *)
  0xba1f00ac;       (* arm_ADCS X12 X5 XZR *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0x9a873000;       (* arm_CSEL X0 X0 X7 Condition_CC *)
  0x9a883021;       (* arm_CSEL X1 X1 X8 Condition_CC *)
  0x9a893042;       (* arm_CSEL X2 X2 X9 Condition_CC *)
  0x9a8a3063;       (* arm_CSEL X3 X3 X10 Condition_CC *)
  0x9a8b3084;       (* arm_CSEL X4 X4 X11 Condition_CC *)
  0x9a8c30a5;       (* arm_CSEL X5 X5 X12 Condition_CC *)
  0xa90307e0;       (* arm_STP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  0xa9040fe2;       (* arm_STP X2 X3 SP (Immediate_Offset (iword (&64))) *)
  0xa90517e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&80))) *)
  0xa94613e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  0xa9471be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  0xa94023e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&0))) *)
  0xd280002a;       (* arm_MOV X10 (rvalue (word 1)) *)
  0xa9482fe1;       (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&128))) *)
  0xa94137ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  0xa9423be2;       (* arm_LDP X2 X14 SP (Immediate_Offset (iword (&32))) *)
  0x9b077c8f;       (* arm_MUL X15 X4 X7 *)
  0x9bc77c70;       (* arm_UMULH X16 X3 X7 *)
  0x9b077cb1;       (* arm_MUL X17 X5 X7 *)
  0x9bc77c93;       (* arm_UMULH X19 X4 X7 *)
  0x9bc77cb4;       (* arm_UMULH X20 X5 X7 *)
  0x9b087c75;       (* arm_MUL X21 X3 X8 *)
  0x9b087c96;       (* arm_MUL X22 X4 X8 *)
  0xab1001ef;       (* arm_ADDS X15 X15 X16 *)
  0xba130230;       (* arm_ADCS X16 X17 X19 *)
  0x9b077cd1;       (* arm_MUL X17 X6 X7 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9b077c33;       (* arm_MUL X19 X1 X7 *)
  0x9bc77cd4;       (* arm_UMULH X20 X6 X7 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x9b077d74;       (* arm_MUL X20 X11 X7 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9bc77d77;       (* arm_UMULH X23 X11 X7 *)
  0x9a1f02f7;       (* arm_ADC X23 X23 XZR *)
  0x9b087cb8;       (* arm_MUL X24 X5 X8 *)
  0xab1501ef;       (* arm_ADDS X15 X15 X21 *)
  0xba160210;       (* arm_ADCS X16 X16 X22 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9b087cd5;       (* arm_MUL X21 X6 X8 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9b087c35;       (* arm_MUL X21 X1 X8 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0x9b087d75;       (* arm_MUL X21 X11 X8 *)
  0xba1502f5;       (* arm_ADCS X21 X23 X21 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b0c7c77;       (* arm_MUL X23 X3 X12 *)
  0x9b0c7c98;       (* arm_MUL X24 X4 X12 *)
  0x9bc87c79;       (* arm_UMULH X25 X3 X8 *)
  0xab190210;       (* arm_ADDS X16 X16 X25 *)
  0x9bc87c99;       (* arm_UMULH X25 X4 X8 *)
  0xba190231;       (* arm_ADCS X17 X17 X25 *)
  0x9bc87cb9;       (* arm_UMULH X25 X5 X8 *)
  0xba190273;       (* arm_ADCS X19 X19 X25 *)
  0x9bc87cd9;       (* arm_UMULH X25 X6 X8 *)
  0xba190294;       (* arm_ADCS X20 X20 X25 *)
  0x9bc87c39;       (* arm_UMULH X25 X1 X8 *)
  0xba1902b5;       (* arm_ADCS X21 X21 X25 *)
  0x9bc87d68;       (* arm_UMULH X8 X11 X8 *)
  0x9a0802c8;       (* arm_ADC X8 X22 X8 *)
  0xab170210;       (* arm_ADDS X16 X16 X23 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9b0c7cb6;       (* arm_MUL X22 X5 X12 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9b0c7cd6;       (* arm_MUL X22 X6 X12 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b0c7c36;       (* arm_MUL X22 X1 X12 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0c7d76;       (* arm_MUL X22 X11 X12 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b0d7c77;       (* arm_MUL X23 X3 X13 *)
  0x9b077c67;       (* arm_MUL X7 X3 X7 *)
  0x9bcc7c78;       (* arm_UMULH X24 X3 X12 *)
  0xab180231;       (* arm_ADDS X17 X17 X24 *)
  0x9bcc7c98;       (* arm_UMULH X24 X4 X12 *)
  0xba180273;       (* arm_ADCS X19 X19 X24 *)
  0x9bcc7cb8;       (* arm_UMULH X24 X5 X12 *)
  0xba180294;       (* arm_ADCS X20 X20 X24 *)
  0x9bcc7cd8;       (* arm_UMULH X24 X6 X12 *)
  0xba1802b5;       (* arm_ADCS X21 X21 X24 *)
  0x9bcc7c38;       (* arm_UMULH X24 X1 X12 *)
  0xba180108;       (* arm_ADCS X8 X8 X24 *)
  0x9bcc7d6c;       (* arm_UMULH X12 X11 X12 *)
  0x9a0c02cc;       (* arm_ADC X12 X22 X12 *)
  0xab170231;       (* arm_ADDS X17 X17 X23 *)
  0x9b0d7c96;       (* arm_MUL X22 X4 X13 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9b0d7cb6;       (* arm_MUL X22 X5 X13 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b0d7cd6;       (* arm_MUL X22 X6 X13 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0d7c36;       (* arm_MUL X22 X1 X13 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b0d7d76;       (* arm_MUL X22 X11 X13 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bcd7c77;       (* arm_UMULH X23 X3 X13 *)
  0xab170273;       (* arm_ADDS X19 X19 X23 *)
  0x9bcd7c97;       (* arm_UMULH X23 X4 X13 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9bcd7cb7;       (* arm_UMULH X23 X5 X13 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9bcd7cd7;       (* arm_UMULH X23 X6 X13 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0x9bcd7c37;       (* arm_UMULH X23 X1 X13 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9bcd7d6d;       (* arm_UMULH X13 X11 X13 *)
  0x9a0d02cd;       (* arm_ADC X13 X22 X13 *)
  0x9b027c76;       (* arm_MUL X22 X3 X2 *)
  0xab160273;       (* arm_ADDS X19 X19 X22 *)
  0x9b027c96;       (* arm_MUL X22 X4 X2 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b027cb6;       (* arm_MUL X22 X5 X2 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b027cd6;       (* arm_MUL X22 X6 X2 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b027c36;       (* arm_MUL X22 X1 X2 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9b027d76;       (* arm_MUL X22 X11 X2 *)
  0xba1601ad;       (* arm_ADCS X13 X13 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bc27c77;       (* arm_UMULH X23 X3 X2 *)
  0xab170294;       (* arm_ADDS X20 X20 X23 *)
  0x9bc27c97;       (* arm_UMULH X23 X4 X2 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9bc27cb7;       (* arm_UMULH X23 X5 X2 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0x9bc27cd7;       (* arm_UMULH X23 X6 X2 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9bc27c37;       (* arm_UMULH X23 X1 X2 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9bc27d62;       (* arm_UMULH X2 X11 X2 *)
  0x9a0202c2;       (* arm_ADC X2 X22 X2 *)
  0x9b0e7c76;       (* arm_MUL X22 X3 X14 *)
  0x9bce7c63;       (* arm_UMULH X3 X3 X14 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9b0e7c96;       (* arm_MUL X22 X4 X14 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0e7cb6;       (* arm_MUL X22 X5 X14 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b0e7cd6;       (* arm_MUL X22 X6 X14 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9b0e7c36;       (* arm_MUL X22 X1 X14 *)
  0xba1601ad;       (* arm_ADCS X13 X13 X22 *)
  0x9b0e7d76;       (* arm_MUL X22 X11 X14 *)
  0xba160042;       (* arm_ADCS X2 X2 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bce7c84;       (* arm_UMULH X4 X4 X14 *)
  0xab0302a3;       (* arm_ADDS X3 X21 X3 *)
  0xba040104;       (* arm_ADCS X4 X8 X4 *)
  0x9bce7ca5;       (* arm_UMULH X5 X5 X14 *)
  0xba050185;       (* arm_ADCS X5 X12 X5 *)
  0x9bce7cc6;       (* arm_UMULH X6 X6 X14 *)
  0xba0601a6;       (* arm_ADCS X6 X13 X6 *)
  0x9bce7c21;       (* arm_UMULH X1 X1 X14 *)
  0xba010041;       (* arm_ADCS X1 X2 X1 *)
  0x9bce7d62;       (* arm_UMULH X2 X11 X14 *)
  0x9a0202c2;       (* arm_ADC X2 X22 X2 *)
  0xab0300e7;       (* arm_ADDS X7 X7 X3 *)
  0xba0401e8;       (* arm_ADCS X8 X15 X4 *)
  0xba05020b;       (* arm_ADCS X11 X16 X5 *)
  0xba06022c;       (* arm_ADCS X12 X17 X6 *)
  0xba01026d;       (* arm_ADCS X13 X19 X1 *)
  0xba02028e;       (* arm_ADCS X14 X20 X2 *)
  0x9a1f014f;       (* arm_ADC X15 X10 XZR *)
  0xd3607c70;       (* arm_LSL X16 X3 32 *)
  0x93c38091;       (* arm_EXTR X17 X4 X3 32 *)
  0xab030223;       (* arm_ADDS X3 X17 X3 *)
  0x93c480b3;       (* arm_EXTR X19 X5 X4 32 *)
  0xba040264;       (* arm_ADCS X4 X19 X4 *)
  0x93c580d4;       (* arm_EXTR X20 X6 X5 32 *)
  0xba050285;       (* arm_ADCS X5 X20 X5 *)
  0x93c68035;       (* arm_EXTR X21 X1 X6 32 *)
  0xba0602a6;       (* arm_ADCS X6 X21 X6 *)
  0x93c18056;       (* arm_EXTR X22 X2 X1 32 *)
  0xba0102c1;       (* arm_ADCS X1 X22 X1 *)
  0xd360fc57;       (* arm_LSR X23 X2 32 *)
  0xba0202e2;       (* arm_ADCS X2 X23 X2 *)
  0x9a1f03f8;       (* arm_ADC X24 XZR XZR *)
  0xab100108;       (* arm_ADDS X8 X8 X16 *)
  0xba030163;       (* arm_ADCS X3 X11 X3 *)
  0xba040184;       (* arm_ADCS X4 X12 X4 *)
  0xba0501a5;       (* arm_ADCS X5 X13 X5 *)
  0xba0601c6;       (* arm_ADCS X6 X14 X6 *)
  0xba0101e1;       (* arm_ADCS X1 X15 X1 *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0x9a1f030b;       (* arm_ADC X11 X24 XZR *)
  0xeb1000e7;       (* arm_SUBS X7 X7 X16 *)
  0xfa110108;       (* arm_SBCS X8 X8 X17 *)
  0xfa130063;       (* arm_SBCS X3 X3 X19 *)
  0xfa140084;       (* arm_SBCS X4 X4 X20 *)
  0xfa1500a5;       (* arm_SBCS X5 X5 X21 *)
  0xfa1600c6;       (* arm_SBCS X6 X6 X22 *)
  0xfa170021;       (* arm_SBCS X1 X1 X23 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f016b;       (* arm_SBC X11 X11 XZR *)
  0xd3607c2c;       (* arm_LSL X12 X1 32 *)
  0x93c1804d;       (* arm_EXTR X13 X2 X1 32 *)
  0xab0c004e;       (* arm_ADDS X14 X2 X12 *)
  0xba0d002f;       (* arm_ADCS X15 X1 X13 *)
  0x93c28170;       (* arm_EXTR X16 X11 X2 32 *)
  0xba100042;       (* arm_ADCS X2 X2 X16 *)
  0x9a1f0171;       (* arm_ADC X17 X11 XZR *)
  0xeb0c0021;       (* arm_SUBS X1 X1 X12 *)
  0xfa0d01cc;       (* arm_SBCS X12 X14 X13 *)
  0xcb0b020b;       (* arm_SUB X11 X16 X11 *)
  0xfa0b01eb;       (* arm_SBCS X11 X15 X11 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f022d;       (* arm_SBC X13 X17 XZR *)
  0xab0100e1;       (* arm_ADDS X1 X7 X1 *)
  0xba0c0107;       (* arm_ADCS X7 X8 X12 *)
  0xba0b0063;       (* arm_ADCS X3 X3 X11 *)
  0xba020082;       (* arm_ADCS X2 X4 X2 *)
  0xba0d00a4;       (* arm_ADCS X4 X5 X13 *)
  0xba1f00c5;       (* arm_ADCS X5 X6 XZR *)
  0xda9f23e8;       (* arm_CSETM X8 Condition_CC *)
  0x92407d09;       (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  0x92607d0a;       (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  0x927ff90b;       (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  0xab090021;       (* arm_ADDS X1 X1 X9 *)
  0xba0a00e6;       (* arm_ADCS X6 X7 X10 *)
  0xba0b0063;       (* arm_ADCS X3 X3 X11 *)
  0xba080042;       (* arm_ADCS X2 X2 X8 *)
  0xba080084;       (* arm_ADCS X4 X4 X8 *)
  0x9a0800a5;       (* arm_ADC X5 X5 X8 *)
  0xa90f1be1;       (* arm_STP X1 X6 SP (Immediate_Offset (iword (&240))) *)
  0xa9100be3;       (* arm_STP X3 X2 SP (Immediate_Offset (iword (&256))) *)
  0xa91117e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  0xa94313e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  0xa9441be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  0xa9451fe1;       (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&80))) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0x9b057c6a;       (* arm_MUL X10 X3 X5 *)
  0x9bc47c6b;       (* arm_UMULH X11 X3 X4 *)
  0x9b067c6c;       (* arm_MUL X12 X3 X6 *)
  0x9bc57c6d;       (* arm_UMULH X13 X3 X5 *)
  0x9b017c6e;       (* arm_MUL X14 X3 X1 *)
  0x9bc67c6f;       (* arm_UMULH X15 X3 X6 *)
  0x9bc17c70;       (* arm_UMULH X16 X3 X1 *)
  0x9b057c91;       (* arm_MUL X17 X4 X5 *)
  0xab0b014a;       (* arm_ADDS X10 X10 X11 *)
  0xba0d018b;       (* arm_ADCS X11 X12 X13 *)
  0xba0f01cc;       (* arm_ADCS X12 X14 X15 *)
  0x9b077c6d;       (* arm_MUL X13 X3 X7 *)
  0xba1001ad;       (* arm_ADCS X13 X13 X16 *)
  0x9bc77c6e;       (* arm_UMULH X14 X3 X7 *)
  0x9a1f01ce;       (* arm_ADC X14 X14 XZR *)
  0x9b067c8f;       (* arm_MUL X15 X4 X6 *)
  0x9bc57c90;       (* arm_UMULH X16 X4 X5 *)
  0xab11016b;       (* arm_ADDS X11 X11 X17 *)
  0xba0f018c;       (* arm_ADCS X12 X12 X15 *)
  0x9b017c8f;       (* arm_MUL X15 X4 X1 *)
  0xba0f01ad;       (* arm_ADCS X13 X13 X15 *)
  0x9b077c8f;       (* arm_MUL X15 X4 X7 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9a1f03ef;       (* arm_ADC X15 XZR XZR *)
  0x9bc67c91;       (* arm_UMULH X17 X4 X6 *)
  0x9bc17c93;       (* arm_UMULH X19 X4 X1 *)
  0x9bc77c94;       (* arm_UMULH X20 X4 X7 *)
  0x9b067cb5;       (* arm_MUL X21 X5 X6 *)
  0xab10018c;       (* arm_ADDS X12 X12 X16 *)
  0xba1101ad;       (* arm_ADCS X13 X13 X17 *)
  0xba1301ce;       (* arm_ADCS X14 X14 X19 *)
  0x9a1401ef;       (* arm_ADC X15 X15 X20 *)
  0x9b017cb0;       (* arm_MUL X16 X5 X1 *)
  0x9bc67cb1;       (* arm_UMULH X17 X5 X6 *)
  0x9b047c73;       (* arm_MUL X19 X3 X4 *)
  0x9b077cb4;       (* arm_MUL X20 X5 X7 *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0xba1001ce;       (* arm_ADCS X14 X14 X16 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0x9bc17cb4;       (* arm_UMULH X20 X5 X1 *)
  0x9bc37c75;       (* arm_UMULH X21 X3 X3 *)
  0x9bc77cb6;       (* arm_UMULH X22 X5 X7 *)
  0x9b017cd7;       (* arm_MUL X23 X6 X1 *)
  0xab1101ce;       (* arm_ADDS X14 X14 X17 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a160210;       (* arm_ADC X16 X16 X22 *)
  0x9b047c91;       (* arm_MUL X17 X4 X4 *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xab1701ef;       (* arm_ADDS X15 X15 X23 *)
  0x9b077cd4;       (* arm_MUL X20 X6 X7 *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc17cd6;       (* arm_UMULH X22 X6 X1 *)
  0xab160210;       (* arm_ADDS X16 X16 X22 *)
  0x9bc77cd6;       (* arm_UMULH X22 X6 X7 *)
  0x9a160294;       (* arm_ADC X20 X20 X22 *)
  0x9b077c36;       (* arm_MUL X22 X1 X7 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab130273;       (* arm_ADDS X19 X19 X19 *)
  0xba0a014a;       (* arm_ADCS X10 X10 X10 *)
  0xba0b016b;       (* arm_ADCS X11 X11 X11 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0xba0d01ad;       (* arm_ADCS X13 X13 X13 *)
  0xba0e01ce;       (* arm_ADCS X14 X14 X14 *)
  0xba0f01ef;       (* arm_ADCS X15 X15 X15 *)
  0xba100210;       (* arm_ADCS X16 X16 X16 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0x8b1702d6;       (* arm_ADD X22 X22 X23 *)
  0xba1602d6;       (* arm_ADCS X22 X22 X22 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0xba11014a;       (* arm_ADCS X10 X10 X17 *)
  0xba040164;       (* arm_ADCS X4 X11 X4 *)
  0x9b057cab;       (* arm_MUL X11 X5 X5 *)
  0xba0b018b;       (* arm_ADCS X11 X12 X11 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0xba0501a5;       (* arm_ADCS X5 X13 X5 *)
  0x9b067ccc;       (* arm_MUL X12 X6 X6 *)
  0xba0c01cc;       (* arm_ADCS X12 X14 X12 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xba0601e6;       (* arm_ADCS X6 X15 X6 *)
  0x9b017c2d;       (* arm_MUL X13 X1 X1 *)
  0xba0d020d;       (* arm_ADCS X13 X16 X13 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xba010281;       (* arm_ADCS X1 X20 X1 *)
  0x9b077cee;       (* arm_MUL X14 X7 X7 *)
  0xba0e02ce;       (* arm_ADCS X14 X22 X14 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x9a0702e7;       (* arm_ADC X7 X23 X7 *)
  0x9b037c63;       (* arm_MUL X3 X3 X3 *)
  0xd3607d8f;       (* arm_LSL X15 X12 32 *)
  0x93cc80d0;       (* arm_EXTR X16 X6 X12 32 *)
  0x93c681b1;       (* arm_EXTR X17 X13 X6 32 *)
  0xab0c0063;       (* arm_ADDS X3 X3 X12 *)
  0xba060273;       (* arm_ADCS X19 X19 X6 *)
  0xba0d014a;       (* arm_ADCS X10 X10 X13 *)
  0xba010084;       (* arm_ADCS X4 X4 X1 *)
  0xba0e016b;       (* arm_ADCS X11 X11 X14 *)
  0xba0700a5;       (* arm_ADCS X5 X5 X7 *)
  0x9a1f0134;       (* arm_ADC X20 X9 XZR *)
  0xeb0f0063;       (* arm_SUBS X3 X3 X15 *)
  0xfa100273;       (* arm_SBCS X19 X19 X16 *)
  0xfa11014a;       (* arm_SBCS X10 X10 X17 *)
  0x93cd8035;       (* arm_EXTR X21 X1 X13 32 *)
  0xfa150084;       (* arm_SBCS X4 X4 X21 *)
  0x93c181d6;       (* arm_EXTR X22 X14 X1 32 *)
  0xfa16016b;       (* arm_SBCS X11 X11 X22 *)
  0x93ce80f7;       (* arm_EXTR X23 X7 X14 32 *)
  0xfa1700a5;       (* arm_SBCS X5 X5 X23 *)
  0xd360fcf8;       (* arm_LSR X24 X7 32 *)
  0xfa180294;       (* arm_SBCS X20 X20 X24 *)
  0xda1f03f9;       (* arm_NGC X25 XZR *)
  0xab0c020c;       (* arm_ADDS X12 X16 X12 *)
  0xba060226;       (* arm_ADCS X6 X17 X6 *)
  0xba0d02ad;       (* arm_ADCS X13 X21 X13 *)
  0xba0102c1;       (* arm_ADCS X1 X22 X1 *)
  0xba0e02ee;       (* arm_ADCS X14 X23 X14 *)
  0xba070307;       (* arm_ADCS X7 X24 X7 *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0xab0f026f;       (* arm_ADDS X15 X19 X15 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0xba060084;       (* arm_ADCS X4 X4 X6 *)
  0xba0d0166;       (* arm_ADCS X6 X11 X13 *)
  0xba0100a1;       (* arm_ADCS X1 X5 X1 *)
  0xba0e0285;       (* arm_ADCS X5 X20 X14 *)
  0xba070327;       (* arm_ADCS X7 X25 X7 *)
  0x9a10032b;       (* arm_ADC X11 X25 X16 *)
  0xa94f37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
  0xa95043ee;       (* arm_LDP X14 X16 SP (Immediate_Offset (iword (&256))) *)
  0xa9514ff1;       (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&272))) *)
  0xd37ffe74;       (* arm_LSR X20 X19 63 *)
  0x93d1fe73;       (* arm_EXTR X19 X19 X17 63 *)
  0x93d0fe31;       (* arm_EXTR X17 X17 X16 63 *)
  0x93cefe10;       (* arm_EXTR X16 X16 X14 63 *)
  0x93cdfdce;       (* arm_EXTR X14 X14 X13 63 *)
  0x93ccfdad;       (* arm_EXTR X13 X13 X12 63 *)
  0xd37ff98c;       (* arm_LSL X12 X12 1 *)
  0xab0c0063;       (* arm_ADDS X3 X3 X12 *)
  0xba0d01ef;       (* arm_ADCS X15 X15 X13 *)
  0xba0e014a;       (* arm_ADCS X10 X10 X14 *)
  0xba100084;       (* arm_ADCS X4 X4 X16 *)
  0xba1100c6;       (* arm_ADCS X6 X6 X17 *)
  0xba130021;       (* arm_ADCS X1 X1 X19 *)
  0xba1400a5;       (* arm_ADCS X5 X5 X20 *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a1f016b;       (* arm_ADC X11 X11 XZR *)
  0xd3607cac;       (* arm_LSL X12 X5 32 *)
  0x93c580ed;       (* arm_EXTR X13 X7 X5 32 *)
  0xab0c00ee;       (* arm_ADDS X14 X7 X12 *)
  0xba0d00b0;       (* arm_ADCS X16 X5 X13 *)
  0x93c78171;       (* arm_EXTR X17 X11 X7 32 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0x9a1f0173;       (* arm_ADC X19 X11 XZR *)
  0xeb0c00a5;       (* arm_SUBS X5 X5 X12 *)
  0xfa0d01cc;       (* arm_SBCS X12 X14 X13 *)
  0xcb0b022b;       (* arm_SUB X11 X17 X11 *)
  0xfa0b020b;       (* arm_SBCS X11 X16 X11 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f026d;       (* arm_SBC X13 X19 XZR *)
  0xab050063;       (* arm_ADDS X3 X3 X5 *)
  0xba0c01e5;       (* arm_ADCS X5 X15 X12 *)
  0xba0b014a;       (* arm_ADCS X10 X10 X11 *)
  0xba070084;       (* arm_ADCS X4 X4 X7 *)
  0xba0d00c6;       (* arm_ADCS X6 X6 X13 *)
  0xba1f0021;       (* arm_ADCS X1 X1 XZR *)
  0xda9f23e8;       (* arm_CSETM X8 Condition_CC *)
  0x92407d09;       (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  0x92607d0b;       (* arm_AND X11 X8 (rvalue (word 18446744069414584320)) *)
  0x927ff90c;       (* arm_AND X12 X8 (rvalue (word 18446744073709551614)) *)
  0xab090063;       (* arm_ADDS X3 X3 X9 *)
  0xba0b00a5;       (* arm_ADCS X5 X5 X11 *)
  0xba0c0147;       (* arm_ADCS X7 X10 X12 *)
  0xba080084;       (* arm_ADCS X4 X4 X8 *)
  0xba0800c6;       (* arm_ADCS X6 X6 X8 *)
  0x9a080021;       (* arm_ADC X1 X1 X8 *)
  0xa9001743;       (* arm_STP X3 X5 X26 (Immediate_Offset (iword (&0))) *)
  0xa9011347;       (* arm_STP X7 X4 X26 (Immediate_Offset (iword (&16))) *)
  0xa9020746;       (* arm_STP X6 X1 X26 (Immediate_Offset (iword (&32))) *)
  0xa94f27e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&240))) *)
  0xab080063;       (* arm_ADDS X3 X3 X8 *)
  0xba0900a5;       (* arm_ADCS X5 X5 X9 *)
  0xa95027e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&256))) *)
  0xba0800e7;       (* arm_ADCS X7 X7 X8 *)
  0xba090084;       (* arm_ADCS X4 X4 X9 *)
  0xa95127e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&272))) *)
  0xba0800c6;       (* arm_ADCS X6 X6 X8 *)
  0xba090021;       (* arm_ADCS X1 X1 X9 *)
  0xda9f33e9;       (* arm_CSETM X9 Condition_CS *)
  0xb2407fe8;       (* arm_MOV X8 (rvalue (word 4294967295)) *)
  0x8a090108;       (* arm_AND X8 X8 X9 *)
  0xeb080063;       (* arm_SUBS X3 X3 X8 *)
  0xca090108;       (* arm_EOR X8 X8 X9 *)
  0xfa0800a5;       (* arm_SBCS X5 X5 X8 *)
  0x92800028;       (* arm_MOVN X8 (word 1) 0 *)
  0x8a090108;       (* arm_AND X8 X8 X9 *)
  0xfa0800e7;       (* arm_SBCS X7 X7 X8 *)
  0xfa090084;       (* arm_SBCS X4 X4 X9 *)
  0xfa0900c6;       (* arm_SBCS X6 X6 X9 *)
  0xda090021;       (* arm_SBC X1 X1 X9 *)
  0xa90617e3;       (* arm_STP X3 X5 SP (Immediate_Offset (iword (&96))) *)
  0xa90713e7;       (* arm_STP X7 X4 SP (Immediate_Offset (iword (&112))) *)
  0xa90807e6;       (* arm_STP X6 X1 SP (Immediate_Offset (iword (&128))) *)
  0xa94013e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  0xa9411be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  0xa9421fe1;       (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&32))) *)
  0x9b057c6a;       (* arm_MUL X10 X3 X5 *)
  0x9bc47c6b;       (* arm_UMULH X11 X3 X4 *)
  0x9b067c6c;       (* arm_MUL X12 X3 X6 *)
  0x9bc57c6d;       (* arm_UMULH X13 X3 X5 *)
  0x9b017c6e;       (* arm_MUL X14 X3 X1 *)
  0x9bc67c6f;       (* arm_UMULH X15 X3 X6 *)
  0x9bc17c70;       (* arm_UMULH X16 X3 X1 *)
  0x9b057c91;       (* arm_MUL X17 X4 X5 *)
  0xab0b014a;       (* arm_ADDS X10 X10 X11 *)
  0xba0d018b;       (* arm_ADCS X11 X12 X13 *)
  0xba0f01cc;       (* arm_ADCS X12 X14 X15 *)
  0x9b077c6d;       (* arm_MUL X13 X3 X7 *)
  0xba1001ad;       (* arm_ADCS X13 X13 X16 *)
  0x9bc77c6e;       (* arm_UMULH X14 X3 X7 *)
  0x9a1f01ce;       (* arm_ADC X14 X14 XZR *)
  0x9b067c8f;       (* arm_MUL X15 X4 X6 *)
  0x9bc57c90;       (* arm_UMULH X16 X4 X5 *)
  0xab11016b;       (* arm_ADDS X11 X11 X17 *)
  0xba0f018c;       (* arm_ADCS X12 X12 X15 *)
  0x9b017c8f;       (* arm_MUL X15 X4 X1 *)
  0xba0f01ad;       (* arm_ADCS X13 X13 X15 *)
  0x9b077c8f;       (* arm_MUL X15 X4 X7 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9a1f03ef;       (* arm_ADC X15 XZR XZR *)
  0x9bc67c91;       (* arm_UMULH X17 X4 X6 *)
  0x9bc17c93;       (* arm_UMULH X19 X4 X1 *)
  0x9bc77c94;       (* arm_UMULH X20 X4 X7 *)
  0x9b067cb5;       (* arm_MUL X21 X5 X6 *)
  0xab10018c;       (* arm_ADDS X12 X12 X16 *)
  0xba1101ad;       (* arm_ADCS X13 X13 X17 *)
  0xba1301ce;       (* arm_ADCS X14 X14 X19 *)
  0x9a1401ef;       (* arm_ADC X15 X15 X20 *)
  0x9b017cb0;       (* arm_MUL X16 X5 X1 *)
  0x9bc67cb1;       (* arm_UMULH X17 X5 X6 *)
  0x9b047c73;       (* arm_MUL X19 X3 X4 *)
  0x9b077cb4;       (* arm_MUL X20 X5 X7 *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0xba1001ce;       (* arm_ADCS X14 X14 X16 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0x9bc17cb4;       (* arm_UMULH X20 X5 X1 *)
  0x9bc37c75;       (* arm_UMULH X21 X3 X3 *)
  0x9bc77cb6;       (* arm_UMULH X22 X5 X7 *)
  0x9b017cd7;       (* arm_MUL X23 X6 X1 *)
  0xab1101ce;       (* arm_ADDS X14 X14 X17 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a160210;       (* arm_ADC X16 X16 X22 *)
  0x9b047c91;       (* arm_MUL X17 X4 X4 *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xab1701ef;       (* arm_ADDS X15 X15 X23 *)
  0x9b077cd4;       (* arm_MUL X20 X6 X7 *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc17cd6;       (* arm_UMULH X22 X6 X1 *)
  0xab160210;       (* arm_ADDS X16 X16 X22 *)
  0x9bc77cd6;       (* arm_UMULH X22 X6 X7 *)
  0x9a160294;       (* arm_ADC X20 X20 X22 *)
  0x9b077c36;       (* arm_MUL X22 X1 X7 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab130273;       (* arm_ADDS X19 X19 X19 *)
  0xba0a014a;       (* arm_ADCS X10 X10 X10 *)
  0xba0b016b;       (* arm_ADCS X11 X11 X11 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0xba0d01ad;       (* arm_ADCS X13 X13 X13 *)
  0xba0e01ce;       (* arm_ADCS X14 X14 X14 *)
  0xba0f01ef;       (* arm_ADCS X15 X15 X15 *)
  0xba100210;       (* arm_ADCS X16 X16 X16 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0x8b1702d6;       (* arm_ADD X22 X22 X23 *)
  0xba1602d6;       (* arm_ADCS X22 X22 X22 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0xba11014a;       (* arm_ADCS X10 X10 X17 *)
  0xba040164;       (* arm_ADCS X4 X11 X4 *)
  0x9b057cab;       (* arm_MUL X11 X5 X5 *)
  0xba0b018b;       (* arm_ADCS X11 X12 X11 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0xba0501a5;       (* arm_ADCS X5 X13 X5 *)
  0x9b067ccc;       (* arm_MUL X12 X6 X6 *)
  0xba0c01cc;       (* arm_ADCS X12 X14 X12 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xba0601e6;       (* arm_ADCS X6 X15 X6 *)
  0x9b017c2d;       (* arm_MUL X13 X1 X1 *)
  0xba0d020d;       (* arm_ADCS X13 X16 X13 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xba010281;       (* arm_ADCS X1 X20 X1 *)
  0x9b077cee;       (* arm_MUL X14 X7 X7 *)
  0xba0e02ce;       (* arm_ADCS X14 X22 X14 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x9a0702e7;       (* arm_ADC X7 X23 X7 *)
  0x9b037c63;       (* arm_MUL X3 X3 X3 *)
  0xa9094fe3;       (* arm_STP X3 X19 SP (Immediate_Offset (iword (&144))) *)
  0xa90a13ea;       (* arm_STP X10 X4 SP (Immediate_Offset (iword (&160))) *)
  0xa90b17eb;       (* arm_STP X11 X5 SP (Immediate_Offset (iword (&176))) *)
  0xa90c1bec;       (* arm_STP X12 X6 SP (Immediate_Offset (iword (&192))) *)
  0xa90d07ed;       (* arm_STP X13 X1 SP (Immediate_Offset (iword (&208))) *)
  0xa90e1fee;       (* arm_STP X14 X7 SP (Immediate_Offset (iword (&224))) *)
  0xa94313e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  0xa9441be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  0xa94623e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&96))) *)
  0xd280002a;       (* arm_MOV X10 (rvalue (word 1)) *)
  0xa9452fe1;       (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&80))) *)
  0xa94737ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&112))) *)
  0xa9483be2;       (* arm_LDP X2 X14 SP (Immediate_Offset (iword (&128))) *)
  0x9b077c8f;       (* arm_MUL X15 X4 X7 *)
  0x9bc77c70;       (* arm_UMULH X16 X3 X7 *)
  0x9b077cb1;       (* arm_MUL X17 X5 X7 *)
  0x9bc77c93;       (* arm_UMULH X19 X4 X7 *)
  0x9bc77cb4;       (* arm_UMULH X20 X5 X7 *)
  0x9b087c75;       (* arm_MUL X21 X3 X8 *)
  0x9b087c96;       (* arm_MUL X22 X4 X8 *)
  0xab1001ef;       (* arm_ADDS X15 X15 X16 *)
  0xba130230;       (* arm_ADCS X16 X17 X19 *)
  0x9b077cd1;       (* arm_MUL X17 X6 X7 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9b077c33;       (* arm_MUL X19 X1 X7 *)
  0x9bc77cd4;       (* arm_UMULH X20 X6 X7 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x9b077d74;       (* arm_MUL X20 X11 X7 *)
  0x9bc77c37;       (* arm_UMULH X23 X1 X7 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9bc77d77;       (* arm_UMULH X23 X11 X7 *)
  0x9a1f02f7;       (* arm_ADC X23 X23 XZR *)
  0x9b087cb8;       (* arm_MUL X24 X5 X8 *)
  0xab1501ef;       (* arm_ADDS X15 X15 X21 *)
  0xba160210;       (* arm_ADCS X16 X16 X22 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9b087cd5;       (* arm_MUL X21 X6 X8 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9b087c35;       (* arm_MUL X21 X1 X8 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0x9b087d75;       (* arm_MUL X21 X11 X8 *)
  0xba1502f5;       (* arm_ADCS X21 X23 X21 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b0c7c77;       (* arm_MUL X23 X3 X12 *)
  0x9b0c7c98;       (* arm_MUL X24 X4 X12 *)
  0x9bc87c79;       (* arm_UMULH X25 X3 X8 *)
  0xab190210;       (* arm_ADDS X16 X16 X25 *)
  0x9bc87c99;       (* arm_UMULH X25 X4 X8 *)
  0xba190231;       (* arm_ADCS X17 X17 X25 *)
  0x9bc87cb9;       (* arm_UMULH X25 X5 X8 *)
  0xba190273;       (* arm_ADCS X19 X19 X25 *)
  0x9bc87cd9;       (* arm_UMULH X25 X6 X8 *)
  0xba190294;       (* arm_ADCS X20 X20 X25 *)
  0x9bc87c39;       (* arm_UMULH X25 X1 X8 *)
  0xba1902b5;       (* arm_ADCS X21 X21 X25 *)
  0x9bc87d68;       (* arm_UMULH X8 X11 X8 *)
  0x9a0802c8;       (* arm_ADC X8 X22 X8 *)
  0xab170210;       (* arm_ADDS X16 X16 X23 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9b0c7cb6;       (* arm_MUL X22 X5 X12 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9b0c7cd6;       (* arm_MUL X22 X6 X12 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b0c7c36;       (* arm_MUL X22 X1 X12 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0c7d76;       (* arm_MUL X22 X11 X12 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b0d7c77;       (* arm_MUL X23 X3 X13 *)
  0x9b077c67;       (* arm_MUL X7 X3 X7 *)
  0x9bcc7c78;       (* arm_UMULH X24 X3 X12 *)
  0xab180231;       (* arm_ADDS X17 X17 X24 *)
  0x9bcc7c98;       (* arm_UMULH X24 X4 X12 *)
  0xba180273;       (* arm_ADCS X19 X19 X24 *)
  0x9bcc7cb8;       (* arm_UMULH X24 X5 X12 *)
  0xba180294;       (* arm_ADCS X20 X20 X24 *)
  0x9bcc7cd8;       (* arm_UMULH X24 X6 X12 *)
  0xba1802b5;       (* arm_ADCS X21 X21 X24 *)
  0x9bcc7c38;       (* arm_UMULH X24 X1 X12 *)
  0xba180108;       (* arm_ADCS X8 X8 X24 *)
  0x9bcc7d6c;       (* arm_UMULH X12 X11 X12 *)
  0x9a0c02cc;       (* arm_ADC X12 X22 X12 *)
  0xab170231;       (* arm_ADDS X17 X17 X23 *)
  0x9b0d7c96;       (* arm_MUL X22 X4 X13 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9b0d7cb6;       (* arm_MUL X22 X5 X13 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b0d7cd6;       (* arm_MUL X22 X6 X13 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0d7c36;       (* arm_MUL X22 X1 X13 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b0d7d76;       (* arm_MUL X22 X11 X13 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bcd7c77;       (* arm_UMULH X23 X3 X13 *)
  0xab170273;       (* arm_ADDS X19 X19 X23 *)
  0x9bcd7c97;       (* arm_UMULH X23 X4 X13 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9bcd7cb7;       (* arm_UMULH X23 X5 X13 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9bcd7cd7;       (* arm_UMULH X23 X6 X13 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0x9bcd7c37;       (* arm_UMULH X23 X1 X13 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9bcd7d6d;       (* arm_UMULH X13 X11 X13 *)
  0x9a0d02cd;       (* arm_ADC X13 X22 X13 *)
  0x9b027c76;       (* arm_MUL X22 X3 X2 *)
  0xab160273;       (* arm_ADDS X19 X19 X22 *)
  0x9b027c96;       (* arm_MUL X22 X4 X2 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b027cb6;       (* arm_MUL X22 X5 X2 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b027cd6;       (* arm_MUL X22 X6 X2 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b027c36;       (* arm_MUL X22 X1 X2 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9b027d76;       (* arm_MUL X22 X11 X2 *)
  0xba1601ad;       (* arm_ADCS X13 X13 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bc27c77;       (* arm_UMULH X23 X3 X2 *)
  0xab170294;       (* arm_ADDS X20 X20 X23 *)
  0x9bc27c97;       (* arm_UMULH X23 X4 X2 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9bc27cb7;       (* arm_UMULH X23 X5 X2 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0x9bc27cd7;       (* arm_UMULH X23 X6 X2 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9bc27c37;       (* arm_UMULH X23 X1 X2 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9bc27d62;       (* arm_UMULH X2 X11 X2 *)
  0x9a0202c2;       (* arm_ADC X2 X22 X2 *)
  0x9b0e7c76;       (* arm_MUL X22 X3 X14 *)
  0x9bce7c63;       (* arm_UMULH X3 X3 X14 *)
  0xab160294;       (* arm_ADDS X20 X20 X22 *)
  0x9b0e7c96;       (* arm_MUL X22 X4 X14 *)
  0xba1602b5;       (* arm_ADCS X21 X21 X22 *)
  0x9b0e7cb6;       (* arm_MUL X22 X5 X14 *)
  0xba160108;       (* arm_ADCS X8 X8 X22 *)
  0x9b0e7cd6;       (* arm_MUL X22 X6 X14 *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0x9b0e7c36;       (* arm_MUL X22 X1 X14 *)
  0xba1601ad;       (* arm_ADCS X13 X13 X22 *)
  0x9b0e7d76;       (* arm_MUL X22 X11 X14 *)
  0xba160042;       (* arm_ADCS X2 X2 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bce7c84;       (* arm_UMULH X4 X4 X14 *)
  0xab0302a3;       (* arm_ADDS X3 X21 X3 *)
  0xba040104;       (* arm_ADCS X4 X8 X4 *)
  0x9bce7ca5;       (* arm_UMULH X5 X5 X14 *)
  0xba050185;       (* arm_ADCS X5 X12 X5 *)
  0x9bce7cc6;       (* arm_UMULH X6 X6 X14 *)
  0xba0601a6;       (* arm_ADCS X6 X13 X6 *)
  0x9bce7c21;       (* arm_UMULH X1 X1 X14 *)
  0xba010041;       (* arm_ADCS X1 X2 X1 *)
  0x9bce7d62;       (* arm_UMULH X2 X11 X14 *)
  0x9a0202c2;       (* arm_ADC X2 X22 X2 *)
  0xa9492fe8;       (* arm_LDP X8 X11 SP (Immediate_Offset (iword (&144))) *)
  0xa94a37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&160))) *)
  0xa94b57ee;       (* arm_LDP X14 X21 SP (Immediate_Offset (iword (&176))) *)
  0xab0800e7;       (* arm_ADDS X7 X7 X8 *)
  0xba0b01ef;       (* arm_ADCS X15 X15 X11 *)
  0xba0c0210;       (* arm_ADCS X16 X16 X12 *)
  0xba0d0231;       (* arm_ADCS X17 X17 X13 *)
  0xba0e0273;       (* arm_ADCS X19 X19 X14 *)
  0xba150294;       (* arm_ADCS X20 X20 X21 *)
  0xa94c2fe8;       (* arm_LDP X8 X11 SP (Immediate_Offset (iword (&192))) *)
  0xa94d37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&208))) *)
  0xa94e57ee;       (* arm_LDP X14 X21 SP (Immediate_Offset (iword (&224))) *)
  0xba080063;       (* arm_ADCS X3 X3 X8 *)
  0xba0b0084;       (* arm_ADCS X4 X4 X11 *)
  0xba0c00a5;       (* arm_ADCS X5 X5 X12 *)
  0xba0d00c6;       (* arm_ADCS X6 X6 X13 *)
  0xba0e0021;       (* arm_ADCS X1 X1 X14 *)
  0xba150042;       (* arm_ADCS X2 X2 X21 *)
  0x9a1f03f9;       (* arm_ADC X25 XZR XZR *)
  0xab0300e7;       (* arm_ADDS X7 X7 X3 *)
  0xba0401e8;       (* arm_ADCS X8 X15 X4 *)
  0xba05020b;       (* arm_ADCS X11 X16 X5 *)
  0xba06022c;       (* arm_ADCS X12 X17 X6 *)
  0xba01026d;       (* arm_ADCS X13 X19 X1 *)
  0xba02028e;       (* arm_ADCS X14 X20 X2 *)
  0x9a0a032f;       (* arm_ADC X15 X25 X10 *)
  0xd3607c70;       (* arm_LSL X16 X3 32 *)
  0x93c38091;       (* arm_EXTR X17 X4 X3 32 *)
  0xab030223;       (* arm_ADDS X3 X17 X3 *)
  0x93c480b3;       (* arm_EXTR X19 X5 X4 32 *)
  0xba040264;       (* arm_ADCS X4 X19 X4 *)
  0x93c580d4;       (* arm_EXTR X20 X6 X5 32 *)
  0xba050285;       (* arm_ADCS X5 X20 X5 *)
  0x93c68035;       (* arm_EXTR X21 X1 X6 32 *)
  0xba0602a6;       (* arm_ADCS X6 X21 X6 *)
  0x93c18056;       (* arm_EXTR X22 X2 X1 32 *)
  0xba0102c1;       (* arm_ADCS X1 X22 X1 *)
  0x93c28337;       (* arm_EXTR X23 X25 X2 32 *)
  0xba0202e2;       (* arm_ADCS X2 X23 X2 *)
  0x9a1f0338;       (* arm_ADC X24 X25 XZR *)
  0xab100108;       (* arm_ADDS X8 X8 X16 *)
  0xba030163;       (* arm_ADCS X3 X11 X3 *)
  0xba040184;       (* arm_ADCS X4 X12 X4 *)
  0xba0501a5;       (* arm_ADCS X5 X13 X5 *)
  0xba0601c6;       (* arm_ADCS X6 X14 X6 *)
  0xba0101e1;       (* arm_ADCS X1 X15 X1 *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0x9a1f030b;       (* arm_ADC X11 X24 XZR *)
  0xeb1000e7;       (* arm_SUBS X7 X7 X16 *)
  0xfa110108;       (* arm_SBCS X8 X8 X17 *)
  0xfa130063;       (* arm_SBCS X3 X3 X19 *)
  0xfa140084;       (* arm_SBCS X4 X4 X20 *)
  0xfa1500a5;       (* arm_SBCS X5 X5 X21 *)
  0xfa1600c6;       (* arm_SBCS X6 X6 X22 *)
  0xfa170021;       (* arm_SBCS X1 X1 X23 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f016b;       (* arm_SBC X11 X11 XZR *)
  0xd3607c2c;       (* arm_LSL X12 X1 32 *)
  0x93c1804d;       (* arm_EXTR X13 X2 X1 32 *)
  0xab0c004e;       (* arm_ADDS X14 X2 X12 *)
  0xba0d002f;       (* arm_ADCS X15 X1 X13 *)
  0x93c28170;       (* arm_EXTR X16 X11 X2 32 *)
  0xba100042;       (* arm_ADCS X2 X2 X16 *)
  0x9a1f0171;       (* arm_ADC X17 X11 XZR *)
  0xeb0c0021;       (* arm_SUBS X1 X1 X12 *)
  0xfa0d01cc;       (* arm_SBCS X12 X14 X13 *)
  0xcb0b020b;       (* arm_SUB X11 X16 X11 *)
  0xfa0b01eb;       (* arm_SBCS X11 X15 X11 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f022d;       (* arm_SBC X13 X17 XZR *)
  0xab0100e1;       (* arm_ADDS X1 X7 X1 *)
  0xba0c0107;       (* arm_ADCS X7 X8 X12 *)
  0xba0b0063;       (* arm_ADCS X3 X3 X11 *)
  0xba020082;       (* arm_ADCS X2 X4 X2 *)
  0xba0d00a4;       (* arm_ADCS X4 X5 X13 *)
  0xba1f00c5;       (* arm_ADCS X5 X6 XZR *)
  0xda9f23e8;       (* arm_CSETM X8 Condition_CC *)
  0x92407d09;       (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  0x92607d0a;       (* arm_AND X10 X8 (rvalue (word 18446744069414584320)) *)
  0x927ff90b;       (* arm_AND X11 X8 (rvalue (word 18446744073709551614)) *)
  0xab090021;       (* arm_ADDS X1 X1 X9 *)
  0xba0a00e6;       (* arm_ADCS X6 X7 X10 *)
  0xba0b0063;       (* arm_ADCS X3 X3 X11 *)
  0xba080042;       (* arm_ADCS X2 X2 X8 *)
  0xba080084;       (* arm_ADCS X4 X4 X8 *)
  0x9a0800a5;       (* arm_ADC X5 X5 X8 *)
  0xa9031b41;       (* arm_STP X1 X6 X26 (Immediate_Offset (iword (&48))) *)
  0xa9040b43;       (* arm_STP X3 X2 X26 (Immediate_Offset (iword (&64))) *)
  0xa9051744;       (* arm_STP X4 X5 X26 (Immediate_Offset (iword (&80))) *)
  0xa95253f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&288))) *)
  0xa9535bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&304))) *)
  0xa95463f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&320))) *)
  0xa9556bf9;       (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&336))) *)
  0xa9567ffb;       (* arm_LDP X27 XZR SP (Immediate_Offset (iword (&352))) *)
  0x9105c3ff;       (* arm_ADD SP SP (rvalue (word 368)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let P384_JDOUBLE_ALT_EXEC = ARM_MK_EXEC_RULE p384_jdouble_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* Common supporting definitions and lemmas for component proofs.            *)
(* ------------------------------------------------------------------------- *)

let lvs =
 ["x_1",[`X27`; `0`];
  "y_1",[`X27`; `48`];
  "z_1",[`X27`; `96`];
  "x_3",[`X26`; `0`];
  "y_3",[`X26`; `48`];
  "z_3",[`X26`; `96`];
  "z2",[`SP`; `0`];
  "y2",[`SP`; `0`];
  "zneg",[`SP`; `48`];
  "mh",[`SP`; `48`];
  "xneg",[`SP`; `96`];
  "t1",[`SP`; `96`];
  "xpz2",[`SP`; `144`];
  "xmz2",[`SP`; `192`];
  "x2p",[`SP`; `240`];
  "nxy2",[`SP`; `240`];
  "y4",[`SP`; `144`]];;

let DESUM_RULE' = cache DESUM_RULE and DECARRY_RULE' = cache DECARRY_RULE;;

(* ------------------------------------------------------------------------- *)
(* Instances of sqr.                                                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_SQR_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_ALT_EXEC p384_jdouble_alt_mc 166 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1.
    !n. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x1a68) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X27 s = read X27 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  read(memory :> bytes(word_add (read p3 t) (word n3),
                       8 * 6)) s = (n EXP 2) MOD p_384)
           (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10;
                       X11; X12; X13; X14; X15; X16; X17; X19; X20;
                       X21; X22; X23; X24; X25] ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
  (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_SQR_P384_ALT_TAC P384_JDOUBLE_ALT_EXEC);;

(* ------------------------------------------------------------------------- *)
(* Instances of mul.                                                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MUL_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_ALT_EXEC p384_jdouble_alt_mc 220 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x1a68) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X27 s = read X27 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  read(memory :> bytes(word_add (read p3 t) (word n3),
                       8 * 6)) s = (m * n) MOD p_384)
            (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                        X10; X11; X12; X13; X14; X15; X16; X17; X19;
                        X20; X21; X22; X23; X24; X25] ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
  (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_MUL_P384_ALT_TAC P384_JDOUBLE_ALT_EXEC);;

(* ------------------------------------------------------------------------- *)
(* Instances of sub.                                                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_SUB_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_ALT_EXEC
    p384_jdouble_alt_mc 27 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x1a68) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X27 s = read X27 t /\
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  ARM_STEPS_TAC P384_JDOUBLE_ALT_EXEC [13] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC (14--27) (14--27) THEN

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

let LOCAL_WEAKADD_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_ALT_EXEC
    p384_jdouble_alt_mc 27 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x1a68) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X27 s = read X27 t /\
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC (1--12) (1--12) THEN
  SUBGOAL_THEN `carry_s12 <=> 2 EXP 384 <= m + n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC P384_JDOUBLE_ALT_EXEC [13] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN
  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC (14--27) (14--27) THEN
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
(* negw_p384(P0,P1): P0 := p_384 - P1 for P1 <= p_384 (16 instructions).     *)
(* ------------------------------------------------------------------------- *)

let NEGW_P384_CORE_TAC =
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC (8--13) (1--16) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s16" THEN

  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `n <= p_384` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; p_384] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  EXPAND_TAC "n" THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[REAL_BITVAL_NOT; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

(* ------------------------------------------------------------------------- *)
(* half3_p384(P0,P1): P0 := 3 * P1 / 2 mod p_384 for P1 < p_384 (47          *)
(* instructions). With n = P1, it computes                                   *)
(*                                                                           *)
(*   h = (if ODD n then n + p_384 else n) DIV 2   (X6..X11 after step 21)    *)
(*   s = n + h                                    (7 words, after step 28)   *)
(*                                                                           *)
(* and then s - p_384, whose borrow carry_s38 <=> s < p_384 selects s or     *)
(* s - p_384, i.e. s MOD p_384 as s < 2 * p_384. And 2 * h is the even       *)
(* number n or n + p_384, so 2 * s == 3 * n (mod p_384).                     *)
(* ------------------------------------------------------------------------- *)

let HALF3_P384_CORE_TAC =
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN

  (*** The mask for the conditional addition of p_384 ***)

  ARM_STEPS_TAC P384_JDOUBLE_ALT_EXEC (1--6) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_LZERO; WORD_AND_1_BITVAL]) THEN
  SUBGOAL_THEN `bit 0 (n_0:int64) <=> ODD n` SUBST_ALL_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[BIT_LSB; ODD_ADD; ODD_MULT; ODD_EXP] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  (*** The halving, with the shifted words named h0, ..., h5 ***)

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC [7;9;11;12;13;14] (7--21) THEN
  ABBREV_TAC `h = (if ODD n then n + p_384 else n) DIV 2` THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [read X6 s21; read X7 s21; read X8 s21;
      read X9 s21; read X10 s21; read X11 s21] = h`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "h" THEN
    SUBGOAL_THEN
     `2 EXP 384 * bitval carry_s14 +
      bignum_of_wordlist [sum_s7; sum_s9; sum_s11; sum_s12; sum_s13; sum_s14] =
      if ODD n then n + p_384 else n`
    (SUBST1_TAC o SYM) THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      EXPAND_TAC "n" THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
      CONV_TAC WORD_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN
    REWRITE_TAC[MATCH_MP VAL_WORD_SUBWORD_JOIN_64 (ARITH_RULE `1 <= 64`)] THEN
    SIMP_TAC[VAL_WORD_BITVAL; ADD_CLAUSES; MULT_CLAUSES; BITVAL_BOUND_ALT;
             MOD_LT; EXP_1] THEN
    ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC] THEN
  MAP_EVERY REABBREV_TAC
   [`h0 = read X6 s21`; `h1 = read X7 s21`; `h2 = read X8 s21`;
    `h3 = read X9 s21`; `h4 = read X10 s21`; `h5 = read X11 s21`] THEN

  (*** The 7-word sum s = n + h ***)

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC (22--27) (22--28) THEN
  SUBGOAL_THEN
   `2 EXP 384 * bitval carry_s27 +
    bignum_of_wordlist [sum_s22; sum_s23; sum_s24; sum_s25; sum_s26; sum_s27] =
    n + h`
  ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME
     `bignum_of_wordlist [h0:int64; h1; h2; h3; h4; h5] = h`)) THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The trial subtraction s - p_384, with borrow carry_s38 ***)

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC [30;32;34;35;36;37;38] (29--38) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [REAL_BITVAL_NOT; ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN `carry_s38 <=> n + h < p_384` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
    SUBST1_TAC(SYM(ASSUME
     `2 EXP 384 * bitval carry_s27 +
      bignum_of_wordlist
       [sum_s22:int64; sum_s23; sum_s24; sum_s25; sum_s26; sum_s27] =
      n + h`)) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** The selection and the stores ***)

  ARM_STEPS_TAC P384_JDOUBLE_ALT_EXEC (39--47) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `n + h < 2 * p_384` ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME `(if ODD n then n + p_384 else n) DIV 2 = h`)) THEN
    UNDISCH_TAC `n < p_384` THEN COND_CASES_TAC THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** The result is (n + h) MOD p_384 and 2 * (n + h) == 3 * n ***)

  MATCH_MP_TAC(MESON[]
   `!x. (x < p_384 /\ (2 * x == 3 * n) (mod p_384)) /\ y = x
        ==> y < p_384 /\ (2 * y == 3 * n) (mod p_384)`) THEN
  EXISTS_TAC `(n + h) MOD p_384` THEN CONJ_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; p_384; ARITH_EQ]; ALL_TAC] THEN
    REWRITE_TAC[CONG] THEN CONV_TAC MOD_DOWN_CONV THEN
    REWRITE_TAC[GSYM CONG; LEFT_ADD_DISTRIB] THEN
    SUBGOAL_THEN `2 * h = if ODD n then n + p_384 else n` SUBST1_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `(if ODD n then n + p_384 else n) DIV 2 = h`)) THEN
      MATCH_MP_TAC(ARITH_RULE `x MOD 2 = 0 ==> 2 * x DIV 2 = x`) THEN
      REWRITE_TAC[GSYM EVEN_MOD] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[EVEN_ADD; GSYM NOT_ODD] THEN
      REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV;
      COND_CASES_TAC THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN

  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s47" THEN
  ASM_SIMP_TAC[MOD_CASES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `n + h < p_384` THEN
    SUBST1_TAC(SYM(ASSUME
     `2 EXP 384 * bitval carry_s27 +
      bignum_of_wordlist
       [sum_s22:int64; sum_s23; sum_s24; sum_s25; sum_s26; sum_s27] =
      n + h`)) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN
    BOOL_CASES_TAC `carry_s27:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES; p_384] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`p_384 <= n + h`; `n + h < 2 * p_384`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  SUBST1_TAC(SYM(ASSUME
   `2 EXP 384 * bitval carry_s27 +
    bignum_of_wordlist
     [sum_s22:int64; sum_s23; sum_s24; sum_s25; sum_s26; sum_s27] =
    n + h`)) THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[p_384] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

let LOCAL_NEGW_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_ALT_EXEC p384_jdouble_alt_mc 16 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1.
    !n. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x1a68) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X27 s = read X27 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  (n <= p_384
                   ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s = p_384 - n))
           (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10] ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
  NEGW_P384_CORE_TAC;;

let LOCAL_HALF3_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_ALT_EXEC p384_jdouble_alt_mc 47 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1.
    !n. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x1a68) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X27 s = read X27 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  (n < p_384
                   ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s < p_384 /\
                       (2 * read(memory :> bytes(word_add (read p3 t)
                                                  (word n3),8 * 6)) s ==
                        3 * n) (mod p_384)))
           (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                       X11; X12; X13] ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
  HALF3_P384_CORE_TAC;;

(* ------------------------------------------------------------------------- *)
(* Instances of sqr_wide and sqr_add2t.                                      *)
(*                                                                           *)
(* Both macros are made from sqr_p384 (= bignum_sqr_p384_alt), so the        *)
(* proofs follow BIGNUM_SQR_P384_ALT_TAC and reuse its lemmas                *)
(* (p384_shift6_lemma, p384_shift3_lemma, p384_sub_lemma, p384_sign_lemma,   *)
(* p384_inc_lemma, p384_wrap_lemma, p384_offset_lemma).                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* sqr_wide_p384(P0,P1): P0[0..11] := P1^2. This is sqr's steps 1-3 and      *)
(* 5-97 (the constant move 4 is omitted, so sqr's step k > 4 is step k - 1   *)
(* here), then 6 stp. The proof is the first part of the sqr proof.          *)
(* ------------------------------------------------------------------------- *)

let SQR_WIDE_P384_CORE_TAC =
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN
  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC (1--96) (1--102) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

let LOCAL_SQR_WIDE_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_ALT_EXEC p384_jdouble_alt_mc 102 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1.
    !n. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x1a68) (word_add (read p3 t) (word n3),96)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X27 s = read X27 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  read(memory :> bytes(word_add (read p3 t) (word n3),
                       8 * 12)) s = n EXP 2)
           (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10;
                       X11; X12; X13; X14; X15; X16; X17; X19; X20;
                       X21; X22; X23; X24; X25] ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 12)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
  SQR_WIDE_P384_CORE_TAC;;

(* ------------------------------------------------------------------------- *)
(* sqr_add2t_p384(P0,P3,P1,P2), with m = P1 and n = P2:                      *)
(*   steps   1-134  sqr's 1-134: m^2 = l + 2^384 * h and the first fold      *)
(*                  r1 = l + c * h + 2^384 (9 words), c = 2^384 - p_384;     *)
(*   steps 135-153  load n, form 2 * n (7 words, by extr #63) and add it:    *)
(*                  r2 = r1 + 2 * n, whose top word is still <= 1;           *)
(*   steps 154-185  sqr's 135-166 (step k here is sqr's k - 19): second      *)
(*                  fold t = r2 MOD 2^384 + c * g, g = r2 DIV 2^384, so      *)
(*                  m^2 + 2 * n + 2^384 = (h + g) * p_384 + t, and the final *)
(*                  correction w = (m^2 + 2 * n) MOD p_384, stored to P0;    *)
(*   steps 186-209  weakadd_p384 tail: w + n, minus p_384 if it carries      *)
(*                  out of 2^384, stored to P3.                              *)
(* ------------------------------------------------------------------------- *)

(*** 2 * n from the lsl, extr and lsr by 1 bit of the words of n ***)

let p384_add2t_shl1_lemma = prove
 (`!x. (2 EXP 1 * x) MOD 2 EXP 64 = 2 EXP 1 * x MOD 2 EXP 63`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 1 * 2 EXP 63`] THEN
  REWRITE_TAC[MOD_MULT2]);;

let p384_add2t_double6_lemma = prove
 (`!h0 h1 h2 h3 h4 h5:int64.
      &(val(word_shl h0 1)) +
      &2 pow 64 *
      &(val(word_subword ((word_join:int64->int64->int128) h1 h0) (63,64)
            :int64)) +
      &2 pow 128 *
      &(val(word_subword ((word_join:int64->int64->int128) h2 h1) (63,64)
            :int64)) +
      &2 pow 192 *
      &(val(word_subword ((word_join:int64->int64->int128) h3 h2) (63,64)
            :int64)) +
      &2 pow 256 *
      &(val(word_subword ((word_join:int64->int64->int128) h4 h3) (63,64)
            :int64)) +
      &2 pow 320 *
      &(val(word_subword ((word_join:int64->int64->int128) h5 h4) (63,64)
            :int64)) +
      &2 pow 384 * &(val(word_ushr h5 63)):real =
      &2 * &(bignum_of_wordlist [h0;h1;h2;h3;h4;h5])`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; VAL_WORD_SHL; VAL_WORD_USHR;
           DIMINDEX_64; ARITH_RULE `63 <= 64`] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p384_add2t_shl1_lemma] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [t; `9223372036854775808`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(h0:int64)`; `val(h1:int64)`; `val(h2:int64)`;
    `val(h3:int64)`; `val(h4:int64)`; `val(h5:int64)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

(*** The congruence for the weakly reduced w + n ***)

let p384_add2t_weakcong_lemma = prove
 (`!w n x p.
        (w == x) (mod p) /\ (~(w + n < 2 EXP 384) ==> p <= w + n)
        ==> ((if w + n < 2 EXP 384 then w + n else (w + n) - p) ==
             x + n) (mod p)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [NUMBER_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (MP_TAC o MATCH_MP (ARITH_RULE `p <= x ==> (x - p) + p = x:num`))) THEN
    SPEC_TAC(`(w + n) - p`,`y:num`) THEN NUMBER_TAC]);;

(*** Use the assumption x MOD p_384 = w ***)

let P384_ADD2T_MODW_TAC ttac =
  FIRST_ASSUM(ttac o check (fun th ->
    let c = concl th in
    is_eq c && rand c = `w:num` && is_binary "MOD" (lhand c)));;

let SQR_ADD2T_P384_CORE_TAC =
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[ARITH_RULE `m EXP 2 + 3 * n = (m EXP 2 + 2 * n) + n`] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** The 12-word square l + 2^384 * h, exactly as in sqr ***)

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC (1--97) (1--97) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `m EXP 2 =
    bignum_of_wordlist
     [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84;
      sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96]`
  SUBST1_TAC THENL
   [EXPAND_TAC "m" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The first fold r1 = l + c * h + 2^384, exactly as in sqr ***)

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC
   ((101--106) @ [108;109;110;112;114;116;118] @ (120--125) @ (127--134))
   (98--134) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; p384_inc_lemma; p384_sign_lemma]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s108; sum_s127; sum_s128; sum_s129; sum_s130; sum_s131;
        sum_s132; sum_s133; sum_s134]):real =
    &(bignum_of_wordlist
       [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist
       [sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96]) +
    &2 pow 384`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`576`; `carry_s118:bool`; `carry_s134:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL [`sum_s86:int64`; `sum_s88:int64`; `sum_s90:int64`;
                    `sum_s92:int64`; `sum_s94:int64`; `sum_s96:int64`]
             p384_shift6_lemma) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Adding 2 * n to the 9-word r1: r2 = l + c * h + 2^384 + 2 * n. ***)
  (*** The top carry is in effect discarded, justified by r2 < 2^576. ***)

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC (145--153) (135--153) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s145; sum_s146; sum_s147; sum_s148; sum_s149; sum_s150;
        sum_s151; sum_s152; sum_s153]):real =
    &(bignum_of_wordlist
       [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist
       [sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96]) +
    &2 pow 384 + &2 * &n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`576`; `F`; `carry_s153:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      EXPAND_TAC "n" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      EXPAND_TAC "n" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL [`y_0:int64`; `y_1:int64`; `y_2:int64`;
                    `y_3:int64`; `y_4:int64`; `y_5:int64`]
             p384_add2t_double6_lemma) THEN
      FIRST_X_ASSUM(MP_TAC o check
       (can (term_match [] `&(bignum_of_wordlist l):real = a`) o concl)) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      EXPAND_TAC "n" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                  BITVAL_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The part g = r2 DIV 2^384 has a top word g2 <= 1 ***)

  SUBGOAL_THEN `val(sum_s153:int64) <= 1` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&(bignum_of_wordlist
         [sum_s145; sum_s146; sum_s147; sum_s148; sum_s149; sum_s150;
          sum_s151; sum_s152; sum_s153]):real < &2 pow 513`
    MP_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
        can (term_match [] `&(bignum_of_wordlist l):real = a`) (concl th) &&
        free_in `sum_s153:int64` (concl th))) THEN
      EXPAND_TAC "n" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; GSYM REAL_OF_NUM_LT] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN

  (*** The second fold t = r + c * g where r = r2 MOD 2^384, as in sqr ***)

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC
   [156;157;159;160;161;162;164;165;166;167;168;169;170;171;172]
   (154--172) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  FIRST_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_sub_lemma th])) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s167; sum_s168; sum_s169; sum_s170; sum_s171; sum_s172]) +
    &2 pow 384 * &(bitval carry_s172):real =
    &(bignum_of_wordlist
       [sum_s145; sum_s146; sum_s147; sum_s148; sum_s149; sum_s150]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist [sum_s151; sum_s152; sum_s153])`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`sum_s151:int64`; `sum_s152:int64`; `sum_s153:int64`]
           p384_shift3_lemma) THEN
    UNDISCH_TAC `val(sum_s153:int64) <= 1` THEN
    DISCH_THEN(fun bth ->
      ANTS_TAC THENL [MP_TAC bth THEN ARITH_TAC; ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        GEN_DECARRY_RULE [REWRITE_RULE[GSYM REAL_OF_NUM_LE] bth])) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Hence m^2 + 2 * n + 2^384 = (h + g) * p_384 + t where c <= t ***)
  (*** and t < 2^384 + p_384, and bit 384 of t is the last carry    ***)

  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s167; sum_s168; sum_s169; sum_s170; sum_s171; sum_s172;
          word(bitval carry_s172)]` THEN
  SUBGOAL_THEN
   `(bignum_of_wordlist
      [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84;
       sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96] + 2 * n) +
    2 EXP 384 =
    (bignum_of_wordlist
      [sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96] +
     bignum_of_wordlist [sum_s151; sum_s152; sum_s153]) * p_384 + t /\
    2 EXP 384 <= t + p_384 /\ t < 2 EXP 384 + p_384 /\
    (t < 2 EXP 384 <=> ~carry_s172)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a`) o concl))) THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l) + b:real = a`) o concl)) THEN
    UNDISCH_TAC `val(sum_s153:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(MATCH_MP (ARITH_RULE
      `n < 2 EXP 64 ==> n <= 18446744073709551615`) (SPEC t VAL_BOUND_64)))
     [`sum_s145:int64`; `sum_s146:int64`; `sum_s147:int64`;
      `sum_s148:int64`; `sum_s149:int64`; `sum_s150:int64`;
      `sum_s151:int64`; `sum_s152:int64`;
      `sum_s167:int64`; `sum_s168:int64`; `sum_s169:int64`;
      `sum_s170:int64`; `sum_s171:int64`; `sum_s172:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    BOOL_CASES_TAC `carry_s172:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The final correction, a masked addition of p_384 modulo 2^384, ***)
  (*** giving w = (m^2 + 2 * n) MOD p_384 in [x3,x5,x7,x4,x6,x1].     ***)

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC (177--182) (173--182) THEN
  SUBGOAL_THEN
   `(bignum_of_wordlist
      [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84;
       sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96] + 2 * n)
    MOD p_384 =
    bignum_of_wordlist
     [sum_s177; sum_s178; sum_s179; sum_s180; sum_s181; sum_s182]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_offset_lemma THEN
    MAP_EVERY EXISTS_TAC
     [`bignum_of_wordlist
        [sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96] +
       bignum_of_wordlist [sum_s151; sum_s152; sum_s153]`;
      `t:num`; `carry_s172:bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384;
                VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    ASM_CASES_TAC `carry_s172:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Store P0, and set up w for the weakadd tail ***)

  ARM_STEPS_TAC P384_JDOUBLE_ALT_EXEC (183--185) THEN
  ABBREV_TAC
   `w = bignum_of_wordlist
         [sum_s177; sum_s178; sum_s179; sum_s180; sum_s181; sum_s182]` THEN
  SUBGOAL_THEN `w + n < 2 EXP 384 + p_384` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE
     `w < p /\ n < 2 EXP 384 ==> w + n < 2 EXP 384 + p`) THEN
    CONJ_TAC THENL
     [P384_ADD2T_MODW_TAC(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[MOD_LT_EQ; p_384] THEN CONV_TAC NUM_REDUCE_CONV;
      EXPAND_TAC "n" THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[]];
    ALL_TAC] THEN

  (*** The weakadd tail: w + n, then subtract p_384 if 2^384 <= w + n ***)

  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC [187;188;190;191;193;194]
   (186--194) THEN
  SUBGOAL_THEN `carry_s194 <=> 2 EXP 384 <= w + n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["w"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC P384_JDOUBLE_ALT_EXEC [195] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN
  ARM_ACCSTEPS_TAC P384_JDOUBLE_ALT_EXEC [198;200;203;204;205;206]
   (196--209) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The postcondition is the P3 congruence, then P0 = w ***)

  CONJ_TAC THENL
   [ALL_TAC;
    CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(MESON[]
   `!x:num. (x == a) (mod p) /\ y = x ==> (y == a) (mod p)`) THEN
  EXISTS_TAC `if w + n < 2 EXP 384 then w + n else (w + n) - p_384` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC p384_add2t_weakcong_lemma THEN CONJ_TAC THENL
     [P384_ADD2T_MODW_TAC(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[CONG_LMOD; CONG_REFL];
      REWRITE_TAC[p_384] THEN ARITH_TAC];
    ALL_TAC] THEN

  (*** The value stored to P3, as in the weakadd_p384 proof ***)

  RULE_ASSUM_TAC(REWRITE_RULE[SYM(NUM_REDUCE_CONV `2 EXP 384`)]) THEN
  ABBREV_TAC `b <=> 2 EXP 384 <= w + n` THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[GSYM NOT_LE] THEN DISCARD_STATE_TAC "s209" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; COND_SWAP] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    UNDISCH_TAC `w + n < 2 EXP 384 + p_384` THEN
    EXPAND_TAC "b" THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  SUBGOAL_THEN
   `&(if b then (w + n) - p_384 else w + n):real =
    if b then (&w + &n) - &p_384 else &w + &n`
  SUBST1_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN
    UNDISCH_TAC `b:bool` THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["w"; "n"] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

let LOCAL_SQR_ADD2T_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_ALT_EXEC p384_jdouble_alt_mc 209 lvs
  `!(t:armstate) pcin pcout p3 n3 p4 n4 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x1a68) (word_add (read p3 t) (word n3),48) /\
    nonoverlapping (word pc,0x1a68) (word_add (read p4 t) (word n4),48) /\
    nonoverlapping (word_add (read p3 t) (word n3),48)
                   (word_add (read p2 t) (word n2),48) /\
    nonoverlapping (word_add (read p3 t) (word n3),48)
                   (word_add (read p4 t) (word n4),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X27 s = read X27 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  (read(memory :> bytes(word_add (read p4 t) (word n4),
                        8 * 6)) s == m EXP 2 + 3 * n) (mod p_384) /\
                  read(memory :> bytes(word_add (read p3 t) (word n3),
                       8 * 6)) s = (m EXP 2 + 2 * n) MOD p_384)
           (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10;
                       X11; X12; X13; X14; X15; X16; X17; X19; X20;
                       X21; X22; X23; X24; X25] ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6);
                memory :> bytes(word_add (read p4 t) (word n4),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
  SQR_ADD2T_P384_CORE_TAC;;

(* ------------------------------------------------------------------------- *)
(* Instances of mul_addw: P0 := (P1 * P2 + w) MOD p_384, where w is the      *)
(* 12-word number at P3.                                                     *)
(*                                                                           *)
(* The code is mul_p384 (= bignum_mul_p384_alt) with w added to the 12-word  *)
(* product before the reduction: steps 1-150 are mul's steps 1-150, steps    *)
(* 151-169 add w (the carry out, a 13th word 0 or 1, goes to x25) and steps  *)
(* 170-239 are mul's steps 151-220, except that the first fold includes the  *)
(* 13th word (steps 176, 188 and 190). So the first fold computes            *)
(* l' + c * h' + 2^384 where h' is a 7-word top part with top word <= 1, and *)
(* the part g of its result above 2^384 has 1 <= g and top word <= 2 (it is  *)
(* <= 1 in mul). The second fold and the final correction are as in mul.     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The 7-word analog of p384_shift6_lemma, for the shifted words forming     *)
(* 2^32 * h', where the top word h6 < 2^32 (here 0 or 1) is taken in by an   *)
(* extr, not an lsr. And the analog of p384_sub_lemma with g2 <= 2.          *)
(* ------------------------------------------------------------------------- *)

let p384_addw_shift7_lemma = prove
 (`!h0 h1 h2 h3 h4 h5 h6:int64.
      val h6 < 2 EXP 32
      ==> &(val(word_shl h0 32)) +
          &2 pow 64 *
          &(val(word_subword ((word_join:int64->int64->int128) h1 h0) (32,64)
                :int64)) +
          &2 pow 128 *
          &(val(word_subword ((word_join:int64->int64->int128) h2 h1) (32,64)
                :int64)) +
          &2 pow 192 *
          &(val(word_subword ((word_join:int64->int64->int128) h3 h2) (32,64)
                :int64)) +
          &2 pow 256 *
          &(val(word_subword ((word_join:int64->int64->int128) h4 h3) (32,64)
                :int64)) +
          &2 pow 320 *
          &(val(word_subword ((word_join:int64->int64->int128) h5 h4) (32,64)
                :int64)) +
          &2 pow 384 *
          &(val(word_subword ((word_join:int64->int64->int128) h6 h5) (32,64)
                :int64)):real =
          &2 pow 32 * &(bignum_of_wordlist [h0;h1;h2;h3;h4;h5;h6])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; VAL_WORD_SHL; VAL_WORD_USHR;
           DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p384_shl32_lemma] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [t; `4294967296`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(h0:int64)`; `val(h1:int64)`; `val(h2:int64)`;
    `val(h3:int64)`; `val(h4:int64)`; `val(h5:int64)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let p384_addw_sub_lemma = prove
 (`!g1 g2:int64.
      val g2 <= 2
      ==> &(val(word_sub
             (word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
              :int64)
             g2)):real =
          &(val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
                :int64)) -
          &(val g2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `val(g2:int64) <=
    val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64):int64)`
  ASSUME_TAC THENL
   [SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
     (ARITH_RULE `n <= 2 ==> n = 0 \/ n = 1 \/ n = 2`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[VAL_WORD_SUB_CASES; REAL_OF_NUM_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* The proof of the main goal after the initial setup, in the style of       *)
(* BIGNUM_MUL_P384_ALT_TAC (and sharing its first 150 steps), taking the     *)
(* EXEC theorem as a parameter. The steps are referred to by number.         *)
(* ------------------------------------------------------------------------- *)

let MUL_ADDW_P384_TAC execth =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "z_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** The 12-word product l + 2^384 * h, by operand scanning ***)

  ARM_ACCSTEPS_TAC execth (1--150) (1--150) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `m * n =
    bignum_of_wordlist
     [mullo_s9; sum_s28; sum_s52; sum_s77; sum_s102; sum_s128;
      sum_s141; sum_s142; sum_s144; sum_s146; sum_s148; sum_s150]`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Adding w gives the 13-word sum l' + 2^384 * h', where the 7-word ***)
  (*** top part h' has as its top word x25 = word(bitval carry_s168)    ***)

  ARM_ACCSTEPS_TAC execth ((154--159) @ (163--168)) (151--169) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s9; sum_s28; sum_s52; sum_s77; sum_s102; sum_s128;
      sum_s141; sum_s142; sum_s144; sum_s146; sum_s148; sum_s150] + w =
    bignum_of_wordlist
     [sum_s154; sum_s155; sum_s156; sum_s157; sum_s158; sum_s159;
      sum_s163; sum_s164; sum_s165; sum_s166; sum_s167; sum_s168;
      word(bitval carry_s168)]`
  SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The first fold r1 = l' + c * h' + 2^384, with s = 2^32 * h' in the ***)
  (*** shifts. As in mul the top carries are in effect discarded. The two ***)
  (*** plain adc steps 176 and 190 now add the 13th word and a carry (and ***)
  (*** in 176 the 1 giving the 2^384), and their own carries, which do    ***)
  (*** not wrap, are shown zero by DECARRY_RULE.                          ***)

  ARM_ACCSTEPS_TAC execth
   ((170--176) @ [179;181;183;185;187;189;190] @ (191--207))
   (170--207) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s199; sum_s200; sum_s201; sum_s202; sum_s203; sum_s204;
        sum_s205; sum_s206; sum_s207]):real =
    &(bignum_of_wordlist
       [sum_s154; sum_s155; sum_s156; sum_s157; sum_s158; sum_s159]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist
       [sum_s163; sum_s164; sum_s165; sum_s166; sum_s167; sum_s168;
        word(bitval carry_s168)]) +
    &2 pow 384`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`576`; `carry_s207:bool`; `carry_s198:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                  VAL_WORD_BITVAL] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                  VAL_WORD_BITVAL] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL [`sum_s163:int64`; `sum_s164:int64`; `sum_s165:int64`;
                    `sum_s166:int64`; `sum_s167:int64`; `sum_s168:int64`;
                    `word(bitval carry_s168):int64`]
             p384_addw_shift7_lemma) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[VAL_WORD_BITVAL] THEN
        MATCH_MP_TAC(ARITH_RULE `b <= 1 ==> b < 2 EXP 32`) THEN
        REWRITE_TAC[BITVAL_BOUND];
        ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(fun ths ->
        let ths1,ths2 = partition
         (fun th -> let fvs = frees(concl th) in
                    mem `carry_s176:bool` fvs || mem `carry_s190:bool` fvs)
         ths in
        MP_TAC(end_itlist CONJ (DECARRY_RULE ths1 @ ths2))) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                  VAL_WORD_BITVAL] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The part g = r1 DIV 2^384 has a top word g2 <= 2, since h' < 2^385, ***)
  (*** and g >= 1 because of the 2^384                                     ***)

  SUBGOAL_THEN `val(sum_s207:int64) <= 2` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `n <= 2 <=> n < 3`; GSYM REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c + d`) o
      concl)) THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`sum_s154:int64`; `sum_s155:int64`; `sum_s156:int64`; `sum_s157:int64`;
      `sum_s158:int64`; `sum_s159:int64`; `sum_s163:int64`; `sum_s164:int64`;
      `sum_s165:int64`; `sum_s166:int64`; `sum_s167:int64`;
      `sum_s168:int64`] THEN
    MP_TAC(SPEC `carry_s168:bool` BITVAL_BOUND) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= bignum_of_wordlist [sum_s205; sum_s206; sum_s207]`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c + d`) o
      concl)) THEN
    MP_TAC(ISPEC
     `[sum_s199:int64; sum_s200; sum_s201; sum_s202; sum_s203; sum_s204]`
     BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_X_ASSUM(MP_TAC o
      check (fun th -> is_eq(concl th) && rand(concl th) = `0`)) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The second fold t = r + c * g where r = r1 MOD 2^384 ***)

  ARM_ACCSTEPS_TAC execth
   [210;211;213;214;215;216;218;219;220;221;222;223;224;225;226]
   (208--226) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  FIRST_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_addw_sub_lemma th])) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s221; sum_s222; sum_s223; sum_s224; sum_s225; sum_s226]) +
    &2 pow 384 * &(bitval carry_s226):real =
    &(bignum_of_wordlist
       [sum_s199; sum_s200; sum_s201; sum_s202; sum_s203; sum_s204]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist [sum_s205; sum_s206; sum_s207])`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`sum_s205:int64`; `sum_s206:int64`; `sum_s207:int64`]
           p384_shift3_lemma) THEN
    UNDISCH_TAC `val(sum_s207:int64) <= 2` THEN
    DISCH_THEN(fun bth ->
      ANTS_TAC THENL [MP_TAC bth THEN ARITH_TAC; ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        GEN_DECARRY_RULE [REWRITE_RULE[GSYM REAL_OF_NUM_LE] bth])) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The final correction, exactly as in mul: add p_384 modulo 2^384 ***)
  (*** when the carry out of t is clear, giving t - c, else t - 2^384  ***)

  ARM_STEPS_TAC execth [227] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
  ARM_ACCSTEPS_TAC execth (231--236) (228--239) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN

  (*** Since m * n + w = (h' + g - 1) * p_384 + t - c, the quotient is ***)
  (*** h' + g - 1 + b and the remainder t - c * (1 - b) where b is the ***)
  (*** carry, i.e. bit 384 of t                                       ***)

  CONV_TAC SYM_CONV THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_REM] THEN
  MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC
   `&(bignum_of_wordlist
       [sum_s163; sum_s164; sum_s165; sum_s166; sum_s167; sum_s168;
        word(bitval carry_s168)]) +
    &(bignum_of_wordlist [sum_s205; sum_s206; sum_s207]) - &1 +
    &(bitval carry_s226):int` THEN
  REWRITE_TAC[INT_ABS_NUM; INT_POS] THEN
  REWRITE_TAC[int_eq; int_lt; int_add_th; int_mul_th; int_sub_th;
              int_of_num_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!a:real. x = q * p + a /\ (&0 <= a /\ a < p) /\ p < &2 pow 384 /\
             (&0 <= z /\ z < &2 pow 384) /\
             ((&0 <= z /\ z < &2 pow 384) /\ (&0 <= a /\ a < &2 pow 384)
              ==> z = a)
             ==> x = q * p + z /\ z < p`) THEN
  EXISTS_TAC
   `&(bignum_of_wordlist
       [sum_s221; sum_s222; sum_s223; sum_s224; sum_s225; sum_s226]) -
    (&1 - &(bitval carry_s226)) *
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1):real` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,7)] THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c + d`) o
      concl)) THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l) + b:real = a`) o concl)) THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,3)] THEN
    REWRITE_TAC[p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l) + b:real = a`) o concl)) THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `1 <= bignum_of_wordlist l`) o concl)) THEN
    MAP_EVERY (fun l -> MP_TAC(ISPEC l BIGNUM_OF_WORDLIST_BOUND_LENGTH))
     [`[sum_s205:int64; sum_s206; sum_s207]`;
      `[sum_s199:int64; sum_s200; sum_s201; sum_s202; sum_s203; sum_s204]`;
      `[sum_s221:int64; sum_s222; sum_s223; sum_s224; sum_s225;
        sum_s226]`] THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    BOOL_CASES_TAC `carry_s226:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  BOOL_CASES_TAC `carry_s226:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

(* ------------------------------------------------------------------------- *)
(* The core tactic for ARM_MACRO_SIM_ABBREV_TAC and the local tactic.        *)
(* ------------------------------------------------------------------------- *)

let MUL_ADDW_P384_CORE_TAC =
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MUL_ADDW_P384_TAC P384_JDOUBLE_ALT_EXEC;;

let LOCAL_MUL_ADDW_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_ALT_EXEC p384_jdouble_alt_mc 239 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2 p4 n4.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    !w. read(memory :> bytes(word_add (read p4 t) (word n4),8 * 12)) t = w
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x1a68) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X27 s = read X27 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n /\
              read(memory :> bytes(word_add (read p4 t) (word n4),8 * 12)) s =
              w)
             (\s. read PC s = pcout /\
                  read(memory :> bytes(word_add (read p3 t) (word n3),
                       8 * 6)) s = (m * n + w) MOD p_384)
            (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                        X10; X11; X12; X13; X14; X15; X16; X17; X19;
                        X20; X21; X22; X23; X24; X25] ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
  MUL_ADDW_P384_CORE_TAC;;

(* ------------------------------------------------------------------------- *)
(* Overall point operation proof.                                            *)
(* ------------------------------------------------------------------------- *)

let represents_plain_p384 = new_definition
 `represents_plain_p384 P (x,y,z) <=>
        x < p_384 /\ y < p_384 /\ z < p_384 /\
        weierstrass_of_jacobian (integer_mod_ring p_384)
         (tripled (modular_decode (384,p_384)) (x,y,z)) = P`;;

let unilemma0 = prove
 (`x = a MOD p_384 ==> x < p_384 /\ &x = &a rem &p_384`,
  REWRITE_TAC[INT_OF_NUM_REM; p_384] THEN ARITH_TAC);;

let rem_cong = prove
 (`!x e p:int. x = e rem p ==> (x == e) (mod p)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]);;

(* Abbreviate the second output of sqr_add2t_p384 (t1), the buffer whose     *)
(* value is only known up to a congruence.                                   *)

let ABBREV_T1_TAC =
  W(fun (asl,w) ->
    let th = snd(find (can (term_match []
               `(read (memory :> bytes(a,8 * 6)) s == e) (mod p_384)`) o
               concl o snd) asl) in
    let rd = find_term (can (term_match []
               `read (memory :> bytes(a,8 * 6)) s`)) (concl th) in
    ABBREV_TAC (mk_eq(`t1:num`,rd)));;

(* The output (x3,y3,z3) is the usual doubling (xd,yd,zd) scaled by -1/2,    *)
(* i.e. (xd/4,-yd/8,-zd/2), which represents the same point.                 *)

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

(* The scaling: (c^2 x,-c^3 y,-c z) is the same point as (x,y,z) for any     *)
(* c coprime to p. (INTEGER_RULE fails on this with c = &2 directly.)        *)

let scaled_jacobian_lemma = prove
 (`!p c x3 y3 z3 xd yd zd:int.
     coprime(c,p) /\ (c pow 2 * x3 == xd) (mod p) /\
     (--(c pow 3) * y3 == yd) (mod p) /\ (--c * z3 == zd) (mod p)
     ==> (p divides z3 <=> p divides zd) /\
         (x3 * zd pow 2 == xd * z3 pow 2) (mod p) /\
         (y3 * zd pow 3 == yd * z3 pow 3) (mod p)`,
  CONV_TAC INTEGER_RULE);;

let weierstrass_of_jacobian_p384_double_scaled = prove
 (`!P1 x1 y1 z1 x3 y3 z3.
        (&4 * x3 ==
         (&3 * (x1 pow 2 - z1 pow 4)) pow 2 - &8 * x1 * y1 pow 2)
        (mod &p_384) /\
        (-- &8 * y3 ==
         &3 * (x1 pow 2 - z1 pow 4) *
         (&4 * x1 * y1 pow 2 -
          ((&3 * (x1 pow 2 - z1 pow 4)) pow 2 - &8 * x1 * y1 pow 2)) -
         &8 * y1 pow 4) (mod &p_384) /\
        (-- &2 * z3 == &2 * y1 * z1) (mod &p_384)
        ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384) = P1
            ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                  (x3 rem &p_384,y3 rem &p_384,z3 rem &p_384) =
                group_mul p384_group P1 P1`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `xd:int = (&3 * (x1 pow 2 - z1 pow 4)) pow 2 - &8 * x1 * y1 pow 2` THEN
  ABBREV_TAC
   `yd:int = &3 * (x1 pow 2 - z1 pow 4) * (&4 * x1 * y1 pow 2 - xd) -
         &8 * y1 pow 4` THEN
  ABBREV_TAC `zd:int = &2 * y1 * z1` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `weierstrass_of_jacobian (integer_mod_ring p_384)
      (xd rem &p_384,yd rem &p_384,zd rem &p_384)` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384; jacobian_point;
                  IN_INTEGER_MOD_RING_CARRIER] THEN
      REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[jacobian_eq; INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC[INT_REM_EQ; INT_REM_EQ_0] THEN
    MATCH_MP_TAC(SPECL [`&p_384:int`; `&2:int`] scaled_jacobian_lemma) THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM num_coprime; p_384] THEN
    CONV_TAC(ONCE_DEPTH_CONV COPRIME_CONV) THEN REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
    MATCH_MP_TAC weierstrass_of_jacobian_p384_double THEN
    REWRITE_TAC[jacobian_double_unexceptional; nistp384;
                INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
    MAP_EVERY EXPAND_TAC ["zd"; "yd"; "xd"] THEN
    SPEC_TAC(`&p_384:int`,`p:int`) THEN
    CONV_TAC INTEGER_RULE]);;

let P384_JDOUBLE_ALT_CORRECT = time prove
 (`!p3 p1 t1 pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,288))
            [(word pc,0x1a68); (p1,144); (p3,144)] /\
        nonoverlapping (p3,144) (word pc,0x1a68)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
                  read PC s = word(pc + 0x18) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1] s /\
                  bignum_triple_from_memory (p1,6) s = t1)
             (\s. read PC s = word (pc + 0x1a4c) /\
                  !P. represents_plain_p384 P t1
                      ==> represents_plain_p384 (group_mul p384_group P P)
                            (bignum_triple_from_memory(p3,6) s))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20;
                      X21; X22; X23; X24; X25; X26; X27] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(stackpointer,288)])`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`;
    `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN

  LOCAL_SQR_P384_TAC 2 ["z2";"z_1"] THEN
  LOCAL_NEGW_P384_TAC 0 ["zneg";"z_1"] THEN
  LOCAL_NEGW_P384_TAC 0 ["xneg";"x_1"] THEN
  LOCAL_WEAKADD_P384_TAC 0 ["xpz2";"x_1";"z2"] THEN
  LOCAL_SUB_P384_TAC 0 ["xmz2";"x_1";"z2"] THEN
  LOCAL_SQR_P384_TAC 0 ["y2";"y_1"] THEN
  LOCAL_MUL_P384_TAC 0 ["x2p";"xmz2";"xpz2"] THEN
  LOCAL_MUL_P384_TAC 0 ["z_3";"zneg";"y_1"] THEN
  LOCAL_HALF3_P384_TAC 0 ["mh";"x2p"] THEN
  LOCAL_MUL_P384_TAC 0 ["nxy2";"xneg";"y2"] THEN
  LOCAL_SQR_ADD2T_P384_TAC 0 ["x_3";"t1";"mh";"nxy2"] THEN
  ABBREV_T1_TAC THEN
  LOCAL_SQR_WIDE_P384_TAC 0 ["y4";"y2"] THEN
  LOCAL_MUL_ADDW_P384_TAC 0 ["y_3";"mh";"t1";"y4"] THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s15" THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  X_GEN_TAC `P:(int#int)option` THEN
  REWRITE_TAC[represents_plain_p384; tripled; modular_decode] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if can (term_match [] `x = a MOD p_384`) (concl th) &&
       is_var(lhs(concl th))
    then STRIP_ASSUME_TAC(MATCH_MP unilemma0 th) else NO_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    STRIP_TAC]) THEN
  REPEAT(CONJ_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; p_384] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_double_scaled THEN
  SUBGOAL_THEN
   `(&zneg:int == -- &z1) (mod &p_384) /\ (&xneg:int == -- &x1) (mod &p_384)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
    CONJ_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP rem_cong o
    check ((=) `&xmz2:int` o lhs o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_REM_EQ]) THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `(a:int == b) (mod &p_384)`) o concl))) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  SPEC_TAC(`&p_384:int`,`p:int`) THEN CONV_TAC INTEGER_RULE);;

let P384_JDOUBLE_ALT_SUBROUTINE_CORRECT = time prove
 (`!p3 p1 t1 pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 368),368))
            [(word pc,0x1a68); (p1,144); (p3,144)] /\
        nonoverlapping (p3,144) (word pc,0x1a68)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [p3; p1] s /\
                  bignum_triple_from_memory (p1,6) s = t1)
             (\s. read PC s = returnaddress /\
                  !P. represents_plain_p384 P t1
                      ==> represents_plain_p384 (group_mul p384_group P P)
                            (bignum_triple_from_memory(p3,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(word_sub stackpointer (word 368),368)])`,
  ARM_ADD_RETURN_STACK_TAC P384_JDOUBLE_ALT_EXEC
   P384_JDOUBLE_ALT_CORRECT
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27]` 368);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "p384_jdouble_alt" subroutine_signatures)
    P384_JDOUBLE_ALT_CORRECT
    P384_JDOUBLE_ALT_EXEC;;

let P384_JDOUBLE_ALT_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,288))
           [word pc,6760; p1,144; p3,144] /\
           nonoverlapping (p3,144) (word pc,6760)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
                    read PC s = word (pc + 24) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 6732) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p3 pc stackpointer /\
                         memaccess_inbounds e2
                         [p1,144; p3,144; stackpointer,288]
                         [p3,144; stackpointer,288]))
               (MAYCHANGE
                [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                 X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25;
                 X26; X27] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE
                [memory :> bytes (p3,144);
                 memory :> bytes (stackpointer,288)])`,
  ASSERT_CONCL_TAC full_spec THEN
  REWRITE_TAC[MODIFIABLE_SIMD_REGS;SOME_FLAGS] THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars P384_JDOUBLE_ALT_EXEC);;

let P384_JDOUBLE_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 368),368))
              [(word pc,0x1a68); (p1,144); (p3,144)] /\
          nonoverlapping (p3,144) (word pc,0x1a68)
          ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) p384_jdouble_alt_mc /\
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
                            (word_sub stackpointer (word 368)) returnaddress /\
                         memaccess_inbounds e2
                         [p1,144; p3,144;
                          word_sub stackpointer (word 368),368]
                         [p3,144;
                          word_sub stackpointer (word 368),368]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,144);
                  memory :> bytes(word_sub stackpointer (word 368),368)])`,
  REWRITE_TAC[fst P384_JDOUBLE_ALT_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_JDOUBLE_ALT_EXEC
   P384_JDOUBLE_ALT_SAFE
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27]` 368 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;