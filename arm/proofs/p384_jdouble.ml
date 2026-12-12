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

needs "arm/proofs/bignum_sqr_p384.ml";;
needs "arm/proofs/bignum_mul_p384.ml";;

(**** print_literal_from_elf "arm/p384/p384_jdouble.o";;
 ****)

let p384_jdouble_mc = define_assert_from_elf
  "p384_jdouble_mc" "arm/p384/p384_jdouble.o"
[
  0xd10783ff;       (* arm_SUB SP SP (rvalue (word 480)) *)
  0xa91953f3;       (* arm_STP X19 X20 SP (Immediate_Offset (iword (&400))) *)
  0xa91a5bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&416))) *)
  0xa91b63f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&432))) *)
  0xa91c6bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&448))) *)
  0xa91d73fb;       (* arm_STP X27 X28 SP (Immediate_Offset (iword (&464))) *)
  0xaa0003fb;       (* arm_MOV X27 X0 *)
  0xaa0103fc;       (* arm_MOV X28 X1 *)
  0xa9461383;       (* arm_LDP X3 X4 X28 (Immediate_Offset (iword (&96))) *)
  0x6f00e5e0;       (* arm_MOVI Q0 (word 4294967295) *)
  0xa9471b85;       (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&112))) *)
  0xa9482387;       (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&128))) *)
  0xeb060069;       (* arm_SUBS X9 X3 X6 *)
  0x3dc01b81;       (* arm_LDR Q1 X28 (Immediate_Offset (word 96)) *)
  0xfa07008a;       (* arm_SBCS X10 X4 X7 *)
  0xfa0800ab;       (* arm_SBCS X11 X5 X8 *)
  0xda9f23ec;       (* arm_CSETM X12 Condition_CC *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0xca0c0129;       (* arm_EOR X9 X9 X12 *)
  0xca0c014a;       (* arm_EOR X10 X10 X12 *)
  0xca0c016b;       (* arm_EOR X11 X11 X12 *)
  0x0f208423;       (* arm_SHRN Q3 Q1 32 32 *)
  0xeb0c0129;       (* arm_SUBS X9 X9 X12 *)
  0xfa0c014a;       (* arm_SBCS X10 X10 X12 *)
  0xda0c016b;       (* arm_SBC X11 X11 X12 *)
  0x0e823821;       (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  0x9b047c6c;       (* arm_MUL X12 X3 X4 *)
  0x9bc47c6d;       (* arm_UMULH X13 X3 X4 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x2ea3c062;       (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  0x9bc57c63;       (* arm_UMULH X3 X3 X5 *)
  0x9b057c8f;       (* arm_MUL X15 X4 X5 *)
  0x9bc57c84;       (* arm_UMULH X4 X4 X5 *)
  0x2ea1c063;       (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  0xab0e01a5;       (* arm_ADDS X5 X13 X14 *)
  0xba0f0063;       (* arm_ADCS X3 X3 X15 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x2ea1c021;       (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  0xab0c018c;       (* arm_ADDS X12 X12 X12 *)
  0xba0500a5;       (* arm_ADCS X5 X5 X5 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0x4ea31c64;       (* arm_MOV_VEC Q4 Q3 128 *)
  0xba040084;       (* arm_ADCS X4 X4 X4 *)
  0x9a1f03ed;       (* arm_ADC X13 XZR XZR *)
  0x6f601424;       (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  0x4e201c85;       (* arm_AND_VEC Q5 Q4 Q0 128 *)
  0x4ee384a3;       (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  0x6f601462;       (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  0x6f605461;       (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  0x4e083c2e;       (* arm_UMOV X14 Q1 0 8 *)
  0x6f601482;       (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  0x4e083c4f;       (* arm_UMOV X15 Q2 0 8 *)
  0x4e183c30;       (* arm_UMOV X16 Q1 1 8 *)
  0x4e183c51;       (* arm_UMOV X17 Q2 1 8 *)
  0x3dc01f81;       (* arm_LDR Q1 X28 (Immediate_Offset (word 112)) *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0x0f208423;       (* arm_SHRN Q3 Q1 32 32 *)
  0x0e823821;       (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  0x2ea3c062;       (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  0x2ea1c063;       (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  0x2ea1c021;       (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  0x4ea31c64;       (* arm_MOV_VEC Q4 Q3 128 *)
  0x6f601424;       (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  0x4e201c85;       (* arm_AND_VEC Q5 Q4 Q0 128 *)
  0x4ee384a3;       (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  0x6f601462;       (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  0x6f605461;       (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  0x4e083c33;       (* arm_UMOV X19 Q1 0 8 *)
  0x6f601482;       (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  0x4e083c54;       (* arm_UMOV X20 Q2 0 8 *)
  0xab0f018c;       (* arm_ADDS X12 X12 X15 *)
  0x3dc02383;       (* arm_LDR Q3 X28 (Immediate_Offset (word 128)) *)
  0xba1000a1;       (* arm_ADCS X1 X5 X16 *)
  0xba110063;       (* arm_ADCS X3 X3 X17 *)
  0xba130084;       (* arm_ADCS X4 X4 X19 *)
  0x6e034064;       (* arm_EXT Q4 Q3 Q3 64 *)
  0x9a1401a5;       (* arm_ADC X5 X13 X20 *)
  0xab0301cd;       (* arm_ADDS X13 X14 X3 *)
  0xba04018f;       (* arm_ADCS X15 X12 X4 *)
  0x0f208465;       (* arm_SHRN Q5 Q3 32 32 *)
  0xba050030;       (* arm_ADCS X16 X1 X5 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0x0e843863;       (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a1f03f1;       (* arm_ADC X17 XZR XZR *)
  0x9b077cd3;       (* arm_MUL X19 X6 X7 *)
  0x2ea5c0a4;       (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  0x9bc77cd4;       (* arm_UMULH X20 X6 X7 *)
  0x9b087cd5;       (* arm_MUL X21 X6 X8 *)
  0x9bc87cc6;       (* arm_UMULH X6 X6 X8 *)
  0x2ea3c0a5;       (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  0x9b087cf6;       (* arm_MUL X22 X7 X8 *)
  0x9bc87ce7;       (* arm_UMULH X7 X7 X8 *)
  0xab150288;       (* arm_ADDS X8 X20 X21 *)
  0x2ea3c063;       (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  0xba1600c6;       (* arm_ADCS X6 X6 X22 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0xab130273;       (* arm_ADDS X19 X19 X19 *)
  0x4ea51ca6;       (* arm_MOV_VEC Q6 Q5 128 *)
  0xba080108;       (* arm_ADCS X8 X8 X8 *)
  0xba0600c6;       (* arm_ADCS X6 X6 X6 *)
  0xba0700e7;       (* arm_ADCS X7 X7 X7 *)
  0x6f601466;       (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x4e183c35;       (* arm_UMOV X21 Q1 1 8 *)
  0x4e183c56;       (* arm_UMOV X22 Q2 1 8 *)
  0x4e201cc0;       (* arm_AND_VEC Q0 Q6 Q0 128 *)
  0x4ee58400;       (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  0x6f601404;       (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  0x6f605403;       (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  0x4e083c77;       (* arm_UMOV X23 Q3 0 8 *)
  0x6f6014c4;       (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  0x4e083c98;       (* arm_UMOV X24 Q4 0 8 *)
  0x4e183c79;       (* arm_UMOV X25 Q3 1 8 *)
  0x4e183c9a;       (* arm_UMOV X26 Q4 1 8 *)
  0xab160273;       (* arm_ADDS X19 X19 X22 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0xba1800c6;       (* arm_ADCS X6 X6 X24 *)
  0xba1900e7;       (* arm_ADCS X7 X7 X25 *)
  0x9a1a0294;       (* arm_ADC X20 X20 X26 *)
  0xab1500d6;       (* arm_ADDS X22 X6 X21 *)
  0xba1300f7;       (* arm_ADCS X23 X7 X19 *)
  0xba080298;       (* arm_ADCS X24 X20 X8 *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a1f0294;       (* arm_ADC X20 X20 XZR *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0xba080208;       (* arm_ADCS X8 X16 X8 *)
  0xba160063;       (* arm_ADCS X3 X3 X22 *)
  0xba170084;       (* arm_ADCS X4 X4 X23 *)
  0xba1800a5;       (* arm_ADCS X5 X5 X24 *)
  0xba060226;       (* arm_ADCS X6 X17 X6 *)
  0xba0703e7;       (* arm_ADCS X7 XZR X7 *)
  0x9a1403f0;       (* arm_ADC X16 XZR X20 *)
  0x9b0a7d31;       (* arm_MUL X17 X9 X10 *)
  0x9bca7d33;       (* arm_UMULH X19 X9 X10 *)
  0x9b0b7d34;       (* arm_MUL X20 X9 X11 *)
  0x9bcb7d35;       (* arm_UMULH X21 X9 X11 *)
  0x9b0b7d56;       (* arm_MUL X22 X10 X11 *)
  0x9bcb7d57;       (* arm_UMULH X23 X10 X11 *)
  0xab140273;       (* arm_ADDS X19 X19 X20 *)
  0xba1602b4;       (* arm_ADCS X20 X21 X22 *)
  0x9a1f02f5;       (* arm_ADC X21 X23 XZR *)
  0xab110231;       (* arm_ADDS X17 X17 X17 *)
  0xba130273;       (* arm_ADCS X19 X19 X19 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0xba1502b5;       (* arm_ADCS X21 X21 X21 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b097d37;       (* arm_MUL X23 X9 X9 *)
  0x9bc97d29;       (* arm_UMULH X9 X9 X9 *)
  0x9b0a7d58;       (* arm_MUL X24 X10 X10 *)
  0x9bca7d4a;       (* arm_UMULH X10 X10 X10 *)
  0x9b0b7d79;       (* arm_MUL X25 X11 X11 *)
  0x9bcb7d6b;       (* arm_UMULH X11 X11 X11 *)
  0xab090229;       (* arm_ADDS X9 X17 X9 *)
  0xba180271;       (* arm_ADCS X17 X19 X24 *)
  0xba0a028a;       (* arm_ADCS X10 X20 X10 *)
  0xba1902b3;       (* arm_ADCS X19 X21 X25 *)
  0x9a0b02cb;       (* arm_ADC X11 X22 X11 *)
  0xeb1701ad;       (* arm_SUBS X13 X13 X23 *)
  0xfa0901e9;       (* arm_SBCS X9 X15 X9 *)
  0xfa110108;       (* arm_SBCS X8 X8 X17 *)
  0xfa0a0063;       (* arm_SBCS X3 X3 X10 *)
  0xfa130084;       (* arm_SBCS X4 X4 X19 *)
  0xfa0b00a5;       (* arm_SBCS X5 X5 X11 *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f020a;       (* arm_SBC X10 X16 XZR *)
  0xd3607c6b;       (* arm_LSL X11 X3 32 *)
  0xd360fc6f;       (* arm_LSR X15 X3 32 *)
  0xaa0481ef;       (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  0xd360fc90;       (* arm_LSR X16 X4 32 *)
  0xaa058210;       (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  0xd360fcb1;       (* arm_LSR X17 X5 32 *)
  0xaa068231;       (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  0xd360fcd3;       (* arm_LSR X19 X6 32 *)
  0xaa078273;       (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  0xd360fcf4;       (* arm_LSR X20 X7 32 *)
  0xaa0a8294;       (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  0xd360fd55;       (* arm_LSR X21 X10 32 *)
  0xab0301ce;       (* arm_ADDS X14 X14 X3 *)
  0xba04018c;       (* arm_ADCS X12 X12 X4 *)
  0xba050021;       (* arm_ADCS X1 X1 X5 *)
  0xba0601ad;       (* arm_ADCS X13 X13 X6 *)
  0xba070129;       (* arm_ADCS X9 X9 X7 *)
  0xba0a0108;       (* arm_ADCS X8 X8 X10 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0301e3;       (* arm_ADDS X3 X15 X3 *)
  0xba040204;       (* arm_ADCS X4 X16 X4 *)
  0xba050225;       (* arm_ADCS X5 X17 X5 *)
  0xba060266;       (* arm_ADCS X6 X19 X6 *)
  0xba070287;       (* arm_ADCS X7 X20 X7 *)
  0xba0a02aa;       (* arm_ADCS X10 X21 X10 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xab0b018c;       (* arm_ADDS X12 X12 X11 *)
  0xba030021;       (* arm_ADCS X1 X1 X3 *)
  0xba0401a3;       (* arm_ADCS X3 X13 X4 *)
  0xba050124;       (* arm_ADCS X4 X9 X5 *)
  0xba060105;       (* arm_ADCS X5 X8 X6 *)
  0xba0702c6;       (* arm_ADCS X6 X22 X7 *)
  0xba1f0147;       (* arm_ADCS X7 X10 XZR *)
  0x9a1f02e8;       (* arm_ADC X8 X23 XZR *)
  0xeb0b01c9;       (* arm_SUBS X9 X14 X11 *)
  0xfa0f018a;       (* arm_SBCS X10 X12 X15 *)
  0xfa100021;       (* arm_SBCS X1 X1 X16 *)
  0xfa110063;       (* arm_SBCS X3 X3 X17 *)
  0xfa130084;       (* arm_SBCS X4 X4 X19 *)
  0xfa1400a5;       (* arm_SBCS X5 X5 X20 *)
  0xfa1500c6;       (* arm_SBCS X6 X6 X21 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xd3607ccb;       (* arm_LSL X11 X6 32 *)
  0xd360fccc;       (* arm_LSR X12 X6 32 *)
  0xaa07818c;       (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  0xd360fced;       (* arm_LSR X13 X7 32 *)
  0xaa0881ad;       (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  0xab0b00ee;       (* arm_ADDS X14 X7 X11 *)
  0xba0c00cf;       (* arm_ADCS X15 X6 X12 *)
  0xba0d00e7;       (* arm_ADCS X7 X7 X13 *)
  0x9a1f0110;       (* arm_ADC X16 X8 XZR *)
  0xcb0801a8;       (* arm_SUB X8 X13 X8 *)
  0xeb0b00c6;       (* arm_SUBS X6 X6 X11 *)
  0xfa0c01cb;       (* arm_SBCS X11 X14 X12 *)
  0xfa0801e8;       (* arm_SBCS X8 X15 X8 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f020c;       (* arm_SBC X12 X16 XZR *)
  0xb2407fed;       (* arm_MOV X13 (rvalue (word 4294967295)) *)
  0xd280002e;       (* arm_MOV X14 (rvalue (word 1)) *)
  0xeb0d00cf;       (* arm_SUBS X15 X6 X13 *)
  0xba0d016d;       (* arm_ADCS X13 X11 X13 *)
  0xba0e010e;       (* arm_ADCS X14 X8 X14 *)
  0xba1f00f0;       (* arm_ADCS X16 X7 XZR *)
  0x9a1f0191;       (* arm_ADC X17 X12 XZR *)
  0xab060126;       (* arm_ADDS X6 X9 X6 *)
  0xba0b014b;       (* arm_ADCS X11 X10 X11 *)
  0xba080028;       (* arm_ADCS X8 X1 X8 *)
  0xba070067;       (* arm_ADCS X7 X3 X7 *)
  0xba0c008c;       (* arm_ADCS X12 X4 X12 *)
  0x9a1f00b3;       (* arm_ADC X19 X5 XZR *)
  0xab0f0129;       (* arm_ADDS X9 X9 X15 *)
  0xba0d014a;       (* arm_ADCS X10 X10 X13 *)
  0xba0e0021;       (* arm_ADCS X1 X1 X14 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba110084;       (* arm_ADCS X4 X4 X17 *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a862126;       (* arm_CSEL X6 X9 X6 Condition_CS *)
  0x9a8b2149;       (* arm_CSEL X9 X10 X11 Condition_CS *)
  0x9a882021;       (* arm_CSEL X1 X1 X8 Condition_CS *)
  0x9a872063;       (* arm_CSEL X3 X3 X7 Condition_CS *)
  0x9a8c2084;       (* arm_CSEL X4 X4 X12 Condition_CS *)
  0x9a9320a5;       (* arm_CSEL X5 X5 X19 Condition_CS *)
  0xa90427e6;       (* arm_STP X6 X9 SP (Immediate_Offset (iword (&64))) *)
  0xa9050fe1;       (* arm_STP X1 X3 SP (Immediate_Offset (iword (&80))) *)
  0xa90617e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&96))) *)
  0xa9431383;       (* arm_LDP X3 X4 X28 (Immediate_Offset (iword (&48))) *)
  0x6f00e5e0;       (* arm_MOVI Q0 (word 4294967295) *)
  0xa9441b85;       (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&64))) *)
  0xa9452387;       (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&80))) *)
  0xeb060069;       (* arm_SUBS X9 X3 X6 *)
  0x3dc00f81;       (* arm_LDR Q1 X28 (Immediate_Offset (word 48)) *)
  0xfa07008a;       (* arm_SBCS X10 X4 X7 *)
  0xfa0800ab;       (* arm_SBCS X11 X5 X8 *)
  0xda9f23ec;       (* arm_CSETM X12 Condition_CC *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0xca0c0129;       (* arm_EOR X9 X9 X12 *)
  0xca0c014a;       (* arm_EOR X10 X10 X12 *)
  0xca0c016b;       (* arm_EOR X11 X11 X12 *)
  0x0f208423;       (* arm_SHRN Q3 Q1 32 32 *)
  0xeb0c0129;       (* arm_SUBS X9 X9 X12 *)
  0xfa0c014a;       (* arm_SBCS X10 X10 X12 *)
  0xda0c016b;       (* arm_SBC X11 X11 X12 *)
  0x0e823821;       (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  0x9b047c6c;       (* arm_MUL X12 X3 X4 *)
  0x9bc47c6d;       (* arm_UMULH X13 X3 X4 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x2ea3c062;       (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  0x9bc57c63;       (* arm_UMULH X3 X3 X5 *)
  0x9b057c8f;       (* arm_MUL X15 X4 X5 *)
  0x9bc57c84;       (* arm_UMULH X4 X4 X5 *)
  0x2ea1c063;       (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  0xab0e01a5;       (* arm_ADDS X5 X13 X14 *)
  0xba0f0063;       (* arm_ADCS X3 X3 X15 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x2ea1c021;       (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  0xab0c018c;       (* arm_ADDS X12 X12 X12 *)
  0xba0500a5;       (* arm_ADCS X5 X5 X5 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0x4ea31c64;       (* arm_MOV_VEC Q4 Q3 128 *)
  0xba040084;       (* arm_ADCS X4 X4 X4 *)
  0x9a1f03ed;       (* arm_ADC X13 XZR XZR *)
  0x6f601424;       (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  0x4e201c85;       (* arm_AND_VEC Q5 Q4 Q0 128 *)
  0x4ee384a3;       (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  0x6f601462;       (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  0x6f605461;       (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  0x4e083c2e;       (* arm_UMOV X14 Q1 0 8 *)
  0x6f601482;       (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  0x4e083c4f;       (* arm_UMOV X15 Q2 0 8 *)
  0x4e183c30;       (* arm_UMOV X16 Q1 1 8 *)
  0x4e183c51;       (* arm_UMOV X17 Q2 1 8 *)
  0x3dc01381;       (* arm_LDR Q1 X28 (Immediate_Offset (word 64)) *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0x0f208423;       (* arm_SHRN Q3 Q1 32 32 *)
  0x0e823821;       (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  0x2ea3c062;       (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  0x2ea1c063;       (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  0x2ea1c021;       (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  0x4ea31c64;       (* arm_MOV_VEC Q4 Q3 128 *)
  0x6f601424;       (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  0x4e201c85;       (* arm_AND_VEC Q5 Q4 Q0 128 *)
  0x4ee384a3;       (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  0x6f601462;       (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  0x6f605461;       (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  0x4e083c33;       (* arm_UMOV X19 Q1 0 8 *)
  0x6f601482;       (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  0x4e083c54;       (* arm_UMOV X20 Q2 0 8 *)
  0xab0f018c;       (* arm_ADDS X12 X12 X15 *)
  0x3dc01783;       (* arm_LDR Q3 X28 (Immediate_Offset (word 80)) *)
  0xba1000a1;       (* arm_ADCS X1 X5 X16 *)
  0xba110063;       (* arm_ADCS X3 X3 X17 *)
  0xba130084;       (* arm_ADCS X4 X4 X19 *)
  0x6e034064;       (* arm_EXT Q4 Q3 Q3 64 *)
  0x9a1401a5;       (* arm_ADC X5 X13 X20 *)
  0xab0301cd;       (* arm_ADDS X13 X14 X3 *)
  0xba04018f;       (* arm_ADCS X15 X12 X4 *)
  0x0f208465;       (* arm_SHRN Q5 Q3 32 32 *)
  0xba050030;       (* arm_ADCS X16 X1 X5 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0x0e843863;       (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a1f03f1;       (* arm_ADC X17 XZR XZR *)
  0x9b077cd3;       (* arm_MUL X19 X6 X7 *)
  0x2ea5c0a4;       (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  0x9bc77cd4;       (* arm_UMULH X20 X6 X7 *)
  0x9b087cd5;       (* arm_MUL X21 X6 X8 *)
  0x9bc87cc6;       (* arm_UMULH X6 X6 X8 *)
  0x2ea3c0a5;       (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  0x9b087cf6;       (* arm_MUL X22 X7 X8 *)
  0x9bc87ce7;       (* arm_UMULH X7 X7 X8 *)
  0xab150288;       (* arm_ADDS X8 X20 X21 *)
  0x2ea3c063;       (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  0xba1600c6;       (* arm_ADCS X6 X6 X22 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0xab130273;       (* arm_ADDS X19 X19 X19 *)
  0x4ea51ca6;       (* arm_MOV_VEC Q6 Q5 128 *)
  0xba080108;       (* arm_ADCS X8 X8 X8 *)
  0xba0600c6;       (* arm_ADCS X6 X6 X6 *)
  0xba0700e7;       (* arm_ADCS X7 X7 X7 *)
  0x6f601466;       (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x4e183c35;       (* arm_UMOV X21 Q1 1 8 *)
  0x4e183c56;       (* arm_UMOV X22 Q2 1 8 *)
  0x4e201cc0;       (* arm_AND_VEC Q0 Q6 Q0 128 *)
  0x4ee58400;       (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  0x6f601404;       (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  0x6f605403;       (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  0x4e083c77;       (* arm_UMOV X23 Q3 0 8 *)
  0x6f6014c4;       (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  0x4e083c98;       (* arm_UMOV X24 Q4 0 8 *)
  0x4e183c79;       (* arm_UMOV X25 Q3 1 8 *)
  0x4e183c9a;       (* arm_UMOV X26 Q4 1 8 *)
  0xab160273;       (* arm_ADDS X19 X19 X22 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0xba1800c6;       (* arm_ADCS X6 X6 X24 *)
  0xba1900e7;       (* arm_ADCS X7 X7 X25 *)
  0x9a1a0294;       (* arm_ADC X20 X20 X26 *)
  0xab1500d6;       (* arm_ADDS X22 X6 X21 *)
  0xba1300f7;       (* arm_ADCS X23 X7 X19 *)
  0xba080298;       (* arm_ADCS X24 X20 X8 *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a1f0294;       (* arm_ADC X20 X20 XZR *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0xba080208;       (* arm_ADCS X8 X16 X8 *)
  0xba160063;       (* arm_ADCS X3 X3 X22 *)
  0xba170084;       (* arm_ADCS X4 X4 X23 *)
  0xba1800a5;       (* arm_ADCS X5 X5 X24 *)
  0xba060226;       (* arm_ADCS X6 X17 X6 *)
  0xba0703e7;       (* arm_ADCS X7 XZR X7 *)
  0x9a1403f0;       (* arm_ADC X16 XZR X20 *)
  0x9b0a7d31;       (* arm_MUL X17 X9 X10 *)
  0x9bca7d33;       (* arm_UMULH X19 X9 X10 *)
  0x9b0b7d34;       (* arm_MUL X20 X9 X11 *)
  0x9bcb7d35;       (* arm_UMULH X21 X9 X11 *)
  0x9b0b7d56;       (* arm_MUL X22 X10 X11 *)
  0x9bcb7d57;       (* arm_UMULH X23 X10 X11 *)
  0xab140273;       (* arm_ADDS X19 X19 X20 *)
  0xba1602b4;       (* arm_ADCS X20 X21 X22 *)
  0x9a1f02f5;       (* arm_ADC X21 X23 XZR *)
  0xab110231;       (* arm_ADDS X17 X17 X17 *)
  0xba130273;       (* arm_ADCS X19 X19 X19 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0xba1502b5;       (* arm_ADCS X21 X21 X21 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b097d37;       (* arm_MUL X23 X9 X9 *)
  0x9bc97d29;       (* arm_UMULH X9 X9 X9 *)
  0x9b0a7d58;       (* arm_MUL X24 X10 X10 *)
  0x9bca7d4a;       (* arm_UMULH X10 X10 X10 *)
  0x9b0b7d79;       (* arm_MUL X25 X11 X11 *)
  0x9bcb7d6b;       (* arm_UMULH X11 X11 X11 *)
  0xab090229;       (* arm_ADDS X9 X17 X9 *)
  0xba180271;       (* arm_ADCS X17 X19 X24 *)
  0xba0a028a;       (* arm_ADCS X10 X20 X10 *)
  0xba1902b3;       (* arm_ADCS X19 X21 X25 *)
  0x9a0b02cb;       (* arm_ADC X11 X22 X11 *)
  0xeb1701ad;       (* arm_SUBS X13 X13 X23 *)
  0xfa0901e9;       (* arm_SBCS X9 X15 X9 *)
  0xfa110108;       (* arm_SBCS X8 X8 X17 *)
  0xfa0a0063;       (* arm_SBCS X3 X3 X10 *)
  0xfa130084;       (* arm_SBCS X4 X4 X19 *)
  0xfa0b00a5;       (* arm_SBCS X5 X5 X11 *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f020a;       (* arm_SBC X10 X16 XZR *)
  0xd3607c6b;       (* arm_LSL X11 X3 32 *)
  0xd360fc6f;       (* arm_LSR X15 X3 32 *)
  0xaa0481ef;       (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  0xd360fc90;       (* arm_LSR X16 X4 32 *)
  0xaa058210;       (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  0xd360fcb1;       (* arm_LSR X17 X5 32 *)
  0xaa068231;       (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  0xd360fcd3;       (* arm_LSR X19 X6 32 *)
  0xaa078273;       (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  0xd360fcf4;       (* arm_LSR X20 X7 32 *)
  0xaa0a8294;       (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  0xd360fd55;       (* arm_LSR X21 X10 32 *)
  0xab0301ce;       (* arm_ADDS X14 X14 X3 *)
  0xba04018c;       (* arm_ADCS X12 X12 X4 *)
  0xba050021;       (* arm_ADCS X1 X1 X5 *)
  0xba0601ad;       (* arm_ADCS X13 X13 X6 *)
  0xba070129;       (* arm_ADCS X9 X9 X7 *)
  0xba0a0108;       (* arm_ADCS X8 X8 X10 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0301e3;       (* arm_ADDS X3 X15 X3 *)
  0xba040204;       (* arm_ADCS X4 X16 X4 *)
  0xba050225;       (* arm_ADCS X5 X17 X5 *)
  0xba060266;       (* arm_ADCS X6 X19 X6 *)
  0xba070287;       (* arm_ADCS X7 X20 X7 *)
  0xba0a02aa;       (* arm_ADCS X10 X21 X10 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xab0b018c;       (* arm_ADDS X12 X12 X11 *)
  0xba030021;       (* arm_ADCS X1 X1 X3 *)
  0xba0401a3;       (* arm_ADCS X3 X13 X4 *)
  0xba050124;       (* arm_ADCS X4 X9 X5 *)
  0xba060105;       (* arm_ADCS X5 X8 X6 *)
  0xba0702c6;       (* arm_ADCS X6 X22 X7 *)
  0xba1f0147;       (* arm_ADCS X7 X10 XZR *)
  0x9a1f02e8;       (* arm_ADC X8 X23 XZR *)
  0xeb0b01c9;       (* arm_SUBS X9 X14 X11 *)
  0xfa0f018a;       (* arm_SBCS X10 X12 X15 *)
  0xfa100021;       (* arm_SBCS X1 X1 X16 *)
  0xfa110063;       (* arm_SBCS X3 X3 X17 *)
  0xfa130084;       (* arm_SBCS X4 X4 X19 *)
  0xfa1400a5;       (* arm_SBCS X5 X5 X20 *)
  0xfa1500c6;       (* arm_SBCS X6 X6 X21 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xd3607ccb;       (* arm_LSL X11 X6 32 *)
  0xd360fccc;       (* arm_LSR X12 X6 32 *)
  0xaa07818c;       (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  0xd360fced;       (* arm_LSR X13 X7 32 *)
  0xaa0881ad;       (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  0xab0b00ee;       (* arm_ADDS X14 X7 X11 *)
  0xba0c00cf;       (* arm_ADCS X15 X6 X12 *)
  0xba0d00e7;       (* arm_ADCS X7 X7 X13 *)
  0x9a1f0110;       (* arm_ADC X16 X8 XZR *)
  0xcb0801a8;       (* arm_SUB X8 X13 X8 *)
  0xeb0b00c6;       (* arm_SUBS X6 X6 X11 *)
  0xfa0c01cb;       (* arm_SBCS X11 X14 X12 *)
  0xfa0801e8;       (* arm_SBCS X8 X15 X8 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f020c;       (* arm_SBC X12 X16 XZR *)
  0xb2407fed;       (* arm_MOV X13 (rvalue (word 4294967295)) *)
  0xd280002e;       (* arm_MOV X14 (rvalue (word 1)) *)
  0xeb0d00cf;       (* arm_SUBS X15 X6 X13 *)
  0xba0d016d;       (* arm_ADCS X13 X11 X13 *)
  0xba0e010e;       (* arm_ADCS X14 X8 X14 *)
  0xba1f00f0;       (* arm_ADCS X16 X7 XZR *)
  0x9a1f0191;       (* arm_ADC X17 X12 XZR *)
  0xab060126;       (* arm_ADDS X6 X9 X6 *)
  0xba0b014b;       (* arm_ADCS X11 X10 X11 *)
  0xba080028;       (* arm_ADCS X8 X1 X8 *)
  0xba070067;       (* arm_ADCS X7 X3 X7 *)
  0xba0c008c;       (* arm_ADCS X12 X4 X12 *)
  0x9a1f00b3;       (* arm_ADC X19 X5 XZR *)
  0xab0f0129;       (* arm_ADDS X9 X9 X15 *)
  0xba0d014a;       (* arm_ADCS X10 X10 X13 *)
  0xba0e0021;       (* arm_ADCS X1 X1 X14 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba110084;       (* arm_ADCS X4 X4 X17 *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a862126;       (* arm_CSEL X6 X9 X6 Condition_CS *)
  0x9a8b2149;       (* arm_CSEL X9 X10 X11 Condition_CS *)
  0x9a882021;       (* arm_CSEL X1 X1 X8 Condition_CS *)
  0x9a872063;       (* arm_CSEL X3 X3 X7 Condition_CS *)
  0x9a8c2084;       (* arm_CSEL X4 X4 X12 Condition_CS *)
  0x9a9320a5;       (* arm_CSEL X5 X5 X19 Condition_CS *)
  0xa90727e6;       (* arm_STP X6 X9 SP (Immediate_Offset (iword (&112))) *)
  0xa9080fe1;       (* arm_STP X1 X3 SP (Immediate_Offset (iword (&128))) *)
  0xa90917e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&144))) *)
  0xa9401b85;       (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  0xa9440fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  0xab0400a5;       (* arm_ADDS X5 X5 X4 *)
  0xba0300c6;       (* arm_ADCS X6 X6 X3 *)
  0xa9412387;       (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  0xa9450fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  0xba0400e7;       (* arm_ADCS X7 X7 X4 *)
  0xba030108;       (* arm_ADCS X8 X8 X3 *)
  0xa9422b89;       (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&32))) *)
  0xa9460fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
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
  0xa9131be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  0xa91423e7;       (* arm_STP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  0xa9152be9;       (* arm_STP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  0xa9401b85;       (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  0xa9440fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  0xeb0400a5;       (* arm_SUBS X5 X5 X4 *)
  0xfa0300c6;       (* arm_SBCS X6 X6 X3 *)
  0xa9412387;       (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  0xa9450fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  0xfa0400e7;       (* arm_SBCS X7 X7 X4 *)
  0xfa030108;       (* arm_SBCS X8 X8 X3 *)
  0xa9422b89;       (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&32))) *)
  0xa9460fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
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
  0xa9101be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  0xa91123e7;       (* arm_STP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  0xa9122be9;       (* arm_STP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  0xa95313e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&304))) *)
  0xa9541be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  0xa95523e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  0xa9502be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&256))) *)
  0xa95133eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&272))) *)
  0xa9523bed;       (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&288))) *)
  0xeb0300c3;       (* arm_SUBS X3 X6 X3 *)
  0xfa0400e4;       (* arm_SBCS X4 X7 X4 *)
  0xfa050105;       (* arm_SBCS X5 X8 X5 *)
  0xda9f23e6;       (* arm_CSETM X6 Condition_CC *)
  0xca060063;       (* arm_EOR X3 X3 X6 *)
  0xca060084;       (* arm_EOR X4 X4 X6 *)
  0xca0600a5;       (* arm_EOR X5 X5 X6 *)
  0xeb060063;       (* arm_SUBS X3 X3 X6 *)
  0xfa060084;       (* arm_SBCS X4 X4 X6 *)
  0xda0600a5;       (* arm_SBC X5 X5 X6 *)
  0xeb0c0127;       (* arm_SUBS X7 X9 X12 *)
  0xfa0d0148;       (* arm_SBCS X8 X10 X13 *)
  0xfa0e0169;       (* arm_SBCS X9 X11 X14 *)
  0xda9f23ea;       (* arm_CSETM X10 Condition_CC *)
  0xca0a00e7;       (* arm_EOR X7 X7 X10 *)
  0xca0a0108;       (* arm_EOR X8 X8 X10 *)
  0xca0a0129;       (* arm_EOR X9 X9 X10 *)
  0xeb0a00e7;       (* arm_SUBS X7 X7 X10 *)
  0xfa0a0108;       (* arm_SBCS X8 X8 X10 *)
  0xda0a0129;       (* arm_SBC X9 X9 X10 *)
  0xca0a00c6;       (* arm_EOR X6 X6 X10 *)
  0x9b077c6a;       (* arm_MUL X10 X3 X7 *)
  0x9b087c8b;       (* arm_MUL X11 X4 X8 *)
  0x9b097cac;       (* arm_MUL X12 X5 X9 *)
  0x9bc77c6d;       (* arm_UMULH X13 X3 X7 *)
  0x3dc04fe0;       (* arm_LDR Q0 SP (Immediate_Offset (word 304)) *)
  0x9bc87c8e;       (* arm_UMULH X14 X4 X8 *)
  0x3dc043e1;       (* arm_LDR Q1 SP (Immediate_Offset (word 256)) *)
  0x9bc97caf;       (* arm_UMULH X15 X5 X9 *)
  0x4e805822;       (* arm_UZP2 Q2 Q1 Q0 32 *)
  0xab0b01ab;       (* arm_ADDS X11 X13 X11 *)
  0x0ea12803;       (* arm_XTN Q3 Q0 32 *)
  0xba0c01cc;       (* arm_ADCS X12 X14 X12 *)
  0x0ea12824;       (* arm_XTN Q4 Q1 32 *)
  0x9a1f01ed;       (* arm_ADC X13 X15 XZR *)
  0x4ea00821;       (* arm_REV64_VEC Q1 Q1 32 *)
  0xab0a016e;       (* arm_ADDS X14 X11 X10 *)
  0x2ea4c065;       (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  0xba0b018f;       (* arm_ADCS X15 X12 X11 *)
  0x2ea2c066;       (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  0xba0c01b0;       (* arm_ADCS X16 X13 X12 *)
  0x4e805807;       (* arm_UZP2 Q7 Q0 Q0 32 *)
  0x9a1f01b1;       (* arm_ADC X17 X13 XZR *)
  0x4ea09c20;       (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  0xab0a01ef;       (* arm_ADDS X15 X15 X10 *)
  0x6f00e5e1;       (* arm_MOVI Q1 (word 4294967295) *)
  0xba0b020b;       (* arm_ADCS X11 X16 X11 *)
  0x6f6014a6;       (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  0xba0c022c;       (* arm_ADCS X12 X17 X12 *)
  0x2ea2c0e2;       (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  0x9a1f01ad;       (* arm_ADC X13 X13 XZR *)
  0x6ea02800;       (* arm_UADDLP Q0 Q0 32 *)
  0xeb040070;       (* arm_SUBS X16 X3 X4 *)
  0x4e211cc1;       (* arm_AND_VEC Q1 Q6 Q1 128 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0x2ea480e1;       (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0x4f605400;       (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  0xeb070113;       (* arm_SUBS X19 X8 X7 *)
  0x6f6014c2;       (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x2ea48060;       (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x6f601422;       (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0x3dc053e1;       (* arm_LDR Q1 SP (Immediate_Offset (word 320)) *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0x3dc047e3;       (* arm_LDR Q3 SP (Immediate_Offset (word 272)) *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0x4e815864;       (* arm_UZP2 Q4 Q3 Q1 32 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0x0ea12825;       (* arm_XTN Q5 Q1 32 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0x0ea12866;       (* arm_XTN Q6 Q3 32 *)
  0xba1301ce;       (* arm_ADCS X14 X14 X19 *)
  0x4ea00863;       (* arm_REV64_VEC Q3 Q3 32 *)
  0xba1001ef;       (* arm_ADCS X15 X15 X16 *)
  0x2ea6c0a7;       (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  0xba11016b;       (* arm_ADCS X11 X11 X17 *)
  0x2ea4c0b0;       (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  0xba11018c;       (* arm_ADCS X12 X12 X17 *)
  0x4e815831;       (* arm_UZP2 Q17 Q1 Q1 32 *)
  0x9a1101ad;       (* arm_ADC X13 X13 X17 *)
  0x4ea19c61;       (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  0xeb050063;       (* arm_SUBS X3 X3 X5 *)
  0x6f00e5e3;       (* arm_MOVI Q3 (word 4294967295) *)
  0xda832463;       (* arm_CNEG X3 X3 Condition_CC *)
  0x6f6014f0;       (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  0xda9f23f0;       (* arm_CSETM X16 Condition_CC *)
  0x2ea4c224;       (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  0xeb070127;       (* arm_SUBS X7 X9 X7 *)
  0x6ea02821;       (* arm_UADDLP Q1 Q1 32 *)
  0xda8724e7;       (* arm_CNEG X7 X7 Condition_CC *)
  0x4e231e03;       (* arm_AND_VEC Q3 Q16 Q3 128 *)
  0x9b077c71;       (* arm_MUL X17 X3 X7 *)
  0x2ea68223;       (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  0x9bc77c63;       (* arm_UMULH X3 X3 X7 *)
  0x4f605421;       (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  0xda902207;       (* arm_CINV X7 X16 Condition_CC *)
  0x6f601604;       (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  0xca070063;       (* arm_EOR X3 X3 X7 *)
  0x2ea680a1;       (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  0xca070230;       (* arm_EOR X16 X17 X7 *)
  0x6f601464;       (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  0xb10004ff;       (* arm_CMN X7 (rvalue (word 1)) *)
  0x3dc057e3;       (* arm_LDR Q3 SP (Immediate_Offset (word 336)) *)
  0xba1001ef;       (* arm_ADCS X15 X15 X16 *)
  0x3dc04be5;       (* arm_LDR Q5 SP (Immediate_Offset (word 288)) *)
  0xba030163;       (* arm_ADCS X3 X11 X3 *)
  0x4e8358a6;       (* arm_UZP2 Q6 Q5 Q3 32 *)
  0xba07018b;       (* arm_ADCS X11 X12 X7 *)
  0x0ea12867;       (* arm_XTN Q7 Q3 32 *)
  0x9a0701a7;       (* arm_ADC X7 X13 X7 *)
  0x0ea128b0;       (* arm_XTN Q16 Q5 32 *)
  0xeb050084;       (* arm_SUBS X4 X4 X5 *)
  0x4ea008a5;       (* arm_REV64_VEC Q5 Q5 32 *)
  0xda842484;       (* arm_CNEG X4 X4 Condition_CC *)
  0x2eb0c0f1;       (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  0xda9f23e5;       (* arm_CSETM X5 Condition_CC *)
  0x2ea6c0f2;       (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  0xeb080128;       (* arm_SUBS X8 X9 X8 *)
  0x4e835873;       (* arm_UZP2 Q19 Q3 Q3 32 *)
  0xda882508;       (* arm_CNEG X8 X8 Condition_CC *)
  0x4ea39ca3;       (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  0x9b087c89;       (* arm_MUL X9 X4 X8 *)
  0x6f00e5e5;       (* arm_MOVI Q5 (word 4294967295) *)
  0x9bc87c84;       (* arm_UMULH X4 X4 X8 *)
  0x6f601632;       (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  0xda8520a5;       (* arm_CINV X5 X5 Condition_CC *)
  0x2ea6c266;       (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  0xca050084;       (* arm_EOR X4 X4 X5 *)
  0x6ea02863;       (* arm_UADDLP Q3 Q3 32 *)
  0xca050128;       (* arm_EOR X8 X9 X5 *)
  0x4e251e45;       (* arm_AND_VEC Q5 Q18 Q5 128 *)
  0xb10004bf;       (* arm_CMN X5 (rvalue (word 1)) *)
  0x2eb08265;       (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  0xba080063;       (* arm_ADCS X3 X3 X8 *)
  0x4f605463;       (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  0xba040164;       (* arm_ADCS X4 X11 X4 *)
  0x6f601646;       (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  0x9a0500e5;       (* arm_ADC X5 X7 X5 *)
  0x2eb080e3;       (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  0x4e083c07;       (* arm_UMOV X7 Q0 0 8 *)
  0x6f6014a6;       (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  0x4e083c48;       (* arm_UMOV X8 Q2 0 8 *)
  0x4e183c09;       (* arm_UMOV X9 Q0 1 8 *)
  0x4e183c4b;       (* arm_UMOV X11 Q2 1 8 *)
  0x4e083c2c;       (* arm_UMOV X12 Q1 0 8 *)
  0x4e083c8d;       (* arm_UMOV X13 Q4 0 8 *)
  0xab090108;       (* arm_ADDS X8 X8 X9 *)
  0xba0c0169;       (* arm_ADCS X9 X11 X12 *)
  0x9a1f01ab;       (* arm_ADC X11 X13 XZR *)
  0xab07010c;       (* arm_ADDS X12 X8 X7 *)
  0xba08012d;       (* arm_ADCS X13 X9 X8 *)
  0xba090170;       (* arm_ADCS X16 X11 X9 *)
  0x9a1f0171;       (* arm_ADC X17 X11 XZR *)
  0xab0701ad;       (* arm_ADDS X13 X13 X7 *)
  0xba080208;       (* arm_ADCS X8 X16 X8 *)
  0xba090229;       (* arm_ADCS X9 X17 X9 *)
  0x9a1f016b;       (* arm_ADC X11 X11 XZR *)
  0xa95347f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&304))) *)
  0xa95053f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&256))) *)
  0xeb110210;       (* arm_SUBS X16 X16 X17 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0xba13018c;       (* arm_ADCS X12 X12 X19 *)
  0xba1001ad;       (* arm_ADCS X13 X13 X16 *)
  0xba110108;       (* arm_ADCS X8 X8 X17 *)
  0xba110129;       (* arm_ADCS X9 X9 X17 *)
  0x9a11016b;       (* arm_ADC X11 X11 X17 *)
  0xf9409bf0;       (* arm_LDR X16 SP (Immediate_Offset (word 304)) *)
  0xf940a3f1;       (* arm_LDR X17 SP (Immediate_Offset (word 320)) *)
  0xf94083f3;       (* arm_LDR X19 SP (Immediate_Offset (word 256)) *)
  0xf9408bf4;       (* arm_LDR X20 SP (Immediate_Offset (word 272)) *)
  0xeb110210;       (* arm_SUBS X16 X16 X17 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0xba100108;       (* arm_ADCS X8 X8 X16 *)
  0xba110129;       (* arm_ADCS X9 X9 X17 *)
  0x9a11016b;       (* arm_ADC X11 X11 X17 *)
  0xa953c7f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&312))) *)
  0xa950d3f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&264))) *)
  0xeb110210;       (* arm_SUBS X16 X16 X17 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0xba130108;       (* arm_ADCS X8 X8 X19 *)
  0xba100129;       (* arm_ADCS X9 X9 X16 *)
  0x9a11016b;       (* arm_ADC X11 X11 X17 *)
  0xa90233e7;       (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  0xf9001bed;       (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  0xab0800e7;       (* arm_ADDS X7 X7 X8 *)
  0xba09018c;       (* arm_ADCS X12 X12 X9 *)
  0xba0b01ad;       (* arm_ADCS X13 X13 X11 *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0xba1f0129;       (* arm_ADCS X9 X9 XZR *)
  0xba1f016b;       (* arm_ADCS X11 X11 XZR *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0xb10004df;       (* arm_CMN X6 (rvalue (word 1)) *)
  0xca06014a;       (* arm_EOR X10 X10 X6 *)
  0xca0601ce;       (* arm_EOR X14 X14 X6 *)
  0xca0601ef;       (* arm_EOR X15 X15 X6 *)
  0xca060063;       (* arm_EOR X3 X3 X6 *)
  0xca060084;       (* arm_EOR X4 X4 X6 *)
  0xca0600a5;       (* arm_EOR X5 X5 X6 *)
  0xba0a00e7;       (* arm_ADCS X7 X7 X10 *)
  0xba0e018a;       (* arm_ADCS X10 X12 X14 *)
  0xba0f01ac;       (* arm_ADCS X12 X13 X15 *)
  0xba030103;       (* arm_ADCS X3 X8 X3 *)
  0xba040124;       (* arm_ADCS X4 X9 X4 *)
  0xba050165;       (* arm_ADCS X5 X11 X5 *)
  0xba060208;       (* arm_ADCS X8 X16 X6 *)
  0x9a0603e6;       (* arm_ADC X6 XZR X6 *)
  0x4e183c29;       (* arm_UMOV X9 Q1 1 8 *)
  0x4e183c8b;       (* arm_UMOV X11 Q4 1 8 *)
  0x4e083c6d;       (* arm_UMOV X13 Q3 0 8 *)
  0x4e083cce;       (* arm_UMOV X14 Q6 0 8 *)
  0x4e183c6f;       (* arm_UMOV X15 Q3 1 8 *)
  0x4e183cd0;       (* arm_UMOV X16 Q6 1 8 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0xba0f01cd;       (* arm_ADCS X13 X14 X15 *)
  0x9a1f020e;       (* arm_ADC X14 X16 XZR *)
  0xab09016f;       (* arm_ADDS X15 X11 X9 *)
  0xba0b01b0;       (* arm_ADCS X16 X13 X11 *)
  0xba0d01d1;       (* arm_ADCS X17 X14 X13 *)
  0x9a1f01d3;       (* arm_ADC X19 X14 XZR *)
  0xab090210;       (* arm_ADDS X16 X16 X9 *)
  0xba0b022b;       (* arm_ADCS X11 X17 X11 *)
  0xba0d026d;       (* arm_ADCS X13 X19 X13 *)
  0x9a1f01ce;       (* arm_ADC X14 X14 XZR *)
  0xa954cff1;       (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&328))) *)
  0xa951d7f4;       (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&280))) *)
  0xeb130231;       (* arm_SUBS X17 X17 X19 *)
  0xda912631;       (* arm_CNEG X17 X17 Condition_CC *)
  0xda9f23f3;       (* arm_CSETM X19 Condition_CC *)
  0xeb1402b4;       (* arm_SUBS X20 X21 X20 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0x9b147e35;       (* arm_MUL X21 X17 X20 *)
  0x9bd47e31;       (* arm_UMULH X17 X17 X20 *)
  0xda932273;       (* arm_CINV X19 X19 Condition_CC *)
  0xca130231;       (* arm_EOR X17 X17 X19 *)
  0xca1302b4;       (* arm_EOR X20 X21 X19 *)
  0xb100067f;       (* arm_CMN X19 (rvalue (word 1)) *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0xba110210;       (* arm_ADCS X16 X16 X17 *)
  0xba13016b;       (* arm_ADCS X11 X11 X19 *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0x9a1301ce;       (* arm_ADC X14 X14 X19 *)
  0xf940a7f1;       (* arm_LDR X17 SP (Immediate_Offset (word 328)) *)
  0xf940aff3;       (* arm_LDR X19 SP (Immediate_Offset (word 344)) *)
  0xf9408ff4;       (* arm_LDR X20 SP (Immediate_Offset (word 280)) *)
  0xf94097f5;       (* arm_LDR X21 SP (Immediate_Offset (word 296)) *)
  0xeb130231;       (* arm_SUBS X17 X17 X19 *)
  0xda912631;       (* arm_CNEG X17 X17 Condition_CC *)
  0xda9f23f3;       (* arm_CSETM X19 Condition_CC *)
  0xeb1402b4;       (* arm_SUBS X20 X21 X20 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0x9b147e35;       (* arm_MUL X21 X17 X20 *)
  0x9bd47e31;       (* arm_UMULH X17 X17 X20 *)
  0xda932273;       (* arm_CINV X19 X19 Condition_CC *)
  0xca130231;       (* arm_EOR X17 X17 X19 *)
  0xca1302b4;       (* arm_EOR X20 X21 X19 *)
  0xb100067f;       (* arm_CMN X19 (rvalue (word 1)) *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0xba11016b;       (* arm_ADCS X11 X11 X17 *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0x9a1301ce;       (* arm_ADC X14 X14 X19 *)
  0xa95547e1;       (* arm_LDP X1 X17 SP (Immediate_Offset (iword (&336))) *)
  0xa9524fe2;       (* arm_LDP X2 X19 SP (Immediate_Offset (iword (&288))) *)
  0xeb110021;       (* arm_SUBS X1 X1 X17 *)
  0xda812421;       (* arm_CNEG X1 X1 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb020262;       (* arm_SUBS X2 X19 X2 *)
  0xda822442;       (* arm_CNEG X2 X2 Condition_CC *)
  0x9b027c33;       (* arm_MUL X19 X1 X2 *)
  0x9bc27c21;       (* arm_UMULH X1 X1 X2 *)
  0xda912222;       (* arm_CINV X2 X17 Condition_CC *)
  0xca020021;       (* arm_EOR X1 X1 X2 *)
  0xca020271;       (* arm_EOR X17 X19 X2 *)
  0xb100045f;       (* arm_CMN X2 (rvalue (word 1)) *)
  0xba11016b;       (* arm_ADCS X11 X11 X17 *)
  0xba0101a1;       (* arm_ADCS X1 X13 X1 *)
  0x9a0201c2;       (* arm_ADC X2 X14 X2 *)
  0xab09016d;       (* arm_ADDS X13 X11 X9 *)
  0xba0f002e;       (* arm_ADCS X14 X1 X15 *)
  0xba100051;       (* arm_ADCS X17 X2 X16 *)
  0xba1f016b;       (* arm_ADCS X11 X11 XZR *)
  0xba1f0021;       (* arm_ADCS X1 X1 XZR *)
  0x9a1f0042;       (* arm_ADC X2 X2 XZR *)
  0xab0900e7;       (* arm_ADDS X7 X7 X9 *)
  0xba0f0149;       (* arm_ADCS X9 X10 X15 *)
  0xba10018a;       (* arm_ADCS X10 X12 X16 *)
  0xba0d0063;       (* arm_ADCS X3 X3 X13 *)
  0xba0e0084;       (* arm_ADCS X4 X4 X14 *)
  0xba1100a5;       (* arm_ADCS X5 X5 X17 *)
  0xba0b0108;       (* arm_ADCS X8 X8 X11 *)
  0xba0100c1;       (* arm_ADCS X1 X6 X1 *)
  0x9a0200c2;       (* arm_ADC X2 X6 X2 *)
  0xa9422fe6;       (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  0xf9401bec;       (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  0xd3607c6d;       (* arm_LSL X13 X3 32 *)
  0xd360fc6e;       (* arm_LSR X14 X3 32 *)
  0xaa0481ce;       (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  0xd360fc8f;       (* arm_LSR X15 X4 32 *)
  0xaa0581ef;       (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  0xd360fcb0;       (* arm_LSR X16 X5 32 *)
  0xaa088210;       (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  0xd360fd11;       (* arm_LSR X17 X8 32 *)
  0xaa018231;       (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  0xd360fc33;       (* arm_LSR X19 X1 32 *)
  0xaa028273;       (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  0xd360fc54;       (* arm_LSR X20 X2 32 *)
  0xab0300c6;       (* arm_ADDS X6 X6 X3 *)
  0xba04016b;       (* arm_ADCS X11 X11 X4 *)
  0xba05018c;       (* arm_ADCS X12 X12 X5 *)
  0xba0800e7;       (* arm_ADCS X7 X7 X8 *)
  0xba010129;       (* arm_ADCS X9 X9 X1 *)
  0xba02014a;       (* arm_ADCS X10 X10 X2 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0xab0301c3;       (* arm_ADDS X3 X14 X3 *)
  0xba0401e4;       (* arm_ADCS X4 X15 X4 *)
  0xba050205;       (* arm_ADCS X5 X16 X5 *)
  0xba080228;       (* arm_ADCS X8 X17 X8 *)
  0xba010261;       (* arm_ADCS X1 X19 X1 *)
  0xba020282;       (* arm_ADCS X2 X20 X2 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0xba030183;       (* arm_ADCS X3 X12 X3 *)
  0xba0400e4;       (* arm_ADCS X4 X7 X4 *)
  0xba050125;       (* arm_ADCS X5 X9 X5 *)
  0xba080147;       (* arm_ADCS X7 X10 X8 *)
  0xba0102a1;       (* arm_ADCS X1 X21 X1 *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0x9a1f02c8;       (* arm_ADC X8 X22 XZR *)
  0xeb0d00c6;       (* arm_SUBS X6 X6 X13 *)
  0xfa0e0169;       (* arm_SBCS X9 X11 X14 *)
  0xfa0f0063;       (* arm_SBCS X3 X3 X15 *)
  0xfa100084;       (* arm_SBCS X4 X4 X16 *)
  0xfa1100a5;       (* arm_SBCS X5 X5 X17 *)
  0xfa1300e7;       (* arm_SBCS X7 X7 X19 *)
  0xfa140021;       (* arm_SBCS X1 X1 X20 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xd3607c2a;       (* arm_LSL X10 X1 32 *)
  0xd360fc2b;       (* arm_LSR X11 X1 32 *)
  0xaa02816b;       (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  0xd360fc4c;       (* arm_LSR X12 X2 32 *)
  0xaa08818c;       (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  0xab0a004d;       (* arm_ADDS X13 X2 X10 *)
  0xba0b002e;       (* arm_ADCS X14 X1 X11 *)
  0xba0c0042;       (* arm_ADCS X2 X2 X12 *)
  0x9a1f010f;       (* arm_ADC X15 X8 XZR *)
  0xcb080188;       (* arm_SUB X8 X12 X8 *)
  0xeb0a0021;       (* arm_SUBS X1 X1 X10 *)
  0xfa0b01aa;       (* arm_SBCS X10 X13 X11 *)
  0xfa0801c8;       (* arm_SBCS X8 X14 X8 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f01eb;       (* arm_SBC X11 X15 XZR *)
  0xb2407fec;       (* arm_MOV X12 (rvalue (word 4294967295)) *)
  0xd280002d;       (* arm_MOV X13 (rvalue (word 1)) *)
  0xeb0c002e;       (* arm_SUBS X14 X1 X12 *)
  0xba0c014c;       (* arm_ADCS X12 X10 X12 *)
  0xba0d010d;       (* arm_ADCS X13 X8 X13 *)
  0xba1f004f;       (* arm_ADCS X15 X2 XZR *)
  0x9a1f0170;       (* arm_ADC X16 X11 XZR *)
  0xab0100c1;       (* arm_ADDS X1 X6 X1 *)
  0xba0a012a;       (* arm_ADCS X10 X9 X10 *)
  0xba080068;       (* arm_ADCS X8 X3 X8 *)
  0xba020082;       (* arm_ADCS X2 X4 X2 *)
  0xba0b00ab;       (* arm_ADCS X11 X5 X11 *)
  0x9a1f00f1;       (* arm_ADC X17 X7 XZR *)
  0xab0e00c6;       (* arm_ADDS X6 X6 X14 *)
  0xba0c0129;       (* arm_ADCS X9 X9 X12 *)
  0xba0d0063;       (* arm_ADCS X3 X3 X13 *)
  0xba0f0084;       (* arm_ADCS X4 X4 X15 *)
  0xba1000a5;       (* arm_ADCS X5 X5 X16 *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a8120c1;       (* arm_CSEL X1 X6 X1 Condition_CS *)
  0x9a8a2126;       (* arm_CSEL X6 X9 X10 Condition_CS *)
  0x9a882063;       (* arm_CSEL X3 X3 X8 Condition_CS *)
  0x9a822082;       (* arm_CSEL X2 X4 X2 Condition_CS *)
  0x9a8b20a4;       (* arm_CSEL X4 X5 X11 Condition_CS *)
  0x9a9120e5;       (* arm_CSEL X5 X7 X17 Condition_CS *)
  0xa90a1be1;       (* arm_STP X1 X6 SP (Immediate_Offset (iword (&160))) *)
  0xa90b0be3;       (* arm_STP X3 X2 SP (Immediate_Offset (iword (&176))) *)
  0xa90c17e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  0xa9431b85;       (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&48))) *)
  0xa9460f84;       (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&96))) *)
  0xab0400a5;       (* arm_ADDS X5 X5 X4 *)
  0xba0300c6;       (* arm_ADCS X6 X6 X3 *)
  0xa9442387;       (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&64))) *)
  0xa9470f84;       (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&112))) *)
  0xba0400e7;       (* arm_ADCS X7 X7 X4 *)
  0xba030108;       (* arm_ADCS X8 X8 X3 *)
  0xa9452b89;       (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&80))) *)
  0xa9480f84;       (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&128))) *)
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
  0xa9131be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  0xa91423e7;       (* arm_STP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  0xa9152be9;       (* arm_STP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  0xa94a13e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  0x6f00e5e0;       (* arm_MOVI Q0 (word 4294967295) *)
  0xa94b1be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  0xa94c23e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  0xeb060069;       (* arm_SUBS X9 X3 X6 *)
  0x3dc02be1;       (* arm_LDR Q1 SP (Immediate_Offset (word 160)) *)
  0xfa07008a;       (* arm_SBCS X10 X4 X7 *)
  0xfa0800ab;       (* arm_SBCS X11 X5 X8 *)
  0xda9f23ec;       (* arm_CSETM X12 Condition_CC *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0xca0c0129;       (* arm_EOR X9 X9 X12 *)
  0xca0c014a;       (* arm_EOR X10 X10 X12 *)
  0xca0c016b;       (* arm_EOR X11 X11 X12 *)
  0x0f208423;       (* arm_SHRN Q3 Q1 32 32 *)
  0xeb0c0129;       (* arm_SUBS X9 X9 X12 *)
  0xfa0c014a;       (* arm_SBCS X10 X10 X12 *)
  0xda0c016b;       (* arm_SBC X11 X11 X12 *)
  0x0e823821;       (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  0x9b047c6c;       (* arm_MUL X12 X3 X4 *)
  0x9bc47c6d;       (* arm_UMULH X13 X3 X4 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x2ea3c062;       (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  0x9bc57c63;       (* arm_UMULH X3 X3 X5 *)
  0x9b057c8f;       (* arm_MUL X15 X4 X5 *)
  0x9bc57c84;       (* arm_UMULH X4 X4 X5 *)
  0x2ea1c063;       (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  0xab0e01a5;       (* arm_ADDS X5 X13 X14 *)
  0xba0f0063;       (* arm_ADCS X3 X3 X15 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x2ea1c021;       (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  0xab0c018c;       (* arm_ADDS X12 X12 X12 *)
  0xba0500a5;       (* arm_ADCS X5 X5 X5 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0x4ea31c64;       (* arm_MOV_VEC Q4 Q3 128 *)
  0xba040084;       (* arm_ADCS X4 X4 X4 *)
  0x9a1f03ed;       (* arm_ADC X13 XZR XZR *)
  0x6f601424;       (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  0x4e201c85;       (* arm_AND_VEC Q5 Q4 Q0 128 *)
  0x4ee384a3;       (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  0x6f601462;       (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  0x6f605461;       (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  0x4e083c2e;       (* arm_UMOV X14 Q1 0 8 *)
  0x6f601482;       (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  0x4e083c4f;       (* arm_UMOV X15 Q2 0 8 *)
  0x4e183c30;       (* arm_UMOV X16 Q1 1 8 *)
  0x4e183c51;       (* arm_UMOV X17 Q2 1 8 *)
  0x3dc02fe1;       (* arm_LDR Q1 SP (Immediate_Offset (word 176)) *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0x0f208423;       (* arm_SHRN Q3 Q1 32 32 *)
  0x0e823821;       (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  0x2ea3c062;       (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  0x2ea1c063;       (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  0x2ea1c021;       (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  0x4ea31c64;       (* arm_MOV_VEC Q4 Q3 128 *)
  0x6f601424;       (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  0x4e201c85;       (* arm_AND_VEC Q5 Q4 Q0 128 *)
  0x4ee384a3;       (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  0x6f601462;       (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  0x6f605461;       (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  0x4e083c33;       (* arm_UMOV X19 Q1 0 8 *)
  0x6f601482;       (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  0x4e083c54;       (* arm_UMOV X20 Q2 0 8 *)
  0xab0f018c;       (* arm_ADDS X12 X12 X15 *)
  0x3dc033e3;       (* arm_LDR Q3 SP (Immediate_Offset (word 192)) *)
  0xba1000a1;       (* arm_ADCS X1 X5 X16 *)
  0xba110063;       (* arm_ADCS X3 X3 X17 *)
  0xba130084;       (* arm_ADCS X4 X4 X19 *)
  0x6e034064;       (* arm_EXT Q4 Q3 Q3 64 *)
  0x9a1401a5;       (* arm_ADC X5 X13 X20 *)
  0xab0301cd;       (* arm_ADDS X13 X14 X3 *)
  0xba04018f;       (* arm_ADCS X15 X12 X4 *)
  0x0f208465;       (* arm_SHRN Q5 Q3 32 32 *)
  0xba050030;       (* arm_ADCS X16 X1 X5 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0x0e843863;       (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a1f03f1;       (* arm_ADC X17 XZR XZR *)
  0x9b077cd3;       (* arm_MUL X19 X6 X7 *)
  0x2ea5c0a4;       (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  0x9bc77cd4;       (* arm_UMULH X20 X6 X7 *)
  0x9b087cd5;       (* arm_MUL X21 X6 X8 *)
  0x9bc87cc6;       (* arm_UMULH X6 X6 X8 *)
  0x2ea3c0a5;       (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  0x9b087cf6;       (* arm_MUL X22 X7 X8 *)
  0x9bc87ce7;       (* arm_UMULH X7 X7 X8 *)
  0xab150288;       (* arm_ADDS X8 X20 X21 *)
  0x2ea3c063;       (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  0xba1600c6;       (* arm_ADCS X6 X6 X22 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0xab130273;       (* arm_ADDS X19 X19 X19 *)
  0x4ea51ca6;       (* arm_MOV_VEC Q6 Q5 128 *)
  0xba080108;       (* arm_ADCS X8 X8 X8 *)
  0xba0600c6;       (* arm_ADCS X6 X6 X6 *)
  0xba0700e7;       (* arm_ADCS X7 X7 X7 *)
  0x6f601466;       (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x4e183c35;       (* arm_UMOV X21 Q1 1 8 *)
  0x4e183c56;       (* arm_UMOV X22 Q2 1 8 *)
  0x4e201cc0;       (* arm_AND_VEC Q0 Q6 Q0 128 *)
  0x4ee58400;       (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  0x6f601404;       (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  0x6f605403;       (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  0x4e083c77;       (* arm_UMOV X23 Q3 0 8 *)
  0x6f6014c4;       (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  0x4e083c98;       (* arm_UMOV X24 Q4 0 8 *)
  0x4e183c79;       (* arm_UMOV X25 Q3 1 8 *)
  0x4e183c9a;       (* arm_UMOV X26 Q4 1 8 *)
  0xab160273;       (* arm_ADDS X19 X19 X22 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0xba1800c6;       (* arm_ADCS X6 X6 X24 *)
  0xba1900e7;       (* arm_ADCS X7 X7 X25 *)
  0x9a1a0294;       (* arm_ADC X20 X20 X26 *)
  0xab1500d6;       (* arm_ADDS X22 X6 X21 *)
  0xba1300f7;       (* arm_ADCS X23 X7 X19 *)
  0xba080298;       (* arm_ADCS X24 X20 X8 *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a1f0294;       (* arm_ADC X20 X20 XZR *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0xba080208;       (* arm_ADCS X8 X16 X8 *)
  0xba160063;       (* arm_ADCS X3 X3 X22 *)
  0xba170084;       (* arm_ADCS X4 X4 X23 *)
  0xba1800a5;       (* arm_ADCS X5 X5 X24 *)
  0xba060226;       (* arm_ADCS X6 X17 X6 *)
  0xba0703e7;       (* arm_ADCS X7 XZR X7 *)
  0x9a1403f0;       (* arm_ADC X16 XZR X20 *)
  0x9b0a7d31;       (* arm_MUL X17 X9 X10 *)
  0x9bca7d33;       (* arm_UMULH X19 X9 X10 *)
  0x9b0b7d34;       (* arm_MUL X20 X9 X11 *)
  0x9bcb7d35;       (* arm_UMULH X21 X9 X11 *)
  0x9b0b7d56;       (* arm_MUL X22 X10 X11 *)
  0x9bcb7d57;       (* arm_UMULH X23 X10 X11 *)
  0xab140273;       (* arm_ADDS X19 X19 X20 *)
  0xba1602b4;       (* arm_ADCS X20 X21 X22 *)
  0x9a1f02f5;       (* arm_ADC X21 X23 XZR *)
  0xab110231;       (* arm_ADDS X17 X17 X17 *)
  0xba130273;       (* arm_ADCS X19 X19 X19 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0xba1502b5;       (* arm_ADCS X21 X21 X21 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b097d37;       (* arm_MUL X23 X9 X9 *)
  0x9bc97d29;       (* arm_UMULH X9 X9 X9 *)
  0x9b0a7d58;       (* arm_MUL X24 X10 X10 *)
  0x9bca7d4a;       (* arm_UMULH X10 X10 X10 *)
  0x9b0b7d79;       (* arm_MUL X25 X11 X11 *)
  0x9bcb7d6b;       (* arm_UMULH X11 X11 X11 *)
  0xab090229;       (* arm_ADDS X9 X17 X9 *)
  0xba180271;       (* arm_ADCS X17 X19 X24 *)
  0xba0a028a;       (* arm_ADCS X10 X20 X10 *)
  0xba1902b3;       (* arm_ADCS X19 X21 X25 *)
  0x9a0b02cb;       (* arm_ADC X11 X22 X11 *)
  0xeb1701ad;       (* arm_SUBS X13 X13 X23 *)
  0xfa0901e9;       (* arm_SBCS X9 X15 X9 *)
  0xfa110108;       (* arm_SBCS X8 X8 X17 *)
  0xfa0a0063;       (* arm_SBCS X3 X3 X10 *)
  0xfa130084;       (* arm_SBCS X4 X4 X19 *)
  0xfa0b00a5;       (* arm_SBCS X5 X5 X11 *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f020a;       (* arm_SBC X10 X16 XZR *)
  0xd3607c6b;       (* arm_LSL X11 X3 32 *)
  0xd360fc6f;       (* arm_LSR X15 X3 32 *)
  0xaa0481ef;       (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  0xd360fc90;       (* arm_LSR X16 X4 32 *)
  0xaa058210;       (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  0xd360fcb1;       (* arm_LSR X17 X5 32 *)
  0xaa068231;       (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  0xd360fcd3;       (* arm_LSR X19 X6 32 *)
  0xaa078273;       (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  0xd360fcf4;       (* arm_LSR X20 X7 32 *)
  0xaa0a8294;       (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  0xd360fd55;       (* arm_LSR X21 X10 32 *)
  0xab0301ce;       (* arm_ADDS X14 X14 X3 *)
  0xba04018c;       (* arm_ADCS X12 X12 X4 *)
  0xba050021;       (* arm_ADCS X1 X1 X5 *)
  0xba0601ad;       (* arm_ADCS X13 X13 X6 *)
  0xba070129;       (* arm_ADCS X9 X9 X7 *)
  0xba0a0108;       (* arm_ADCS X8 X8 X10 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0301e3;       (* arm_ADDS X3 X15 X3 *)
  0xba040204;       (* arm_ADCS X4 X16 X4 *)
  0xba050225;       (* arm_ADCS X5 X17 X5 *)
  0xba060266;       (* arm_ADCS X6 X19 X6 *)
  0xba070287;       (* arm_ADCS X7 X20 X7 *)
  0xba0a02aa;       (* arm_ADCS X10 X21 X10 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xab0b018c;       (* arm_ADDS X12 X12 X11 *)
  0xba030021;       (* arm_ADCS X1 X1 X3 *)
  0xba0401a3;       (* arm_ADCS X3 X13 X4 *)
  0xba050124;       (* arm_ADCS X4 X9 X5 *)
  0xba060105;       (* arm_ADCS X5 X8 X6 *)
  0xba0702c6;       (* arm_ADCS X6 X22 X7 *)
  0xba1f0147;       (* arm_ADCS X7 X10 XZR *)
  0x9a1f02e8;       (* arm_ADC X8 X23 XZR *)
  0xeb0b01c9;       (* arm_SUBS X9 X14 X11 *)
  0xfa0f018a;       (* arm_SBCS X10 X12 X15 *)
  0xfa100021;       (* arm_SBCS X1 X1 X16 *)
  0xfa110063;       (* arm_SBCS X3 X3 X17 *)
  0xfa130084;       (* arm_SBCS X4 X4 X19 *)
  0xfa1400a5;       (* arm_SBCS X5 X5 X20 *)
  0xfa1500c6;       (* arm_SBCS X6 X6 X21 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xd3607ccb;       (* arm_LSL X11 X6 32 *)
  0xd360fccc;       (* arm_LSR X12 X6 32 *)
  0xaa07818c;       (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  0xd360fced;       (* arm_LSR X13 X7 32 *)
  0xaa0881ad;       (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  0xab0b00ee;       (* arm_ADDS X14 X7 X11 *)
  0xba0c00cf;       (* arm_ADCS X15 X6 X12 *)
  0xba0d00e7;       (* arm_ADCS X7 X7 X13 *)
  0x9a1f0110;       (* arm_ADC X16 X8 XZR *)
  0xcb0801a8;       (* arm_SUB X8 X13 X8 *)
  0xeb0b00c6;       (* arm_SUBS X6 X6 X11 *)
  0xfa0c01cb;       (* arm_SBCS X11 X14 X12 *)
  0xfa0801e8;       (* arm_SBCS X8 X15 X8 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f020c;       (* arm_SBC X12 X16 XZR *)
  0xb2407fed;       (* arm_MOV X13 (rvalue (word 4294967295)) *)
  0xd280002e;       (* arm_MOV X14 (rvalue (word 1)) *)
  0xeb0d00cf;       (* arm_SUBS X15 X6 X13 *)
  0xba0d016d;       (* arm_ADCS X13 X11 X13 *)
  0xba0e010e;       (* arm_ADCS X14 X8 X14 *)
  0xba1f00f0;       (* arm_ADCS X16 X7 XZR *)
  0x9a1f0191;       (* arm_ADC X17 X12 XZR *)
  0xab060126;       (* arm_ADDS X6 X9 X6 *)
  0xba0b014b;       (* arm_ADCS X11 X10 X11 *)
  0xba080028;       (* arm_ADCS X8 X1 X8 *)
  0xba070067;       (* arm_ADCS X7 X3 X7 *)
  0xba0c008c;       (* arm_ADCS X12 X4 X12 *)
  0x9a1f00b3;       (* arm_ADC X19 X5 XZR *)
  0xab0f0129;       (* arm_ADDS X9 X9 X15 *)
  0xba0d014a;       (* arm_ADCS X10 X10 X13 *)
  0xba0e0021;       (* arm_ADCS X1 X1 X14 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba110084;       (* arm_ADCS X4 X4 X17 *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a862126;       (* arm_CSEL X6 X9 X6 Condition_CS *)
  0x9a8b2149;       (* arm_CSEL X9 X10 X11 Condition_CS *)
  0x9a882021;       (* arm_CSEL X1 X1 X8 Condition_CS *)
  0x9a872063;       (* arm_CSEL X3 X3 X7 Condition_CS *)
  0x9a8c2084;       (* arm_CSEL X4 X4 X12 Condition_CS *)
  0x9a9320a5;       (* arm_CSEL X5 X5 X19 Condition_CS *)
  0xa91627e6;       (* arm_STP X6 X9 SP (Immediate_Offset (iword (&352))) *)
  0xa9170fe1;       (* arm_STP X1 X3 SP (Immediate_Offset (iword (&368))) *)
  0xa91817e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&384))) *)
  0xa9401383;       (* arm_LDP X3 X4 X28 (Immediate_Offset (iword (&0))) *)
  0xa9411b85;       (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&16))) *)
  0xa9422387;       (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&32))) *)
  0xa9472be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&112))) *)
  0xa94833eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&128))) *)
  0xa9493bed;       (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&144))) *)
  0xeb0300c3;       (* arm_SUBS X3 X6 X3 *)
  0xfa0400e4;       (* arm_SBCS X4 X7 X4 *)
  0xfa050105;       (* arm_SBCS X5 X8 X5 *)
  0xda9f23e6;       (* arm_CSETM X6 Condition_CC *)
  0xca060063;       (* arm_EOR X3 X3 X6 *)
  0xca060084;       (* arm_EOR X4 X4 X6 *)
  0xca0600a5;       (* arm_EOR X5 X5 X6 *)
  0xeb060063;       (* arm_SUBS X3 X3 X6 *)
  0xfa060084;       (* arm_SBCS X4 X4 X6 *)
  0xda0600a5;       (* arm_SBC X5 X5 X6 *)
  0xeb0c0127;       (* arm_SUBS X7 X9 X12 *)
  0xfa0d0148;       (* arm_SBCS X8 X10 X13 *)
  0xfa0e0169;       (* arm_SBCS X9 X11 X14 *)
  0xda9f23ea;       (* arm_CSETM X10 Condition_CC *)
  0xca0a00e7;       (* arm_EOR X7 X7 X10 *)
  0xca0a0108;       (* arm_EOR X8 X8 X10 *)
  0xca0a0129;       (* arm_EOR X9 X9 X10 *)
  0xeb0a00e7;       (* arm_SUBS X7 X7 X10 *)
  0xfa0a0108;       (* arm_SBCS X8 X8 X10 *)
  0xda0a0129;       (* arm_SBC X9 X9 X10 *)
  0xca0a00c6;       (* arm_EOR X6 X6 X10 *)
  0x9b077c6a;       (* arm_MUL X10 X3 X7 *)
  0x9b087c8b;       (* arm_MUL X11 X4 X8 *)
  0x9b097cac;       (* arm_MUL X12 X5 X9 *)
  0x9bc77c6d;       (* arm_UMULH X13 X3 X7 *)
  0x3dc00380;       (* arm_LDR Q0 X28 (Immediate_Offset (word 0)) *)
  0x9bc87c8e;       (* arm_UMULH X14 X4 X8 *)
  0x3dc01fe1;       (* arm_LDR Q1 SP (Immediate_Offset (word 112)) *)
  0x9bc97caf;       (* arm_UMULH X15 X5 X9 *)
  0x4e805822;       (* arm_UZP2 Q2 Q1 Q0 32 *)
  0xab0b01ab;       (* arm_ADDS X11 X13 X11 *)
  0x0ea12803;       (* arm_XTN Q3 Q0 32 *)
  0xba0c01cc;       (* arm_ADCS X12 X14 X12 *)
  0x0ea12824;       (* arm_XTN Q4 Q1 32 *)
  0x9a1f01ed;       (* arm_ADC X13 X15 XZR *)
  0x4ea00821;       (* arm_REV64_VEC Q1 Q1 32 *)
  0xab0a016e;       (* arm_ADDS X14 X11 X10 *)
  0x2ea4c065;       (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  0xba0b018f;       (* arm_ADCS X15 X12 X11 *)
  0x2ea2c066;       (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  0xba0c01b0;       (* arm_ADCS X16 X13 X12 *)
  0x4e805807;       (* arm_UZP2 Q7 Q0 Q0 32 *)
  0x9a1f01b1;       (* arm_ADC X17 X13 XZR *)
  0x4ea09c20;       (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  0xab0a01ef;       (* arm_ADDS X15 X15 X10 *)
  0x6f00e5e1;       (* arm_MOVI Q1 (word 4294967295) *)
  0xba0b020b;       (* arm_ADCS X11 X16 X11 *)
  0x6f6014a6;       (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  0xba0c022c;       (* arm_ADCS X12 X17 X12 *)
  0x2ea2c0e2;       (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  0x9a1f01ad;       (* arm_ADC X13 X13 XZR *)
  0x6ea02800;       (* arm_UADDLP Q0 Q0 32 *)
  0xeb040070;       (* arm_SUBS X16 X3 X4 *)
  0x4e211cc1;       (* arm_AND_VEC Q1 Q6 Q1 128 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0x2ea480e1;       (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0x4f605400;       (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  0xeb070113;       (* arm_SUBS X19 X8 X7 *)
  0x6f6014c2;       (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x2ea48060;       (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x6f601422;       (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0x3dc00781;       (* arm_LDR Q1 X28 (Immediate_Offset (word 16)) *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0x3dc023e3;       (* arm_LDR Q3 SP (Immediate_Offset (word 128)) *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0x4e815864;       (* arm_UZP2 Q4 Q3 Q1 32 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0x0ea12825;       (* arm_XTN Q5 Q1 32 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0x0ea12866;       (* arm_XTN Q6 Q3 32 *)
  0xba1301ce;       (* arm_ADCS X14 X14 X19 *)
  0x4ea00863;       (* arm_REV64_VEC Q3 Q3 32 *)
  0xba1001ef;       (* arm_ADCS X15 X15 X16 *)
  0x2ea6c0a7;       (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  0xba11016b;       (* arm_ADCS X11 X11 X17 *)
  0x2ea4c0b0;       (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  0xba11018c;       (* arm_ADCS X12 X12 X17 *)
  0x4e815831;       (* arm_UZP2 Q17 Q1 Q1 32 *)
  0x9a1101ad;       (* arm_ADC X13 X13 X17 *)
  0x4ea19c61;       (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  0xeb050063;       (* arm_SUBS X3 X3 X5 *)
  0x6f00e5e3;       (* arm_MOVI Q3 (word 4294967295) *)
  0xda832463;       (* arm_CNEG X3 X3 Condition_CC *)
  0x6f6014f0;       (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  0xda9f23f0;       (* arm_CSETM X16 Condition_CC *)
  0x2ea4c224;       (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  0xeb070127;       (* arm_SUBS X7 X9 X7 *)
  0x6ea02821;       (* arm_UADDLP Q1 Q1 32 *)
  0xda8724e7;       (* arm_CNEG X7 X7 Condition_CC *)
  0x4e231e03;       (* arm_AND_VEC Q3 Q16 Q3 128 *)
  0x9b077c71;       (* arm_MUL X17 X3 X7 *)
  0x2ea68223;       (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  0x9bc77c63;       (* arm_UMULH X3 X3 X7 *)
  0x4f605421;       (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  0xda902207;       (* arm_CINV X7 X16 Condition_CC *)
  0x6f601604;       (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  0xca070063;       (* arm_EOR X3 X3 X7 *)
  0x2ea680a1;       (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  0xca070230;       (* arm_EOR X16 X17 X7 *)
  0x6f601464;       (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  0xb10004ff;       (* arm_CMN X7 (rvalue (word 1)) *)
  0x3dc00b83;       (* arm_LDR Q3 X28 (Immediate_Offset (word 32)) *)
  0xba1001ef;       (* arm_ADCS X15 X15 X16 *)
  0x3dc027e5;       (* arm_LDR Q5 SP (Immediate_Offset (word 144)) *)
  0xba030163;       (* arm_ADCS X3 X11 X3 *)
  0x4e8358a6;       (* arm_UZP2 Q6 Q5 Q3 32 *)
  0xba07018b;       (* arm_ADCS X11 X12 X7 *)
  0x0ea12867;       (* arm_XTN Q7 Q3 32 *)
  0x9a0701a7;       (* arm_ADC X7 X13 X7 *)
  0x0ea128b0;       (* arm_XTN Q16 Q5 32 *)
  0xeb050084;       (* arm_SUBS X4 X4 X5 *)
  0x4ea008a5;       (* arm_REV64_VEC Q5 Q5 32 *)
  0xda842484;       (* arm_CNEG X4 X4 Condition_CC *)
  0x2eb0c0f1;       (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  0xda9f23e5;       (* arm_CSETM X5 Condition_CC *)
  0x2ea6c0f2;       (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  0xeb080128;       (* arm_SUBS X8 X9 X8 *)
  0x4e835873;       (* arm_UZP2 Q19 Q3 Q3 32 *)
  0xda882508;       (* arm_CNEG X8 X8 Condition_CC *)
  0x4ea39ca3;       (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  0x9b087c89;       (* arm_MUL X9 X4 X8 *)
  0x6f00e5e5;       (* arm_MOVI Q5 (word 4294967295) *)
  0x9bc87c84;       (* arm_UMULH X4 X4 X8 *)
  0x6f601632;       (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  0xda8520a5;       (* arm_CINV X5 X5 Condition_CC *)
  0x2ea6c266;       (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  0xca050084;       (* arm_EOR X4 X4 X5 *)
  0x6ea02863;       (* arm_UADDLP Q3 Q3 32 *)
  0xca050128;       (* arm_EOR X8 X9 X5 *)
  0x4e251e45;       (* arm_AND_VEC Q5 Q18 Q5 128 *)
  0xb10004bf;       (* arm_CMN X5 (rvalue (word 1)) *)
  0x2eb08265;       (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  0xba080063;       (* arm_ADCS X3 X3 X8 *)
  0x4f605463;       (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  0xba040164;       (* arm_ADCS X4 X11 X4 *)
  0x6f601646;       (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  0x9a0500e5;       (* arm_ADC X5 X7 X5 *)
  0x2eb080e3;       (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  0x4e083c07;       (* arm_UMOV X7 Q0 0 8 *)
  0x6f6014a6;       (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  0x4e083c48;       (* arm_UMOV X8 Q2 0 8 *)
  0x4e183c09;       (* arm_UMOV X9 Q0 1 8 *)
  0x4e183c4b;       (* arm_UMOV X11 Q2 1 8 *)
  0x4e083c2c;       (* arm_UMOV X12 Q1 0 8 *)
  0x4e083c8d;       (* arm_UMOV X13 Q4 0 8 *)
  0xab090108;       (* arm_ADDS X8 X8 X9 *)
  0xba0c0169;       (* arm_ADCS X9 X11 X12 *)
  0x9a1f01ab;       (* arm_ADC X11 X13 XZR *)
  0xab07010c;       (* arm_ADDS X12 X8 X7 *)
  0xba08012d;       (* arm_ADCS X13 X9 X8 *)
  0xba090170;       (* arm_ADCS X16 X11 X9 *)
  0x9a1f0171;       (* arm_ADC X17 X11 XZR *)
  0xab0701ad;       (* arm_ADDS X13 X13 X7 *)
  0xba080208;       (* arm_ADCS X8 X16 X8 *)
  0xba090229;       (* arm_ADCS X9 X17 X9 *)
  0x9a1f016b;       (* arm_ADC X11 X11 XZR *)
  0xa9404790;       (* arm_LDP X16 X17 X28 (Immediate_Offset (iword (&0))) *)
  0xa94753f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&112))) *)
  0xeb110210;       (* arm_SUBS X16 X16 X17 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0xba13018c;       (* arm_ADCS X12 X12 X19 *)
  0xba1001ad;       (* arm_ADCS X13 X13 X16 *)
  0xba110108;       (* arm_ADCS X8 X8 X17 *)
  0xba110129;       (* arm_ADCS X9 X9 X17 *)
  0x9a11016b;       (* arm_ADC X11 X11 X17 *)
  0xf9400390;       (* arm_LDR X16 X28 (Immediate_Offset (word 0)) *)
  0xf9400b91;       (* arm_LDR X17 X28 (Immediate_Offset (word 16)) *)
  0xf9403bf3;       (* arm_LDR X19 SP (Immediate_Offset (word 112)) *)
  0xf94043f4;       (* arm_LDR X20 SP (Immediate_Offset (word 128)) *)
  0xeb110210;       (* arm_SUBS X16 X16 X17 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0xba100108;       (* arm_ADCS X8 X8 X16 *)
  0xba110129;       (* arm_ADCS X9 X9 X17 *)
  0x9a11016b;       (* arm_ADC X11 X11 X17 *)
  0xa940c790;       (* arm_LDP X16 X17 X28 (Immediate_Offset (iword (&8))) *)
  0xa947d3f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&120))) *)
  0xeb110210;       (* arm_SUBS X16 X16 X17 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0xba130108;       (* arm_ADCS X8 X8 X19 *)
  0xba100129;       (* arm_ADCS X9 X9 X16 *)
  0x9a11016b;       (* arm_ADC X11 X11 X17 *)
  0xa90233e7;       (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  0xf9001bed;       (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  0xab0800e7;       (* arm_ADDS X7 X7 X8 *)
  0xba09018c;       (* arm_ADCS X12 X12 X9 *)
  0xba0b01ad;       (* arm_ADCS X13 X13 X11 *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0xba1f0129;       (* arm_ADCS X9 X9 XZR *)
  0xba1f016b;       (* arm_ADCS X11 X11 XZR *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0xb10004df;       (* arm_CMN X6 (rvalue (word 1)) *)
  0xca06014a;       (* arm_EOR X10 X10 X6 *)
  0xca0601ce;       (* arm_EOR X14 X14 X6 *)
  0xca0601ef;       (* arm_EOR X15 X15 X6 *)
  0xca060063;       (* arm_EOR X3 X3 X6 *)
  0xca060084;       (* arm_EOR X4 X4 X6 *)
  0xca0600a5;       (* arm_EOR X5 X5 X6 *)
  0xba0a00e7;       (* arm_ADCS X7 X7 X10 *)
  0xba0e018a;       (* arm_ADCS X10 X12 X14 *)
  0xba0f01ac;       (* arm_ADCS X12 X13 X15 *)
  0xba030103;       (* arm_ADCS X3 X8 X3 *)
  0xba040124;       (* arm_ADCS X4 X9 X4 *)
  0xba050165;       (* arm_ADCS X5 X11 X5 *)
  0xba060208;       (* arm_ADCS X8 X16 X6 *)
  0x9a0603e6;       (* arm_ADC X6 XZR X6 *)
  0x4e183c29;       (* arm_UMOV X9 Q1 1 8 *)
  0x4e183c8b;       (* arm_UMOV X11 Q4 1 8 *)
  0x4e083c6d;       (* arm_UMOV X13 Q3 0 8 *)
  0x4e083cce;       (* arm_UMOV X14 Q6 0 8 *)
  0x4e183c6f;       (* arm_UMOV X15 Q3 1 8 *)
  0x4e183cd0;       (* arm_UMOV X16 Q6 1 8 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0xba0f01cd;       (* arm_ADCS X13 X14 X15 *)
  0x9a1f020e;       (* arm_ADC X14 X16 XZR *)
  0xab09016f;       (* arm_ADDS X15 X11 X9 *)
  0xba0b01b0;       (* arm_ADCS X16 X13 X11 *)
  0xba0d01d1;       (* arm_ADCS X17 X14 X13 *)
  0x9a1f01d3;       (* arm_ADC X19 X14 XZR *)
  0xab090210;       (* arm_ADDS X16 X16 X9 *)
  0xba0b022b;       (* arm_ADCS X11 X17 X11 *)
  0xba0d026d;       (* arm_ADCS X13 X19 X13 *)
  0x9a1f01ce;       (* arm_ADC X14 X14 XZR *)
  0xa941cf91;       (* arm_LDP X17 X19 X28 (Immediate_Offset (iword (&24))) *)
  0xa948d7f4;       (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&136))) *)
  0xeb130231;       (* arm_SUBS X17 X17 X19 *)
  0xda912631;       (* arm_CNEG X17 X17 Condition_CC *)
  0xda9f23f3;       (* arm_CSETM X19 Condition_CC *)
  0xeb1402b4;       (* arm_SUBS X20 X21 X20 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0x9b147e35;       (* arm_MUL X21 X17 X20 *)
  0x9bd47e31;       (* arm_UMULH X17 X17 X20 *)
  0xda932273;       (* arm_CINV X19 X19 Condition_CC *)
  0xca130231;       (* arm_EOR X17 X17 X19 *)
  0xca1302b4;       (* arm_EOR X20 X21 X19 *)
  0xb100067f;       (* arm_CMN X19 (rvalue (word 1)) *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0xba110210;       (* arm_ADCS X16 X16 X17 *)
  0xba13016b;       (* arm_ADCS X11 X11 X19 *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0x9a1301ce;       (* arm_ADC X14 X14 X19 *)
  0xf9400f91;       (* arm_LDR X17 X28 (Immediate_Offset (word 24)) *)
  0xf9401793;       (* arm_LDR X19 X28 (Immediate_Offset (word 40)) *)
  0xf94047f4;       (* arm_LDR X20 SP (Immediate_Offset (word 136)) *)
  0xf9404ff5;       (* arm_LDR X21 SP (Immediate_Offset (word 152)) *)
  0xeb130231;       (* arm_SUBS X17 X17 X19 *)
  0xda912631;       (* arm_CNEG X17 X17 Condition_CC *)
  0xda9f23f3;       (* arm_CSETM X19 Condition_CC *)
  0xeb1402b4;       (* arm_SUBS X20 X21 X20 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0x9b147e35;       (* arm_MUL X21 X17 X20 *)
  0x9bd47e31;       (* arm_UMULH X17 X17 X20 *)
  0xda932273;       (* arm_CINV X19 X19 Condition_CC *)
  0xca130231;       (* arm_EOR X17 X17 X19 *)
  0xca1302b4;       (* arm_EOR X20 X21 X19 *)
  0xb100067f;       (* arm_CMN X19 (rvalue (word 1)) *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0xba11016b;       (* arm_ADCS X11 X11 X17 *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0x9a1301ce;       (* arm_ADC X14 X14 X19 *)
  0xa9424781;       (* arm_LDP X1 X17 X28 (Immediate_Offset (iword (&32))) *)
  0xa9494fe2;       (* arm_LDP X2 X19 SP (Immediate_Offset (iword (&144))) *)
  0xeb110021;       (* arm_SUBS X1 X1 X17 *)
  0xda812421;       (* arm_CNEG X1 X1 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb020262;       (* arm_SUBS X2 X19 X2 *)
  0xda822442;       (* arm_CNEG X2 X2 Condition_CC *)
  0x9b027c33;       (* arm_MUL X19 X1 X2 *)
  0x9bc27c21;       (* arm_UMULH X1 X1 X2 *)
  0xda912222;       (* arm_CINV X2 X17 Condition_CC *)
  0xca020021;       (* arm_EOR X1 X1 X2 *)
  0xca020271;       (* arm_EOR X17 X19 X2 *)
  0xb100045f;       (* arm_CMN X2 (rvalue (word 1)) *)
  0xba11016b;       (* arm_ADCS X11 X11 X17 *)
  0xba0101a1;       (* arm_ADCS X1 X13 X1 *)
  0x9a0201c2;       (* arm_ADC X2 X14 X2 *)
  0xab09016d;       (* arm_ADDS X13 X11 X9 *)
  0xba0f002e;       (* arm_ADCS X14 X1 X15 *)
  0xba100051;       (* arm_ADCS X17 X2 X16 *)
  0xba1f016b;       (* arm_ADCS X11 X11 XZR *)
  0xba1f0021;       (* arm_ADCS X1 X1 XZR *)
  0x9a1f0042;       (* arm_ADC X2 X2 XZR *)
  0xab0900e7;       (* arm_ADDS X7 X7 X9 *)
  0xba0f0149;       (* arm_ADCS X9 X10 X15 *)
  0xba10018a;       (* arm_ADCS X10 X12 X16 *)
  0xba0d0063;       (* arm_ADCS X3 X3 X13 *)
  0xba0e0084;       (* arm_ADCS X4 X4 X14 *)
  0xba1100a5;       (* arm_ADCS X5 X5 X17 *)
  0xba0b0108;       (* arm_ADCS X8 X8 X11 *)
  0xba0100c1;       (* arm_ADCS X1 X6 X1 *)
  0x9a0200c2;       (* arm_ADC X2 X6 X2 *)
  0xa9422fe6;       (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  0xf9401bec;       (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  0xd3607c6d;       (* arm_LSL X13 X3 32 *)
  0xd360fc6e;       (* arm_LSR X14 X3 32 *)
  0xaa0481ce;       (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  0xd360fc8f;       (* arm_LSR X15 X4 32 *)
  0xaa0581ef;       (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  0xd360fcb0;       (* arm_LSR X16 X5 32 *)
  0xaa088210;       (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  0xd360fd11;       (* arm_LSR X17 X8 32 *)
  0xaa018231;       (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  0xd360fc33;       (* arm_LSR X19 X1 32 *)
  0xaa028273;       (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  0xd360fc54;       (* arm_LSR X20 X2 32 *)
  0xab0300c6;       (* arm_ADDS X6 X6 X3 *)
  0xba04016b;       (* arm_ADCS X11 X11 X4 *)
  0xba05018c;       (* arm_ADCS X12 X12 X5 *)
  0xba0800e7;       (* arm_ADCS X7 X7 X8 *)
  0xba010129;       (* arm_ADCS X9 X9 X1 *)
  0xba02014a;       (* arm_ADCS X10 X10 X2 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0xab0301c3;       (* arm_ADDS X3 X14 X3 *)
  0xba0401e4;       (* arm_ADCS X4 X15 X4 *)
  0xba050205;       (* arm_ADCS X5 X16 X5 *)
  0xba080228;       (* arm_ADCS X8 X17 X8 *)
  0xba010261;       (* arm_ADCS X1 X19 X1 *)
  0xba020282;       (* arm_ADCS X2 X20 X2 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0xba030183;       (* arm_ADCS X3 X12 X3 *)
  0xba0400e4;       (* arm_ADCS X4 X7 X4 *)
  0xba050125;       (* arm_ADCS X5 X9 X5 *)
  0xba080147;       (* arm_ADCS X7 X10 X8 *)
  0xba0102a1;       (* arm_ADCS X1 X21 X1 *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0x9a1f02c8;       (* arm_ADC X8 X22 XZR *)
  0xeb0d00c6;       (* arm_SUBS X6 X6 X13 *)
  0xfa0e0169;       (* arm_SBCS X9 X11 X14 *)
  0xfa0f0063;       (* arm_SBCS X3 X3 X15 *)
  0xfa100084;       (* arm_SBCS X4 X4 X16 *)
  0xfa1100a5;       (* arm_SBCS X5 X5 X17 *)
  0xfa1300e7;       (* arm_SBCS X7 X7 X19 *)
  0xfa140021;       (* arm_SBCS X1 X1 X20 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xd3607c2a;       (* arm_LSL X10 X1 32 *)
  0xd360fc2b;       (* arm_LSR X11 X1 32 *)
  0xaa02816b;       (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  0xd360fc4c;       (* arm_LSR X12 X2 32 *)
  0xaa08818c;       (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  0xab0a004d;       (* arm_ADDS X13 X2 X10 *)
  0xba0b002e;       (* arm_ADCS X14 X1 X11 *)
  0xba0c0042;       (* arm_ADCS X2 X2 X12 *)
  0x9a1f010f;       (* arm_ADC X15 X8 XZR *)
  0xcb080188;       (* arm_SUB X8 X12 X8 *)
  0xeb0a0021;       (* arm_SUBS X1 X1 X10 *)
  0xfa0b01aa;       (* arm_SBCS X10 X13 X11 *)
  0xfa0801c8;       (* arm_SBCS X8 X14 X8 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f01eb;       (* arm_SBC X11 X15 XZR *)
  0xb2407fec;       (* arm_MOV X12 (rvalue (word 4294967295)) *)
  0xd280002d;       (* arm_MOV X13 (rvalue (word 1)) *)
  0xeb0c002e;       (* arm_SUBS X14 X1 X12 *)
  0xba0c014c;       (* arm_ADCS X12 X10 X12 *)
  0xba0d010d;       (* arm_ADCS X13 X8 X13 *)
  0xba1f004f;       (* arm_ADCS X15 X2 XZR *)
  0x9a1f0170;       (* arm_ADC X16 X11 XZR *)
  0xab0100c1;       (* arm_ADDS X1 X6 X1 *)
  0xba0a012a;       (* arm_ADCS X10 X9 X10 *)
  0xba080068;       (* arm_ADCS X8 X3 X8 *)
  0xba020082;       (* arm_ADCS X2 X4 X2 *)
  0xba0b00ab;       (* arm_ADCS X11 X5 X11 *)
  0x9a1f00f1;       (* arm_ADC X17 X7 XZR *)
  0xab0e00c6;       (* arm_ADDS X6 X6 X14 *)
  0xba0c0129;       (* arm_ADCS X9 X9 X12 *)
  0xba0d0063;       (* arm_ADCS X3 X3 X13 *)
  0xba0f0084;       (* arm_ADCS X4 X4 X15 *)
  0xba1000a5;       (* arm_ADCS X5 X5 X16 *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a8120c1;       (* arm_CSEL X1 X6 X1 Condition_CS *)
  0x9a8a2126;       (* arm_CSEL X6 X9 X10 Condition_CS *)
  0x9a882063;       (* arm_CSEL X3 X3 X8 Condition_CS *)
  0x9a822082;       (* arm_CSEL X2 X4 X2 Condition_CS *)
  0x9a8b20a4;       (* arm_CSEL X4 X5 X11 Condition_CS *)
  0x9a9120e5;       (* arm_CSEL X5 X7 X17 Condition_CS *)
  0xa90d1be1;       (* arm_STP X1 X6 SP (Immediate_Offset (iword (&208))) *)
  0xa90e0be3;       (* arm_STP X3 X2 SP (Immediate_Offset (iword (&224))) *)
  0xa90f17e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  0xa95313e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&304))) *)
  0x6f00e5e0;       (* arm_MOVI Q0 (word 4294967295) *)
  0xa9541be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  0xa95523e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  0xeb060069;       (* arm_SUBS X9 X3 X6 *)
  0x3dc04fe1;       (* arm_LDR Q1 SP (Immediate_Offset (word 304)) *)
  0xfa07008a;       (* arm_SBCS X10 X4 X7 *)
  0xfa0800ab;       (* arm_SBCS X11 X5 X8 *)
  0xda9f23ec;       (* arm_CSETM X12 Condition_CC *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0xca0c0129;       (* arm_EOR X9 X9 X12 *)
  0xca0c014a;       (* arm_EOR X10 X10 X12 *)
  0xca0c016b;       (* arm_EOR X11 X11 X12 *)
  0x0f208423;       (* arm_SHRN Q3 Q1 32 32 *)
  0xeb0c0129;       (* arm_SUBS X9 X9 X12 *)
  0xfa0c014a;       (* arm_SBCS X10 X10 X12 *)
  0xda0c016b;       (* arm_SBC X11 X11 X12 *)
  0x0e823821;       (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  0x9b047c6c;       (* arm_MUL X12 X3 X4 *)
  0x9bc47c6d;       (* arm_UMULH X13 X3 X4 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x2ea3c062;       (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  0x9bc57c63;       (* arm_UMULH X3 X3 X5 *)
  0x9b057c8f;       (* arm_MUL X15 X4 X5 *)
  0x9bc57c84;       (* arm_UMULH X4 X4 X5 *)
  0x2ea1c063;       (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  0xab0e01a5;       (* arm_ADDS X5 X13 X14 *)
  0xba0f0063;       (* arm_ADCS X3 X3 X15 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x2ea1c021;       (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  0xab0c018c;       (* arm_ADDS X12 X12 X12 *)
  0xba0500a5;       (* arm_ADCS X5 X5 X5 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0x4ea31c64;       (* arm_MOV_VEC Q4 Q3 128 *)
  0xba040084;       (* arm_ADCS X4 X4 X4 *)
  0x9a1f03ed;       (* arm_ADC X13 XZR XZR *)
  0x6f601424;       (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  0x4e201c85;       (* arm_AND_VEC Q5 Q4 Q0 128 *)
  0x4ee384a3;       (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  0x6f601462;       (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  0x6f605461;       (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  0x4e083c2e;       (* arm_UMOV X14 Q1 0 8 *)
  0x6f601482;       (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  0x4e083c4f;       (* arm_UMOV X15 Q2 0 8 *)
  0x4e183c30;       (* arm_UMOV X16 Q1 1 8 *)
  0x4e183c51;       (* arm_UMOV X17 Q2 1 8 *)
  0x3dc053e1;       (* arm_LDR Q1 SP (Immediate_Offset (word 320)) *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0x0f208423;       (* arm_SHRN Q3 Q1 32 32 *)
  0x0e823821;       (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  0x2ea3c062;       (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  0x2ea1c063;       (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  0x2ea1c021;       (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  0x4ea31c64;       (* arm_MOV_VEC Q4 Q3 128 *)
  0x6f601424;       (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  0x4e201c85;       (* arm_AND_VEC Q5 Q4 Q0 128 *)
  0x4ee384a3;       (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  0x6f601462;       (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  0x6f605461;       (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  0x4e083c33;       (* arm_UMOV X19 Q1 0 8 *)
  0x6f601482;       (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  0x4e083c54;       (* arm_UMOV X20 Q2 0 8 *)
  0xab0f018c;       (* arm_ADDS X12 X12 X15 *)
  0x3dc057e3;       (* arm_LDR Q3 SP (Immediate_Offset (word 336)) *)
  0xba1000a1;       (* arm_ADCS X1 X5 X16 *)
  0xba110063;       (* arm_ADCS X3 X3 X17 *)
  0xba130084;       (* arm_ADCS X4 X4 X19 *)
  0x6e034064;       (* arm_EXT Q4 Q3 Q3 64 *)
  0x9a1401a5;       (* arm_ADC X5 X13 X20 *)
  0xab0301cd;       (* arm_ADDS X13 X14 X3 *)
  0xba04018f;       (* arm_ADCS X15 X12 X4 *)
  0x0f208465;       (* arm_SHRN Q5 Q3 32 32 *)
  0xba050030;       (* arm_ADCS X16 X1 X5 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0x0e843863;       (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a1f03f1;       (* arm_ADC X17 XZR XZR *)
  0x9b077cd3;       (* arm_MUL X19 X6 X7 *)
  0x2ea5c0a4;       (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  0x9bc77cd4;       (* arm_UMULH X20 X6 X7 *)
  0x9b087cd5;       (* arm_MUL X21 X6 X8 *)
  0x9bc87cc6;       (* arm_UMULH X6 X6 X8 *)
  0x2ea3c0a5;       (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  0x9b087cf6;       (* arm_MUL X22 X7 X8 *)
  0x9bc87ce7;       (* arm_UMULH X7 X7 X8 *)
  0xab150288;       (* arm_ADDS X8 X20 X21 *)
  0x2ea3c063;       (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  0xba1600c6;       (* arm_ADCS X6 X6 X22 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0xab130273;       (* arm_ADDS X19 X19 X19 *)
  0x4ea51ca6;       (* arm_MOV_VEC Q6 Q5 128 *)
  0xba080108;       (* arm_ADCS X8 X8 X8 *)
  0xba0600c6;       (* arm_ADCS X6 X6 X6 *)
  0xba0700e7;       (* arm_ADCS X7 X7 X7 *)
  0x6f601466;       (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x4e183c35;       (* arm_UMOV X21 Q1 1 8 *)
  0x4e183c56;       (* arm_UMOV X22 Q2 1 8 *)
  0x4e201cc0;       (* arm_AND_VEC Q0 Q6 Q0 128 *)
  0x4ee58400;       (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  0x6f601404;       (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  0x6f605403;       (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  0x4e083c77;       (* arm_UMOV X23 Q3 0 8 *)
  0x6f6014c4;       (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  0x4e083c98;       (* arm_UMOV X24 Q4 0 8 *)
  0x4e183c79;       (* arm_UMOV X25 Q3 1 8 *)
  0x4e183c9a;       (* arm_UMOV X26 Q4 1 8 *)
  0xab160273;       (* arm_ADDS X19 X19 X22 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0xba1800c6;       (* arm_ADCS X6 X6 X24 *)
  0xba1900e7;       (* arm_ADCS X7 X7 X25 *)
  0x9a1a0294;       (* arm_ADC X20 X20 X26 *)
  0xab1500d6;       (* arm_ADDS X22 X6 X21 *)
  0xba1300f7;       (* arm_ADCS X23 X7 X19 *)
  0xba080298;       (* arm_ADCS X24 X20 X8 *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a1f0294;       (* arm_ADC X20 X20 XZR *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0xba080208;       (* arm_ADCS X8 X16 X8 *)
  0xba160063;       (* arm_ADCS X3 X3 X22 *)
  0xba170084;       (* arm_ADCS X4 X4 X23 *)
  0xba1800a5;       (* arm_ADCS X5 X5 X24 *)
  0xba060226;       (* arm_ADCS X6 X17 X6 *)
  0xba0703e7;       (* arm_ADCS X7 XZR X7 *)
  0x9a1403f0;       (* arm_ADC X16 XZR X20 *)
  0x9b0a7d31;       (* arm_MUL X17 X9 X10 *)
  0x9bca7d33;       (* arm_UMULH X19 X9 X10 *)
  0x9b0b7d34;       (* arm_MUL X20 X9 X11 *)
  0x9bcb7d35;       (* arm_UMULH X21 X9 X11 *)
  0x9b0b7d56;       (* arm_MUL X22 X10 X11 *)
  0x9bcb7d57;       (* arm_UMULH X23 X10 X11 *)
  0xab140273;       (* arm_ADDS X19 X19 X20 *)
  0xba1602b4;       (* arm_ADCS X20 X21 X22 *)
  0x9a1f02f5;       (* arm_ADC X21 X23 XZR *)
  0xab110231;       (* arm_ADDS X17 X17 X17 *)
  0xba130273;       (* arm_ADCS X19 X19 X19 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0xba1502b5;       (* arm_ADCS X21 X21 X21 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b097d37;       (* arm_MUL X23 X9 X9 *)
  0x9bc97d29;       (* arm_UMULH X9 X9 X9 *)
  0x9b0a7d58;       (* arm_MUL X24 X10 X10 *)
  0x9bca7d4a;       (* arm_UMULH X10 X10 X10 *)
  0x9b0b7d79;       (* arm_MUL X25 X11 X11 *)
  0x9bcb7d6b;       (* arm_UMULH X11 X11 X11 *)
  0xab090229;       (* arm_ADDS X9 X17 X9 *)
  0xba180271;       (* arm_ADCS X17 X19 X24 *)
  0xba0a028a;       (* arm_ADCS X10 X20 X10 *)
  0xba1902b3;       (* arm_ADCS X19 X21 X25 *)
  0x9a0b02cb;       (* arm_ADC X11 X22 X11 *)
  0xeb1701ad;       (* arm_SUBS X13 X13 X23 *)
  0xfa0901e9;       (* arm_SBCS X9 X15 X9 *)
  0xfa110108;       (* arm_SBCS X8 X8 X17 *)
  0xfa0a0063;       (* arm_SBCS X3 X3 X10 *)
  0xfa130084;       (* arm_SBCS X4 X4 X19 *)
  0xfa0b00a5;       (* arm_SBCS X5 X5 X11 *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f020a;       (* arm_SBC X10 X16 XZR *)
  0xd3607c6b;       (* arm_LSL X11 X3 32 *)
  0xd360fc6f;       (* arm_LSR X15 X3 32 *)
  0xaa0481ef;       (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  0xd360fc90;       (* arm_LSR X16 X4 32 *)
  0xaa058210;       (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  0xd360fcb1;       (* arm_LSR X17 X5 32 *)
  0xaa068231;       (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  0xd360fcd3;       (* arm_LSR X19 X6 32 *)
  0xaa078273;       (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  0xd360fcf4;       (* arm_LSR X20 X7 32 *)
  0xaa0a8294;       (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  0xd360fd55;       (* arm_LSR X21 X10 32 *)
  0xab0301ce;       (* arm_ADDS X14 X14 X3 *)
  0xba04018c;       (* arm_ADCS X12 X12 X4 *)
  0xba050021;       (* arm_ADCS X1 X1 X5 *)
  0xba0601ad;       (* arm_ADCS X13 X13 X6 *)
  0xba070129;       (* arm_ADCS X9 X9 X7 *)
  0xba0a0108;       (* arm_ADCS X8 X8 X10 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0301e3;       (* arm_ADDS X3 X15 X3 *)
  0xba040204;       (* arm_ADCS X4 X16 X4 *)
  0xba050225;       (* arm_ADCS X5 X17 X5 *)
  0xba060266;       (* arm_ADCS X6 X19 X6 *)
  0xba070287;       (* arm_ADCS X7 X20 X7 *)
  0xba0a02aa;       (* arm_ADCS X10 X21 X10 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xab0b018c;       (* arm_ADDS X12 X12 X11 *)
  0xba030021;       (* arm_ADCS X1 X1 X3 *)
  0xba0401a3;       (* arm_ADCS X3 X13 X4 *)
  0xba050124;       (* arm_ADCS X4 X9 X5 *)
  0xba060105;       (* arm_ADCS X5 X8 X6 *)
  0xba0702c6;       (* arm_ADCS X6 X22 X7 *)
  0xba1f0147;       (* arm_ADCS X7 X10 XZR *)
  0x9a1f02e8;       (* arm_ADC X8 X23 XZR *)
  0xeb0b01c9;       (* arm_SUBS X9 X14 X11 *)
  0xfa0f018a;       (* arm_SBCS X10 X12 X15 *)
  0xfa100021;       (* arm_SBCS X1 X1 X16 *)
  0xfa110063;       (* arm_SBCS X3 X3 X17 *)
  0xfa130084;       (* arm_SBCS X4 X4 X19 *)
  0xfa1400a5;       (* arm_SBCS X5 X5 X20 *)
  0xfa1500c6;       (* arm_SBCS X6 X6 X21 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xd3607ccb;       (* arm_LSL X11 X6 32 *)
  0xd360fccc;       (* arm_LSR X12 X6 32 *)
  0xaa07818c;       (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  0xd360fced;       (* arm_LSR X13 X7 32 *)
  0xaa0881ad;       (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  0xab0b00ee;       (* arm_ADDS X14 X7 X11 *)
  0xba0c00cf;       (* arm_ADCS X15 X6 X12 *)
  0xba0d00e7;       (* arm_ADCS X7 X7 X13 *)
  0x9a1f0110;       (* arm_ADC X16 X8 XZR *)
  0xcb0801a8;       (* arm_SUB X8 X13 X8 *)
  0xeb0b00c6;       (* arm_SUBS X6 X6 X11 *)
  0xfa0c01cb;       (* arm_SBCS X11 X14 X12 *)
  0xfa0801e8;       (* arm_SBCS X8 X15 X8 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f020c;       (* arm_SBC X12 X16 XZR *)
  0xb2407fed;       (* arm_MOV X13 (rvalue (word 4294967295)) *)
  0xd280002e;       (* arm_MOV X14 (rvalue (word 1)) *)
  0xeb0d00cf;       (* arm_SUBS X15 X6 X13 *)
  0xba0d016d;       (* arm_ADCS X13 X11 X13 *)
  0xba0e010e;       (* arm_ADCS X14 X8 X14 *)
  0xba1f00f0;       (* arm_ADCS X16 X7 XZR *)
  0x9a1f0191;       (* arm_ADC X17 X12 XZR *)
  0xab060126;       (* arm_ADDS X6 X9 X6 *)
  0xba0b014b;       (* arm_ADCS X11 X10 X11 *)
  0xba080028;       (* arm_ADCS X8 X1 X8 *)
  0xba070067;       (* arm_ADCS X7 X3 X7 *)
  0xba0c008c;       (* arm_ADCS X12 X4 X12 *)
  0x9a1f00b3;       (* arm_ADC X19 X5 XZR *)
  0xab0f0129;       (* arm_ADDS X9 X9 X15 *)
  0xba0d014a;       (* arm_ADCS X10 X10 X13 *)
  0xba0e0021;       (* arm_ADCS X1 X1 X14 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba110084;       (* arm_ADCS X4 X4 X17 *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a862126;       (* arm_CSEL X6 X9 X6 Condition_CS *)
  0x9a8b2149;       (* arm_CSEL X9 X10 X11 Condition_CS *)
  0x9a882021;       (* arm_CSEL X1 X1 X8 Condition_CS *)
  0x9a872063;       (* arm_CSEL X3 X3 X7 Condition_CS *)
  0x9a8c2084;       (* arm_CSEL X4 X4 X12 Condition_CS *)
  0x9a9320a5;       (* arm_CSEL X5 X5 X19 Condition_CS *)
  0xa91027e6;       (* arm_STP X6 X9 SP (Immediate_Offset (iword (&256))) *)
  0xa9110fe1;       (* arm_STP X1 X3 SP (Immediate_Offset (iword (&272))) *)
  0xa91217e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&288))) *)
  0xa95607e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&352))) *)
  0xb2407fe6;       (* arm_MOV X6 (rvalue (word 4294967295)) *)
  0xeb0000c6;       (* arm_SUBS X6 X6 X0 *)
  0xb2607fe7;       (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  0xfa0100e7;       (* arm_SBCS X7 X7 X1 *)
  0xa95707e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&368))) *)
  0x92800028;       (* arm_MOVN X8 (word 1) 0 *)
  0xfa000108;       (* arm_SBCS X8 X8 X0 *)
  0x9280000d;       (* arm_MOVN X13 (word 0) 0 *)
  0xfa0101a9;       (* arm_SBCS X9 X13 X1 *)
  0xa95807e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&384))) *)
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
  0xa94d27e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  0xa94e2fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  0xa94f37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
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
  0xa91607e0;       (* arm_STP X0 X1 SP (Immediate_Offset (iword (&352))) *)
  0xa9170fe2;       (* arm_STP X2 X3 SP (Immediate_Offset (iword (&368))) *)
  0xa91817e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&384))) *)
  0xa9501be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  0xa9440fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  0xeb0400a5;       (* arm_SUBS X5 X5 X4 *)
  0xfa0300c6;       (* arm_SBCS X6 X6 X3 *)
  0xa95123e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  0xa9450fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  0xfa0400e7;       (* arm_SBCS X7 X7 X4 *)
  0xfa030108;       (* arm_SBCS X8 X8 X3 *)
  0xa9522be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  0xa9460fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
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
  0xa9131be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  0xa91423e7;       (* arm_STP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  0xa9152be9;       (* arm_STP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  0xa94713e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&112))) *)
  0x6f00e5e0;       (* arm_MOVI Q0 (word 4294967295) *)
  0xa9481be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  0xa94923e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  0xeb060069;       (* arm_SUBS X9 X3 X6 *)
  0x3dc01fe1;       (* arm_LDR Q1 SP (Immediate_Offset (word 112)) *)
  0xfa07008a;       (* arm_SBCS X10 X4 X7 *)
  0xfa0800ab;       (* arm_SBCS X11 X5 X8 *)
  0xda9f23ec;       (* arm_CSETM X12 Condition_CC *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0xca0c0129;       (* arm_EOR X9 X9 X12 *)
  0xca0c014a;       (* arm_EOR X10 X10 X12 *)
  0xca0c016b;       (* arm_EOR X11 X11 X12 *)
  0x0f208423;       (* arm_SHRN Q3 Q1 32 32 *)
  0xeb0c0129;       (* arm_SUBS X9 X9 X12 *)
  0xfa0c014a;       (* arm_SBCS X10 X10 X12 *)
  0xda0c016b;       (* arm_SBC X11 X11 X12 *)
  0x0e823821;       (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  0x9b047c6c;       (* arm_MUL X12 X3 X4 *)
  0x9bc47c6d;       (* arm_UMULH X13 X3 X4 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x2ea3c062;       (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  0x9bc57c63;       (* arm_UMULH X3 X3 X5 *)
  0x9b057c8f;       (* arm_MUL X15 X4 X5 *)
  0x9bc57c84;       (* arm_UMULH X4 X4 X5 *)
  0x2ea1c063;       (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  0xab0e01a5;       (* arm_ADDS X5 X13 X14 *)
  0xba0f0063;       (* arm_ADCS X3 X3 X15 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x2ea1c021;       (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  0xab0c018c;       (* arm_ADDS X12 X12 X12 *)
  0xba0500a5;       (* arm_ADCS X5 X5 X5 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0x4ea31c64;       (* arm_MOV_VEC Q4 Q3 128 *)
  0xba040084;       (* arm_ADCS X4 X4 X4 *)
  0x9a1f03ed;       (* arm_ADC X13 XZR XZR *)
  0x6f601424;       (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  0x4e201c85;       (* arm_AND_VEC Q5 Q4 Q0 128 *)
  0x4ee384a3;       (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  0x6f601462;       (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  0x6f605461;       (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  0x4e083c2e;       (* arm_UMOV X14 Q1 0 8 *)
  0x6f601482;       (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  0x4e083c4f;       (* arm_UMOV X15 Q2 0 8 *)
  0x4e183c30;       (* arm_UMOV X16 Q1 1 8 *)
  0x4e183c51;       (* arm_UMOV X17 Q2 1 8 *)
  0x3dc023e1;       (* arm_LDR Q1 SP (Immediate_Offset (word 128)) *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0x0f208423;       (* arm_SHRN Q3 Q1 32 32 *)
  0x0e823821;       (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  0x2ea3c062;       (* arm_UMULL_VEC Q2 Q3 Q3 32 *)
  0x2ea1c063;       (* arm_UMULL_VEC Q3 Q3 Q1 32 *)
  0x2ea1c021;       (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  0x4ea31c64;       (* arm_MOV_VEC Q4 Q3 128 *)
  0x6f601424;       (* arm_USRA_VEC Q4 Q1 32 64 128 *)
  0x4e201c85;       (* arm_AND_VEC Q5 Q4 Q0 128 *)
  0x4ee384a3;       (* arm_ADD_VEC Q3 Q5 Q3 64 128 *)
  0x6f601462;       (* arm_USRA_VEC Q2 Q3 32 64 128 *)
  0x6f605461;       (* arm_SLI_VEC Q1 Q3 32 128 64 *)
  0x4e083c33;       (* arm_UMOV X19 Q1 0 8 *)
  0x6f601482;       (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  0x4e083c54;       (* arm_UMOV X20 Q2 0 8 *)
  0xab0f018c;       (* arm_ADDS X12 X12 X15 *)
  0x3dc027e3;       (* arm_LDR Q3 SP (Immediate_Offset (word 144)) *)
  0xba1000a1;       (* arm_ADCS X1 X5 X16 *)
  0xba110063;       (* arm_ADCS X3 X3 X17 *)
  0xba130084;       (* arm_ADCS X4 X4 X19 *)
  0x6e034064;       (* arm_EXT Q4 Q3 Q3 64 *)
  0x9a1401a5;       (* arm_ADC X5 X13 X20 *)
  0xab0301cd;       (* arm_ADDS X13 X14 X3 *)
  0xba04018f;       (* arm_ADCS X15 X12 X4 *)
  0x0f208465;       (* arm_SHRN Q5 Q3 32 32 *)
  0xba050030;       (* arm_ADCS X16 X1 X5 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0x0e843863;       (* arm_ZIP1 Q3 Q3 Q4 32 64 *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a1f03f1;       (* arm_ADC X17 XZR XZR *)
  0x9b077cd3;       (* arm_MUL X19 X6 X7 *)
  0x2ea5c0a4;       (* arm_UMULL_VEC Q4 Q5 Q5 32 *)
  0x9bc77cd4;       (* arm_UMULH X20 X6 X7 *)
  0x9b087cd5;       (* arm_MUL X21 X6 X8 *)
  0x9bc87cc6;       (* arm_UMULH X6 X6 X8 *)
  0x2ea3c0a5;       (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  0x9b087cf6;       (* arm_MUL X22 X7 X8 *)
  0x9bc87ce7;       (* arm_UMULH X7 X7 X8 *)
  0xab150288;       (* arm_ADDS X8 X20 X21 *)
  0x2ea3c063;       (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  0xba1600c6;       (* arm_ADCS X6 X6 X22 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0xab130273;       (* arm_ADDS X19 X19 X19 *)
  0x4ea51ca6;       (* arm_MOV_VEC Q6 Q5 128 *)
  0xba080108;       (* arm_ADCS X8 X8 X8 *)
  0xba0600c6;       (* arm_ADCS X6 X6 X6 *)
  0xba0700e7;       (* arm_ADCS X7 X7 X7 *)
  0x6f601466;       (* arm_USRA_VEC Q6 Q3 32 64 128 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x4e183c35;       (* arm_UMOV X21 Q1 1 8 *)
  0x4e183c56;       (* arm_UMOV X22 Q2 1 8 *)
  0x4e201cc0;       (* arm_AND_VEC Q0 Q6 Q0 128 *)
  0x4ee58400;       (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  0x6f601404;       (* arm_USRA_VEC Q4 Q0 32 64 128 *)
  0x6f605403;       (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  0x4e083c77;       (* arm_UMOV X23 Q3 0 8 *)
  0x6f6014c4;       (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  0x4e083c98;       (* arm_UMOV X24 Q4 0 8 *)
  0x4e183c79;       (* arm_UMOV X25 Q3 1 8 *)
  0x4e183c9a;       (* arm_UMOV X26 Q4 1 8 *)
  0xab160273;       (* arm_ADDS X19 X19 X22 *)
  0xba170108;       (* arm_ADCS X8 X8 X23 *)
  0xba1800c6;       (* arm_ADCS X6 X6 X24 *)
  0xba1900e7;       (* arm_ADCS X7 X7 X25 *)
  0x9a1a0294;       (* arm_ADC X20 X20 X26 *)
  0xab1500d6;       (* arm_ADDS X22 X6 X21 *)
  0xba1300f7;       (* arm_ADCS X23 X7 X19 *)
  0xba080298;       (* arm_ADCS X24 X20 X8 *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a1f0294;       (* arm_ADC X20 X20 XZR *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0xba080208;       (* arm_ADCS X8 X16 X8 *)
  0xba160063;       (* arm_ADCS X3 X3 X22 *)
  0xba170084;       (* arm_ADCS X4 X4 X23 *)
  0xba1800a5;       (* arm_ADCS X5 X5 X24 *)
  0xba060226;       (* arm_ADCS X6 X17 X6 *)
  0xba0703e7;       (* arm_ADCS X7 XZR X7 *)
  0x9a1403f0;       (* arm_ADC X16 XZR X20 *)
  0x9b0a7d31;       (* arm_MUL X17 X9 X10 *)
  0x9bca7d33;       (* arm_UMULH X19 X9 X10 *)
  0x9b0b7d34;       (* arm_MUL X20 X9 X11 *)
  0x9bcb7d35;       (* arm_UMULH X21 X9 X11 *)
  0x9b0b7d56;       (* arm_MUL X22 X10 X11 *)
  0x9bcb7d57;       (* arm_UMULH X23 X10 X11 *)
  0xab140273;       (* arm_ADDS X19 X19 X20 *)
  0xba1602b4;       (* arm_ADCS X20 X21 X22 *)
  0x9a1f02f5;       (* arm_ADC X21 X23 XZR *)
  0xab110231;       (* arm_ADDS X17 X17 X17 *)
  0xba130273;       (* arm_ADCS X19 X19 X19 *)
  0xba140294;       (* arm_ADCS X20 X20 X20 *)
  0xba1502b5;       (* arm_ADCS X21 X21 X21 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9b097d37;       (* arm_MUL X23 X9 X9 *)
  0x9bc97d29;       (* arm_UMULH X9 X9 X9 *)
  0x9b0a7d58;       (* arm_MUL X24 X10 X10 *)
  0x9bca7d4a;       (* arm_UMULH X10 X10 X10 *)
  0x9b0b7d79;       (* arm_MUL X25 X11 X11 *)
  0x9bcb7d6b;       (* arm_UMULH X11 X11 X11 *)
  0xab090229;       (* arm_ADDS X9 X17 X9 *)
  0xba180271;       (* arm_ADCS X17 X19 X24 *)
  0xba0a028a;       (* arm_ADCS X10 X20 X10 *)
  0xba1902b3;       (* arm_ADCS X19 X21 X25 *)
  0x9a0b02cb;       (* arm_ADC X11 X22 X11 *)
  0xeb1701ad;       (* arm_SUBS X13 X13 X23 *)
  0xfa0901e9;       (* arm_SBCS X9 X15 X9 *)
  0xfa110108;       (* arm_SBCS X8 X8 X17 *)
  0xfa0a0063;       (* arm_SBCS X3 X3 X10 *)
  0xfa130084;       (* arm_SBCS X4 X4 X19 *)
  0xfa0b00a5;       (* arm_SBCS X5 X5 X11 *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f020a;       (* arm_SBC X10 X16 XZR *)
  0xd3607c6b;       (* arm_LSL X11 X3 32 *)
  0xd360fc6f;       (* arm_LSR X15 X3 32 *)
  0xaa0481ef;       (* arm_ORR X15 X15 (Shiftedreg X4 LSL 32) *)
  0xd360fc90;       (* arm_LSR X16 X4 32 *)
  0xaa058210;       (* arm_ORR X16 X16 (Shiftedreg X5 LSL 32) *)
  0xd360fcb1;       (* arm_LSR X17 X5 32 *)
  0xaa068231;       (* arm_ORR X17 X17 (Shiftedreg X6 LSL 32) *)
  0xd360fcd3;       (* arm_LSR X19 X6 32 *)
  0xaa078273;       (* arm_ORR X19 X19 (Shiftedreg X7 LSL 32) *)
  0xd360fcf4;       (* arm_LSR X20 X7 32 *)
  0xaa0a8294;       (* arm_ORR X20 X20 (Shiftedreg X10 LSL 32) *)
  0xd360fd55;       (* arm_LSR X21 X10 32 *)
  0xab0301ce;       (* arm_ADDS X14 X14 X3 *)
  0xba04018c;       (* arm_ADCS X12 X12 X4 *)
  0xba050021;       (* arm_ADCS X1 X1 X5 *)
  0xba0601ad;       (* arm_ADCS X13 X13 X6 *)
  0xba070129;       (* arm_ADCS X9 X9 X7 *)
  0xba0a0108;       (* arm_ADCS X8 X8 X10 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0301e3;       (* arm_ADDS X3 X15 X3 *)
  0xba040204;       (* arm_ADCS X4 X16 X4 *)
  0xba050225;       (* arm_ADCS X5 X17 X5 *)
  0xba060266;       (* arm_ADCS X6 X19 X6 *)
  0xba070287;       (* arm_ADCS X7 X20 X7 *)
  0xba0a02aa;       (* arm_ADCS X10 X21 X10 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xab0b018c;       (* arm_ADDS X12 X12 X11 *)
  0xba030021;       (* arm_ADCS X1 X1 X3 *)
  0xba0401a3;       (* arm_ADCS X3 X13 X4 *)
  0xba050124;       (* arm_ADCS X4 X9 X5 *)
  0xba060105;       (* arm_ADCS X5 X8 X6 *)
  0xba0702c6;       (* arm_ADCS X6 X22 X7 *)
  0xba1f0147;       (* arm_ADCS X7 X10 XZR *)
  0x9a1f02e8;       (* arm_ADC X8 X23 XZR *)
  0xeb0b01c9;       (* arm_SUBS X9 X14 X11 *)
  0xfa0f018a;       (* arm_SBCS X10 X12 X15 *)
  0xfa100021;       (* arm_SBCS X1 X1 X16 *)
  0xfa110063;       (* arm_SBCS X3 X3 X17 *)
  0xfa130084;       (* arm_SBCS X4 X4 X19 *)
  0xfa1400a5;       (* arm_SBCS X5 X5 X20 *)
  0xfa1500c6;       (* arm_SBCS X6 X6 X21 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xd3607ccb;       (* arm_LSL X11 X6 32 *)
  0xd360fccc;       (* arm_LSR X12 X6 32 *)
  0xaa07818c;       (* arm_ORR X12 X12 (Shiftedreg X7 LSL 32) *)
  0xd360fced;       (* arm_LSR X13 X7 32 *)
  0xaa0881ad;       (* arm_ORR X13 X13 (Shiftedreg X8 LSL 32) *)
  0xab0b00ee;       (* arm_ADDS X14 X7 X11 *)
  0xba0c00cf;       (* arm_ADCS X15 X6 X12 *)
  0xba0d00e7;       (* arm_ADCS X7 X7 X13 *)
  0x9a1f0110;       (* arm_ADC X16 X8 XZR *)
  0xcb0801a8;       (* arm_SUB X8 X13 X8 *)
  0xeb0b00c6;       (* arm_SUBS X6 X6 X11 *)
  0xfa0c01cb;       (* arm_SBCS X11 X14 X12 *)
  0xfa0801e8;       (* arm_SBCS X8 X15 X8 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f020c;       (* arm_SBC X12 X16 XZR *)
  0xb2407fed;       (* arm_MOV X13 (rvalue (word 4294967295)) *)
  0xd280002e;       (* arm_MOV X14 (rvalue (word 1)) *)
  0xeb0d00cf;       (* arm_SUBS X15 X6 X13 *)
  0xba0d016d;       (* arm_ADCS X13 X11 X13 *)
  0xba0e010e;       (* arm_ADCS X14 X8 X14 *)
  0xba1f00f0;       (* arm_ADCS X16 X7 XZR *)
  0x9a1f0191;       (* arm_ADC X17 X12 XZR *)
  0xab060126;       (* arm_ADDS X6 X9 X6 *)
  0xba0b014b;       (* arm_ADCS X11 X10 X11 *)
  0xba080028;       (* arm_ADCS X8 X1 X8 *)
  0xba070067;       (* arm_ADCS X7 X3 X7 *)
  0xba0c008c;       (* arm_ADCS X12 X4 X12 *)
  0x9a1f00b3;       (* arm_ADC X19 X5 XZR *)
  0xab0f0129;       (* arm_ADDS X9 X9 X15 *)
  0xba0d014a;       (* arm_ADCS X10 X10 X13 *)
  0xba0e0021;       (* arm_ADCS X1 X1 X14 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba110084;       (* arm_ADCS X4 X4 X17 *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a862126;       (* arm_CSEL X6 X9 X6 Condition_CS *)
  0x9a8b2149;       (* arm_CSEL X9 X10 X11 Condition_CS *)
  0x9a882021;       (* arm_CSEL X1 X1 X8 Condition_CS *)
  0x9a872063;       (* arm_CSEL X3 X3 X7 Condition_CS *)
  0x9a8c2084;       (* arm_CSEL X4 X4 X12 Condition_CS *)
  0x9a9320a5;       (* arm_CSEL X5 X5 X19 Condition_CS *)
  0xa91027e6;       (* arm_STP X6 X9 SP (Immediate_Offset (iword (&256))) *)
  0xa9110fe1;       (* arm_STP X1 X3 SP (Immediate_Offset (iword (&272))) *)
  0xa91217e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&288))) *)
  0xa9531be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  0xa9470fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  0xeb0400a5;       (* arm_SUBS X5 X5 X4 *)
  0xfa0300c6;       (* arm_SBCS X6 X6 X3 *)
  0xa95423e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  0xa9480fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  0xfa0400e7;       (* arm_SBCS X7 X7 X4 *)
  0xfa030108;       (* arm_SBCS X8 X8 X3 *)
  0xa9552be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  0xa9490fe4;       (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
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
  0xa9061b65;       (* arm_STP X5 X6 X27 (Immediate_Offset (iword (&96))) *)
  0xa9072367;       (* arm_STP X7 X8 X27 (Immediate_Offset (iword (&112))) *)
  0xa9082b69;       (* arm_STP X9 X10 X27 (Immediate_Offset (iword (&128))) *)
  0xa95613e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&352))) *)
  0xa9571be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&368))) *)
  0xa95823e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&384))) *)
  0xa94a2be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  0xa94b33eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&176))) *)
  0xa94c3bed;       (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&192))) *)
  0xeb0300c3;       (* arm_SUBS X3 X6 X3 *)
  0xfa0400e4;       (* arm_SBCS X4 X7 X4 *)
  0xfa050105;       (* arm_SBCS X5 X8 X5 *)
  0xda9f23e6;       (* arm_CSETM X6 Condition_CC *)
  0xca060063;       (* arm_EOR X3 X3 X6 *)
  0xca060084;       (* arm_EOR X4 X4 X6 *)
  0xca0600a5;       (* arm_EOR X5 X5 X6 *)
  0xeb060063;       (* arm_SUBS X3 X3 X6 *)
  0xfa060084;       (* arm_SBCS X4 X4 X6 *)
  0xda0600a5;       (* arm_SBC X5 X5 X6 *)
  0xeb0c0127;       (* arm_SUBS X7 X9 X12 *)
  0xfa0d0148;       (* arm_SBCS X8 X10 X13 *)
  0xfa0e0169;       (* arm_SBCS X9 X11 X14 *)
  0xda9f23ea;       (* arm_CSETM X10 Condition_CC *)
  0xca0a00e7;       (* arm_EOR X7 X7 X10 *)
  0xca0a0108;       (* arm_EOR X8 X8 X10 *)
  0xca0a0129;       (* arm_EOR X9 X9 X10 *)
  0xeb0a00e7;       (* arm_SUBS X7 X7 X10 *)
  0xfa0a0108;       (* arm_SBCS X8 X8 X10 *)
  0xda0a0129;       (* arm_SBC X9 X9 X10 *)
  0xca0a00c6;       (* arm_EOR X6 X6 X10 *)
  0x9b077c6a;       (* arm_MUL X10 X3 X7 *)
  0x9b087c8b;       (* arm_MUL X11 X4 X8 *)
  0x9b097cac;       (* arm_MUL X12 X5 X9 *)
  0x9bc77c6d;       (* arm_UMULH X13 X3 X7 *)
  0x3dc05be0;       (* arm_LDR Q0 SP (Immediate_Offset (word 352)) *)
  0x9bc87c8e;       (* arm_UMULH X14 X4 X8 *)
  0x3dc02be1;       (* arm_LDR Q1 SP (Immediate_Offset (word 160)) *)
  0x9bc97caf;       (* arm_UMULH X15 X5 X9 *)
  0x4e805822;       (* arm_UZP2 Q2 Q1 Q0 32 *)
  0xab0b01ab;       (* arm_ADDS X11 X13 X11 *)
  0x0ea12803;       (* arm_XTN Q3 Q0 32 *)
  0xba0c01cc;       (* arm_ADCS X12 X14 X12 *)
  0x0ea12824;       (* arm_XTN Q4 Q1 32 *)
  0x9a1f01ed;       (* arm_ADC X13 X15 XZR *)
  0x4ea00821;       (* arm_REV64_VEC Q1 Q1 32 *)
  0xab0a016e;       (* arm_ADDS X14 X11 X10 *)
  0x2ea4c065;       (* arm_UMULL_VEC Q5 Q3 Q4 32 *)
  0xba0b018f;       (* arm_ADCS X15 X12 X11 *)
  0x2ea2c066;       (* arm_UMULL_VEC Q6 Q3 Q2 32 *)
  0xba0c01b0;       (* arm_ADCS X16 X13 X12 *)
  0x4e805807;       (* arm_UZP2 Q7 Q0 Q0 32 *)
  0x9a1f01b1;       (* arm_ADC X17 X13 XZR *)
  0x4ea09c20;       (* arm_MUL_VEC Q0 Q1 Q0 32 128 *)
  0xab0a01ef;       (* arm_ADDS X15 X15 X10 *)
  0x6f00e5e1;       (* arm_MOVI Q1 (word 4294967295) *)
  0xba0b020b;       (* arm_ADCS X11 X16 X11 *)
  0x6f6014a6;       (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  0xba0c022c;       (* arm_ADCS X12 X17 X12 *)
  0x2ea2c0e2;       (* arm_UMULL_VEC Q2 Q7 Q2 32 *)
  0x9a1f01ad;       (* arm_ADC X13 X13 XZR *)
  0x6ea02800;       (* arm_UADDLP Q0 Q0 32 *)
  0xeb040070;       (* arm_SUBS X16 X3 X4 *)
  0x4e211cc1;       (* arm_AND_VEC Q1 Q6 Q1 128 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0x2ea480e1;       (* arm_UMLAL_VEC Q1 Q7 Q4 32 *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0x4f605400;       (* arm_SHL_VEC Q0 Q0 32 64 128 *)
  0xeb070113;       (* arm_SUBS X19 X8 X7 *)
  0x6f6014c2;       (* arm_USRA_VEC Q2 Q6 32 64 128 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x2ea48060;       (* arm_UMLAL_VEC Q0 Q3 Q4 32 *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x6f601422;       (* arm_USRA_VEC Q2 Q1 32 64 128 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0x3dc05fe1;       (* arm_LDR Q1 SP (Immediate_Offset (word 368)) *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0x3dc02fe3;       (* arm_LDR Q3 SP (Immediate_Offset (word 176)) *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0x4e815864;       (* arm_UZP2 Q4 Q3 Q1 32 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0x0ea12825;       (* arm_XTN Q5 Q1 32 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0x0ea12866;       (* arm_XTN Q6 Q3 32 *)
  0xba1301ce;       (* arm_ADCS X14 X14 X19 *)
  0x4ea00863;       (* arm_REV64_VEC Q3 Q3 32 *)
  0xba1001ef;       (* arm_ADCS X15 X15 X16 *)
  0x2ea6c0a7;       (* arm_UMULL_VEC Q7 Q5 Q6 32 *)
  0xba11016b;       (* arm_ADCS X11 X11 X17 *)
  0x2ea4c0b0;       (* arm_UMULL_VEC Q16 Q5 Q4 32 *)
  0xba11018c;       (* arm_ADCS X12 X12 X17 *)
  0x4e815831;       (* arm_UZP2 Q17 Q1 Q1 32 *)
  0x9a1101ad;       (* arm_ADC X13 X13 X17 *)
  0x4ea19c61;       (* arm_MUL_VEC Q1 Q3 Q1 32 128 *)
  0xeb050063;       (* arm_SUBS X3 X3 X5 *)
  0x6f00e5e3;       (* arm_MOVI Q3 (word 4294967295) *)
  0xda832463;       (* arm_CNEG X3 X3 Condition_CC *)
  0x6f6014f0;       (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  0xda9f23f0;       (* arm_CSETM X16 Condition_CC *)
  0x2ea4c224;       (* arm_UMULL_VEC Q4 Q17 Q4 32 *)
  0xeb070127;       (* arm_SUBS X7 X9 X7 *)
  0x6ea02821;       (* arm_UADDLP Q1 Q1 32 *)
  0xda8724e7;       (* arm_CNEG X7 X7 Condition_CC *)
  0x4e231e03;       (* arm_AND_VEC Q3 Q16 Q3 128 *)
  0x9b077c71;       (* arm_MUL X17 X3 X7 *)
  0x2ea68223;       (* arm_UMLAL_VEC Q3 Q17 Q6 32 *)
  0x9bc77c63;       (* arm_UMULH X3 X3 X7 *)
  0x4f605421;       (* arm_SHL_VEC Q1 Q1 32 64 128 *)
  0xda902207;       (* arm_CINV X7 X16 Condition_CC *)
  0x6f601604;       (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  0xca070063;       (* arm_EOR X3 X3 X7 *)
  0x2ea680a1;       (* arm_UMLAL_VEC Q1 Q5 Q6 32 *)
  0xca070230;       (* arm_EOR X16 X17 X7 *)
  0x6f601464;       (* arm_USRA_VEC Q4 Q3 32 64 128 *)
  0xb10004ff;       (* arm_CMN X7 (rvalue (word 1)) *)
  0x3dc063e3;       (* arm_LDR Q3 SP (Immediate_Offset (word 384)) *)
  0xba1001ef;       (* arm_ADCS X15 X15 X16 *)
  0x3dc033e5;       (* arm_LDR Q5 SP (Immediate_Offset (word 192)) *)
  0xba030163;       (* arm_ADCS X3 X11 X3 *)
  0x4e8358a6;       (* arm_UZP2 Q6 Q5 Q3 32 *)
  0xba07018b;       (* arm_ADCS X11 X12 X7 *)
  0x0ea12867;       (* arm_XTN Q7 Q3 32 *)
  0x9a0701a7;       (* arm_ADC X7 X13 X7 *)
  0x0ea128b0;       (* arm_XTN Q16 Q5 32 *)
  0xeb050084;       (* arm_SUBS X4 X4 X5 *)
  0x4ea008a5;       (* arm_REV64_VEC Q5 Q5 32 *)
  0xda842484;       (* arm_CNEG X4 X4 Condition_CC *)
  0x2eb0c0f1;       (* arm_UMULL_VEC Q17 Q7 Q16 32 *)
  0xda9f23e5;       (* arm_CSETM X5 Condition_CC *)
  0x2ea6c0f2;       (* arm_UMULL_VEC Q18 Q7 Q6 32 *)
  0xeb080128;       (* arm_SUBS X8 X9 X8 *)
  0x4e835873;       (* arm_UZP2 Q19 Q3 Q3 32 *)
  0xda882508;       (* arm_CNEG X8 X8 Condition_CC *)
  0x4ea39ca3;       (* arm_MUL_VEC Q3 Q5 Q3 32 128 *)
  0x9b087c89;       (* arm_MUL X9 X4 X8 *)
  0x6f00e5e5;       (* arm_MOVI Q5 (word 4294967295) *)
  0x9bc87c84;       (* arm_UMULH X4 X4 X8 *)
  0x6f601632;       (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  0xda8520a5;       (* arm_CINV X5 X5 Condition_CC *)
  0x2ea6c266;       (* arm_UMULL_VEC Q6 Q19 Q6 32 *)
  0xca050084;       (* arm_EOR X4 X4 X5 *)
  0x6ea02863;       (* arm_UADDLP Q3 Q3 32 *)
  0xca050128;       (* arm_EOR X8 X9 X5 *)
  0x4e251e45;       (* arm_AND_VEC Q5 Q18 Q5 128 *)
  0xb10004bf;       (* arm_CMN X5 (rvalue (word 1)) *)
  0x2eb08265;       (* arm_UMLAL_VEC Q5 Q19 Q16 32 *)
  0xba080063;       (* arm_ADCS X3 X3 X8 *)
  0x4f605463;       (* arm_SHL_VEC Q3 Q3 32 64 128 *)
  0xba040164;       (* arm_ADCS X4 X11 X4 *)
  0x6f601646;       (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  0x9a0500e5;       (* arm_ADC X5 X7 X5 *)
  0x2eb080e3;       (* arm_UMLAL_VEC Q3 Q7 Q16 32 *)
  0x4e083c07;       (* arm_UMOV X7 Q0 0 8 *)
  0x6f6014a6;       (* arm_USRA_VEC Q6 Q5 32 64 128 *)
  0x4e083c48;       (* arm_UMOV X8 Q2 0 8 *)
  0x4e183c09;       (* arm_UMOV X9 Q0 1 8 *)
  0x4e183c4b;       (* arm_UMOV X11 Q2 1 8 *)
  0x4e083c2c;       (* arm_UMOV X12 Q1 0 8 *)
  0x4e083c8d;       (* arm_UMOV X13 Q4 0 8 *)
  0xab090108;       (* arm_ADDS X8 X8 X9 *)
  0xba0c0169;       (* arm_ADCS X9 X11 X12 *)
  0x9a1f01ab;       (* arm_ADC X11 X13 XZR *)
  0xab07010c;       (* arm_ADDS X12 X8 X7 *)
  0xba08012d;       (* arm_ADCS X13 X9 X8 *)
  0xba090170;       (* arm_ADCS X16 X11 X9 *)
  0x9a1f0171;       (* arm_ADC X17 X11 XZR *)
  0xab0701ad;       (* arm_ADDS X13 X13 X7 *)
  0xba080208;       (* arm_ADCS X8 X16 X8 *)
  0xba090229;       (* arm_ADCS X9 X17 X9 *)
  0x9a1f016b;       (* arm_ADC X11 X11 XZR *)
  0xa95647f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&352))) *)
  0xa94a53f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  0xeb110210;       (* arm_SUBS X16 X16 X17 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0xba13018c;       (* arm_ADCS X12 X12 X19 *)
  0xba1001ad;       (* arm_ADCS X13 X13 X16 *)
  0xba110108;       (* arm_ADCS X8 X8 X17 *)
  0xba110129;       (* arm_ADCS X9 X9 X17 *)
  0x9a11016b;       (* arm_ADC X11 X11 X17 *)
  0xf940b3f0;       (* arm_LDR X16 SP (Immediate_Offset (word 352)) *)
  0xf940bbf1;       (* arm_LDR X17 SP (Immediate_Offset (word 368)) *)
  0xf94053f3;       (* arm_LDR X19 SP (Immediate_Offset (word 160)) *)
  0xf9405bf4;       (* arm_LDR X20 SP (Immediate_Offset (word 176)) *)
  0xeb110210;       (* arm_SUBS X16 X16 X17 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0xba100108;       (* arm_ADCS X8 X8 X16 *)
  0xba110129;       (* arm_ADCS X9 X9 X17 *)
  0x9a11016b;       (* arm_ADC X11 X11 X17 *)
  0xa956c7f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&360))) *)
  0xa94ad3f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&168))) *)
  0xeb110210;       (* arm_SUBS X16 X16 X17 *)
  0xda902610;       (* arm_CNEG X16 X16 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb130293;       (* arm_SUBS X19 X20 X19 *)
  0xda932673;       (* arm_CNEG X19 X19 Condition_CC *)
  0x9b137e14;       (* arm_MUL X20 X16 X19 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0xca110210;       (* arm_EOR X16 X16 X17 *)
  0xca110293;       (* arm_EOR X19 X20 X17 *)
  0xb100063f;       (* arm_CMN X17 (rvalue (word 1)) *)
  0xba130108;       (* arm_ADCS X8 X8 X19 *)
  0xba100129;       (* arm_ADCS X9 X9 X16 *)
  0x9a11016b;       (* arm_ADC X11 X11 X17 *)
  0xa90233e7;       (* arm_STP X7 X12 SP (Immediate_Offset (iword (&32))) *)
  0xf9001bed;       (* arm_STR X13 SP (Immediate_Offset (word 48)) *)
  0xab0800e7;       (* arm_ADDS X7 X7 X8 *)
  0xba09018c;       (* arm_ADCS X12 X12 X9 *)
  0xba0b01ad;       (* arm_ADCS X13 X13 X11 *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0xba1f0129;       (* arm_ADCS X9 X9 XZR *)
  0xba1f016b;       (* arm_ADCS X11 X11 XZR *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0xb10004df;       (* arm_CMN X6 (rvalue (word 1)) *)
  0xca06014a;       (* arm_EOR X10 X10 X6 *)
  0xca0601ce;       (* arm_EOR X14 X14 X6 *)
  0xca0601ef;       (* arm_EOR X15 X15 X6 *)
  0xca060063;       (* arm_EOR X3 X3 X6 *)
  0xca060084;       (* arm_EOR X4 X4 X6 *)
  0xca0600a5;       (* arm_EOR X5 X5 X6 *)
  0xba0a00e7;       (* arm_ADCS X7 X7 X10 *)
  0xba0e018a;       (* arm_ADCS X10 X12 X14 *)
  0xba0f01ac;       (* arm_ADCS X12 X13 X15 *)
  0xba030103;       (* arm_ADCS X3 X8 X3 *)
  0xba040124;       (* arm_ADCS X4 X9 X4 *)
  0xba050165;       (* arm_ADCS X5 X11 X5 *)
  0xba060208;       (* arm_ADCS X8 X16 X6 *)
  0x9a0603e6;       (* arm_ADC X6 XZR X6 *)
  0x4e183c29;       (* arm_UMOV X9 Q1 1 8 *)
  0x4e183c8b;       (* arm_UMOV X11 Q4 1 8 *)
  0x4e083c6d;       (* arm_UMOV X13 Q3 0 8 *)
  0x4e083cce;       (* arm_UMOV X14 Q6 0 8 *)
  0x4e183c6f;       (* arm_UMOV X15 Q3 1 8 *)
  0x4e183cd0;       (* arm_UMOV X16 Q6 1 8 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0xba0f01cd;       (* arm_ADCS X13 X14 X15 *)
  0x9a1f020e;       (* arm_ADC X14 X16 XZR *)
  0xab09016f;       (* arm_ADDS X15 X11 X9 *)
  0xba0b01b0;       (* arm_ADCS X16 X13 X11 *)
  0xba0d01d1;       (* arm_ADCS X17 X14 X13 *)
  0x9a1f01d3;       (* arm_ADC X19 X14 XZR *)
  0xab090210;       (* arm_ADDS X16 X16 X9 *)
  0xba0b022b;       (* arm_ADCS X11 X17 X11 *)
  0xba0d026d;       (* arm_ADCS X13 X19 X13 *)
  0x9a1f01ce;       (* arm_ADC X14 X14 XZR *)
  0xa957cff1;       (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&376))) *)
  0xa94bd7f4;       (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&184))) *)
  0xeb130231;       (* arm_SUBS X17 X17 X19 *)
  0xda912631;       (* arm_CNEG X17 X17 Condition_CC *)
  0xda9f23f3;       (* arm_CSETM X19 Condition_CC *)
  0xeb1402b4;       (* arm_SUBS X20 X21 X20 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0x9b147e35;       (* arm_MUL X21 X17 X20 *)
  0x9bd47e31;       (* arm_UMULH X17 X17 X20 *)
  0xda932273;       (* arm_CINV X19 X19 Condition_CC *)
  0xca130231;       (* arm_EOR X17 X17 X19 *)
  0xca1302b4;       (* arm_EOR X20 X21 X19 *)
  0xb100067f;       (* arm_CMN X19 (rvalue (word 1)) *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0xba110210;       (* arm_ADCS X16 X16 X17 *)
  0xba13016b;       (* arm_ADCS X11 X11 X19 *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0x9a1301ce;       (* arm_ADC X14 X14 X19 *)
  0xf940bff1;       (* arm_LDR X17 SP (Immediate_Offset (word 376)) *)
  0xf940c7f3;       (* arm_LDR X19 SP (Immediate_Offset (word 392)) *)
  0xf9405ff4;       (* arm_LDR X20 SP (Immediate_Offset (word 184)) *)
  0xf94067f5;       (* arm_LDR X21 SP (Immediate_Offset (word 200)) *)
  0xeb130231;       (* arm_SUBS X17 X17 X19 *)
  0xda912631;       (* arm_CNEG X17 X17 Condition_CC *)
  0xda9f23f3;       (* arm_CSETM X19 Condition_CC *)
  0xeb1402b4;       (* arm_SUBS X20 X21 X20 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0x9b147e35;       (* arm_MUL X21 X17 X20 *)
  0x9bd47e31;       (* arm_UMULH X17 X17 X20 *)
  0xda932273;       (* arm_CINV X19 X19 Condition_CC *)
  0xca130231;       (* arm_EOR X17 X17 X19 *)
  0xca1302b4;       (* arm_EOR X20 X21 X19 *)
  0xb100067f;       (* arm_CMN X19 (rvalue (word 1)) *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0xba11016b;       (* arm_ADCS X11 X11 X17 *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0x9a1301ce;       (* arm_ADC X14 X14 X19 *)
  0xa95847e1;       (* arm_LDP X1 X17 SP (Immediate_Offset (iword (&384))) *)
  0xa94c4fe2;       (* arm_LDP X2 X19 SP (Immediate_Offset (iword (&192))) *)
  0xeb110021;       (* arm_SUBS X1 X1 X17 *)
  0xda812421;       (* arm_CNEG X1 X1 Condition_CC *)
  0xda9f23f1;       (* arm_CSETM X17 Condition_CC *)
  0xeb020262;       (* arm_SUBS X2 X19 X2 *)
  0xda822442;       (* arm_CNEG X2 X2 Condition_CC *)
  0x9b027c33;       (* arm_MUL X19 X1 X2 *)
  0x9bc27c21;       (* arm_UMULH X1 X1 X2 *)
  0xda912222;       (* arm_CINV X2 X17 Condition_CC *)
  0xca020021;       (* arm_EOR X1 X1 X2 *)
  0xca020271;       (* arm_EOR X17 X19 X2 *)
  0xb100045f;       (* arm_CMN X2 (rvalue (word 1)) *)
  0xba11016b;       (* arm_ADCS X11 X11 X17 *)
  0xba0101a1;       (* arm_ADCS X1 X13 X1 *)
  0x9a0201c2;       (* arm_ADC X2 X14 X2 *)
  0xab09016d;       (* arm_ADDS X13 X11 X9 *)
  0xba0f002e;       (* arm_ADCS X14 X1 X15 *)
  0xba100051;       (* arm_ADCS X17 X2 X16 *)
  0xba1f016b;       (* arm_ADCS X11 X11 XZR *)
  0xba1f0021;       (* arm_ADCS X1 X1 XZR *)
  0x9a1f0042;       (* arm_ADC X2 X2 XZR *)
  0xab0900e7;       (* arm_ADDS X7 X7 X9 *)
  0xba0f0149;       (* arm_ADCS X9 X10 X15 *)
  0xba10018a;       (* arm_ADCS X10 X12 X16 *)
  0xba0d0063;       (* arm_ADCS X3 X3 X13 *)
  0xba0e0084;       (* arm_ADCS X4 X4 X14 *)
  0xba1100a5;       (* arm_ADCS X5 X5 X17 *)
  0xba0b0108;       (* arm_ADCS X8 X8 X11 *)
  0xba0100c1;       (* arm_ADCS X1 X6 X1 *)
  0x9a0200c2;       (* arm_ADC X2 X6 X2 *)
  0xa9422fe6;       (* arm_LDP X6 X11 SP (Immediate_Offset (iword (&32))) *)
  0xf9401bec;       (* arm_LDR X12 SP (Immediate_Offset (word 48)) *)
  0xd3607c6d;       (* arm_LSL X13 X3 32 *)
  0xd360fc6e;       (* arm_LSR X14 X3 32 *)
  0xaa0481ce;       (* arm_ORR X14 X14 (Shiftedreg X4 LSL 32) *)
  0xd360fc8f;       (* arm_LSR X15 X4 32 *)
  0xaa0581ef;       (* arm_ORR X15 X15 (Shiftedreg X5 LSL 32) *)
  0xd360fcb0;       (* arm_LSR X16 X5 32 *)
  0xaa088210;       (* arm_ORR X16 X16 (Shiftedreg X8 LSL 32) *)
  0xd360fd11;       (* arm_LSR X17 X8 32 *)
  0xaa018231;       (* arm_ORR X17 X17 (Shiftedreg X1 LSL 32) *)
  0xd360fc33;       (* arm_LSR X19 X1 32 *)
  0xaa028273;       (* arm_ORR X19 X19 (Shiftedreg X2 LSL 32) *)
  0xd360fc54;       (* arm_LSR X20 X2 32 *)
  0xab0300c6;       (* arm_ADDS X6 X6 X3 *)
  0xba04016b;       (* arm_ADCS X11 X11 X4 *)
  0xba05018c;       (* arm_ADCS X12 X12 X5 *)
  0xba0800e7;       (* arm_ADCS X7 X7 X8 *)
  0xba010129;       (* arm_ADCS X9 X9 X1 *)
  0xba02014a;       (* arm_ADCS X10 X10 X2 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0xab0301c3;       (* arm_ADDS X3 X14 X3 *)
  0xba0401e4;       (* arm_ADCS X4 X15 X4 *)
  0xba050205;       (* arm_ADCS X5 X16 X5 *)
  0xba080228;       (* arm_ADCS X8 X17 X8 *)
  0xba010261;       (* arm_ADCS X1 X19 X1 *)
  0xba020282;       (* arm_ADCS X2 X20 X2 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0xba030183;       (* arm_ADCS X3 X12 X3 *)
  0xba0400e4;       (* arm_ADCS X4 X7 X4 *)
  0xba050125;       (* arm_ADCS X5 X9 X5 *)
  0xba080147;       (* arm_ADCS X7 X10 X8 *)
  0xba0102a1;       (* arm_ADCS X1 X21 X1 *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0x9a1f02c8;       (* arm_ADC X8 X22 XZR *)
  0xeb0d00c6;       (* arm_SUBS X6 X6 X13 *)
  0xfa0e0169;       (* arm_SBCS X9 X11 X14 *)
  0xfa0f0063;       (* arm_SBCS X3 X3 X15 *)
  0xfa100084;       (* arm_SBCS X4 X4 X16 *)
  0xfa1100a5;       (* arm_SBCS X5 X5 X17 *)
  0xfa1300e7;       (* arm_SBCS X7 X7 X19 *)
  0xfa140021;       (* arm_SBCS X1 X1 X20 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xd3607c2a;       (* arm_LSL X10 X1 32 *)
  0xd360fc2b;       (* arm_LSR X11 X1 32 *)
  0xaa02816b;       (* arm_ORR X11 X11 (Shiftedreg X2 LSL 32) *)
  0xd360fc4c;       (* arm_LSR X12 X2 32 *)
  0xaa08818c;       (* arm_ORR X12 X12 (Shiftedreg X8 LSL 32) *)
  0xab0a004d;       (* arm_ADDS X13 X2 X10 *)
  0xba0b002e;       (* arm_ADCS X14 X1 X11 *)
  0xba0c0042;       (* arm_ADCS X2 X2 X12 *)
  0x9a1f010f;       (* arm_ADC X15 X8 XZR *)
  0xcb080188;       (* arm_SUB X8 X12 X8 *)
  0xeb0a0021;       (* arm_SUBS X1 X1 X10 *)
  0xfa0b01aa;       (* arm_SBCS X10 X13 X11 *)
  0xfa0801c8;       (* arm_SBCS X8 X14 X8 *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f01eb;       (* arm_SBC X11 X15 XZR *)
  0xb2407fec;       (* arm_MOV X12 (rvalue (word 4294967295)) *)
  0xd280002d;       (* arm_MOV X13 (rvalue (word 1)) *)
  0xeb0c002e;       (* arm_SUBS X14 X1 X12 *)
  0xba0c014c;       (* arm_ADCS X12 X10 X12 *)
  0xba0d010d;       (* arm_ADCS X13 X8 X13 *)
  0xba1f004f;       (* arm_ADCS X15 X2 XZR *)
  0x9a1f0170;       (* arm_ADC X16 X11 XZR *)
  0xab0100c1;       (* arm_ADDS X1 X6 X1 *)
  0xba0a012a;       (* arm_ADCS X10 X9 X10 *)
  0xba080068;       (* arm_ADCS X8 X3 X8 *)
  0xba020082;       (* arm_ADCS X2 X4 X2 *)
  0xba0b00ab;       (* arm_ADCS X11 X5 X11 *)
  0x9a1f00f1;       (* arm_ADC X17 X7 XZR *)
  0xab0e00c6;       (* arm_ADDS X6 X6 X14 *)
  0xba0c0129;       (* arm_ADCS X9 X9 X12 *)
  0xba0d0063;       (* arm_ADCS X3 X3 X13 *)
  0xba0f0084;       (* arm_ADCS X4 X4 X15 *)
  0xba1000a5;       (* arm_ADCS X5 X5 X16 *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a8120c1;       (* arm_CSEL X1 X6 X1 Condition_CS *)
  0x9a8a2126;       (* arm_CSEL X6 X9 X10 Condition_CS *)
  0x9a882063;       (* arm_CSEL X3 X3 X8 Condition_CS *)
  0x9a822082;       (* arm_CSEL X2 X4 X2 Condition_CS *)
  0x9a8b20a4;       (* arm_CSEL X4 X5 X11 Condition_CS *)
  0x9a9120e5;       (* arm_CSEL X5 X7 X17 Condition_CS *)
  0xa9131be1;       (* arm_STP X1 X6 SP (Immediate_Offset (iword (&304))) *)
  0xa9140be3;       (* arm_STP X3 X2 SP (Immediate_Offset (iword (&320))) *)
  0xa91517e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&336))) *)
  0xa94d0be1;       (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&208))) *)
  0xa94e13e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  0xa94f1be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  0xd37ef420;       (* arm_LSL X0 X1 2 *)
  0xa95623e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&352))) *)
  0xeb070000;       (* arm_SUBS X0 X0 X7 *)
  0x93c1f841;       (* arm_EXTR X1 X2 X1 62 *)
  0xfa080021;       (* arm_SBCS X1 X1 X8 *)
  0xa95723e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  0x93c2f862;       (* arm_EXTR X2 X3 X2 62 *)
  0xfa070042;       (* arm_SBCS X2 X2 X7 *)
  0x93c3f883;       (* arm_EXTR X3 X4 X3 62 *)
  0xfa080063;       (* arm_SBCS X3 X3 X8 *)
  0x93c4f8a4;       (* arm_EXTR X4 X5 X4 62 *)
  0xa95823e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&384))) *)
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
  0xa9000760;       (* arm_STP X0 X1 X27 (Immediate_Offset (iword (&0))) *)
  0xa9010f62;       (* arm_STP X2 X3 X27 (Immediate_Offset (iword (&16))) *)
  0xa9021764;       (* arm_STP X4 X5 X27 (Immediate_Offset (iword (&32))) *)
  0xa95007e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&256))) *)
  0xb2407fe6;       (* arm_MOV X6 (rvalue (word 4294967295)) *)
  0xeb0000c6;       (* arm_SUBS X6 X6 X0 *)
  0xb2607fe7;       (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  0xfa0100e7;       (* arm_SBCS X7 X7 X1 *)
  0xa95107e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&272))) *)
  0x92800028;       (* arm_MOVN X8 (word 1) 0 *)
  0xfa000108;       (* arm_SBCS X8 X8 X0 *)
  0x9280000d;       (* arm_MOVN X13 (word 0) 0 *)
  0xfa0101a9;       (* arm_SBCS X9 X13 X1 *)
  0xa95207e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&288))) *)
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
  0xa95327e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&304))) *)
  0xa9542fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&320))) *)
  0xa95537ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&336))) *)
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
  0xa9030760;       (* arm_STP X0 X1 X27 (Immediate_Offset (iword (&48))) *)
  0xa9040f62;       (* arm_STP X2 X3 X27 (Immediate_Offset (iword (&64))) *)
  0xa9051764;       (* arm_STP X4 X5 X27 (Immediate_Offset (iword (&80))) *)
  0xa95953f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&400))) *)
  0xa95a5bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&416))) *)
  0xa95b63f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&432))) *)
  0xa95c6bf9;       (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&448))) *)
  0xa95d73fb;       (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&464))) *)
  0x910783ff;       (* arm_ADD SP SP (rvalue (word 480)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let P384_JDOUBLE_EXEC = ARM_MK_EXEC_RULE p384_jdouble_mc;;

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
 ["x_1",[`X28`; `0`];
  "y_1",[`X28`; `48`];
  "z_1",[`X28`; `96`];
  "x_3",[`X27`; `0`];
  "y_3",[`X27`; `48`];
  "z_3",[`X27`; `96`];
  "z2",[`SP`; `64`];
  "y2",[`SP`; `112`];
  "x2p",[`SP`; `160`];
  "xy2",[`SP`; `208`];
  "y4",[`SP`; `256`];
  "t2",[`SP`; `256`];
  "dx2",[`SP`; `304`];
  "t1",[`SP`; `304`];
  "d",[`SP`; `352`];
  "x4p",[`SP`; `352`]];;

let DESUM_RULE' = cache DESUM_RULE and DECARRY_RULE' = cache DECARRY_RULE;;

(* ------------------------------------------------------------------------- *)
(* Instances of sqr.                                                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_SQR_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_EXEC p384_jdouble_mc 248 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1.
    !n. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x2c94) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X27 s = read X27 t /\
              read X28 s = read X28 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  read(memory :> bytes(word_add (read p3 t) (word n3),
                       8 * 6)) s = (n EXP 2) MOD p_384)
           (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10;
                       X11; X12; X13; X14; X15; X16; X17; X19; X20;
                       X21; X22; X23; X24; X25; X26] ,,
              MAYCHANGE MODIFIABLE_SIMD_REGS ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_SQR_P384_TAC P384_JDOUBLE_EXEC);;

(* ------------------------------------------------------------------------- *)
(* Instances of mul.                                                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MUL_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_EXEC p384_jdouble_mc 416 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x2c94) (word_add (read SP t) (word 32),24) /\
    nonoverlapping (word pc,0x2c94) (word_add (read p3 t) (word n3),48) /\
    nonoverlapping (word_add (read SP t) (word 32),24)
                   (word_add (read p1 t) (word n1),48) /\
    nonoverlapping (word_add (read SP t) (word 32),24)
                   (word_add (read p2 t) (word n2),48) /\
    nonoverlapping (word_add (read SP t) (word 32),24)
                   (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X27 s = read X27 t /\
              read X28 s = read X28 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  read(memory :> bytes(word_add (read p3 t) (word n3),
                       8 * 6)) s = (m * n) MOD p_384)
            (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                        X10; X11; X12; X13; X14; X15; X16; X17; X19;
                        X20; X21; X22] ,,
              MAYCHANGE MODIFIABLE_SIMD_REGS ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE [memory :> bytes(word_add (read SP t) (word 32),24)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_MUL_P384_TAC P384_JDOUBLE_EXEC);;

(* ------------------------------------------------------------------------- *)
(* Instances of sub.                                                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_SUB_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_EXEC
    p384_jdouble_mc 27 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x2c94) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X27 s = read X27 t /\
              read X28 s = read X28 t /\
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  ARM_STEPS_TAC P384_JDOUBLE_EXEC [13] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC (14--27) (14--27) THEN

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
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_EXEC
    p384_jdouble_mc 27 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x2c94) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X27 s = read X27 t /\
              read X28 s = read X28 t /\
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC (1--12) (1--12) THEN
  SUBGOAL_THEN `carry_s12 <=> 2 EXP 384 <= m + n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC P384_JDOUBLE_EXEC [13] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN
  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC (14--27) (14--27) THEN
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
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_EXEC
    p384_jdouble_mc 38 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x2c94) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X27 s = read X27 t /\
              read X28 s = read X28 t /\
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC (1--13) (1--13) THEN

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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC (14--22) (14--22) THEN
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

  ARM_STEPS_TAC P384_JDOUBLE_EXEC [23;24] THEN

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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC (25--38) (25--38) THEN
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
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_EXEC
    p384_jdouble_mc 86 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x2c94) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X27 s = read X27 t /\
              read X28 s = read X28 t /\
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
   [ASM_REWRITE_TAC[]; ARM_SIM_TAC P384_JDOUBLE_EXEC (1--86)] THEN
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC (1--13) (1--13) THEN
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC (14--62) (14--62) THEN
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC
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
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_EXEC
    p384_jdouble_mc 44 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x2c94) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X27 s = read X27 t /\
              read X28 s = read X28 t /\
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
   [ASM_REWRITE_TAC[]; ARM_SIM_TAC P384_JDOUBLE_EXEC (1--44)] THEN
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC [6;8;11;13;16;18;20] (1--20) THEN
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC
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
  ARM_MACRO_SIM_ABBREV_TAC P384_JDOUBLE_EXEC
    p384_jdouble_mc 74 lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x2c94) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X27 s = read X27 t /\
              read X28 s = read X28 t /\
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
   [ASM_REWRITE_TAC[]; ARM_SIM_TAC P384_JDOUBLE_EXEC (1--74)] THEN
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC (1--13) (1--13) THEN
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC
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

  ARM_ACCSTEPS_TAC P384_JDOUBLE_EXEC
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

let weaklemma = prove
 (`(&x == e) (mod &p_384)
   ==> (!y. (&x * y) rem &p_384 = (e * y) rem &p_384) /\
       (!y. (y * &x) rem &p_384 = (y * e) rem &p_384)`,
  REWRITE_TAC[GSYM INT_REM_EQ] THEN DISCH_TAC THEN
  CONJ_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN
  ASM_REWRITE_TAC[]);;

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

let represents_plain_p384 = new_definition
 `represents_plain_p384 P (x,y,z) <=>
        x < p_384 /\ y < p_384 /\ z < p_384 /\
        weierstrass_of_jacobian (integer_mod_ring p_384)
         (tripled (modular_decode (384,p_384)) (x,y,z)) = P`;;

let P384_JDOUBLE_CORRECT = time prove
 (`!p3 p1 t1 pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,400))
            [(word pc,0x2c94); (p1,144); (p3,144)] /\
        nonoverlapping (p3,144) (word pc,0x2c94)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
                  read PC s = word(pc + 0x18) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1] s /\
                  bignum_triple_from_memory (p1,6) s = t1)
             (\s. read PC s = word (pc + 0x2c78) /\
                  !P. represents_plain_p384 P t1
                      ==> represents_plain_p384 (group_mul p384_group P P)
                            (bignum_triple_from_memory(p3,6) s))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20;
                      X21; X22; X23; X24; X25; X26; X27; X28] ,,
           MAYCHANGE MODIFIABLE_SIMD_REGS ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(stackpointer,400)])`,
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
  LOCAL_SQR_P384_TAC 0 ["y2";"y_1"] THEN
  LOCAL_WEAKADD_P384_TAC 0 ["t1";"x_1";"z2"] THEN
  LOCAL_SUB_P384_TAC 0 ["t2";"x_1";"z2"] THEN
  LOCAL_MUL_P384_TAC 0 ["x2p";"t1";"t2"] THEN
  LOCAL_ADD_P384_TAC 0 ["t1";"y_1";"z_1"] THEN
  LOCAL_SQR_P384_TAC 0 ["x4p";"x2p"] THEN
  LOCAL_MUL_P384_TAC 0 ["xy2";"x_1";"y2"] THEN
  LOCAL_SQR_P384_TAC 0 ["t2";"t1"] THEN
  LOCAL_CMSUBC9_P384_TAC 0 ["d";"xy2";"x4p"] THEN
  LOCAL_SUB_P384_TAC 0 ["t1";"t2";"z2"] THEN
  LOCAL_SQR_P384_TAC 0 ["y4";"y2"] THEN
  LOCAL_SUB_P384_TAC 0 ["z_3";"t1";"y2"] THEN
  LOCAL_MUL_P384_TAC 0 ["dx2";"d";"x2p"] THEN
  LOCAL_CMSUB41_P384_TAC 0 ["x_3";"xy2";"d"] THEN
  LOCAL_CMSUB38_P384_TAC 0 ["y_3";"dx2";"y4"] THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s18" THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  X_GEN_TAC `P:(int#int)option` THEN
  REWRITE_TAC[represents_plain_p384; tripled] THEN
  REWRITE_TAC[modular_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if can (term_match [] `(&x:int == e) (mod &p_384)`) (concl th)
    then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP weaklemma th])
    else NO_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_SUB_REM; GSYM INT_ADD_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_MUL_REM]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; INT_REM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_double THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_double_unexceptional; nistp384;
                  INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let P384_JDOUBLE_SUBROUTINE_CORRECT = time prove
 (`!p3 p1 t1 pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 480),480))
            [(word pc,0x2c94); (p1,144); (p3,144)] /\
        nonoverlapping (p3,144) (word pc,0x2c94)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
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
                      memory :> bytes(word_sub stackpointer (word 480),480)])`,
  ARM_ADD_RETURN_STACK_TAC P384_JDOUBLE_EXEC
   P384_JDOUBLE_CORRECT
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28]` 480);;


(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "p384_jdouble" subroutine_signatures)
    P384_JDOUBLE_CORRECT
    P384_JDOUBLE_EXEC;;

let P384_JDOUBLE_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,400))
           [word pc,11412; p1,144; p3,144] /\
           nonoverlapping (p3,144) (word pc,11412)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
                    read PC s = word (pc + 24) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 11384) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p3 pc stackpointer /\
                         memaccess_inbounds e2
                         [p1,144; p3,144; stackpointer,400]
                         [p3,144; stackpointer,400]))
               (MAYCHANGE
                [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                 X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25;
                 X26; X27; X28] ,,
                MAYCHANGE MODIFIABLE_SIMD_REGS ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE
                [memory :> bytes (p3,144);
                 memory :> bytes (stackpointer,400)])`,
  ASSERT_CONCL_TAC full_spec THEN
  REWRITE_TAC[MODIFIABLE_SIMD_REGS;SOME_FLAGS] THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars P384_JDOUBLE_EXEC);;

let P384_JDOUBLE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 480),480))
              [(word pc,0x2c94); (p1,144); (p3,144)] /\
          nonoverlapping (p3,144) (word pc,0x2c94)
          ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) p384_jdouble_mc /\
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
                            (word_sub stackpointer (word 480)) returnaddress /\
                         memaccess_inbounds e2
                         [p1,144; p3,144;
                          word_sub stackpointer (word 480),480]
                         [p3,144;
                          word_sub stackpointer (word 480),480]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,144);
                  memory :> bytes(word_sub stackpointer (word 480),480)])`,
  REWRITE_TAC[fst P384_JDOUBLE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_JDOUBLE_EXEC
   P384_JDOUBLE_SAFE
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28]` 480 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;