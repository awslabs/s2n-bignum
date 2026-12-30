(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Multiplication modulo p_384, the field characteristic for the NIST P-384  *)
(* curve, using one level of Karatsuba with ADK for the 3x3 blocks, NEON     *)
(* for the diagonal products, and a direct (non-Montgomery) Solinas-style    *)
(* reduction.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/neon_helper.ml";;

(**** print_literal_from_elf "arm/p384/bignum_mul_p384.o";;
 ****)

let bignum_mul_p384_mc = define_assert_from_elf "bignum_mul_p384_mc" "arm/p384/bignum_mul_p384.o"
[
  0xa9bc53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &64))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa9401023;       (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411825;       (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  0xa9422027;       (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&32))) *)
  0xa9402849;       (* arm_LDP X9 X10 X2 (Immediate_Offset (iword (&0))) *)
  0xa941304b;       (* arm_LDP X11 X12 X2 (Immediate_Offset (iword (&16))) *)
  0xa942384d;       (* arm_LDP X13 X14 X2 (Immediate_Offset (iword (&32))) *)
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
  0x3dc00020;       (* arm_LDR Q0 X1 (Immediate_Offset (word 0)) *)
  0x9bc87c8e;       (* arm_UMULH X14 X4 X8 *)
  0x3dc00041;       (* arm_LDR Q1 X2 (Immediate_Offset (word 0)) *)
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
  0x3dc00421;       (* arm_LDR Q1 X1 (Immediate_Offset (word 16)) *)
  0xda912231;       (* arm_CINV X17 X17 Condition_CC *)
  0x3dc00443;       (* arm_LDR Q3 X2 (Immediate_Offset (word 16)) *)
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
  0x3dc00823;       (* arm_LDR Q3 X1 (Immediate_Offset (word 32)) *)
  0xba1001ef;       (* arm_ADCS X15 X15 X16 *)
  0x3dc00845;       (* arm_LDR Q5 X2 (Immediate_Offset (word 32)) *)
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
  0xa9404430;       (* arm_LDP X16 X17 X1 (Immediate_Offset (iword (&0))) *)
  0xa9405053;       (* arm_LDP X19 X20 X2 (Immediate_Offset (iword (&0))) *)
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
  0xf9400030;       (* arm_LDR X16 X1 (Immediate_Offset (word 0)) *)
  0xf9400831;       (* arm_LDR X17 X1 (Immediate_Offset (word 16)) *)
  0xf9400053;       (* arm_LDR X19 X2 (Immediate_Offset (word 0)) *)
  0xf9400854;       (* arm_LDR X20 X2 (Immediate_Offset (word 16)) *)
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
  0xa940c430;       (* arm_LDP X16 X17 X1 (Immediate_Offset (iword (&8))) *)
  0xa940d053;       (* arm_LDP X19 X20 X2 (Immediate_Offset (iword (&8))) *)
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
  0xa941cc31;       (* arm_LDP X17 X19 X1 (Immediate_Offset (iword (&24))) *)
  0xa941d454;       (* arm_LDP X20 X21 X2 (Immediate_Offset (iword (&24))) *)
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
  0xf9400c31;       (* arm_LDR X17 X1 (Immediate_Offset (word 24)) *)
  0xf9401433;       (* arm_LDR X19 X1 (Immediate_Offset (word 40)) *)
  0xf9400c54;       (* arm_LDR X20 X2 (Immediate_Offset (word 24)) *)
  0xf9401455;       (* arm_LDR X21 X2 (Immediate_Offset (word 40)) *)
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
  0xa9424421;       (* arm_LDP X1 X17 X1 (Immediate_Offset (iword (&32))) *)
  0xa9424c42;       (* arm_LDP X2 X19 X2 (Immediate_Offset (iword (&32))) *)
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
  0xa9001801;       (* arm_STP X1 X6 X0 (Immediate_Offset (iword (&0))) *)
  0xa9010803;       (* arm_STP X3 X2 X0 (Immediate_Offset (iword (&16))) *)
  0xa9021404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8c453f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&64))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_MUL_P384_EXEC = ARM_MK_EXEC_RULE bignum_mul_p384_mc;;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the reduction, as in bignum_mul_p384_alt. Since p_384 =        *)
(* 2^384 - c where c = 2^128 + 2^96 - 2^32 + 1, a term 2^384 * h is          *)
(* congruent to c * h. The code forms the 2^32 * h part of c * h using lsl,  *)
(* lsr and orr, both for the 6-word h and for the 3-word part g of the first *)
(* fold above 2^384, and since g's top word g2 is <= 1 it subtracts g2       *)
(* directly from its top shifted word. The lsr/orr pairs are first turned    *)
(* into the extr form, word_subword of word_join, used by those lemmas. The  *)
(* last lemma justifies ignoring the top carries out of the folds.           *)
(* ------------------------------------------------------------------------- *)

let p_384 = new_definition `p_384 = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319`;;

let p384_orr_lemma = prove
 (`!h0 h1:int64.
        word_or (word_ushr h0 32) (word_shl h1 32) =
        word_subword ((word_join:int64->int64->int128) h1 h0) (32,64)`,
  CONV_TAC WORD_BLAST);;

let p384_shl32_lemma = prove
 (`!x. (2 EXP 32 * x) MOD 2 EXP 64 = 2 EXP 32 * x MOD 2 EXP 32`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`] THEN
  REWRITE_TAC[MOD_MULT2]);;

let p384_shift6_lemma = prove
 (`!h0 h1 h2 h3 h4 h5:int64.
      &(val(word_shl h0 32)) +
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
      &2 pow 384 * &(val(word_ushr h5 32)):real =
      &2 pow 32 * &(bignum_of_wordlist [h0;h1;h2;h3;h4;h5])`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; VAL_WORD_SHL; VAL_WORD_USHR;
           DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p384_shl32_lemma] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [t; `4294967296`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(h0:int64)`; `val(h1:int64)`; `val(h2:int64)`;
    `val(h3:int64)`; `val(h4:int64)`; `val(h5:int64)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let p384_shift3_lemma = prove
 (`!g0 g1 g2:int64.
      val g2 < 2 EXP 32
      ==> &(val(word_shl g0 32)) +
          &2 pow 64 *
          &(val(word_subword ((word_join:int64->int64->int128) g1 g0) (32,64)
                :int64)) +
          &2 pow 128 *
          &(val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
                :int64)):real =
          &2 pow 32 * &(bignum_of_wordlist [g0;g1;g2])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; VAL_WORD_SHL; VAL_WORD_USHR;
           DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p384_shl32_lemma] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [t; `4294967296`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(g0:int64)`; `val(g1:int64)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let p384_sub_lemma = prove
 (`!g1 g2:int64.
      val g2 <= 1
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
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
     `n <= 1 ==> n = 0 \/ n = 1`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[VAL_WORD_SUB_CASES; REAL_OF_NUM_SUB]]);;

let p384_wrap_lemma = prove
 (`!k x y b c.
        &0 <= x /\ x < &2 pow k /\ &0 <= y /\ y < &2 pow k /\
        x = y + &2 pow k * (&(bitval b) - &(bitval c))
        ==> x = y`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the ADK 3x3 products, as in bignum_mul_6_12, which halve the   *)
(* number of case splits: the first gives the cinv-adjusted csetm mask of    *)
(* each cross term, the second the signed product of the cneg magnitudes.    *)
(* ------------------------------------------------------------------------- *)

let p384_adk_lemma1 = prove
 (`!(x0:num) x1 (y0:num) y1.
       (if y0 <= y1
        then if x1 <= x0 then word 0 else word 18446744073709551615
        else word_not
         (if x1 <= x0 then word 0 else word 18446744073709551615)):int64 =
   word_neg(word(bitval(y0 <= y1 <=> x0 < x1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]) THEN
  CONV_TAC WORD_REDUCE_CONV);;

let p384_adk_lemma2 = prove
 (`!(x0:int64) (x1:int64) (y0:int64) (y1:int64).
        &(val(if val x1 <= val x0 then word_sub x0 x1
              else word_neg (word_sub x0 x1))) *
        &(val(if val y0 <= val y1 then word_sub y1 y0
              else word_neg (word_sub y1 y0))):real =
        --(&1) pow bitval(val y0 <= val y1 <=> val x0 < val x1) *
        (&(val x0) - &(val x1)) * (&(val y1) - &(val y0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE; WORD_NEG_SUB] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (ARITH_RULE
   `~(m:num <= n) ==> n <= m /\ ~(m <= n)`))) THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_CASES; GSYM REAL_OF_NUM_SUB] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics shared by the partial products.                                   *)
(*                                                                           *)
(* P384_JOIN128_TAC lo hi uses the digitized assumptions read(bytes64 a) s = *)
(* lo and read(bytes64 (a + 8)) s = hi to add read(bytes128 a) s =           *)
(* word_join hi lo, for the NEON loads of the inputs, taking the address a   *)
(* from the first assumption so as to be independent of its form.            *)
(*                                                                           *)
(* P384_ADK_TAC proves &x = &y for an accumulated 3x3 ADK product x and the  *)
(* corresponding polynomial y in the input words, both in [0,2^384), by      *)
(* showing that x - y is an integer multiple of 2^384, as ADK_36_TAC does in *)
(* bignum_mul_6_12.                                                          *)
(*                                                                           *)
(* P384_STASH_TAC conjoins the current accumulated facts into a single       *)
(* assumption, hiding them from later uses of ACCUMULATOR_POP_ASSUM_LIST,    *)
(* and P384_UNSTASH_TAC splits all such stashed conjunctions again.          *)
(* ------------------------------------------------------------------------- *)

let P384_JOIN128_TAC lo hi =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if not(is_eq c) || rand c <> lo then failwith "P384_JOIN128_TAC" else
    let r = lhand c in
    let comp = rand(rator r) and s = rand r in
    let b64 = rand comp in
    if fst(dest_const(rator b64)) <> "bytes64"
    then failwith "P384_JOIN128_TAC" else
    let a = rand b64 in
    BYTES128_EQ_JOIN64_TAC
     (vsubst [a,`a:int64`; s,`s:armstate`]
             `read (memory :> bytes128 a) s`) hi lo);;

let P384_ADK_TAC =
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[p384_adk_lemma1; p384_adk_lemma2] THEN
  REWRITE_TAC[WORD_XOR_MASK] THEN
  REPEAT(COND_CASES_TAC THEN
         ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT]) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
  FIRST_ASSUM(MP_TAC o end_itlist CONJ o filter (is_ratconst o rand o concl) o
              DECARRY_RULE o CONJUNCTS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let P384_STASH_TAC =
  ACCUMULATOR_POP_ASSUM_LIST(fun ths -> ASSUME_TAC(end_itlist CONJ ths));;

let P384_UNSTASH_TAC =
  let p1 = can (term_match [] `&2 pow 64 * c + h:real = x`)
  and p2 = can (term_match [] `--(&2 pow 64) * c + h:real = x`) in
  REPEAT(FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_conj c && (p1(lhand c) || p2(lhand c))
    then STRIP_ASSUME_TAC th else failwith "P384_UNSTASH_TAC"));;

(* ------------------------------------------------------------------------- *)
(* The main proof, usable for inlined instances by passing a different EXEC  *)
(* theorem, provided the inlined code has the same instruction sequence.     *)
(* The goal is the "ensures" with its precondition including the inputs as   *)
(* bignum_from_memory (x,6) s = m and bignum_from_memory (y,6) s = n, or in  *)
(* the read(memory :> bytes(.,8 * 6)) form, in that order and with the names *)
(* m and n required, and the postcondition giving the output as              *)
(* (m * n) MOD p_384. Everything is in terms of step numbers, 416 in all.    *)
(* The product phase saves three words to the stack and reloads them (steps  *)
(* 220-221 and 329-330), so the goal also needs alignment of the stack       *)
(* pointer and nonoverlapping of that area with the inputs and code.         *)
(* The frame may use MODIFIABLE_SIMD_REGS for the NEON registers.            *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MUL_P384_TAC execth =
  REWRITE_TAC[MODIFIABLE_SIMD_REGS] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN
  P384_JOIN128_TAC `x_0:int64` `x_1:int64` THEN
  P384_JOIN128_TAC `x_2:int64` `x_3:int64` THEN
  P384_JOIN128_TAC `x_4:int64` `x_5:int64` THEN
  P384_JOIN128_TAC `y_0:int64` `y_1:int64` THEN
  P384_JOIN128_TAC `y_2:int64` `y_3:int64` THEN
  P384_JOIN128_TAC `y_4:int64` `y_5:int64` THEN

  (*** The sign-magnitude differences xh - xl and yl - yh ***)

  ARM_ACCSTEPS_TAC execth
   [7;8;9;14;15;16;17;18;19;24;25;26] (1--27) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
  MAP_EVERY ABBREV_TAC
  [`sgn <=> ~(carry_s9 <=> carry_s19)`;
   `xd = bignum_of_wordlist[sum_s14;sum_s15;sum_s16]`;
   `yd = bignum_of_wordlist[sum_s24;sum_s25;sum_s26]`] THEN
  SUBGOAL_THEN
   `(&(bignum_of_wordlist[x_3;x_4;x_5]) -
     &(bignum_of_wordlist[x_0;x_1;x_2])) *
    (&(bignum_of_wordlist[y_0;y_1;y_2]) -
     &(bignum_of_wordlist[y_3;y_4;y_5])):real =
    --(&1) pow bitval sgn * &xd * &yd`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(--(&1) pow bitval carry_s9 * &xd) *
      (--(&1) pow bitval carry_s19 * &yd):real` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "sgn" THEN REWRITE_TAC[BITVAL_NOT; BITVAL_IFF] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[bitval] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `(carry_s9 <=>
       bignum_of_wordlist[x_3;x_4;x_5] < bignum_of_wordlist[x_0;x_1;x_2]) /\
      (carry_s19 <=>
       bignum_of_wordlist[y_0;y_1;y_2] < bignum_of_wordlist[y_3;y_4;y_5])`
     (CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL
     [CONJ_TAC THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `192` THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      REWRITE_TAC[REAL_BITVAL_NOT; REAL_VAL_WORD_MASK; DIMINDEX_64] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    BINOP_TAC THEN REWRITE_TAC[bitval] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    REWRITE_TAC[REAL_ARITH `x - y:real = --(&1) pow 1 * z <=> y - x = z`] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`192`; `&0:real`] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC(REAL_ARITH
        `y:real <= x /\ (&0 <= x /\ x < e) /\ (&0 <= y /\ y < e)
         ==> &0 <= x - y /\ x - y < e`) THEN
       ASM_SIMP_TAC[REAL_OF_NUM_CLAUSES; LT_IMP_LE;
                    ARITH_RULE `~(a:num < b) ==> b <= a`] THEN
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       CONJ_TAC THEN BOUNDER_TAC[];
       ALL_TAC] THEN
     MAP_EVERY EXPAND_TAC ["xd"; "yd"] THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]]) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    ASM_REWRITE_TAC[WORD_XOR_MASK] THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; BITVAL_CLAUSES; DIMINDEX_64] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The ADK block M = xd * yd, all scalar, with the NEON instructions  ***)
  (*** for the diagonal products x_i * y_i interleaved but not analyzed. ***)

  ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 execth [] []
   [28;29;30;37;39;41;43;45;47;49;51;53;55;57;69;81;83;85;87;89;
    101;113;115;117;119;131;143;145;147]
   (28--148) [] THEN
  SUBGOAL_THEN
   `&xd * &yd:real =
    &(bignum_of_wordlist[mullo_s28; sum_s81; sum_s113;
                         sum_s143; sum_s145; sum_s147])`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xd"; "yd"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_ADK_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The ADK block L = xl * yl, with x_0 * y_0, x_1 * y_1 and x_2 * y_2 ***)
  (*** from NEON, simplified when they are moved to scalar registers.     ***)

  ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 execth
   [149;151;152;153;154;155] [WORD_MUL64_LO; WORD_MUL64_HI]
   [151;153;155;156;157;158;159;160;161;162;163;164;165;166;
    174;180;181;182;183;184;194;200;201;202;203;211;217;218;219]
   (149--219) [] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s151; sum_s180; sum_s200; sum_s217; sum_s218; sum_s219] =
    bignum_of_wordlist [x_0;x_1;x_2] * bignum_of_wordlist [y_0;y_1;y_2]`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_ADK_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The spill of the low half of L, then T = L + L_hi and the signed ***)
  (*** sum U = T + (-1)^sgn * M as 8 words. The carry out of the top     ***)
  (*** word of U is the same as the carry into it, in either sign case.  ***)

  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [WORD_XOR_MASKS]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_ACCSTEPS_TAC execth
   [222;223;224;225;226;227;236;237;238;239;240;241;242;243] (220--243) THEN
  SUBGOAL_THEN `carry_s243 <=> carry_s242` SUBST_ALL_TAC THENL
   [ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o filter (fun th ->
      let c = concl th in
      can (find_term ((=) `sum_s242:int64`)) c ||
      can (find_term ((=) `sum_s243:int64`)) c)) THEN
    MP_TAC(SPEC `sum_s242:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `sum_s243:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `carry_s227:bool` BITVAL_BOUND) THEN
    MP_TAC(SPEC `carry_s241:bool` BITVAL_BOUND) THEN
    REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL; REAL_VAL_WORD_MASK;
                DIMINDEX_64; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOOL_CASES_TAC `sgn:bool` THEN BOOL_CASES_TAC `carry_s242:bool` THEN
    BOOL_CASES_TAC `carry_s243:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC;
    P384_STASH_TAC] THEN

  (*** The ADK block H = xh * yh, with x_3 * y_3, x_4 * y_4 and x_5 * y_5 ***)
  (*** again from NEON.                                                  ***)

  ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 execth
   [244;245;246;247;248;249] [WORD_MUL64_LO; WORD_MUL64_HI]
   [245;247;249;250;251;252;253;254;255;256;257;258;259;260;
    268;274;275;276;277;278;288;294;295;296;297;305;311;312;313]
   (244--313) [] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s245; sum_s274; sum_s294; sum_s311; sum_s312; sum_s313] =
    bignum_of_wordlist [x_3;x_4;x_5] * bignum_of_wordlist [y_3;y_4;y_5]`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_ADK_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The addition of H * (1 + 2^192) to give the top 9 words, the      ***)
  (*** reload of the low ones, and the 12-word product.                  ***)

  ARM_ACCSTEPS_TAC execth (314--328) (314--330) THEN
  P384_UNSTASH_TAC THEN
  SUBGOAL_THEN
   `&m * &n:real =
    &(bignum_of_wordlist
       [mullo_s151; sum_s180; sum_s200; sum_s217; sum_s218; sum_s219]) +
    &2 pow 192 *
    (&(bignum_of_wordlist
        [mullo_s151; sum_s180; sum_s200; sum_s217; sum_s218; sum_s219]) +
     &(bignum_of_wordlist
        [mullo_s245; sum_s274; sum_s294; sum_s311; sum_s312; sum_s313]) +
     --(&1) pow bitval sgn *
     &(bignum_of_wordlist
        [mullo_s28; sum_s81; sum_s113; sum_s143; sum_s145; sum_s147])) +
    &2 pow 384 *
    &(bignum_of_wordlist
       [mullo_s245; sum_s274; sum_s294; sum_s311; sum_s312; sum_s313])`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (can (term_match [`xd:num`; `yd:num`] `&xd * &yd:real = x`) o concl)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (can (term_match [] `(&a - &b) * (&c - &d):real = x`) o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `m * n =
    bignum_of_wordlist
     [mullo_s151; sum_s180; sum_s200; sum_s320; sum_s321; sum_s322;
      sum_s323; sum_s324; sum_s325; sum_s326; sum_s327; sum_s328]`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`768`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS];
      MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check
     (can (term_match [`m:num`; `n:num`] `&m * &n:real = x`) o concl)) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL; WORD_XOR_MASK] THEN
    BOOL_CASES_TAC `sgn:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;
    DISCARD_MATCHING_ASSUMPTIONS
     [`bignum_of_wordlist a = b`; `&(bignum_of_wordlist a):real = b`;
      `&a * &b:real = x`; `(&a - &b) * (&c - &d):real = x`;
      `a = n:num`]] THEN

  (*** The first fold r1 = l + c * h, with s = 2^32 * h in the shifts. ***)
  (*** The top carries are in effect discarded, which is justified by  ***)
  (*** both sides being < 2^576.                                       ***)

  ARM_ACCSTEPS_TAC execth
   ((343--348) @ (350--355) @ (357--373)) (331--373) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; p384_orr_lemma]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s365; sum_s366; sum_s367; sum_s368; sum_s369; sum_s370;
        sum_s371; sum_s372; sum_s373]):real =
    &(bignum_of_wordlist
       [mullo_s151; sum_s180; sum_s200; sum_s320; sum_s321; sum_s322]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist
       [sum_s323; sum_s324; sum_s325; sum_s326; sum_s327; sum_s328])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`576`; `carry_s373:bool`; `carry_s364:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL [`sum_s323:int64`; `sum_s324:int64`; `sum_s325:int64`;
                    `sum_s326:int64`; `sum_s327:int64`; `sum_s328:int64`]
             p384_shift6_lemma) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The part g = r1 DIV 2^384 has a top word g2 <= 1 ***)

  SUBGOAL_THEN `val(sum_s373:int64) <= 1` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; GSYM REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c`) o
      concl)) THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`mullo_s151:int64`; `sum_s180:int64`; `sum_s200:int64`;
      `sum_s320:int64`; `sum_s321:int64`; `sum_s322:int64`;
      `sum_s323:int64`; `sum_s324:int64`; `sum_s325:int64`;
      `sum_s326:int64`; `sum_s327:int64`; `sum_s328:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The product c * g, again ignoring the top carries ***)

  ARM_ACCSTEPS_TAC execth
   [379;380;381;382;384;385;386;387;388] (374--388) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; p384_orr_lemma]) THEN
  FIRST_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_sub_lemma th])) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s384; sum_s385; sum_s386; sum_s387; sum_s388]):real =
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist [sum_s371; sum_s372; sum_s373])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`320`; `carry_s388:bool`; `carry_s382:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      UNDISCH_TAC `val(sum_s373:int64) <= 1` THEN
      MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
       [`sum_s371:int64`; `sum_s372:int64`] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC;
      MP_TAC(SPECL [`sum_s371:int64`; `sum_s372:int64`; `sum_s373:int64`]
             p384_shift3_lemma) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `val(sum_s373:int64) <= 1` THEN ARITH_TAC; ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Hence t = r + c * g == n^2 (mod p_384) and t < 2 * p_384 ***)

  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s365; sum_s366; sum_s367; sum_s368; sum_s369; sum_s370] +
        bignum_of_wordlist
         [sum_s384; sum_s385; sum_s386; sum_s387; sum_s388]` THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s151; sum_s180; sum_s200; sum_s320; sum_s321; sum_s322;
      sum_s323; sum_s324; sum_s325; sum_s326; sum_s327; sum_s328] =
    (bignum_of_wordlist
      [sum_s323; sum_s324; sum_s325; sum_s326; sum_s327; sum_s328] +
     bignum_of_wordlist [sum_s371; sum_s372; sum_s373]) * p_384 + t /\
    t < 2 * p_384`
  (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    ASSUM_LIST(fun ths -> MAP_EVERY MP_TAC (filter (can
     (term_match [] `&(bignum_of_wordlist l):real = a`) o concl) ths)) THEN
    UNDISCH_TAC `val(sum_s373:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`sum_s365:int64`; `sum_s366:int64`; `sum_s367:int64`; `sum_s368:int64`;
      `sum_s369:int64`; `sum_s370:int64`; `sum_s371:int64`;
      `sum_s372:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD]] THEN

  (*** The final correction: t and u = t + c = t - p_384 + 2^384 are  ***)
  (*** both formed, the latter via c * g + c (with no carry out), and ***)
  (*** the carry out of u, i.e. t >= p_384, selects the result.       ***)

  ARM_ACCSTEPS_TAC execth (391--407) (389--416) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; REAL_BITVAL_NOT]) THEN
  SUBGOAL_THEN `~carry_s395` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a * b`) o concl)) THEN
    UNDISCH_TAC `val(sum_s373:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`sum_s371:int64`; `sum_s372:int64`] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOOL_CASES_TAC `carry_s395:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `carry_s407 <=> ~(t < p_384)` SUBST_ALL_TAC THENL
   [REWRITE_TAC[NOT_LT] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    SUBGOAL_THEN
     `&2 pow 384 * (&1 - &(bitval carry_s407)) + &t - &p_384:real =
      &(bignum_of_wordlist
         [sum_s402; sum_s403; sum_s404; sum_s405; sum_s406; sum_s407])`
    SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[ASSUME `~carry_s395`; BITVAL_CLAUSES] THEN REAL_ARITH_TAC;
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      CONJ_TAC THEN BOUNDER_TAC[]];
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`384`; `if t < p_384 then &t:real else &t - &p_384`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_CASES] THEN
    GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN
    SIMP_TAC[REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
  REWRITE_TAC[COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;


(* ------------------------------------------------------------------------- *)
(* Correctness proof.                                                        *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MUL_P384_CORRECT = time prove
 (`!z x y m n pc stackpointer.
        aligned 16 stackpointer /\
        nonoverlapping (word pc,0x694) (z,8 * 6) /\
        ALL (nonoverlapping (word_add stackpointer (word 32),24))
            [(word pc,0x694); (x,8 * 6); (y,8 * 6)]
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_mul_p384_mc /\
                  read PC s = word(pc + 0x8) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = m /\
                  bignum_from_memory (y,6) s = n)
             (\s. read PC s = word (pc + 0x688) /\
                  bignum_from_memory (z,6) s = (m * n) MOD p_384)
             (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15; X16; X17; X19; X20; X21; X22] ,,
              MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7;
                         Q16; Q17; Q18; Q19] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(word_add stackpointer (word 32),
                                         24)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `m:num`; `n:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_MUL_P384_TAC BIGNUM_MUL_P384_EXEC);;

let BIGNUM_MUL_P384_SUBROUTINE_CORRECT = time prove
 (`!z x y m n pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x694) (z,8 * 6) /\
      ALL (nonoverlapping (word_sub stackpointer (word 64),64))
          [(word pc,0x694); (x,8 * 6); (y,8 * 6); (z,8 * 6)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_mul_p384_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x; y] s /\
                bignum_from_memory (x,6) s = m /\
                bignum_from_memory (y,6) s = n)
           (\s. read PC s = returnaddress /\
                bignum_from_memory (z,6) s = (m * n) MOD p_384)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,8 * 6);
                       memory :> bytes(word_sub stackpointer (word 64),64)])`,
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(2,2)
   BIGNUM_MUL_P384_EXEC BIGNUM_MUL_P384_CORRECT
   `[X19;X20;X21;X22]` 64);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_mul_p384" subroutine_signatures)
    BIGNUM_MUL_P384_CORRECT
    BIGNUM_MUL_P384_EXEC;;

let BIGNUM_MUL_P384_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,1684) (z,8 * 6) /\
           ALL (nonoverlapping (word_add stackpointer (word 32),24))
           [word pc,1684; x,8 * 6; y,8 * 6]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mul_p384_mc /\
                    read PC s = word (pc + 8) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 1672) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc stackpointer /\
                         memaccess_inbounds e2
                         [x,48; y,48; z,48;
                          word_add stackpointer (word 32),24]
                         [z,48; word_add stackpointer (word 32),24]))
               (MAYCHANGE
                [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22] ,,
                MAYCHANGE
                [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19] ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6);
                 memory :> bytes (word_add stackpointer (word 32),24)] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events])`,
  (* ASSERT_CONCL_TAC full_spec THEN <- f_events takes stackpointer, not *)
  (* the address word_add stackpointer (word 32) of the spilled words.  *)
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MUL_P384_EXEC);;

let BIGNUM_MUL_P384_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,1684) (z,8 * 6) /\
           ALL (nonoverlapping (word_sub stackpointer (word 64),64))
           [word pc,1684; x,8 * 6; y,8 * 6; z,8 * 6]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mul_p384_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x y z pc (word_sub stackpointer (word 64))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,48; y,48; z,48;
                          word_sub stackpointer (word 64),64]
                         [z,48; word_sub stackpointer (word 64),64]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6);
                 memory :> bytes (word_sub stackpointer (word 64),64)])`,
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(2,2)
   BIGNUM_MUL_P384_EXEC BIGNUM_MUL_P384_SAFE
   `[X19;X20;X21;X22]` 64 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
