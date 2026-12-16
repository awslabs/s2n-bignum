(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Squaring modulo p_384, the field characteristic for the NIST P-384 curve, *)
(* using one level of Karatsuba, NEON for the diagonal squares, and a direct *)
(* (non-Montgomery) Solinas-style reduction.                                 *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/neon_helper.ml";;

(**** print_literal_from_elf "arm/p384/bignum_sqr_p384.o";;
 ****)

let bignum_sqr_p384_mc = define_assert_from_elf "bignum_sqr_p384_mc" "arm/p384/bignum_sqr_p384.o"
[
  0xa9bc53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &64))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9036bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa9401023;       (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  0x6f00e5e0;       (* arm_MOVI Q0 (word 4294967295) *)
  0xa9411825;       (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  0xa9422027;       (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&32))) *)
  0xeb060069;       (* arm_SUBS X9 X3 X6 *)
  0x3dc00021;       (* arm_LDR Q1 X1 (Immediate_Offset (word 0)) *)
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
  0x3dc00421;       (* arm_LDR Q1 X1 (Immediate_Offset (word 16)) *)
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
  0x3dc00823;       (* arm_LDR Q3 X1 (Immediate_Offset (word 32)) *)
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
  0xa9002406;       (* arm_STP X6 X9 X0 (Immediate_Offset (iword (&0))) *)
  0xa9010c01;       (* arm_STP X1 X3 X0 (Immediate_Offset (iword (&16))) *)
  0xa9021404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  0xa9436bf9;       (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa94263f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8c453f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&64))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_SQR_P384_EXEC = ARM_MK_EXEC_RULE bignum_sqr_p384_mc;;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the reduction, as in bignum_sqr_p384_alt. Since p_384 =        *)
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
(* The complemented words in the sign-magnitude difference xl - xh are       *)
(* formed by eor with the all-ones mask.                                     *)
(* ------------------------------------------------------------------------- *)

let p384_xor_ones_lemma = prove
 (`!x:int64. word_xor x (word 18446744073709551615) = word_not x`,
  CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* Tactics shared by the 3-word squarings and other partial products.        *)
(*                                                                           *)
(* P384_JOIN128_TAC lo hi uses the digitized assumptions read(bytes64 a) s = *)
(* lo and read(bytes64 (a + 8)) s = hi to add read(bytes128 a) s =           *)
(* word_join hi lo, for the NEON loads of the input, taking the address a    *)
(* from the first assumption so as to be independent of its form.            *)
(*                                                                           *)
(* P384_PRODUCT_TAC n proves &x = &y for an accumulated partial product x    *)
(* and a polynomial y in the input words, both in [0,2^n), by showing that   *)
(* x - y is an integer multiple of 2^n; this disregards the top carries,     *)
(* which need not be computed and may be "phantoms" in the accumulation.     *)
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

let P384_PRODUCT_TAC n =
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [mk_small_numeral n; `&0:real`] THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_TAC THEN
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
(* The goal is the "ensures" with its precondition including the input as    *)
(* bignum_from_memory (x,6) s = n or read(memory :> bytes(x,8 * 6)) s = n,   *)
(* the name n being required, and the postcondition giving the output as     *)
(* (n EXP 2) MOD p_384. Everything is in terms of step numbers, 248 in all.  *)
(* The frame may use MODIFIABLE_SIMD_REGS for the NEON registers.            *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_SQR_P384_TAC execth =
  REWRITE_TAC[MODIFIABLE_SIMD_REGS] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN
  P384_JOIN128_TAC `x_0:int64` `x_1:int64` THEN
  P384_JOIN128_TAC `x_2:int64` `x_3:int64` THEN
  P384_JOIN128_TAC `x_4:int64` `x_5:int64` THEN

  (*** The sign-magnitude difference |xl - xh| for D = (xl - xh)^2 ***)

  ARM_ACCSTEPS_TAC execth [5;7;8;15;16;17] (1--17) THEN
  SUBGOAL_THEN
   `carry_s8 <=>
    bignum_of_wordlist [x_0;x_1;x_2] < bignum_of_wordlist [x_3;x_4;x_5]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `192` THEN
    SUBGOAL_THEN
     `&2 pow 192 * &(bitval carry_s8) +
      &(bignum_of_wordlist [x_0;x_1;x_2]) -
      &(bignum_of_wordlist [x_3;x_4;x_5]):real =
      &(bignum_of_wordlist[sum_s5;sum_s7;sum_s8])`
    SUBST1_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REAL_ARITH_TAC;
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist [sum_s15; sum_s16; sum_s17]):real =
    abs(&(bignum_of_wordlist [x_0;x_1;x_2]) -
        &(bignum_of_wordlist [x_3;x_4;x_5]))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`192`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= x /\ x < e /\ &0 <= y /\ y < e ==> abs(x - y) < e`) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REPEAT CONJ_TAC THEN BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    REWRITE_TAC[real_abs; REAL_SUB_LE; REAL_OF_NUM_LE; GSYM NOT_LT] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    BOOL_CASES_TAC `carry_s8:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES; p384_xor_ones_lemma; WORD_XOR_0] THEN
    CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** L = xl^2, with the diagonal squares x_0^2 and x_1^2 done by NEON ***)

  ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 execth
   [42;44;45;46;60;62] [WORD_SQR64_LO; WORD_SQR64_HI]
   [19;21;24;27;28;29;31;32;33;35;44;46;62;63;65;66;67;69]
   (18--69) [] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s44; sum_s63; sum_s65; sum_s66; sum_s67; sum_s69] =
    bignum_of_wordlist [x_0;x_1;x_2] EXP 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_PRODUCT_TAC 384;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The sum L + 2^192 * L_hi, stashed for later ***)

  ARM_ACCSTEPS_TAC execth [70;71;73;74;75;77] (70--78) THEN
  P384_STASH_TAC THEN

  (*** H = xh^2, with the diagonal squares x_3^2 and x_4^2 done by NEON ***)

  ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 execth
   [98;99;104;106;107;108] [WORD_SQR64_LO; WORD_SQR64_HI]
   [79;82;85;87;89;90;91;93;94;95;99;106;108;109;110;111;112;113]
   (79--113) [] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s99; sum_s109; sum_s110; sum_s111; sum_s112; sum_s113] =
    bignum_of_wordlist [x_3;x_4;x_5] EXP 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_PRODUCT_TAC 384;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The addition of H * (1 + 2^192), stashed for later ***)

  ARM_ACCSTEPS_TAC execth (114--128) (114--128) THEN
  P384_STASH_TAC THEN

  (*** D = |xl - xh|^2, all scalar ***)

  ARM_ACCSTEPS_TAC execth
   [129;131;133;135;136;137;138;139;140;141;143;145;147;149;150;151;152;153]
   (129--153) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s143; sum_s149; sum_s150; sum_s151; sum_s152; sum_s153] =
    bignum_of_wordlist [sum_s15; sum_s16; sum_s17] EXP 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P384_PRODUCT_TAC 384;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The subtraction of 2^192 * D, and the full 12-word square ***)

  ARM_ACCSTEPS_TAC execth (154--162) (154--162) THEN
  P384_UNSTASH_TAC THEN
  SUBGOAL_THEN
   `(&n:real) pow 2 =
    &(bignum_of_wordlist
       [mullo_s44; sum_s63; sum_s65; sum_s66; sum_s67; sum_s69]) +
    &2 pow 192 *
    (&(bignum_of_wordlist
        [mullo_s44; sum_s63; sum_s65; sum_s66; sum_s67; sum_s69]) +
     &(bignum_of_wordlist
        [mullo_s99; sum_s109; sum_s110; sum_s111; sum_s112; sum_s113]) -
     &(bignum_of_wordlist
        [mullo_s143; sum_s149; sum_s150; sum_s151; sum_s152; sum_s153])) +
    &2 pow 384 *
    &(bignum_of_wordlist
       [mullo_s99; sum_s109; sum_s110; sum_s111; sum_s112; sum_s113])`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_POW; REAL_POW2_ABS] THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `n EXP 2 =
    bignum_of_wordlist
     [mullo_s44; sum_s63; sum_s65; sum_s154; sum_s155; sum_s156;
      sum_s157; sum_s158; sum_s159; sum_s160; sum_s161; sum_s162]`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`768`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2];
      EXPAND_TAC "n" THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check
     (can (term_match [] `(&n:real) pow 2 = x`) o concl)) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;
    DISCARD_MATCHING_ASSUMPTIONS
     [`bignum_of_wordlist a = b`; `&(bignum_of_wordlist a):real = b`;
      `(&n:real) pow 2 = x`; `(c:bool) <=> (x:num) < y`; `a = n:num`]] THEN

  (*** The first fold r1 = l + c * h, with s = 2^32 * h in the shifts. ***)
  (*** The top carries are in effect discarded, which is justified by  ***)
  (*** both sides being < 2^576.                                       ***)

  ARM_ACCSTEPS_TAC execth
   ((175--180) @ (182--187) @ (189--205)) (163--205) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; p384_orr_lemma]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s197; sum_s198; sum_s199; sum_s200; sum_s201; sum_s202;
        sum_s203; sum_s204; sum_s205]):real =
    &(bignum_of_wordlist
       [mullo_s44; sum_s63; sum_s65; sum_s154; sum_s155; sum_s156]) +
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist
       [sum_s157; sum_s158; sum_s159; sum_s160; sum_s161; sum_s162])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`576`; `carry_s205:bool`; `carry_s196:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL [`sum_s157:int64`; `sum_s158:int64`; `sum_s159:int64`;
                    `sum_s160:int64`; `sum_s161:int64`; `sum_s162:int64`]
             p384_shift6_lemma) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The part g = r1 DIV 2^384 has a top word g2 <= 1 ***)

  SUBGOAL_THEN `val(sum_s205:int64) <= 1` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; GSYM REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c`) o
      concl)) THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`mullo_s44:int64`; `sum_s63:int64`; `sum_s65:int64`; `sum_s154:int64`;
      `sum_s155:int64`; `sum_s156:int64`; `sum_s157:int64`; `sum_s158:int64`;
      `sum_s159:int64`; `sum_s160:int64`; `sum_s161:int64`;
      `sum_s162:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The product c * g, again ignoring the top carries ***)

  ARM_ACCSTEPS_TAC execth
   [211;212;213;214;216;217;218;219;220] (206--220) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; p384_orr_lemma]) THEN
  FIRST_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_sub_lemma th])) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s216; sum_s217; sum_s218; sum_s219; sum_s220]):real =
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
    &(bignum_of_wordlist [sum_s203; sum_s204; sum_s205])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`320`; `carry_s220:bool`; `carry_s214:bool`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      UNDISCH_TAC `val(sum_s205:int64) <= 1` THEN
      MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
       [`sum_s203:int64`; `sum_s204:int64`] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC;
      MP_TAC(SPECL [`sum_s203:int64`; `sum_s204:int64`; `sum_s205:int64`]
             p384_shift3_lemma) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `val(sum_s205:int64) <= 1` THEN ARITH_TAC; ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Hence t = r + c * g == n^2 (mod p_384) and t < 2 * p_384 ***)

  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s197; sum_s198; sum_s199; sum_s200; sum_s201; sum_s202] +
        bignum_of_wordlist
         [sum_s216; sum_s217; sum_s218; sum_s219; sum_s220]` THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s44; sum_s63; sum_s65; sum_s154; sum_s155; sum_s156;
      sum_s157; sum_s158; sum_s159; sum_s160; sum_s161; sum_s162] =
    (bignum_of_wordlist
      [sum_s157; sum_s158; sum_s159; sum_s160; sum_s161; sum_s162] +
     bignum_of_wordlist [sum_s203; sum_s204; sum_s205]) * p_384 + t /\
    t < 2 * p_384`
  (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    ASSUM_LIST(fun ths -> MAP_EVERY MP_TAC (filter (can
     (term_match [] `&(bignum_of_wordlist l):real = a`) o concl) ths)) THEN
    UNDISCH_TAC `val(sum_s205:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`sum_s197:int64`; `sum_s198:int64`; `sum_s199:int64`; `sum_s200:int64`;
      `sum_s201:int64`; `sum_s202:int64`; `sum_s203:int64`;
      `sum_s204:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD]] THEN

  (*** The final correction: t and u = t + c = t - p_384 + 2^384 are  ***)
  (*** both formed, the latter via c * g + c (with no carry out), and ***)
  (*** the carry out of u, i.e. t >= p_384, selects the result.       ***)

  ARM_ACCSTEPS_TAC execth (223--239) (221--248) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ADD_CLAUSES; VAL_WORD_BITVAL; REAL_BITVAL_NOT]) THEN
  SUBGOAL_THEN `~carry_s227` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a * b`) o concl)) THEN
    UNDISCH_TAC `val(sum_s205:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     [`sum_s203:int64`; `sum_s204:int64`] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOOL_CASES_TAC `carry_s227:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `carry_s239 <=> ~(t < p_384)` SUBST_ALL_TAC THENL
   [REWRITE_TAC[NOT_LT] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    SUBGOAL_THEN
     `&2 pow 384 * (&1 - &(bitval carry_s239)) + &t - &p_384:real =
      &(bignum_of_wordlist
         [sum_s234; sum_s235; sum_s236; sum_s237; sum_s238; sum_s239])`
    SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[ASSUME `~carry_s227`; BITVAL_CLAUSES] THEN REAL_ARITH_TAC;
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

let BIGNUM_SQR_P384_CORRECT = time prove
 (`!z x n pc.
        nonoverlapping (word pc,0x404) (z,8 * 6)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_sqr_p384_mc /\
                  read PC s = word(pc + 0x10) /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,6) s = n)
             (\s. read PC s = word (pc + 0x3f0) /\
                  bignum_from_memory (z,6) s = (n EXP 2) MOD p_384)
             (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15; X16; X17; X19; X20; X21; X22;
                         X23; X24; X25; X26] ,,
              MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_SQR_P384_TAC BIGNUM_SQR_P384_EXEC);;

let BIGNUM_SQR_P384_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x404) (z,8 * 6) /\
      ALL (nonoverlapping (word_sub stackpointer (word 64),64))
          [(word pc,0x404); (x,8 * 6); (z,8 * 6)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_sqr_p384_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x] s /\
                bignum_from_memory (x,6) s = n)
           (\s. read PC s = returnaddress /\
                bignum_from_memory (z,6) s = (n EXP 2) MOD p_384)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,8 * 6);
                       memory :> bytes(word_sub stackpointer (word 64),64)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_SQR_P384_EXEC BIGNUM_SQR_P384_CORRECT
   `[X19;X20;X21;X22;X23;X24;X25;X26]` 64);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_sqr_p384" subroutine_signatures)
    BIGNUM_SQR_P384_CORRECT
    BIGNUM_SQR_P384_EXEC;;

let BIGNUM_SQR_P384_SAFE = time prove
 (`exists f_events.
       forall e z x pc.
           nonoverlapping (word pc,1028) (z,8 * 6)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_sqr_p384_mc /\
                    read PC s = word (pc + 16) /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 1008) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc /\
                         memaccess_inbounds e2 [x,48; z,48] [z,48]))
               (MAYCHANGE
                [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                 X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6] ,,
                MAYCHANGE [memory :> bytes (z,8 * 6)] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_SQR_P384_EXEC);;

let BIGNUM_SQR_P384_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,1028) (z,8 * 6) /\
           ALL (nonoverlapping (word_sub stackpointer (word 64),64))
           [word pc,1028; x,8 * 6; z,8 * 6]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_sqr_p384_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x z pc (word_sub stackpointer (word 64))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,48; z,48; word_sub stackpointer (word 64),64]
                         [z,48; word_sub stackpointer (word 64),64]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6);
                 memory :> bytes (word_sub stackpointer (word 64),64)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_SQR_P384_EXEC BIGNUM_SQR_P384_SAFE
   `[X19;X20;X21;X22;X23;X24;X25;X26]` 64 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
