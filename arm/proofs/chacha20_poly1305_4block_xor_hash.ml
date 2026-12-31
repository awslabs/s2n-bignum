(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* ChaCha20 encryption of four blocks stitched with Poly1305 of 16 blocks.   *)
(* ========================================================================= *)

needs "arm/proofs/chacha20_4block_xor.ml";;
needs "arm/proofs/poly1305_blocks.ml";;

(**** print_literal_from_elf "arm/chacha/chacha20_poly1305_4block_xor_hash.o";;
 ****)

let chacha20_poly1305_4block_xor_hash_mc = define_assert_from_elf
  "chacha20_poly1305_4block_xor_hash_mc"
  "arm/chacha/chacha20_poly1305_4block_xor_hash.o"
[
  0xa9bf53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xa9bf5bf5;       (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xa9401c86;       (* arm_LDP X6 X7 X4 (Immediate_Offset (iword (&0))) *)
  0xf9400888;       (* arm_LDR X8 X4 (Immediate_Offset (word 16)) *)
  0xa941a889;       (* arm_LDP X9 X10 X4 (Immediate_Offset (iword (&24))) *)
  0x8b4a094b;       (* arm_ADD X11 X10 (Shiftedreg X10 LSR 2) *)
  0xd280002c;       (* arm_MOV X12 (rvalue (word 1)) *)
  0xd2800073;       (* arm_MOV X19 (rvalue (word 3)) *)
  0xf2a04033;       (* arm_MOVK X19 (word 513) 16 *)
  0xf2c080f3;       (* arm_MOVK X19 (word 1031) 32 *)
  0xf2e0c0b3;       (* arm_MOVK X19 (word 1541) 48 *)
  0x9e670264;       (* arm_FMOV_ItoF Q4 X19 0 *)
  0xd2810173;       (* arm_MOV X19 (rvalue (word 2059)) *)
  0xf2a14133;       (* arm_MOVK X19 (word 2569) 16 *)
  0xf2c181f3;       (* arm_MOVK X19 (word 3087) 32 *)
  0xf2e1c1b3;       (* arm_MOVK X19 (word 3597) 48 *)
  0x4e181e64;       (* arm_INS_GEN Q4 X19 64 64 *)
  0xd2800013;       (* arm_MOV X19 (rvalue (word 0)) *)
  0xf2c00033;       (* arm_MOVK X19 (word 1) 32 *)
  0x9e670267;       (* arm_FMOV_ItoF Q7 X19 0 *)
  0xd2800053;       (* arm_MOV X19 (rvalue (word 2)) *)
  0xf2c00073;       (* arm_MOVK X19 (word 3) 32 *)
  0x4e181e67;       (* arm_INS_GEN Q7 X19 64 64 *)
  0xa8c144b0;       (* arm_LDP X16 X17 X5 (Postimmediate_Offset (iword (&16))) *)
  0xab1000c6;       (* arm_ADDS X6 X6 X16 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0x9a0c0108;       (* arm_ADC X8 X8 X12 *)
  0x9b097ccd;       (* arm_MUL X13 X6 X9 *)
  0x9bc97cce;       (* arm_UMULH X14 X6 X9 *)
  0x9b0b7cf0;       (* arm_MUL X16 X7 X11 *)
  0x9bcb7cf1;       (* arm_UMULH X17 X7 X11 *)
  0xab1001ad;       (* arm_ADDS X13 X13 X16 *)
  0x9a1101ce;       (* arm_ADC X14 X14 X17 *)
  0x9b0a7cd0;       (* arm_MUL X16 X6 X10 *)
  0x9bca7ccf;       (* arm_UMULH X15 X6 X10 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1f01ef;       (* arm_ADC X15 X15 XZR *)
  0x9b097cf0;       (* arm_MUL X16 X7 X9 *)
  0x9bc97cf1;       (* arm_UMULH X17 X7 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x9b0b7d10;       (* arm_MUL X16 X8 X11 *)
  0x9b097d11;       (* arm_MUL X17 X8 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x924005e8;       (* arm_AND X8 X15 (rvalue (word 3)) *)
  0xd342fdf0;       (* arm_LSR X16 X15 2 *)
  0x8b100a10;       (* arm_ADD X16 X16 (Shiftedreg X16 LSL 2) *)
  0xab1001a6;       (* arm_ADDS X6 X13 X16 *)
  0xba1f01c7;       (* arm_ADCS X7 X14 XZR *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0x528f0cb3;       (* arm_MOV W19 (rvalue (word 30821)) *)
  0x72ac2e13;       (* arm_MOVK W19 (word 24944) 16 *)
  0x528c8dd4;       (* arm_MOV W20 (rvalue (word 25710)) *)
  0x72a66414;       (* arm_MOVK W20 (word 13088) 16 *)
  0x4e040e70;       (* arm_DUP_GEN Q16 X19 32 128 *)
  0x4e040e91;       (* arm_DUP_GEN Q17 X20 32 128 *)
  0x5285a653;       (* arm_MOV W19 (rvalue (word 11570)) *)
  0x72af2c53;       (* arm_MOVK W19 (word 31074) 16 *)
  0x528cae94;       (* arm_MOV W20 (rvalue (word 25972)) *)
  0x72ad6414;       (* arm_MOVK W20 (word 27424) 16 *)
  0x4e040e72;       (* arm_DUP_GEN Q18 X19 32 128 *)
  0x4e040e93;       (* arm_DUP_GEN Q19 X20 32 128 *)
  0x29405053;       (* arm_LDP W19 W20 X2 (Immediate_Offset (iword (&0))) *)
  0x4e040e74;       (* arm_DUP_GEN Q20 X19 32 128 *)
  0x4e040e95;       (* arm_DUP_GEN Q21 X20 32 128 *)
  0x29415053;       (* arm_LDP W19 W20 X2 (Immediate_Offset (iword (&8))) *)
  0x4e040e76;       (* arm_DUP_GEN Q22 X19 32 128 *)
  0x4e040e97;       (* arm_DUP_GEN Q23 X20 32 128 *)
  0xa8c144b0;       (* arm_LDP X16 X17 X5 (Postimmediate_Offset (iword (&16))) *)
  0xab1000c6;       (* arm_ADDS X6 X6 X16 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0x9a0c0108;       (* arm_ADC X8 X8 X12 *)
  0x9b097ccd;       (* arm_MUL X13 X6 X9 *)
  0x9bc97cce;       (* arm_UMULH X14 X6 X9 *)
  0x9b0b7cf0;       (* arm_MUL X16 X7 X11 *)
  0x9bcb7cf1;       (* arm_UMULH X17 X7 X11 *)
  0xab1001ad;       (* arm_ADDS X13 X13 X16 *)
  0x9a1101ce;       (* arm_ADC X14 X14 X17 *)
  0x9b0a7cd0;       (* arm_MUL X16 X6 X10 *)
  0x9bca7ccf;       (* arm_UMULH X15 X6 X10 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1f01ef;       (* arm_ADC X15 X15 XZR *)
  0x9b097cf0;       (* arm_MUL X16 X7 X9 *)
  0x9bc97cf1;       (* arm_UMULH X17 X7 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x9b0b7d10;       (* arm_MUL X16 X8 X11 *)
  0x9b097d11;       (* arm_MUL X17 X8 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x924005e8;       (* arm_AND X8 X15 (rvalue (word 3)) *)
  0xd342fdf0;       (* arm_LSR X16 X15 2 *)
  0x8b100a10;       (* arm_ADD X16 X16 (Shiftedreg X16 LSL 2) *)
  0xab1001a6;       (* arm_ADDS X6 X13 X16 *)
  0xba1f01c7;       (* arm_ADCS X7 X14 XZR *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0x29425053;       (* arm_LDP W19 W20 X2 (Immediate_Offset (iword (&16))) *)
  0x4e040e78;       (* arm_DUP_GEN Q24 X19 32 128 *)
  0x4e040e99;       (* arm_DUP_GEN Q25 X20 32 128 *)
  0x29435053;       (* arm_LDP W19 W20 X2 (Immediate_Offset (iword (&24))) *)
  0x4e040e7a;       (* arm_DUP_GEN Q26 X19 32 128 *)
  0x4e040e9b;       (* arm_DUP_GEN Q27 X20 32 128 *)
  0x29405073;       (* arm_LDP W19 W20 X3 (Immediate_Offset (iword (&0))) *)
  0x4e040e7c;       (* arm_DUP_GEN Q28 X19 32 128 *)
  0x4ea7879c;       (* arm_ADD_VEC Q28 Q28 Q7 32 128 *)
  0x4e040e9d;       (* arm_DUP_GEN Q29 X20 32 128 *)
  0x29415073;       (* arm_LDP W19 W20 X3 (Immediate_Offset (iword (&8))) *)
  0x4e040e7e;       (* arm_DUP_GEN Q30 X19 32 128 *)
  0x4e040e9f;       (* arm_DUP_GEN Q31 X20 32 128 *)
  0xa8c144b0;       (* arm_LDP X16 X17 X5 (Postimmediate_Offset (iword (&16))) *)
  0xab1000c6;       (* arm_ADDS X6 X6 X16 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0x9a0c0108;       (* arm_ADC X8 X8 X12 *)
  0x9b097ccd;       (* arm_MUL X13 X6 X9 *)
  0x9bc97cce;       (* arm_UMULH X14 X6 X9 *)
  0x9b0b7cf0;       (* arm_MUL X16 X7 X11 *)
  0x9bcb7cf1;       (* arm_UMULH X17 X7 X11 *)
  0xab1001ad;       (* arm_ADDS X13 X13 X16 *)
  0x9a1101ce;       (* arm_ADC X14 X14 X17 *)
  0x9b0a7cd0;       (* arm_MUL X16 X6 X10 *)
  0x9bca7ccf;       (* arm_UMULH X15 X6 X10 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1f01ef;       (* arm_ADC X15 X15 XZR *)
  0x9b097cf0;       (* arm_MUL X16 X7 X9 *)
  0x9bc97cf1;       (* arm_UMULH X17 X7 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x9b0b7d10;       (* arm_MUL X16 X8 X11 *)
  0x9b097d11;       (* arm_MUL X17 X8 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x924005e8;       (* arm_AND X8 X15 (rvalue (word 3)) *)
  0xd342fdf0;       (* arm_LSR X16 X15 2 *)
  0x8b100a10;       (* arm_ADD X16 X16 (Shiftedreg X16 LSL 2) *)
  0xab1001a6;       (* arm_ADDS X6 X13 X16 *)
  0xba1f01c7;       (* arm_ADCS X7 X14 XZR *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0xd2800155;       (* arm_MOV X21 (rvalue (word 10)) *)
  0x4eb48610;       (* arm_ADD_VEC Q16 Q16 Q20 32 128 *)
  0x4eb58631;       (* arm_ADD_VEC Q17 Q17 Q21 32 128 *)
  0x4eb68652;       (* arm_ADD_VEC Q18 Q18 Q22 32 128 *)
  0x4eb78673;       (* arm_ADD_VEC Q19 Q19 Q23 32 128 *)
  0x6e3c1e1c;       (* arm_EOR_VEC Q28 Q16 Q28 128 *)
  0x6e3d1e3d;       (* arm_EOR_VEC Q29 Q17 Q29 128 *)
  0x6e3e1e5e;       (* arm_EOR_VEC Q30 Q18 Q30 128 *)
  0x6e3f1e7f;       (* arm_EOR_VEC Q31 Q19 Q31 128 *)
  0x6e600b9c;       (* arm_REV32_VEC Q28 Q28 16 *)
  0x6e600bbd;       (* arm_REV32_VEC Q29 Q29 16 *)
  0x6e600bde;       (* arm_REV32_VEC Q30 Q30 16 *)
  0x6e600bff;       (* arm_REV32_VEC Q31 Q31 16 *)
  0x4ebc8718;       (* arm_ADD_VEC Q24 Q24 Q28 32 128 *)
  0x4ebd8739;       (* arm_ADD_VEC Q25 Q25 Q29 32 128 *)
  0x4ebe875a;       (* arm_ADD_VEC Q26 Q26 Q30 32 128 *)
  0x4ebf877b;       (* arm_ADD_VEC Q27 Q27 Q31 32 128 *)
  0x6e341f00;       (* arm_EOR_VEC Q0 Q24 Q20 128 *)
  0x6e351f21;       (* arm_EOR_VEC Q1 Q25 Q21 128 *)
  0x6e361f42;       (* arm_EOR_VEC Q2 Q26 Q22 128 *)
  0x6e371f63;       (* arm_EOR_VEC Q3 Q27 Q23 128 *)
  0x6f2c0414;       (* arm_USHR_VEC Q20 Q0 20 32 128 *)
  0x6f2c0435;       (* arm_USHR_VEC Q21 Q1 20 32 128 *)
  0x6f2c0456;       (* arm_USHR_VEC Q22 Q2 20 32 128 *)
  0x6f2c0477;       (* arm_USHR_VEC Q23 Q3 20 32 128 *)
  0x6f2c5414;       (* arm_SLI_VEC Q20 Q0 12 128 32 *)
  0x6f2c5435;       (* arm_SLI_VEC Q21 Q1 12 128 32 *)
  0x6f2c5456;       (* arm_SLI_VEC Q22 Q2 12 128 32 *)
  0x6f2c5477;       (* arm_SLI_VEC Q23 Q3 12 128 32 *)
  0x4eb48610;       (* arm_ADD_VEC Q16 Q16 Q20 32 128 *)
  0x4eb58631;       (* arm_ADD_VEC Q17 Q17 Q21 32 128 *)
  0x4eb68652;       (* arm_ADD_VEC Q18 Q18 Q22 32 128 *)
  0x4eb78673;       (* arm_ADD_VEC Q19 Q19 Q23 32 128 *)
  0x6e3c1e1c;       (* arm_EOR_VEC Q28 Q16 Q28 128 *)
  0x6e3d1e3d;       (* arm_EOR_VEC Q29 Q17 Q29 128 *)
  0x6e3e1e5e;       (* arm_EOR_VEC Q30 Q18 Q30 128 *)
  0x6e3f1e7f;       (* arm_EOR_VEC Q31 Q19 Q31 128 *)
  0x4e04039c;       (* arm_TBL Q28 [Q28] Q4 128 *)
  0x4e0403bd;       (* arm_TBL Q29 [Q29] Q4 128 *)
  0x4e0403de;       (* arm_TBL Q30 [Q30] Q4 128 *)
  0x4e0403ff;       (* arm_TBL Q31 [Q31] Q4 128 *)
  0x4ebc8718;       (* arm_ADD_VEC Q24 Q24 Q28 32 128 *)
  0x4ebd8739;       (* arm_ADD_VEC Q25 Q25 Q29 32 128 *)
  0x4ebe875a;       (* arm_ADD_VEC Q26 Q26 Q30 32 128 *)
  0x4ebf877b;       (* arm_ADD_VEC Q27 Q27 Q31 32 128 *)
  0x6e341f00;       (* arm_EOR_VEC Q0 Q24 Q20 128 *)
  0x6e351f21;       (* arm_EOR_VEC Q1 Q25 Q21 128 *)
  0x6e361f42;       (* arm_EOR_VEC Q2 Q26 Q22 128 *)
  0x6e371f63;       (* arm_EOR_VEC Q3 Q27 Q23 128 *)
  0x6f270414;       (* arm_USHR_VEC Q20 Q0 25 32 128 *)
  0x6f270435;       (* arm_USHR_VEC Q21 Q1 25 32 128 *)
  0x6f270456;       (* arm_USHR_VEC Q22 Q2 25 32 128 *)
  0x6f270477;       (* arm_USHR_VEC Q23 Q3 25 32 128 *)
  0x6f275414;       (* arm_SLI_VEC Q20 Q0 7 128 32 *)
  0x6f275435;       (* arm_SLI_VEC Q21 Q1 7 128 32 *)
  0x6f275456;       (* arm_SLI_VEC Q22 Q2 7 128 32 *)
  0x6f275477;       (* arm_SLI_VEC Q23 Q3 7 128 32 *)
  0xa8c144b0;       (* arm_LDP X16 X17 X5 (Postimmediate_Offset (iword (&16))) *)
  0xab1000c6;       (* arm_ADDS X6 X6 X16 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0x9a0c0108;       (* arm_ADC X8 X8 X12 *)
  0x9b097ccd;       (* arm_MUL X13 X6 X9 *)
  0x9bc97cce;       (* arm_UMULH X14 X6 X9 *)
  0x9b0b7cf0;       (* arm_MUL X16 X7 X11 *)
  0x9bcb7cf1;       (* arm_UMULH X17 X7 X11 *)
  0xab1001ad;       (* arm_ADDS X13 X13 X16 *)
  0x9a1101ce;       (* arm_ADC X14 X14 X17 *)
  0x9b0a7cd0;       (* arm_MUL X16 X6 X10 *)
  0x9bca7ccf;       (* arm_UMULH X15 X6 X10 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1f01ef;       (* arm_ADC X15 X15 XZR *)
  0x9b097cf0;       (* arm_MUL X16 X7 X9 *)
  0x9bc97cf1;       (* arm_UMULH X17 X7 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x9b0b7d10;       (* arm_MUL X16 X8 X11 *)
  0x9b097d11;       (* arm_MUL X17 X8 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x924005e8;       (* arm_AND X8 X15 (rvalue (word 3)) *)
  0xd342fdf0;       (* arm_LSR X16 X15 2 *)
  0x8b100a10;       (* arm_ADD X16 X16 (Shiftedreg X16 LSL 2) *)
  0xab1001a6;       (* arm_ADDS X6 X13 X16 *)
  0xba1f01c7;       (* arm_ADCS X7 X14 XZR *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0x4eb58610;       (* arm_ADD_VEC Q16 Q16 Q21 32 128 *)
  0x4eb68631;       (* arm_ADD_VEC Q17 Q17 Q22 32 128 *)
  0x4eb78652;       (* arm_ADD_VEC Q18 Q18 Q23 32 128 *)
  0x4eb48673;       (* arm_ADD_VEC Q19 Q19 Q20 32 128 *)
  0x6e3f1e1f;       (* arm_EOR_VEC Q31 Q16 Q31 128 *)
  0x6e3c1e3c;       (* arm_EOR_VEC Q28 Q17 Q28 128 *)
  0x6e3d1e5d;       (* arm_EOR_VEC Q29 Q18 Q29 128 *)
  0x6e3e1e7e;       (* arm_EOR_VEC Q30 Q19 Q30 128 *)
  0x6e600bff;       (* arm_REV32_VEC Q31 Q31 16 *)
  0x6e600b9c;       (* arm_REV32_VEC Q28 Q28 16 *)
  0x6e600bbd;       (* arm_REV32_VEC Q29 Q29 16 *)
  0x6e600bde;       (* arm_REV32_VEC Q30 Q30 16 *)
  0x4ebf875a;       (* arm_ADD_VEC Q26 Q26 Q31 32 128 *)
  0x4ebc877b;       (* arm_ADD_VEC Q27 Q27 Q28 32 128 *)
  0x4ebd8718;       (* arm_ADD_VEC Q24 Q24 Q29 32 128 *)
  0x4ebe8739;       (* arm_ADD_VEC Q25 Q25 Q30 32 128 *)
  0x6e351f40;       (* arm_EOR_VEC Q0 Q26 Q21 128 *)
  0x6e361f61;       (* arm_EOR_VEC Q1 Q27 Q22 128 *)
  0x6e371f02;       (* arm_EOR_VEC Q2 Q24 Q23 128 *)
  0x6e341f23;       (* arm_EOR_VEC Q3 Q25 Q20 128 *)
  0x6f2c0415;       (* arm_USHR_VEC Q21 Q0 20 32 128 *)
  0x6f2c0436;       (* arm_USHR_VEC Q22 Q1 20 32 128 *)
  0x6f2c0457;       (* arm_USHR_VEC Q23 Q2 20 32 128 *)
  0x6f2c0474;       (* arm_USHR_VEC Q20 Q3 20 32 128 *)
  0x6f2c5415;       (* arm_SLI_VEC Q21 Q0 12 128 32 *)
  0x6f2c5436;       (* arm_SLI_VEC Q22 Q1 12 128 32 *)
  0x6f2c5457;       (* arm_SLI_VEC Q23 Q2 12 128 32 *)
  0x6f2c5474;       (* arm_SLI_VEC Q20 Q3 12 128 32 *)
  0x4eb58610;       (* arm_ADD_VEC Q16 Q16 Q21 32 128 *)
  0x4eb68631;       (* arm_ADD_VEC Q17 Q17 Q22 32 128 *)
  0x4eb78652;       (* arm_ADD_VEC Q18 Q18 Q23 32 128 *)
  0x4eb48673;       (* arm_ADD_VEC Q19 Q19 Q20 32 128 *)
  0x6e3f1e1f;       (* arm_EOR_VEC Q31 Q16 Q31 128 *)
  0x6e3c1e3c;       (* arm_EOR_VEC Q28 Q17 Q28 128 *)
  0x6e3d1e5d;       (* arm_EOR_VEC Q29 Q18 Q29 128 *)
  0x6e3e1e7e;       (* arm_EOR_VEC Q30 Q19 Q30 128 *)
  0x4e0403ff;       (* arm_TBL Q31 [Q31] Q4 128 *)
  0x4e04039c;       (* arm_TBL Q28 [Q28] Q4 128 *)
  0x4e0403bd;       (* arm_TBL Q29 [Q29] Q4 128 *)
  0x4e0403de;       (* arm_TBL Q30 [Q30] Q4 128 *)
  0x4ebf875a;       (* arm_ADD_VEC Q26 Q26 Q31 32 128 *)
  0x4ebc877b;       (* arm_ADD_VEC Q27 Q27 Q28 32 128 *)
  0x4ebd8718;       (* arm_ADD_VEC Q24 Q24 Q29 32 128 *)
  0x4ebe8739;       (* arm_ADD_VEC Q25 Q25 Q30 32 128 *)
  0x6e351f40;       (* arm_EOR_VEC Q0 Q26 Q21 128 *)
  0x6e361f61;       (* arm_EOR_VEC Q1 Q27 Q22 128 *)
  0x6e371f02;       (* arm_EOR_VEC Q2 Q24 Q23 128 *)
  0x6e341f23;       (* arm_EOR_VEC Q3 Q25 Q20 128 *)
  0x6f270415;       (* arm_USHR_VEC Q21 Q0 25 32 128 *)
  0x6f270436;       (* arm_USHR_VEC Q22 Q1 25 32 128 *)
  0x6f270457;       (* arm_USHR_VEC Q23 Q2 25 32 128 *)
  0x6f270474;       (* arm_USHR_VEC Q20 Q3 25 32 128 *)
  0x6f275415;       (* arm_SLI_VEC Q21 Q0 7 128 32 *)
  0x6f275436;       (* arm_SLI_VEC Q22 Q1 7 128 32 *)
  0x6f275457;       (* arm_SLI_VEC Q23 Q2 7 128 32 *)
  0x6f275474;       (* arm_SLI_VEC Q20 Q3 7 128 32 *)
  0xf10006b5;       (* arm_SUBS X21 X21 (rvalue (word 1)) *)
  0x54ffee61;       (* arm_BNE (word 2096588) *)
  0x528f0cb3;       (* arm_MOV W19 (rvalue (word 30821)) *)
  0x72ac2e13;       (* arm_MOVK W19 (word 24944) 16 *)
  0x528c8dd4;       (* arm_MOV W20 (rvalue (word 25710)) *)
  0x72a66414;       (* arm_MOVK W20 (word 13088) 16 *)
  0x4e040e65;       (* arm_DUP_GEN Q5 X19 32 128 *)
  0x4ea58610;       (* arm_ADD_VEC Q16 Q16 Q5 32 128 *)
  0x4e040e86;       (* arm_DUP_GEN Q6 X20 32 128 *)
  0x4ea68631;       (* arm_ADD_VEC Q17 Q17 Q6 32 128 *)
  0x5285a653;       (* arm_MOV W19 (rvalue (word 11570)) *)
  0x72af2c53;       (* arm_MOVK W19 (word 31074) 16 *)
  0x528cae94;       (* arm_MOV W20 (rvalue (word 25972)) *)
  0x72ad6414;       (* arm_MOVK W20 (word 27424) 16 *)
  0x4e040e65;       (* arm_DUP_GEN Q5 X19 32 128 *)
  0x4ea58652;       (* arm_ADD_VEC Q18 Q18 Q5 32 128 *)
  0x4e040e86;       (* arm_DUP_GEN Q6 X20 32 128 *)
  0xa8c144b0;       (* arm_LDP X16 X17 X5 (Postimmediate_Offset (iword (&16))) *)
  0xab1000c6;       (* arm_ADDS X6 X6 X16 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0x9a0c0108;       (* arm_ADC X8 X8 X12 *)
  0x9b097ccd;       (* arm_MUL X13 X6 X9 *)
  0x9bc97cce;       (* arm_UMULH X14 X6 X9 *)
  0x9b0b7cf0;       (* arm_MUL X16 X7 X11 *)
  0x9bcb7cf1;       (* arm_UMULH X17 X7 X11 *)
  0xab1001ad;       (* arm_ADDS X13 X13 X16 *)
  0x9a1101ce;       (* arm_ADC X14 X14 X17 *)
  0x9b0a7cd0;       (* arm_MUL X16 X6 X10 *)
  0x9bca7ccf;       (* arm_UMULH X15 X6 X10 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1f01ef;       (* arm_ADC X15 X15 XZR *)
  0x9b097cf0;       (* arm_MUL X16 X7 X9 *)
  0x9bc97cf1;       (* arm_UMULH X17 X7 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x9b0b7d10;       (* arm_MUL X16 X8 X11 *)
  0x9b097d11;       (* arm_MUL X17 X8 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x924005e8;       (* arm_AND X8 X15 (rvalue (word 3)) *)
  0xd342fdf0;       (* arm_LSR X16 X15 2 *)
  0x8b100a10;       (* arm_ADD X16 X16 (Shiftedreg X16 LSL 2) *)
  0xab1001a6;       (* arm_ADDS X6 X13 X16 *)
  0xba1f01c7;       (* arm_ADCS X7 X14 XZR *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0x4ea68673;       (* arm_ADD_VEC Q19 Q19 Q6 32 128 *)
  0x29405053;       (* arm_LDP W19 W20 X2 (Immediate_Offset (iword (&0))) *)
  0x4e040e65;       (* arm_DUP_GEN Q5 X19 32 128 *)
  0x4ea58694;       (* arm_ADD_VEC Q20 Q20 Q5 32 128 *)
  0x4e040e86;       (* arm_DUP_GEN Q6 X20 32 128 *)
  0x4ea686b5;       (* arm_ADD_VEC Q21 Q21 Q6 32 128 *)
  0x29415053;       (* arm_LDP W19 W20 X2 (Immediate_Offset (iword (&8))) *)
  0x4e040e65;       (* arm_DUP_GEN Q5 X19 32 128 *)
  0x4ea586d6;       (* arm_ADD_VEC Q22 Q22 Q5 32 128 *)
  0x4e040e86;       (* arm_DUP_GEN Q6 X20 32 128 *)
  0x4ea686f7;       (* arm_ADD_VEC Q23 Q23 Q6 32 128 *)
  0x29425053;       (* arm_LDP W19 W20 X2 (Immediate_Offset (iword (&16))) *)
  0x4e040e65;       (* arm_DUP_GEN Q5 X19 32 128 *)
  0x4ea58718;       (* arm_ADD_VEC Q24 Q24 Q5 32 128 *)
  0x4e040e86;       (* arm_DUP_GEN Q6 X20 32 128 *)
  0x4ea68739;       (* arm_ADD_VEC Q25 Q25 Q6 32 128 *)
  0xa8c144b0;       (* arm_LDP X16 X17 X5 (Postimmediate_Offset (iword (&16))) *)
  0xab1000c6;       (* arm_ADDS X6 X6 X16 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0x9a0c0108;       (* arm_ADC X8 X8 X12 *)
  0x9b097ccd;       (* arm_MUL X13 X6 X9 *)
  0x9bc97cce;       (* arm_UMULH X14 X6 X9 *)
  0x9b0b7cf0;       (* arm_MUL X16 X7 X11 *)
  0x9bcb7cf1;       (* arm_UMULH X17 X7 X11 *)
  0xab1001ad;       (* arm_ADDS X13 X13 X16 *)
  0x9a1101ce;       (* arm_ADC X14 X14 X17 *)
  0x9b0a7cd0;       (* arm_MUL X16 X6 X10 *)
  0x9bca7ccf;       (* arm_UMULH X15 X6 X10 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1f01ef;       (* arm_ADC X15 X15 XZR *)
  0x9b097cf0;       (* arm_MUL X16 X7 X9 *)
  0x9bc97cf1;       (* arm_UMULH X17 X7 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x9b0b7d10;       (* arm_MUL X16 X8 X11 *)
  0x9b097d11;       (* arm_MUL X17 X8 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x924005e8;       (* arm_AND X8 X15 (rvalue (word 3)) *)
  0xd342fdf0;       (* arm_LSR X16 X15 2 *)
  0x8b100a10;       (* arm_ADD X16 X16 (Shiftedreg X16 LSL 2) *)
  0xab1001a6;       (* arm_ADDS X6 X13 X16 *)
  0xba1f01c7;       (* arm_ADCS X7 X14 XZR *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0x29435053;       (* arm_LDP W19 W20 X2 (Immediate_Offset (iword (&24))) *)
  0x4e040e65;       (* arm_DUP_GEN Q5 X19 32 128 *)
  0x4ea5875a;       (* arm_ADD_VEC Q26 Q26 Q5 32 128 *)
  0x4e040e86;       (* arm_DUP_GEN Q6 X20 32 128 *)
  0x4ea6877b;       (* arm_ADD_VEC Q27 Q27 Q6 32 128 *)
  0x29405073;       (* arm_LDP W19 W20 X3 (Immediate_Offset (iword (&0))) *)
  0x4e040e65;       (* arm_DUP_GEN Q5 X19 32 128 *)
  0x4ea784a5;       (* arm_ADD_VEC Q5 Q5 Q7 32 128 *)
  0x4ea5879c;       (* arm_ADD_VEC Q28 Q28 Q5 32 128 *)
  0x4e040e86;       (* arm_DUP_GEN Q6 X20 32 128 *)
  0x4ea687bd;       (* arm_ADD_VEC Q29 Q29 Q6 32 128 *)
  0x29415073;       (* arm_LDP W19 W20 X3 (Immediate_Offset (iword (&8))) *)
  0x4e040e65;       (* arm_DUP_GEN Q5 X19 32 128 *)
  0x4ea587de;       (* arm_ADD_VEC Q30 Q30 Q5 32 128 *)
  0x4e040e86;       (* arm_DUP_GEN Q6 X20 32 128 *)
  0x4ea687ff;       (* arm_ADD_VEC Q31 Q31 Q6 32 128 *)
  0xa8c144b0;       (* arm_LDP X16 X17 X5 (Postimmediate_Offset (iword (&16))) *)
  0xab1000c6;       (* arm_ADDS X6 X6 X16 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0x9a0c0108;       (* arm_ADC X8 X8 X12 *)
  0x9b097ccd;       (* arm_MUL X13 X6 X9 *)
  0x9bc97cce;       (* arm_UMULH X14 X6 X9 *)
  0x9b0b7cf0;       (* arm_MUL X16 X7 X11 *)
  0x9bcb7cf1;       (* arm_UMULH X17 X7 X11 *)
  0xab1001ad;       (* arm_ADDS X13 X13 X16 *)
  0x9a1101ce;       (* arm_ADC X14 X14 X17 *)
  0x9b0a7cd0;       (* arm_MUL X16 X6 X10 *)
  0x9bca7ccf;       (* arm_UMULH X15 X6 X10 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1f01ef;       (* arm_ADC X15 X15 XZR *)
  0x9b097cf0;       (* arm_MUL X16 X7 X9 *)
  0x9bc97cf1;       (* arm_UMULH X17 X7 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x9b0b7d10;       (* arm_MUL X16 X8 X11 *)
  0x9b097d11;       (* arm_MUL X17 X8 X9 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0x9a1101ef;       (* arm_ADC X15 X15 X17 *)
  0x924005e8;       (* arm_AND X8 X15 (rvalue (word 3)) *)
  0xd342fdf0;       (* arm_LSR X16 X15 2 *)
  0x8b100a10;       (* arm_ADD X16 X16 (Shiftedreg X16 LSL 2) *)
  0xab1001a6;       (* arm_ADDS X6 X13 X16 *)
  0xba1f01c7;       (* arm_ADCS X7 X14 XZR *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0xa9001c86;       (* arm_STP X6 X7 X4 (Immediate_Offset (iword (&0))) *)
  0xf9000888;       (* arm_STR X8 X4 (Immediate_Offset (word 16)) *)
  0x4e912a00;       (* arm_TRN1 Q0 Q16 Q17 32 128 *)
  0x4e916a01;       (* arm_TRN2 Q1 Q16 Q17 32 128 *)
  0x4e932a42;       (* arm_TRN1 Q2 Q18 Q19 32 128 *)
  0x4e936a43;       (* arm_TRN2 Q3 Q18 Q19 32 128 *)
  0x4ec22804;       (* arm_TRN1 Q4 Q0 Q2 64 128 *)
  0x4ec32825;       (* arm_TRN1 Q5 Q1 Q3 64 128 *)
  0x4ec26806;       (* arm_TRN2 Q6 Q0 Q2 64 128 *)
  0x4ec36827;       (* arm_TRN2 Q7 Q1 Q3 64 128 *)
  0x3dc00020;       (* arm_LDR Q0 X1 (Immediate_Offset (word 0)) *)
  0x3dc01021;       (* arm_LDR Q1 X1 (Immediate_Offset (word 64)) *)
  0x3dc02022;       (* arm_LDR Q2 X1 (Immediate_Offset (word 128)) *)
  0x3dc03023;       (* arm_LDR Q3 X1 (Immediate_Offset (word 192)) *)
  0x6e201c84;       (* arm_EOR_VEC Q4 Q4 Q0 128 *)
  0x6e211ca5;       (* arm_EOR_VEC Q5 Q5 Q1 128 *)
  0x6e221cc6;       (* arm_EOR_VEC Q6 Q6 Q2 128 *)
  0x6e231ce7;       (* arm_EOR_VEC Q7 Q7 Q3 128 *)
  0x3d800004;       (* arm_STR Q4 X0 (Immediate_Offset (word 0)) *)
  0x3d801005;       (* arm_STR Q5 X0 (Immediate_Offset (word 64)) *)
  0x3d802006;       (* arm_STR Q6 X0 (Immediate_Offset (word 128)) *)
  0x3d803007;       (* arm_STR Q7 X0 (Immediate_Offset (word 192)) *)
  0x4e952a80;       (* arm_TRN1 Q0 Q20 Q21 32 128 *)
  0x4e956a81;       (* arm_TRN2 Q1 Q20 Q21 32 128 *)
  0x4e972ac2;       (* arm_TRN1 Q2 Q22 Q23 32 128 *)
  0x4e976ac3;       (* arm_TRN2 Q3 Q22 Q23 32 128 *)
  0x4ec22804;       (* arm_TRN1 Q4 Q0 Q2 64 128 *)
  0x4ec32825;       (* arm_TRN1 Q5 Q1 Q3 64 128 *)
  0x4ec26806;       (* arm_TRN2 Q6 Q0 Q2 64 128 *)
  0x4ec36827;       (* arm_TRN2 Q7 Q1 Q3 64 128 *)
  0x3dc00420;       (* arm_LDR Q0 X1 (Immediate_Offset (word 16)) *)
  0x3dc01421;       (* arm_LDR Q1 X1 (Immediate_Offset (word 80)) *)
  0x3dc02422;       (* arm_LDR Q2 X1 (Immediate_Offset (word 144)) *)
  0x3dc03423;       (* arm_LDR Q3 X1 (Immediate_Offset (word 208)) *)
  0x6e201c84;       (* arm_EOR_VEC Q4 Q4 Q0 128 *)
  0x6e211ca5;       (* arm_EOR_VEC Q5 Q5 Q1 128 *)
  0x6e221cc6;       (* arm_EOR_VEC Q6 Q6 Q2 128 *)
  0x6e231ce7;       (* arm_EOR_VEC Q7 Q7 Q3 128 *)
  0x3d800404;       (* arm_STR Q4 X0 (Immediate_Offset (word 16)) *)
  0x3d801405;       (* arm_STR Q5 X0 (Immediate_Offset (word 80)) *)
  0x3d802406;       (* arm_STR Q6 X0 (Immediate_Offset (word 144)) *)
  0x3d803407;       (* arm_STR Q7 X0 (Immediate_Offset (word 208)) *)
  0x4e992b00;       (* arm_TRN1 Q0 Q24 Q25 32 128 *)
  0x4e996b01;       (* arm_TRN2 Q1 Q24 Q25 32 128 *)
  0x4e9b2b42;       (* arm_TRN1 Q2 Q26 Q27 32 128 *)
  0x4e9b6b43;       (* arm_TRN2 Q3 Q26 Q27 32 128 *)
  0x4ec22804;       (* arm_TRN1 Q4 Q0 Q2 64 128 *)
  0x4ec32825;       (* arm_TRN1 Q5 Q1 Q3 64 128 *)
  0x4ec26806;       (* arm_TRN2 Q6 Q0 Q2 64 128 *)
  0x4ec36827;       (* arm_TRN2 Q7 Q1 Q3 64 128 *)
  0x3dc00820;       (* arm_LDR Q0 X1 (Immediate_Offset (word 32)) *)
  0x3dc01821;       (* arm_LDR Q1 X1 (Immediate_Offset (word 96)) *)
  0x3dc02822;       (* arm_LDR Q2 X1 (Immediate_Offset (word 160)) *)
  0x3dc03823;       (* arm_LDR Q3 X1 (Immediate_Offset (word 224)) *)
  0x6e201c84;       (* arm_EOR_VEC Q4 Q4 Q0 128 *)
  0x6e211ca5;       (* arm_EOR_VEC Q5 Q5 Q1 128 *)
  0x6e221cc6;       (* arm_EOR_VEC Q6 Q6 Q2 128 *)
  0x6e231ce7;       (* arm_EOR_VEC Q7 Q7 Q3 128 *)
  0x3d800804;       (* arm_STR Q4 X0 (Immediate_Offset (word 32)) *)
  0x3d801805;       (* arm_STR Q5 X0 (Immediate_Offset (word 96)) *)
  0x3d802806;       (* arm_STR Q6 X0 (Immediate_Offset (word 160)) *)
  0x3d803807;       (* arm_STR Q7 X0 (Immediate_Offset (word 224)) *)
  0x4e9d2b80;       (* arm_TRN1 Q0 Q28 Q29 32 128 *)
  0x4e9d6b81;       (* arm_TRN2 Q1 Q28 Q29 32 128 *)
  0x4e9f2bc2;       (* arm_TRN1 Q2 Q30 Q31 32 128 *)
  0x4e9f6bc3;       (* arm_TRN2 Q3 Q30 Q31 32 128 *)
  0x4ec22804;       (* arm_TRN1 Q4 Q0 Q2 64 128 *)
  0x4ec32825;       (* arm_TRN1 Q5 Q1 Q3 64 128 *)
  0x4ec26806;       (* arm_TRN2 Q6 Q0 Q2 64 128 *)
  0x4ec36827;       (* arm_TRN2 Q7 Q1 Q3 64 128 *)
  0x3dc00c20;       (* arm_LDR Q0 X1 (Immediate_Offset (word 48)) *)
  0x3dc01c21;       (* arm_LDR Q1 X1 (Immediate_Offset (word 112)) *)
  0x3dc02c22;       (* arm_LDR Q2 X1 (Immediate_Offset (word 176)) *)
  0x3dc03c23;       (* arm_LDR Q3 X1 (Immediate_Offset (word 240)) *)
  0x6e201c84;       (* arm_EOR_VEC Q4 Q4 Q0 128 *)
  0x6e211ca5;       (* arm_EOR_VEC Q5 Q5 Q1 128 *)
  0x6e221cc6;       (* arm_EOR_VEC Q6 Q6 Q2 128 *)
  0x6e231ce7;       (* arm_EOR_VEC Q7 Q7 Q3 128 *)
  0x3d800c04;       (* arm_STR Q4 X0 (Immediate_Offset (word 48)) *)
  0x3d801c05;       (* arm_STR Q5 X0 (Immediate_Offset (word 112)) *)
  0x3d802c06;       (* arm_STR Q6 X0 (Immediate_Offset (word 176)) *)
  0x3d803c07;       (* arm_STR Q7 X0 (Immediate_Offset (word 240)) *)
  0xa8c15bf5;       (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  0xa8c153f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC =
  ARM_MK_EXEC_RULE chacha20_poly1305_4block_xor_hash_mc;;

(* ------------------------------------------------------------------------- *)
(* Poly1305 block tactics.                                                   *)
(* ------------------------------------------------------------------------- *)

let POLY1305_BLOCKS_STEP = prove
 (`!r h l b g v.
        g MOD poly1305_p = poly1305_blocks r h l MOD poly1305_p /\
        v MOD poly1305_p =
        ((g + val(b:int128) + 2 EXP 128) * r) MOD poly1305_p
        ==> v MOD poly1305_p =
            poly1305_blocks r h (APPEND l [b]) MOD poly1305_p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[POLY1305_BLOCKS_APPEND; poly1305_blocks; MOD_MOD_REFL] THEN
  REWRITE_TAC[GSYM CONG] THEN CONV_TAC NUMBER_RULE);;

let POLY1305_FOLD_LEMMA = prove
 (`!g b c s r v p k:num.
        g + b + c = s /\ s * r = v + p * k
        ==> v MOD p = ((g + b + c) * r) MOD p`,
  REWRITE_TAC[GSYM CONG] THEN CONV_TAC NUMBER_RULE);;

(* ARITH_TAC using only the assumptions about numbers, words and bits        *)

let POLY1305_ARITH_TAC =
  let ok ty = mem ty [`:num`; `:int64`; `:int128`; `:bool`] in
  W(fun (asl,w) ->
    MAP_EVERY (fun (_,th) ->
      if forall (ok o type_of) (frees(concl th)) && not(is_eq(concl th) &&
         type_of(lhs(concl th)) = `:real`)
      then MP_TAC th else ALL_TAC) asl) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;;

let POLY1305_ARM_BLOCK_ACCS =
  [2;3;4;5;7;9;10;11;13;14;15;17;18;21;22;26;27;28];;

(* Simulate the 28 instructions of a Poly1305 block from step b, where       *)
(* word_join mhi mlo = blk is the block read, and conclude                   *)
(*   val o2 < 8 /\                                                           *)
(*   ((g + val blk + 2^128) * r) MOD p =                                     *)
(*   (val o0 + 2^64 * val o1 + 2^128 * val o2) MOD p                         *)
(* with g the accumulator in X6-X8 before the block and o0-o2 after it.      *)
(* Needs val g2 < 8, val r0 < 2^60, 4 * kr = val r1, kr < 2^58 and           *)
(* 5 * kr = val sr1 in the assumptions, the bounds as plain numerals and     *)
(* the equations that way round so the simulation does not use them.         *)

let POLY1305_ARM_BLOCK_STEPS execth b blk mlo mhi =
  let n k = string_of_int(b - 1 + k) in
  let sm k = "(sum_s" ^ n k ^ ":int64)"
  and cr k = "(carry_s" ^ n k ^ ":bool)" in
  let pt s = parse_term s in
  let prev = mk_var("s" ^ string_of_int(b - 1),`:armstate`) in
  let regval r (asl,w) =
    rhs(concl(snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c &&
      lhs c = list_mk_comb(`read:(armstate,int64)component->armstate->int64`,
                           [r; prev]))
     asl))) in
  fun (asl,w as gl) ->
  let i0 = regval `X6` gl and i1 = regval `X7` gl and i2 = regval `X8` gl in
  let ps t = "(" ^ string_of_term t ^ ")" in
  let g = "(val(" ^ ps i0 ^ ":int64) + 2 EXP 64 * val(" ^ ps i1 ^
          ":int64) + 2 EXP 128 * val(" ^ ps i2 ^ ":int64))" in
  let bl = "(" ^ ps blk ^ ":int128)" in
  let lo = "(" ^ ps mlo ^ ":int64)" and hi = "(" ^ ps mhi ^ ":int64)" in
  let rr = "(val(r0:int64) + 2 EXP 64 * val(r1:int64))" in
  let accs = map (fun k -> b - 1 + k) POLY1305_ARM_BLOCK_ACCS in
  let e2 = sm 22 and c3 = cr 4 and c2 = cr 3 in
  let ssum = "(val" ^ sm 2 ^ " + 2 EXP 64 * val" ^ sm 3 ^
             " + 2 EXP 128 * val" ^ sm 4 ^ ")"
  and osum = "(val" ^ sm 26 ^ " + 2 EXP 64 * val" ^ sm 27 ^
             " + 2 EXP 128 * val" ^ sm 28 ^ ")"
  and kk = "(kr * (val" ^ sm 3 ^ " + 2 EXP 64 * val" ^ sm 4 ^ ") + val" ^
           e2 ^ " DIV 4)" in
  [ARM_ACCSTEPS_TAC execth accs (b--(b+27));
   SUBGOAL_THEN (pt("~" ^ c3 ^ " /\\ val" ^ sm 4 ^ " <= 9"))
     STRIP_ASSUME_TAC THENL
    [FIRST_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
       free_in (pt c3) (lhs(concl th)))) THEN
     REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
     BOOL_CASES_TAC (pt c3) THEN BOOL_CASES_TAC (pt c2) THEN
     REWRITE_TAC[BITVAL_CLAUSES] THEN POLY1305_ARITH_TAC;
     ALL_TAC];
   SUBGOAL_THEN
    (pt("val(word (0 + val" ^ sm 4 ^ " * val(sr1:int64)):int64) = val " ^
        sm 4 ^ " * val(sr1:int64) /\\ val(word (0 + val" ^ sm 4 ^
        " * val(r0:int64)):int64) = val " ^ sm 4 ^ " * val(r0:int64)"))
    (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
    [REWRITE_TAC[ADD_CLAUSES; VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THEN
     MATCH_MP_TAC MOD_LT THENL
      [TRANS_TAC LET_TRANS `9 * val(sr1:int64)`;
       TRANS_TAC LET_TRANS `9 * val(r0:int64)`] THEN
     ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN POLY1305_ARITH_TAC;
     ALL_TAC];
   W(fun gl ->
    let r1th = SYM(POLY1305_ASSUM_BY `4 * kr = val(r1:int64)` gl)
    and sr1th = SYM(POLY1305_ASSUM_BY `5 * kr = val(sr1:int64)` gl)
    and c3th = POLY1305_ASSUM_BY (pt("~" ^ c3)) gl in
    RULE_ASSUM_TAC(fun th -> if poly1305_is_acc th then
        REWRITE_RULE[r1th; sr1th; c3th; BITVAL_CLAUSES;
                     GSYM REAL_OF_NUM_MUL] th
        else th));
   SUBGOAL_THEN
    (pt("&(val(" ^ ps i2 ^ ":int64)) <= &7 /\\ &kr <= &(2 EXP 58 - 1) /\\ " ^
        "&(val(r0:int64)) <= &(2 EXP 60 - 1) /\\ &(val" ^ sm 4 ^ ") <= &9"))
   MP_TAC THENL
    [REWRITE_TAC[REAL_OF_NUM_LE] THEN POLY1305_ARITH_TAC; ALL_TAC];
   DISCH_THEN(fun bth ->
     let boths = map (CONV_RULE NUM_REDUCE_CONV) (CONJUNCTS bth) in
     ACCUMULATOR_ASSUM_LIST(fun ths ->
       let dec = GEN_DECARRY_RULE boths ths in
       let eth = (PURE_REWRITE_CONV dec THENC REAL_POLY_CONV)
                 (pt("&(val" ^ e2 ^ ")")) in
       let bth = BOUNDER_RULE boths (rhs(concl eth)) in
       MAP_EVERY ASSUME_TAC dec THEN MP_TAC(CONJ eth bth)));
   DISCH_THEN(fun th ->
     SUBGOAL_THEN (pt("val" ^ e2 ^ " <= 13835058055282163712")) ASSUME_TAC THENL
      [REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN CONV_TAC NUM_REDUCE_CONV THEN
       MP_TAC th THEN REAL_ARITH_TAC;
       ALL_TAC]);
   MP_TAC(SPECL [pt("val" ^ e2); `4`] DIVISION) THEN
   CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC;
   SUBGOAL_THEN
    (pt("val(word_and " ^ e2 ^ " (word 3):int64) = val " ^ e2 ^ " MOD 4 /\\ " ^
        "val(word_add (word_ushr " ^ e2 ^ " 2) (word_shl (word_ushr " ^
        e2 ^ " 2) 2):int64) = 5 * val " ^ e2 ^ " DIV 4"))
   (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
    [CONJ_TAC THENL
      [REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 2 - 1`)] THEN
       REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN CONV_TAC NUM_REDUCE_CONV;
       REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_USHR; VAL_WORD_SHL; DIMINDEX_64] THEN
       CONV_TAC NUM_REDUCE_CONV THEN
       SUBGOAL_THEN
        (pt("(4 * val" ^ e2 ^ " DIV 4) MOD 18446744073709551616 = 4 * val " ^
            e2 ^ " DIV 4"))
       SUBST1_TAC THENL
        [MATCH_MP_TAC MOD_LT THEN POLY1305_ARITH_TAC; ALL_TAC] THEN
       MATCH_MP_TAC(MESON[MOD_LT] `x < n /\ y = x ==> y MOD n = x`) THEN
       POLY1305_ARITH_TAC];
     ALL_TAC];
   SUBGOAL_THEN (pt("val" ^ sm 28 ^ " < 8")) ASSUME_TAC THENL
    [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      pt("&(val" ^ sm 28 ^ ") = &(val " ^ e2 ^ " MOD 4) + &(bitval " ^
         cr 27 ^ ")"))) THEN
     REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
     MP_TAC(ISPEC (pt(cr 27)) BITVAL_BOUND) THEN POLY1305_ARITH_TAC;
     ALL_TAC];
   SUBGOAL_THEN (pt("val" ^ bl ^ " = val" ^ lo ^ " + 2 EXP 64 * val" ^ hi))
     ASSUME_TAC THENL
    [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
       concl th = pt("word_join " ^ hi ^ " " ^ lo ^ ":int128 = " ^ bl))) THEN
     REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
     MATCH_MP_TAC(MESON[MOD_LT] `x < n /\ y = x ==> y MOD n = x`) THEN
     MP_TAC(ISPEC (pt lo) VAL_BOUND_64) THEN
     MP_TAC(ISPEC (pt hi) VAL_BOUND_64) THEN ARITH_TAC;
     ALL_TAC];
   SUBGOAL_THEN (pt(g ^ " + val" ^ bl ^ " + 2 EXP 128 = " ^ ssum))
   ASSUME_TAC THENL
    [ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
     W(fun (asl,w) -> MP_TAC(end_itlist CONJ (filter (fun th ->
         poly1305_is_acc th &&
         exists (fun v -> free_in v (concl th)) [i0; i1; i2])
       (map snd asl)))) THEN
     REAL_ARITH_TAC;
     ALL_TAC];
   SUBGOAL_THEN (pt(ssum ^ " * " ^ rr ^ " = " ^ osum ^ " + poly1305_p * " ^ kk))
   ASSUME_TAC THENL
    [W(fun gl -> REWRITE_TAC
       [SYM(POLY1305_ASSUM_BY `4 * kr = val(r1:int64)` gl);
        POLY1305_P_CLAUSES]) THEN
     REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
     FIRST_ASSUM(MP_TAC o REWRITE_RULE[GSYM REAL_OF_NUM_CLAUSES] o
       check (fun th -> concl th =
         pt("val" ^ e2 ^ " = val " ^ e2 ^ " DIV 4 * 4 + val " ^ e2 ^
            " MOD 4"))) THEN
     W(fun (asl,w) -> MP_TAC(end_itlist CONJ
       (map (REWRITE_RULE[GSYM REAL_OF_NUM_CLAUSES])
        (filter (fun th -> poly1305_is_acc th ||
           can (term_match [] `&(bitval b) = &0`) (concl th))
         (map snd asl))))) THEN
     REAL_ARITH_TAC;
     ALL_TAC];
   SUBGOAL_THEN
    (pt(osum ^ " MOD poly1305_p = ((" ^ g ^ " + val" ^ bl ^
        " + 2 EXP 128) * " ^ rr ^ ") MOD poly1305_p"))
   ASSUME_TAC THENL
    [MATCH_MP_TAC POLY1305_FOLD_LEMMA THEN
     MAP_EVERY EXISTS_TAC [pt ssum; pt kk] THEN
     CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
     ALL_TAC];
   ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
   REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
     let c = concl th in
     c = pt(g ^ " + val" ^ bl ^ " + 2 EXP 128 = " ^ ssum) ||
     c = pt(ssum ^ " * " ^ rr ^ " = " ^ osum ^ " + poly1305_p * " ^ kk) ||
     c = pt("val" ^ bl ^ " = val" ^ lo ^ " + 2 EXP 64 * val" ^ hi)))) THEN
   FIRST_X_ASSUM(ASSUME_TAC o SYM o CONV_RULE NUM_REDUCE_CONV o check (fun th ->
     concl th = pt(osum ^ " MOD poly1305_p = ((" ^ g ^ " + val" ^ bl ^
                   " + 2 EXP 128) * " ^ rr ^ ") MOD poly1305_p")))];;

let POLY1305_ARM_BLOCK_TAC execth b blk mlo mhi gl =
  EVERY (POLY1305_ARM_BLOCK_STEPS execth b blk mlo mhi gl) gl;;

let POLY1305_CLOSE_TAC =
  FIRST_ASSUM(fun th -> let th' = CONV_RULE(TRY_CONV NUM_REDUCE_CONV) th in
     ACCEPT_TAC th' ORELSE ACCEPT_TAC(SYM th'));;

let POLY1305_READ_BLOCKS_TAC bound s js =
  FIRST_ASSUM(fun th -> if is_forall(concl th) then
    let hmth = ASSUME(subst [s,`s:armstate`]
      `read (memory :> bytes (hm,256)) s = num_of_wordlist (ms:int128 list)`) in
    let f j = MP (SPECL [j; s] th)
      (CONJ hmth (bound (mk_binop `(<):num->num->bool` j `16`))) in
    MAP_EVERY (MP_TAC o f) js
    else NO_TAC);;

let POLY1305_NUM_BOUND t = EQT_ELIM(NUM_REDUCE_CONV t);;
let POLY1305_I_BOUND t = UNDISCH(ARITH_RULE(mk_imp(`i < 10`, t)));;

(* Read block jt at state s, rewrite its address with mpth (or not), split   *)
(* into halves and abbreviate the block and the halves.                      *)

let POLY1305_BLOCK_READ_TAC bound rw s jt blk mlo mhi =
  POLY1305_READ_BLOCKS_TAC bound s [jt] THEN
  REWRITE_TAC rw THEN
  CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_ADD_0; el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN(fun th ->
    let l,r = dest_eq(concl th) in
    let hi = rand(rator l) and lo = rand l in
    MP_TAC th THEN ABBREV_TAC(mk_eq(blk,r)) THEN
    ABBREV_TAC(mk_eq(mlo,lo)) THEN ABBREV_TAC(mk_eq(mhi,hi)) THEN
    DISCH_TAC);;

let CHACHA20_POLY1305_FINALE_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(GEN_REWRITE_RULE (TRY_CONV o REDEPTH_CONV)
   [el 0 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);
    el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);
    el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)]) THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
  ASM_REWRITE_TAC[WORD_XOR_SYM];;

(* Add the last three Poly1305 blocks, store the accumulator, transpose and  *)
(* XOR with the input.                                                       *)

let CHACHA20_POLY1305_4BLOCK_FINALE_TAC =
  ENSURES_INIT_TAC "s0" THEN MEMORY_128_FROM_32_TAC "inp" 0 16 THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  CHACHA20_STEPS_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC (1--16) THEN
  POLY1305_BLOCK_READ_TAC POLY1305_NUM_BOUND [] `s16:armstate` `13`
   `blkA:int128` `mloA:int64` `mhiA:int64` THEN
  POLY1305_ARM_BLOCK_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC 17
    `blkA:int128` `mloA:int64` `mhiA:int64` THEN
  CHACHA20_STEPS_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC (45--60) THEN
  POLY1305_BLOCK_READ_TAC POLY1305_NUM_BOUND [] `s60:armstate` `14`
   `blkB:int128` `mloB:int64` `mhiB:int64` THEN
  POLY1305_ARM_BLOCK_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC 61
    `blkB:int128` `mloB:int64` `mhiB:int64` THEN
  CHACHA20_STEPS_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC (89--104) THEN
  POLY1305_BLOCK_READ_TAC POLY1305_NUM_BOUND [] `s104:armstate` `15`
   `blkC:int128` `mloC:int64` `mhiC:int64` THEN
  POLY1305_ARM_BLOCK_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC 105
    `blkC:int128` `mloC:int64` `mhiC:int64` THEN
  CHACHA20_STEPS_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC (133--214) THEN
  SUBGOAL_THEN `list_of_seq (\j. EL j (ms:int128 list)) 16 = ms`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM(ASSUME `LENGTH(ms:int128 list) = 16`)] THEN
    MATCH_ACCEPT_TAC LIST_OF_SEQ_EQ_SELF;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(sum_s130:int64) + 18446744073709551616 * val(sum_s131:int64) +
     340282366920938463463374607431768211456 * val(sum_s132:int64)) MOD
    poly1305_p =
    poly1305_blocks (val(r0:int64) + 18446744073709551616 * val(r1:int64))
     (val(h0:int64) + 18446744073709551616 * val(h1:int64) +
      340282366920938463463374607431768211456 * val(h2:int64))
     ms MOD poly1305_p`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[num_CONV `16`; num_CONV `15`; num_CONV `14`; list_of_seq] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[ASSUME `EL 13 (ms:int128 list) = blkA`;
                ASSUME `EL 14 (ms:int128 list) = blkB`;
                ASSUME `EL 15 (ms:int128 list) = blkC`] THEN
    MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
    EXISTS_TAC `val(sum_s86:int64) + 2 EXP 64 * val(sum_s87:int64) +
                2 EXP 128 * val(sum_s88:int64)` THEN
    CONJ_TAC THENL
     [ALL_TAC; CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN POLY1305_CLOSE_TAC] THEN
    MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
    EXISTS_TAC `val(sum_s42:int64) + 2 EXP 64 * val(sum_s43:int64) +
                2 EXP 128 * val(sum_s44:int64)` THEN
    CONJ_TAC THENL
     [ALL_TAC; CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN POLY1305_CLOSE_TAC] THEN
    MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
    EXISTS_TAC `val(g0:int64) + 2 EXP 64 * val(g1:int64) +
                2 EXP 128 * val(g2:int64)` THEN
    CONJ_TAC THEN CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN
    POLY1305_CLOSE_TAC;
    ALL_TAC] THEN
  CHACHA20_POLY1305_FINALE_TAC THEN
  MP_TAC(ISPEC `sum_s130:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `sum_s131:int64` VAL_BOUND_64) THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    concl th = `val(sum_s132:int64) < 8`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* Correctness of the core, without the stack frame.                         *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_POLY1305_4BLOCK_XOR_HASH_CORRECT = time prove
 (`!out inp key ctr st hm m k counter nonce h r ms pc.
    ALL (nonoverlapping (st,24))
        [(word pc,LENGTH chacha20_poly1305_4block_xor_hash_mc);
         (inp,256); (out,256)] /\
    nonoverlapping (word pc,LENGTH chacha20_poly1305_4block_xor_hash_mc)
                   (out,256) /\
    (out = inp \/ nonoverlapping (out,256) (inp,256)) /\
    h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
    LENGTH ms = 16
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                chacha20_poly1305_4block_xor_hash_mc /\
              read PC s = word(pc + 0x8) /\
              C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
              wordlist_from_memory(inp,64) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce /\
              bignum_from_memory(st,3) s = h /\
              bignum_from_memory(word_add st (word 24),2) s = r /\
              read (memory :> bytes(hm,256)) s = num_of_wordlist ms)
         (\s. read PC s = word(pc + 0x7b8) /\
              wordlist_from_memory(out,64) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 4) /\
              bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
              bignum_from_memory(st,3) s MOD poly1305_p =
              poly1305_blocks r h ms MOD poly1305_p)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X19; X20; X21] ,,
          MAYCHANGE [memory :> bytes(out,256); memory :> bytes(st,24)])`,
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `inp:int64`; `key:int64`; `ctr:int64`; `st:int64`;
    `hm:int64`; `m:int32 list`; `k:int32 list`; `counter:int32`;
    `nonce:int32 list`; `h:num`; `r:num`; `ms:int128 list`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; ALL; NONOVERLAPPING_CLAUSES;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              fst CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC
   `LENGTH(m:int32 list) = 64 /\ LENGTH(k:int32 list) = 8 /\
    LENGTH(nonce:int32 list) = 3`
  THENL
   [FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);
    ENSURES_INIT_TAC "s0" THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:int32 list->num`)) THEN
    CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN
    REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
  REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
  GHOST_INTRO_TAC `h0:int64` `read (memory :> bytes64 st)` THEN
  GHOST_INTRO_TAC `h1:int64`
   `read (memory :> bytes64 (word_add st (word 8)))` THEN
  GHOST_INTRO_TAC `h2:int64`
   `read (memory :> bytes64 (word_add st (word 16)))` THEN
  GHOST_INTRO_TAC `r0:int64`
   `read (memory :> bytes64 (word_add st (word 24)))` THEN
  GHOST_INTRO_TAC `r1:int64`
   `read (memory :> bytes64 (word_add st (word 32)))` THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_var(rhs(concl th)) &&
                     type_of(rhs(concl th)) = `:num`))) THEN
  SUBGOAL_THEN `val(h2:int64) < 8` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_binary "<" o concl)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (CONV_RULE NUM_REDUCE_CONV POLY1305_CLAMPED_LIMBS)) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `kr:num` o REWRITE_RULE[divides] o
    check (can (term_match [] `4 divides n`) o concl)) THEN
  SUBGOAL_THEN `kr < 288230376151711744` ASSUME_TAC THENL
   [UNDISCH_TAC `val(r1:int64) < 1152921504606846976` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `sr1:int64 = word_add r1 (word_ushr r1 2)` THEN
  SUBGOAL_THEN `5 * kr = val(sr1:int64)` ASSUME_TAC THENL
   [EXPAND_TAC "sr1" THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_USHR; DIMINDEX_64] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[ARITH_RULE `2 EXP 2 = 4`; DIV_MULT; ARITH_EQ] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MESON[MOD_LT] `x < n /\ y = x ==> y MOD n = x`) THEN
    POLY1305_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> concl th = `val(r1:int64) = 4 * kr`)) THEN
  MP_TAC(SPECL [`hm:int64`; `16`; `ms:int128 list`] POLY1305_READ_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ENSURES_WHILE_PUP_TAC `10` `pc + 0x22c` `pc + 0x460`
  `\i s.
        (read X0 s = out /\ read X1 s = inp /\ read X2 s = key /\
         read X3 s = ctr /\ read X21 s = word(10 - i) /\
         read (memory :> bytes32 key) s = EL 0 k /\
         read (memory :> bytes32 (word_add key (word 4))) s = EL 1 k /\
         read (memory :> bytes32 (word_add key (word 8))) s = EL 2 k /\
         read (memory :> bytes32 (word_add key (word 12))) s = EL 3 k /\
         read (memory :> bytes32 (word_add key (word 16))) s = EL 4 k /\
         read (memory :> bytes32 (word_add key (word 20))) s = EL 5 k /\
         read (memory :> bytes32 (word_add key (word 24))) s = EL 6 k /\
         read (memory :> bytes32 (word_add key (word 28))) s = EL 7 k /\
         read (memory :> bytes32 ctr) s = counter /\
         read (memory :> bytes32 (word_add ctr (word 4))) s = EL 0 nonce /\
         read (memory :> bytes32 (word_add ctr (word 8))) s = EL 1 nonce /\
         read (memory :> bytes32 (word_add ctr (word 12))) s = EL 2 nonce /\
         read Q4 s = word 0x0e0d0c0f0a09080b0605040702010003 /\
         read Q7 s = word 0x00000003000000020000000100000000 /\
         wordlist_from_memory(inp,64) s = (m:int32 list) /\
         read Q16 s = chacha20_4lanes k counter nonce i 0 /\
         read Q17 s = chacha20_4lanes k counter nonce i 1 /\
         read Q18 s = chacha20_4lanes k counter nonce i 2 /\
         read Q19 s = chacha20_4lanes k counter nonce i 3 /\
         read Q20 s = chacha20_4lanes k counter nonce i 4 /\
         read Q21 s = chacha20_4lanes k counter nonce i 5 /\
         read Q22 s = chacha20_4lanes k counter nonce i 6 /\
         read Q23 s = chacha20_4lanes k counter nonce i 7 /\
         read Q24 s = chacha20_4lanes k counter nonce i 8 /\
         read Q25 s = chacha20_4lanes k counter nonce i 9 /\
         read Q26 s = chacha20_4lanes k counter nonce i 10 /\
         read Q27 s = chacha20_4lanes k counter nonce i 11 /\
         read Q28 s = chacha20_4lanes k counter nonce i 12 /\
         read Q29 s = chacha20_4lanes k counter nonce i 13 /\
         read Q30 s = chacha20_4lanes k counter nonce i 14 /\
         read Q31 s = chacha20_4lanes k counter nonce i 15 /\
         read X4 s = st /\
         read X5 s = word_add hm (word(16 * (i + 3))) /\
         read X9 s = r0 /\ read X10 s = r1 /\ read X11 s = sr1 /\
         read X12 s = word 1 /\
         read (memory :> bytes(hm,256)) s = num_of_wordlist ms /\
         val(read X8 s) < 8 /\
         (val(read X6 s) + 18446744073709551616 * val(read X7 s) +
          340282366920938463463374607431768211456 * val(read X8 s)) MOD
         poly1305_p =
         poly1305_blocks (val(r0:int64) + 18446744073709551616 * val(r1:int64))
          (val(h0:int64) + 18446744073709551616 * val(h1:int64) +
           340282366920938463463374607431768211456 * val(h2:int64))
          (list_of_seq (\j. EL j (ms:int128 list)) (i + 3)) MOD
         poly1305_p) /\
        (read ZF s <=> i = 10)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization: ChaCha setup and the first three Poly1305 blocks ***)

    REWRITE_TAC[chacha20_4lanes; chacha20_doublerounds] THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_8
     (ASSUME `LENGTH(k:int32 list) = 8`)) THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_3
     (ASSUME `LENGTH(nonce:int32 list) = 3`)) THEN
    REWRITE_TAC[chacha20_init; chacha20_constants; APPEND] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    CHACHA20_EXPAND_INPUT_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC (1--21) THEN
    POLY1305_BLOCK_READ_TAC POLY1305_NUM_BOUND [] `s21:armstate` `0`
     `blk0:int128` `mlo0:int64` `mhi0:int64` THEN
    POLY1305_ARM_BLOCK_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC 22
      `blk0:int128` `mlo0:int64` `mhi0:int64` THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC (50--67) THEN
    POLY1305_BLOCK_READ_TAC POLY1305_NUM_BOUND [] `s67:armstate` `1`
     `blk1:int128` `mlo1:int64` `mhi1:int64` THEN
    POLY1305_ARM_BLOCK_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC 68
      `blk1:int128` `mlo1:int64` `mhi1:int64` THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC (96--108) THEN
    POLY1305_BLOCK_READ_TAC POLY1305_NUM_BOUND [] `s108:armstate` `2`
     `blk2:int128` `mlo2:int64` `mhi2:int64` THEN
    POLY1305_ARM_BLOCK_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC 109
      `blk2:int128` `mlo2:int64` `mhi2:int64` THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC [137] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
    CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; list_of_seq] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
    EXISTS_TAC `val(sum_s93:int64) + 2 EXP 64 * val(sum_s94:int64) +
                2 EXP 128 * val(sum_s95:int64)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[ARITH_RULE `SUC(SUC 0) = 2`] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN POLY1305_CLOSE_TAC] THEN
    MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
    EXISTS_TAC `val(sum_s47:int64) + 2 EXP 64 * val(sum_s48:int64) +
                2 EXP 128 * val(sum_s49:int64)` THEN
    CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[GSYM ONE] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN POLY1305_CLOSE_TAC] THEN
    MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
    EXISTS_TAC `val(h0:int64) + 2 EXP 64 * val(h1:int64) +
                2 EXP 128 * val(h2:int64)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[poly1305_blocks] THEN CONV_TAC NUM_REDUCE_CONV;
      CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN POLY1305_CLOSE_TAC];

    (*** One double round on all four blocks and one Poly1305 block ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[chacha20_4lanes; GSYM ADD1;
                CONJUNCT2 chacha20_doublerounds] THEN
    MAP_EVERY (fun b ->
      ABBREV_TAC(subst [mk_var("y"^string_of_int b,`:int32 list`),
                        `y:int32 list`;
                        mk_small_numeral b,`b:num`]
       `y = chacha20_doublerounds i
              (chacha20_init k (word_add counter (word b)) nonce)`))
     [0;1;2;3] THEN
    REWRITE_TAC[CHACHA20_DOUBLEROUND_EXPLICIT] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    CHACHA20_EXPAND_INPUT_TAC THEN
    GHOST_INTRO_TAC `g0:int64` `read X6` THEN
    GHOST_INTRO_TAC `g1:int64` `read X7` THEN
    GHOST_INTRO_TAC `g2:int64` `read X8` THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(fun th -> let c = concl th in
      if is_eq c && is_var(rhs c) then th else
      REWRITE_RULE[ASSUME `read X6 s0 = g0`;
        ASSUME `read X7 s0 = g1`; ASSUME `read X8 s0 = g2`] th) THEN
    ABBREV_TAC `mp = word_add (hm:int64) (word(16 * (i + 3)))` THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC (1--56) THEN
    POLY1305_BLOCK_READ_TAC POLY1305_I_BOUND
     [ASSUME `word_add (hm:int64) (word(16 * (i + 3))) = mp`]
     `s56:armstate` `i + 3` `blkA:int128` `mloA:int64` `mhiA:int64` THEN
    POLY1305_ARM_BLOCK_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC 57
      `blkA:int128` `mloA:int64` `mhiA:int64` THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC (85--141) THEN
    SUBGOAL_THEN
     `word_add mp (word 16) = word_add (hm:int64) (word(16 * (SUC i + 3)))`
    ASSUME_TAC THENL
     [EXPAND_TAC "mp" THEN
      REWRITE_TAC[ARITH_RULE `16 * (SUC i + 3) = 16 * (i + 3) + 16`;
                  WORD_ADD; WORD_ADD_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(val(sum_s82:int64) + 18446744073709551616 * val(sum_s83:int64) +
       340282366920938463463374607431768211456 * val(sum_s84:int64)) MOD
      poly1305_p =
      poly1305_blocks (val(r0:int64) + 18446744073709551616 * val(r1:int64))
       (val(h0:int64) + 18446744073709551616 * val(h1:int64) +
        340282366920938463463374607431768211456 * val(h2:int64))
       (list_of_seq (\j. EL j (ms:int128 list)) (SUC i + 3)) MOD
      poly1305_p`
    ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `SUC i + 3 = SUC(i + 3)`; list_of_seq] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[ASSUME `EL (i + 3) (ms:int128 list) = blkA`] THEN
      MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
      EXISTS_TAC `val(g0:int64) + 2 EXP 64 * val(g1:int64) +
                  2 EXP 128 * val(g2:int64)` THEN
      CONJ_TAC THEN CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN
      POLY1305_CLOSE_TAC;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    SIMP_TAC[MOD_LT; ARITH_RULE `10 - i < 2 EXP 64`;
             ARITH_RULE `10 - SUC i < 2 EXP 64`;
             ARITH_RULE `1 < 2 EXP 64`] THEN
    ASM_ARITH_TAC;

    (*** The loop-back branch ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    CHACHA20_EXPAND_INPUT_TAC THEN
    ARM_SIM_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC [1];

    (*** The last three Poly1305 blocks and the ChaCha finale ***)

    GHOST_INTRO_TAC `g0:int64` `read X6` THEN
    GHOST_INTRO_TAC `g1:int64` `read X7` THEN
    GHOST_INTRO_TAC `g2:int64` `read X8` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    RULE_ASSUM_TAC(fun th ->
      if can (find_term (can (term_match [] `list_of_seq f n`))) (concl th)
      then CONV_RULE(TRY_CONV NUM_REDUCE_CONV) th else th) THEN
    REWRITE_TAC[chacha20_4lanes; CHACHA20_KEYSTREAM_4; chacha20_block] THEN
    REWRITE_TAC[CONJUNCT1 chacha20_doublerounds] THEN
    MAP_EVERY (fun b ->
      ABBREV_TAC(subst [mk_var("z"^string_of_int b,`:int32 list`),
                        `z:int32 list`;
                        mk_small_numeral b,`b:num`]
       `z = chacha20_doublerounds 10
              (chacha20_init k (word_add counter (word b)) nonce)`))
     [0;1;2;3] THEN
    SUBGOAL_THEN
     `LENGTH(z0:int32 list) = 16 /\ LENGTH(z1:int32 list) = 16 /\
      LENGTH(z2:int32 list) = 16 /\ LENGTH(z3:int32 list) = 16`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["z0"; "z1"; "z2"; "z3"] THEN
      ASM_SIMP_TAC[LENGTH_CHACHA20_DOUBLEROUNDS; LENGTH_CHACHA20_INIT];
      ALL_TAC] THEN
    MAP_EVERY (fun v ->
      SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_16
       (ASSUME(subst [mk_var(v,`:int32 list`),`z:int32 list`]
                `LENGTH(z:int32 list) = 16`))))
     ["z0"; "z1"; "z2"; "z3"] THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_8
     (ASSUME `LENGTH(k:int32 list) = 8`)) THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_3
     (ASSUME `LENGTH(nonce:int32 list) = 3`)) THEN
    REWRITE_TAC[chacha20_init; chacha20_constants; APPEND; MAP2] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_64
     (ASSUME `LENGTH(m:int32 list) = 64`)) THEN
    REWRITE_TAC[MAP2] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    REWRITE_TAC[CONS_11] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o
                  check (is_disj o concl)) THEN
    CHACHA20_POLY1305_4BLOCK_FINALE_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, with the stack frame and return.           *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_POLY1305_4BLOCK_XOR_HASH_SUBROUTINE_CORRECT = time prove
 (`!out inp key ctr st hm m k counter nonce h r ms
     pc stackpointer returnaddress.
    aligned 16 stackpointer /\
    ALL (nonoverlapping (word_sub stackpointer (word 32),32))
        [(word pc,LENGTH chacha20_poly1305_4block_xor_hash_mc);
         (inp,256); (key,32); (ctr,16); (st,40); (hm,256); (out,256)] /\
    ALL (nonoverlapping (st,24))
        [(word pc,LENGTH chacha20_poly1305_4block_xor_hash_mc);
         (inp,256); (out,256)] /\
    nonoverlapping (word pc,LENGTH chacha20_poly1305_4block_xor_hash_mc)
                   (out,256) /\
    (out = inp \/ nonoverlapping (out,256) (inp,256)) /\
    h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
    LENGTH ms = 16
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                chacha20_poly1305_4block_xor_hash_mc /\
              read PC s = word pc /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
              wordlist_from_memory(inp,64) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce /\
              bignum_from_memory(st,3) s = h /\
              bignum_from_memory(word_add st (word 24),2) s = r /\
              read (memory :> bytes(hm,256)) s = num_of_wordlist ms)
         (\s. read PC s = returnaddress /\
              wordlist_from_memory(out,64) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 4) /\
              bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
              bignum_from_memory(st,3) s MOD poly1305_p =
              poly1305_blocks r h ms MOD poly1305_p)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,256); memory :> bytes(st,24);
                     memory :> bytes(word_sub stackpointer (word 32),32)])`,
  let TWEAK_CONV =
    ONCE_DEPTH_CONV
     (WORDLIST_FROM_MEMORY_CONV THENC
      ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) in
  REWRITE_TAC[fst CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC] THEN
  CONV_TAC TWEAK_CONV THEN
  ARM_ADD_RETURN_STACK_TAC CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC
    (CONV_RULE TWEAK_CONV
      (REWRITE_RULE[fst CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC]
        CHACHA20_POLY1305_4BLOCK_XOR_HASH_CORRECT))
    `[X19;X20;X21;X22]` 32);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "chacha20_poly1305_4block_xor_hash" subroutine_signatures)
    CHACHA20_POLY1305_4BLOCK_XOR_HASH_SUBROUTINE_CORRECT
    CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC;;

let CHACHA20_POLY1305_4BLOCK_XOR_HASH_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e out inp key ctr st hm h r ms pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (word_sub stackpointer (word 32),32))
           [word pc,LENGTH chacha20_poly1305_4block_xor_hash_mc; inp,256;
            key,32; ctr,16; st,40; hm,256; out,256] /\
           ALL (nonoverlapping (st,24))
           [word pc,LENGTH chacha20_poly1305_4block_xor_hash_mc; inp,256;
            out,256] /\
           nonoverlapping
           (word pc,LENGTH chacha20_poly1305_4block_xor_hash_mc)
           (out,256) /\
           (out = inp \/ nonoverlapping (out,256) (inp,256)) /\
           h < 8 * 2 EXP 128 /\
           val (poly1305_clamp (word r)) = r /\
           LENGTH (ms:int128 list) = 16
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                    chacha20_poly1305_4block_xor_hash_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events inp key ctr hm out st pc
                         (word_sub stackpointer (word 32))
                         returnaddress /\
                         memaccess_inbounds e2
                         [inp,256; key,32; ctr,16; st,40; hm,256; out,256;
                          st,24; word_sub stackpointer (word 32),32]
                         [out,256; st,24; word_sub stackpointer (word 32),32]))
               (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
    CHACHA20_POLY1305_4BLOCK_XOR_HASH_EXEC);;
