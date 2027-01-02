(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* ChaCha20 encryption of four blocks, computed side by side in NEON.        *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/chacha20.ml";;

(**** print_literal_from_elf "arm/chacha/chacha20_4block_xor.o";;
 ****)

let chacha20_4block_xor_mc = define_assert_from_elf
  "chacha20_4block_xor_mc" "arm/chacha/chacha20_4block_xor.o"
[
  0x29401444;       (* arm_LDP W4 W5 X2 (Immediate_Offset (iword (&0))) *)
  0x29411c46;       (* arm_LDP W6 W7 X2 (Immediate_Offset (iword (&8))) *)
  0x29422448;       (* arm_LDP W8 W9 X2 (Immediate_Offset (iword (&16))) *)
  0x29432c4a;       (* arm_LDP W10 W11 X2 (Immediate_Offset (iword (&24))) *)
  0x2940346c;       (* arm_LDP W12 W13 X3 (Immediate_Offset (iword (&0))) *)
  0x29413c6e;       (* arm_LDP W14 W15 X3 (Immediate_Offset (iword (&8))) *)
  0xd2800063;       (* arm_MOV X3 (rvalue (word 3)) *)
  0xf2a04023;       (* arm_MOVK X3 (word 513) 16 *)
  0xf2c080e3;       (* arm_MOVK X3 (word 1031) 32 *)
  0xf2e0c0a3;       (* arm_MOVK X3 (word 1541) 48 *)
  0x9e670064;       (* arm_FMOV_ItoF Q4 X3 0 *)
  0xd2810163;       (* arm_MOV X3 (rvalue (word 2059)) *)
  0xf2a14123;       (* arm_MOVK X3 (word 2569) 16 *)
  0xf2c181e3;       (* arm_MOVK X3 (word 3087) 32 *)
  0xf2e1c1a3;       (* arm_MOVK X3 (word 3597) 48 *)
  0x4e181c64;       (* arm_INS_GEN Q4 X3 64 64 *)
  0xd2800003;       (* arm_MOV X3 (rvalue (word 0)) *)
  0xf2c00023;       (* arm_MOVK X3 (word 1) 32 *)
  0x9e670067;       (* arm_FMOV_ItoF Q7 X3 0 *)
  0xd2800043;       (* arm_MOV X3 (rvalue (word 2)) *)
  0xf2c00063;       (* arm_MOVK X3 (word 3) 32 *)
  0x4e181c67;       (* arm_INS_GEN Q7 X3 64 64 *)
  0x528f0cb0;       (* arm_MOV W16 (rvalue (word 30821)) *)
  0x72ac2e10;       (* arm_MOVK W16 (word 24944) 16 *)
  0x528c8dd1;       (* arm_MOV W17 (rvalue (word 25710)) *)
  0x72a66411;       (* arm_MOVK W17 (word 13088) 16 *)
  0x4e040e10;       (* arm_DUP_GEN Q16 X16 32 128 *)
  0x4e040e31;       (* arm_DUP_GEN Q17 X17 32 128 *)
  0x5285a650;       (* arm_MOV W16 (rvalue (word 11570)) *)
  0x72af2c50;       (* arm_MOVK W16 (word 31074) 16 *)
  0x528cae91;       (* arm_MOV W17 (rvalue (word 25972)) *)
  0x72ad6411;       (* arm_MOVK W17 (word 27424) 16 *)
  0x4e040e12;       (* arm_DUP_GEN Q18 X16 32 128 *)
  0x4e040e33;       (* arm_DUP_GEN Q19 X17 32 128 *)
  0x4e040c94;       (* arm_DUP_GEN Q20 X4 32 128 *)
  0x4e040cb5;       (* arm_DUP_GEN Q21 X5 32 128 *)
  0x4e040cd6;       (* arm_DUP_GEN Q22 X6 32 128 *)
  0x4e040cf7;       (* arm_DUP_GEN Q23 X7 32 128 *)
  0x4e040d18;       (* arm_DUP_GEN Q24 X8 32 128 *)
  0x4e040d39;       (* arm_DUP_GEN Q25 X9 32 128 *)
  0x4e040d5a;       (* arm_DUP_GEN Q26 X10 32 128 *)
  0x4e040d7b;       (* arm_DUP_GEN Q27 X11 32 128 *)
  0x4e040d9c;       (* arm_DUP_GEN Q28 X12 32 128 *)
  0x4ea7879c;       (* arm_ADD_VEC Q28 Q28 Q7 32 128 *)
  0x4e040dbd;       (* arm_DUP_GEN Q29 X13 32 128 *)
  0x4e040dde;       (* arm_DUP_GEN Q30 X14 32 128 *)
  0x4e040dff;       (* arm_DUP_GEN Q31 X15 32 128 *)
  0xd2800142;       (* arm_MOV X2 (rvalue (word 10)) *)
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
  0xf1000442;       (* arm_SUBS X2 X2 (rvalue (word 1)) *)
  0x54fff1e1;       (* arm_BNE (word 2096700) *)
  0x528f0cb0;       (* arm_MOV W16 (rvalue (word 30821)) *)
  0x72ac2e10;       (* arm_MOVK W16 (word 24944) 16 *)
  0x528c8dd1;       (* arm_MOV W17 (rvalue (word 25710)) *)
  0x72a66411;       (* arm_MOVK W17 (word 13088) 16 *)
  0x4e040e05;       (* arm_DUP_GEN Q5 X16 32 128 *)
  0x4ea58610;       (* arm_ADD_VEC Q16 Q16 Q5 32 128 *)
  0x4e040e26;       (* arm_DUP_GEN Q6 X17 32 128 *)
  0x4ea68631;       (* arm_ADD_VEC Q17 Q17 Q6 32 128 *)
  0x5285a650;       (* arm_MOV W16 (rvalue (word 11570)) *)
  0x72af2c50;       (* arm_MOVK W16 (word 31074) 16 *)
  0x528cae91;       (* arm_MOV W17 (rvalue (word 25972)) *)
  0x72ad6411;       (* arm_MOVK W17 (word 27424) 16 *)
  0x4e040e05;       (* arm_DUP_GEN Q5 X16 32 128 *)
  0x4ea58652;       (* arm_ADD_VEC Q18 Q18 Q5 32 128 *)
  0x4e040e26;       (* arm_DUP_GEN Q6 X17 32 128 *)
  0x4ea68673;       (* arm_ADD_VEC Q19 Q19 Q6 32 128 *)
  0x4e040c85;       (* arm_DUP_GEN Q5 X4 32 128 *)
  0x4ea58694;       (* arm_ADD_VEC Q20 Q20 Q5 32 128 *)
  0x4e040ca6;       (* arm_DUP_GEN Q6 X5 32 128 *)
  0x4ea686b5;       (* arm_ADD_VEC Q21 Q21 Q6 32 128 *)
  0x4e040cc5;       (* arm_DUP_GEN Q5 X6 32 128 *)
  0x4ea586d6;       (* arm_ADD_VEC Q22 Q22 Q5 32 128 *)
  0x4e040ce6;       (* arm_DUP_GEN Q6 X7 32 128 *)
  0x4ea686f7;       (* arm_ADD_VEC Q23 Q23 Q6 32 128 *)
  0x4e040d05;       (* arm_DUP_GEN Q5 X8 32 128 *)
  0x4ea58718;       (* arm_ADD_VEC Q24 Q24 Q5 32 128 *)
  0x4e040d26;       (* arm_DUP_GEN Q6 X9 32 128 *)
  0x4ea68739;       (* arm_ADD_VEC Q25 Q25 Q6 32 128 *)
  0x4e040d45;       (* arm_DUP_GEN Q5 X10 32 128 *)
  0x4ea5875a;       (* arm_ADD_VEC Q26 Q26 Q5 32 128 *)
  0x4e040d66;       (* arm_DUP_GEN Q6 X11 32 128 *)
  0x4ea6877b;       (* arm_ADD_VEC Q27 Q27 Q6 32 128 *)
  0x4e040d85;       (* arm_DUP_GEN Q5 X12 32 128 *)
  0x4ea784a5;       (* arm_ADD_VEC Q5 Q5 Q7 32 128 *)
  0x4ea5879c;       (* arm_ADD_VEC Q28 Q28 Q5 32 128 *)
  0x4e040da6;       (* arm_DUP_GEN Q6 X13 32 128 *)
  0x4ea687bd;       (* arm_ADD_VEC Q29 Q29 Q6 32 128 *)
  0x4e040dc5;       (* arm_DUP_GEN Q5 X14 32 128 *)
  0x4ea587de;       (* arm_ADD_VEC Q30 Q30 Q5 32 128 *)
  0x4e040de6;       (* arm_DUP_GEN Q6 X15 32 128 *)
  0x4ea687ff;       (* arm_ADD_VEC Q31 Q31 Q6 32 128 *)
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
  0xd65f03c0        (* arm_RET X30 *)
];;

let CHACHA20_4BLOCK_XOR_EXEC = ARM_MK_EXEC_RULE chacha20_4block_xor_mc;;

(* ------------------------------------------------------------------------- *)
(* Each state vector holds one word of all four blocks, block j in lane j.   *)
(* The simulation keeps every vector in the form of a join of its four lanes *)
(* and turns the lane-wise shift and permutation idioms back into rotations, *)
(* so that the lanes come out syntactically as the terms of the spec.        *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_WORD_XOR_JOIN_128 = prove
 (`!(a:int64) (b:int64) (c:int64) (d:int64).
     word_xor (word_join a b:int128) (word_join c d) =
     word_join (word_xor a c) (word_xor b d)`,
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_XOR; BIT_WORD_JOIN;
              DIMINDEX_64; DIMINDEX_128] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 128 ==> i - 64 < 64`]);;

let CHACHA20_WORD_XOR_JOIN_64 = prove
 (`!(a:int32) (b:int32) (c:int32) (d:int32).
     word_xor (word_join a b:int64) (word_join c d) =
     word_join (word_xor a c) (word_xor b d)`,
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_XOR; BIT_WORD_JOIN;
              DIMINDEX_32; DIMINDEX_64] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 64 ==> i - 32 < 32`]);;

let CHACHA20_ROL16 = prove
 (`!x:int32. word_reversefields 16 x = word_rol x 16`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_ROL12 = prove
 (`!x:int32. word_or (word_shl x 12) (word_and (word_ushr x 20) (word 4095)) =
             word_rol x 12`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_ROL8 = prove
 (`!x:int32.
     word_join
      (word_join (word_subword x (16,8):byte) (word_subword x (8,8):byte):int16)
      (word_join (word_subword x (0,8):byte)
                 (word_subword x (24,8):byte):int16) =
     word_rol x 8`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_ROL7 = prove
 (`!x:int32. word_or (word_shl x 7) (word_and (word_ushr x 25) (word 127)) =
             word_rol x 7`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_WORD_ZX_ZX = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_WORD_DUPLICATE = prove
 (`!x:int32. word_duplicate x:int128 =
             word_join (word_join x x:int64) (word_join x x:int64)`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_SIMD_CONV =
  REWRITE_CONV[CHACHA20_WORD_ZX_ZX; CHACHA20_WORD_DUPLICATE] THENC
  TOP_DEPTH_CONV
   (REWR_CONV CHACHA20_WORD_XOR_JOIN_128 ORELSEC
    REWR_CONV CHACHA20_WORD_XOR_JOIN_64 ORELSEC
    WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV THENC
  REWRITE_CONV[CHACHA20_ROL16; CHACHA20_ROL12; CHACHA20_ROL8; CHACHA20_ROL7];;

let CHACHA20_SIMD_TAC =
  let simdable = can (term_match [] `read X (s:armstate):int128 = whatever`) in
  TRY(FIRST_X_ASSUM
   (ASSUME_TAC o CONV_RULE(RAND_CONV CHACHA20_SIMD_CONV) o
    check (simdable o concl)));;

let CHACHA20_STEPS_TAC execth ns =
  MAP_EVERY (fun n -> ARM_STEPS_TAC execth [n] THEN CHACHA20_SIMD_TAC) ns;;

(* ------------------------------------------------------------------------- *)
(* A double round written out in terms of the words of its input.            *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_DOUBLEROUND_EXPLICIT =
  let conv = REWR_CONV chacha20_doubleround THENC
             REWRITE_CONV[chacha20_quarterround] THENC
             REPEATC(CHANGED_CONV(TOP_DEPTH_CONV let_CONV)) in
  GEN_ALL(conv `chacha20_doubleround x`);;

(*** |- !l. LENGTH l = n ==> l = [EL 0 l; ...; EL (n-1) l] ***)

let CHACHA20_LIST_EXPAND_RULE n =
  let l = `l:A list` in
  let els = map (fun i -> mk_comb(mk_comb(`EL:num->A list->A`,
                                          mk_small_numeral i),l))
                (0--(n-1)) in
  let tm = mk_forall(l,mk_imp(mk_eq(`LENGTH (l:A list)`,mk_small_numeral n),
                              mk_eq(l,mk_list(els,`:A`)))) in
  prove(tm,
    GEN_TAC THEN CONV_TAC(LAND_CONV(RAND_CONV(REDEPTH_CONV num_CONV))) THEN
    REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    REWRITE_TAC[]);;

let CHACHA20_LIST_EXPAND_3 = CHACHA20_LIST_EXPAND_RULE 3;;
let CHACHA20_LIST_EXPAND_8 = CHACHA20_LIST_EXPAND_RULE 8;;
let CHACHA20_LIST_EXPAND_16 = CHACHA20_LIST_EXPAND_RULE 16;;
let CHACHA20_LIST_EXPAND_64 = CHACHA20_LIST_EXPAND_RULE 64;;

let CHACHA20_KEYSTREAM_4 = prove
 (`!key counter nonce.
     chacha20_keystream key counter nonce 4 =
     APPEND (chacha20_block key (word_add counter (word 0)) nonce)
      (APPEND (chacha20_block key (word_add counter (word 1)) nonce)
       (APPEND (chacha20_block key (word_add counter (word 2)) nonce)
               (chacha20_block key (word_add counter (word 3)) nonce)))`,
  REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`] THEN
  REWRITE_TAC[chacha20_keystream; APPEND; GSYM APPEND_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(*** The four lanes of state word w after i double rounds ***)

let chacha20_4lanes = new_definition
 `chacha20_4lanes key counter nonce i w : int128 =
    word_join
     (word_join
       (EL w (chacha20_doublerounds i
                (chacha20_init key (word_add counter (word 3)) nonce)))
       (EL w (chacha20_doublerounds i
                (chacha20_init key (word_add counter (word 2)) nonce))):int64)
     (word_join
       (EL w (chacha20_doublerounds i
                (chacha20_init key (word_add counter (word 1)) nonce)))
       (EL w (chacha20_doublerounds i
                (chacha20_init key (word_add counter (word 0))
                  nonce))):int64)`;;

(* ------------------------------------------------------------------------- *)
(* Correctness proof.                                                        *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_EXPAND_INPUT_TAC =
  SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_64
   (ASSUME `LENGTH(m:int32 list) = 64`)) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[CONS_11];;

let CHACHA20_FINALE_TAC =
  ENSURES_INIT_TAC "s0" THEN MEMORY_128_FROM_32_TAC "inp" 0 16 THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  CHACHA20_STEPS_TAC CHACHA20_4BLOCK_XOR_EXEC (1--122) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(GEN_REWRITE_RULE (TRY_CONV o REDEPTH_CONV)
   [el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);
    el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)]) THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
  ASM_REWRITE_TAC[];;

let CHACHA20_4BLOCK_XOR_CORRECT = prove
 (`!out inp key ctr m k counter nonce pc.
    nonoverlapping (word pc,0x470) (out,256) /\
    (out = inp \/ nonoverlapping (out,256) (inp,256))
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) chacha20_4block_xor_mc /\
              read PC s = word pc /\
              C_ARGUMENTS [out; inp; key; ctr] s /\
              wordlist_from_memory(inp,64) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce)
         (\s. read PC s = word(pc + 0x46c) /\
              wordlist_from_memory(out,64) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 4))
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,256)])`,
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `inp:int64`; `key:int64`; `ctr:int64`; `m:int32 list`;
    `k:int32 list`; `counter:int32`; `nonce:int32 list`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              fst CHACHA20_4BLOCK_XOR_EXEC] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** The list lengths follow from the memory reads ***)

  ASM_CASES_TAC
   `LENGTH(m:int32 list) = 64 /\ LENGTH(k:int32 list) = 8 /\
    LENGTH(nonce:int32 list) = 3`
  THENL
   [FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);
    ENSURES_INIT_TAC "s0" THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:int32 list->num`)) THEN
    CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN
    REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC] THEN

  (*** The double-round loop, with i double rounds done ***)

  ENSURES_WHILE_PUP_TAC `10` `pc + 0xc0` `pc + 0x284`
  `\i s.
        (read X0 s = out /\ read X1 s = inp /\ read X2 s = word(10 - i) /\
         read X4 s = word_zx(EL 0 k) /\
         read X5 s = word_zx(EL 1 k) /\
         read X6 s = word_zx(EL 2 k) /\
         read X7 s = word_zx(EL 3 k) /\
         read X8 s = word_zx(EL 4 k) /\
         read X9 s = word_zx(EL 5 k) /\
         read X10 s = word_zx(EL 6 k) /\
         read X11 s = word_zx(EL 7 k) /\
         read X12 s = word_zx counter /\
         read X13 s = word_zx(EL 0 nonce) /\
         read X14 s = word_zx(EL 1 nonce) /\
         read X15 s = word_zx(EL 2 nonce) /\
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
         read Q31 s = chacha20_4lanes k counter nonce i 15) /\
        (read ZF s <=> i = 10)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Setting up the initial state ***)

    REWRITE_TAC[chacha20_4lanes; chacha20_doublerounds] THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_8
     (ASSUME `LENGTH(k:int32 list) = 8`)) THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_3
     (ASSUME `LENGTH(nonce:int32 list) = 3`)) THEN
    REWRITE_TAC[chacha20_init; chacha20_constants; APPEND] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    CHACHA20_EXPAND_INPUT_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    CHACHA20_STEPS_TAC CHACHA20_4BLOCK_XOR_EXEC (1--48) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
    CONV_TAC NUM_REDUCE_CONV;

    (*** One double round on all four blocks ***)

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
    ENSURES_INIT_TAC "s0" THEN
    CHACHA20_STEPS_TAC CHACHA20_4BLOCK_XOR_EXEC (1--113) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    SIMP_TAC[MOD_LT; ARITH_RULE `10 - i < 2 EXP 64`;
             ARITH_RULE `10 - SUC i < 2 EXP 64`;
             ARITH_RULE `1 < 2 EXP 64`] THEN
    ASM_ARITH_TAC;

    (*** The loop-back branch ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    CHACHA20_EXPAND_INPUT_TAC THEN
    ARM_SIM_TAC CHACHA20_4BLOCK_XOR_EXEC [1];

    (*** Adding the input state, transposing and XORing with the input ***)

    REWRITE_TAC[chacha20_4lanes; CHACHA20_KEYSTREAM_4; chacha20_block] THEN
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
    CHACHA20_FINALE_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, with the return.                           *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_4BLOCK_XOR_SUBROUTINE_CORRECT = prove
 (`!out inp key ctr m k counter nonce pc returnaddress.
    nonoverlapping (word pc,0x470) (out,256) /\
    (out = inp \/ nonoverlapping (out,256) (inp,256))
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) chacha20_4block_xor_mc /\
              read PC s = word pc /\
              read X30 s = returnaddress /\
              C_ARGUMENTS [out; inp; key; ctr] s /\
              wordlist_from_memory(inp,64) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce)
         (\s. read PC s = returnaddress /\
              wordlist_from_memory(out,64) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 4))
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,256)])`,
  let TWEAK_CONV =
    ONCE_DEPTH_CONV
     (WORDLIST_FROM_MEMORY_CONV THENC
      ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) in
  CONV_TAC TWEAK_CONV THEN
  ARM_ADD_RETURN_NOSTACK_TAC CHACHA20_4BLOCK_XOR_EXEC
    (CONV_RULE TWEAK_CONV CHACHA20_4BLOCK_XOR_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "chacha20_4block_xor" subroutine_signatures)
    CHACHA20_4BLOCK_XOR_SUBROUTINE_CORRECT
    CHACHA20_4BLOCK_XOR_EXEC;;

let CHACHA20_4BLOCK_XOR_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e out inp key ctr pc returnaddress.
           nonoverlapping (word pc,0x470) (out,256) /\
           (out = inp \/ nonoverlapping (out,256) (inp,256))
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) chacha20_4block_xor_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [out; inp; key; ctr] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events inp key ctr out pc returnaddress /\
                         memaccess_inbounds e2
                         [inp,256; key,32; ctr,16; out,256]
                         [out,256]))
               (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars CHACHA20_4BLOCK_XOR_EXEC);;
