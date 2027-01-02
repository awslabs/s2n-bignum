(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* ChaCha20 encryption of eight blocks: six in NEON rows, two scalar.        *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/chacha20.ml";;

(**** print_literal_from_elf "arm/chacha/chacha20_8block_xor.o";;
 ****)

let chacha20_8block_xor_mc = define_assert_from_elf
  "chacha20_8block_xor_mc" "arm/chacha/chacha20_8block_xor.o"
[
  0xd10283ff;       (* arm_SUB SP SP (rvalue (word 160)) *)
  0x6d0427e8;       (* arm_STP D8 D9 SP (Immediate_Offset (iword (&64))) *)
  0x6d052fea;       (* arm_STP D10 D11 SP (Immediate_Offset (iword (&80))) *)
  0x6d0637ec;       (* arm_STP D12 D13 SP (Immediate_Offset (iword (&96))) *)
  0x6d073fee;       (* arm_STP D14 D15 SP (Immediate_Offset (iword (&112))) *)
  0xa90853f3;       (* arm_STP X19 X20 SP (Immediate_Offset (iword (&128))) *)
  0xa9095bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&144))) *)
  0xd28f0cb5;       (* arm_MOV X21 (rvalue (word 30821)) *)
  0xf2ac2e15;       (* arm_MOVK X21 (word 24944) 16 *)
  0xf2cc8dd5;       (* arm_MOVK X21 (word 25710) 32 *)
  0xf2e66415;       (* arm_MOVK X21 (word 13088) 48 *)
  0x9e6702be;       (* arm_FMOV_ItoF Q30 X21 0 *)
  0xd285a655;       (* arm_MOV X21 (rvalue (word 11570)) *)
  0xf2af2c55;       (* arm_MOVK X21 (word 31074) 16 *)
  0xf2ccae95;       (* arm_MOVK X21 (word 25972) 32 *)
  0xf2ed6415;       (* arm_MOVK X21 (word 27424) 48 *)
  0x4e181ebe;       (* arm_INS_GEN Q30 X21 64 64 *)
  0xd2800035;       (* arm_MOV X21 (rvalue (word 1)) *)
  0x9e6702bf;       (* arm_FMOV_ItoF Q31 X21 0 *)
  0xad400841;       (* arm_LDP Q1 Q2 X2 (Immediate_Offset (iword (&0))) *)
  0x3dc00063;       (* arm_LDR Q3 X3 (Immediate_Offset (word 0)) *)
  0x4ebf8463;       (* arm_ADD_VEC Q3 Q3 Q31 32 128 *)
  0x4ebf8463;       (* arm_ADD_VEC Q3 Q3 Q31 32 128 *)
  0x4ebe1fc0;       (* arm_MOV_VEC Q0 Q30 128 *)
  0x4ebe1fc4;       (* arm_MOV_VEC Q4 Q30 128 *)
  0x4ea11c25;       (* arm_MOV_VEC Q5 Q1 128 *)
  0x4ea21c46;       (* arm_MOV_VEC Q6 Q2 128 *)
  0x4ebf8467;       (* arm_ADD_VEC Q7 Q3 Q31 32 128 *)
  0x4ebe1fc8;       (* arm_MOV_VEC Q8 Q30 128 *)
  0x4ea11c29;       (* arm_MOV_VEC Q9 Q1 128 *)
  0x4ea21c4a;       (* arm_MOV_VEC Q10 Q2 128 *)
  0x4ebf84eb;       (* arm_ADD_VEC Q11 Q7 Q31 32 128 *)
  0x4ebe1fcc;       (* arm_MOV_VEC Q12 Q30 128 *)
  0x4ea11c2d;       (* arm_MOV_VEC Q13 Q1 128 *)
  0x4ea21c4e;       (* arm_MOV_VEC Q14 Q2 128 *)
  0x4ebf856f;       (* arm_ADD_VEC Q15 Q11 Q31 32 128 *)
  0x4ebe1fd0;       (* arm_MOV_VEC Q16 Q30 128 *)
  0x4ea11c31;       (* arm_MOV_VEC Q17 Q1 128 *)
  0x4ea21c52;       (* arm_MOV_VEC Q18 Q2 128 *)
  0x4ebf85f3;       (* arm_ADD_VEC Q19 Q15 Q31 32 128 *)
  0x4ebe1fd4;       (* arm_MOV_VEC Q20 Q30 128 *)
  0x4ea11c35;       (* arm_MOV_VEC Q21 Q1 128 *)
  0x4ea21c56;       (* arm_MOV_VEC Q22 Q2 128 *)
  0x4ebf8677;       (* arm_ADD_VEC Q23 Q19 Q31 32 128 *)
  0x528f0ca4;       (* arm_MOV W4 (rvalue (word 30821)) *)
  0x72ac2e04;       (* arm_MOVK W4 (word 24944) 16 *)
  0x528c8dc5;       (* arm_MOV W5 (rvalue (word 25710)) *)
  0x72a66405;       (* arm_MOVK W5 (word 13088) 16 *)
  0x5285a646;       (* arm_MOV W6 (rvalue (word 11570)) *)
  0x72af2c46;       (* arm_MOVK W6 (word 31074) 16 *)
  0x528cae87;       (* arm_MOV W7 (rvalue (word 25972)) *)
  0x72ad6407;       (* arm_MOVK W7 (word 27424) 16 *)
  0x29402448;       (* arm_LDP W8 W9 X2 (Immediate_Offset (iword (&0))) *)
  0x29412c4a;       (* arm_LDP W10 W11 X2 (Immediate_Offset (iword (&8))) *)
  0x2942344c;       (* arm_LDP W12 W13 X2 (Immediate_Offset (iword (&16))) *)
  0x29433c4e;       (* arm_LDP W14 W15 X2 (Immediate_Offset (iword (&24))) *)
  0x29404470;       (* arm_LDP W16 W17 X3 (Immediate_Offset (iword (&0))) *)
  0x29415073;       (* arm_LDP W19 W20 X3 (Immediate_Offset (iword (&8))) *)
  0xd28000b5;       (* arm_MOV X21 (rvalue (word 5)) *)
  0x4ea18400;       (* arm_ADD_VEC Q0 Q0 Q1 32 128 *)
  0x0b080084;       (* arm_ADD W4 W4 W8 *)
  0x4ea58484;       (* arm_ADD_VEC Q4 Q4 Q5 32 128 *)
  0x0b0900a5;       (* arm_ADD W5 W5 W9 *)
  0x4ea98508;       (* arm_ADD_VEC Q8 Q8 Q9 32 128 *)
  0x0b0a00c6;       (* arm_ADD W6 W6 W10 *)
  0x4ead858c;       (* arm_ADD_VEC Q12 Q12 Q13 32 128 *)
  0x0b0b00e7;       (* arm_ADD W7 W7 W11 *)
  0x4eb18610;       (* arm_ADD_VEC Q16 Q16 Q17 32 128 *)
  0x4a040210;       (* arm_EOR W16 W16 W4 *)
  0x4eb58694;       (* arm_ADD_VEC Q20 Q20 Q21 32 128 *)
  0x4a050231;       (* arm_EOR W17 W17 W5 *)
  0x6e231c03;       (* arm_EOR_VEC Q3 Q0 Q3 128 *)
  0x4a060273;       (* arm_EOR W19 W19 W6 *)
  0x6e271c87;       (* arm_EOR_VEC Q7 Q4 Q7 128 *)
  0x4a070294;       (* arm_EOR W20 W20 W7 *)
  0x6e2b1d0b;       (* arm_EOR_VEC Q11 Q8 Q11 128 *)
  0x13904210;       (* arm_ROR W16 W16 16 *)
  0x6e2f1d8f;       (* arm_EOR_VEC Q15 Q12 Q15 128 *)
  0x13914231;       (* arm_ROR W17 W17 16 *)
  0x6e331e13;       (* arm_EOR_VEC Q19 Q16 Q19 128 *)
  0x13934273;       (* arm_ROR W19 W19 16 *)
  0x6e371e97;       (* arm_EOR_VEC Q23 Q20 Q23 128 *)
  0x13944294;       (* arm_ROR W20 W20 16 *)
  0x6e600863;       (* arm_REV32_VEC Q3 Q3 16 *)
  0x0b10018c;       (* arm_ADD W12 W12 W16 *)
  0x6e6008e7;       (* arm_REV32_VEC Q7 Q7 16 *)
  0x0b1101ad;       (* arm_ADD W13 W13 W17 *)
  0x6e60096b;       (* arm_REV32_VEC Q11 Q11 16 *)
  0x0b1301ce;       (* arm_ADD W14 W14 W19 *)
  0x6e6009ef;       (* arm_REV32_VEC Q15 Q15 16 *)
  0x0b1401ef;       (* arm_ADD W15 W15 W20 *)
  0x6e600a73;       (* arm_REV32_VEC Q19 Q19 16 *)
  0x4a0c0108;       (* arm_EOR W8 W8 W12 *)
  0x6e600af7;       (* arm_REV32_VEC Q23 Q23 16 *)
  0x4a0d0129;       (* arm_EOR W9 W9 W13 *)
  0x4ea38442;       (* arm_ADD_VEC Q2 Q2 Q3 32 128 *)
  0x4a0e014a;       (* arm_EOR W10 W10 W14 *)
  0x4ea784c6;       (* arm_ADD_VEC Q6 Q6 Q7 32 128 *)
  0x4a0f016b;       (* arm_EOR W11 W11 W15 *)
  0x4eab854a;       (* arm_ADD_VEC Q10 Q10 Q11 32 128 *)
  0x13885108;       (* arm_ROR W8 W8 20 *)
  0x4eaf85ce;       (* arm_ADD_VEC Q14 Q14 Q15 32 128 *)
  0x13895129;       (* arm_ROR W9 W9 20 *)
  0x4eb38652;       (* arm_ADD_VEC Q18 Q18 Q19 32 128 *)
  0x138a514a;       (* arm_ROR W10 W10 20 *)
  0x4eb786d6;       (* arm_ADD_VEC Q22 Q22 Q23 32 128 *)
  0x138b516b;       (* arm_ROR W11 W11 20 *)
  0x6e211c58;       (* arm_EOR_VEC Q24 Q2 Q1 128 *)
  0x0b080084;       (* arm_ADD W4 W4 W8 *)
  0x6e251cd9;       (* arm_EOR_VEC Q25 Q6 Q5 128 *)
  0x0b0900a5;       (* arm_ADD W5 W5 W9 *)
  0x6e291d5a;       (* arm_EOR_VEC Q26 Q10 Q9 128 *)
  0x0b0a00c6;       (* arm_ADD W6 W6 W10 *)
  0x6e2d1ddb;       (* arm_EOR_VEC Q27 Q14 Q13 128 *)
  0x0b0b00e7;       (* arm_ADD W7 W7 W11 *)
  0x6e311e5c;       (* arm_EOR_VEC Q28 Q18 Q17 128 *)
  0x4a040210;       (* arm_EOR W16 W16 W4 *)
  0x6e351edd;       (* arm_EOR_VEC Q29 Q22 Q21 128 *)
  0x4a050231;       (* arm_EOR W17 W17 W5 *)
  0x6f2c0701;       (* arm_USHR_VEC Q1 Q24 20 32 128 *)
  0x4a060273;       (* arm_EOR W19 W19 W6 *)
  0x6f2c0725;       (* arm_USHR_VEC Q5 Q25 20 32 128 *)
  0x4a070294;       (* arm_EOR W20 W20 W7 *)
  0x6f2c0749;       (* arm_USHR_VEC Q9 Q26 20 32 128 *)
  0x13906210;       (* arm_ROR W16 W16 24 *)
  0x6f2c076d;       (* arm_USHR_VEC Q13 Q27 20 32 128 *)
  0x13916231;       (* arm_ROR W17 W17 24 *)
  0x6f2c0791;       (* arm_USHR_VEC Q17 Q28 20 32 128 *)
  0x13936273;       (* arm_ROR W19 W19 24 *)
  0x6f2c07b5;       (* arm_USHR_VEC Q21 Q29 20 32 128 *)
  0x13946294;       (* arm_ROR W20 W20 24 *)
  0x6f2c5701;       (* arm_SLI_VEC Q1 Q24 12 128 32 *)
  0x0b10018c;       (* arm_ADD W12 W12 W16 *)
  0x6f2c5725;       (* arm_SLI_VEC Q5 Q25 12 128 32 *)
  0x0b1101ad;       (* arm_ADD W13 W13 W17 *)
  0x6f2c5749;       (* arm_SLI_VEC Q9 Q26 12 128 32 *)
  0x0b1301ce;       (* arm_ADD W14 W14 W19 *)
  0x6f2c576d;       (* arm_SLI_VEC Q13 Q27 12 128 32 *)
  0x0b1401ef;       (* arm_ADD W15 W15 W20 *)
  0x6f2c5791;       (* arm_SLI_VEC Q17 Q28 12 128 32 *)
  0x4a0c0108;       (* arm_EOR W8 W8 W12 *)
  0x6f2c57b5;       (* arm_SLI_VEC Q21 Q29 12 128 32 *)
  0x4a0d0129;       (* arm_EOR W9 W9 W13 *)
  0x4ea18400;       (* arm_ADD_VEC Q0 Q0 Q1 32 128 *)
  0x4a0e014a;       (* arm_EOR W10 W10 W14 *)
  0x4ea58484;       (* arm_ADD_VEC Q4 Q4 Q5 32 128 *)
  0x4a0f016b;       (* arm_EOR W11 W11 W15 *)
  0x4ea98508;       (* arm_ADD_VEC Q8 Q8 Q9 32 128 *)
  0x13886508;       (* arm_ROR W8 W8 25 *)
  0x4ead858c;       (* arm_ADD_VEC Q12 Q12 Q13 32 128 *)
  0x13896529;       (* arm_ROR W9 W9 25 *)
  0x4eb18610;       (* arm_ADD_VEC Q16 Q16 Q17 32 128 *)
  0x138a654a;       (* arm_ROR W10 W10 25 *)
  0x4eb58694;       (* arm_ADD_VEC Q20 Q20 Q21 32 128 *)
  0x138b656b;       (* arm_ROR W11 W11 25 *)
  0x6e231c18;       (* arm_EOR_VEC Q24 Q0 Q3 128 *)
  0x0b090084;       (* arm_ADD W4 W4 W9 *)
  0x6e271c99;       (* arm_EOR_VEC Q25 Q4 Q7 128 *)
  0x0b0a00a5;       (* arm_ADD W5 W5 W10 *)
  0x6e2b1d1a;       (* arm_EOR_VEC Q26 Q8 Q11 128 *)
  0x0b0b00c6;       (* arm_ADD W6 W6 W11 *)
  0x6e2f1d9b;       (* arm_EOR_VEC Q27 Q12 Q15 128 *)
  0x0b0800e7;       (* arm_ADD W7 W7 W8 *)
  0x6e331e1c;       (* arm_EOR_VEC Q28 Q16 Q19 128 *)
  0x4a040294;       (* arm_EOR W20 W20 W4 *)
  0x6e371e9d;       (* arm_EOR_VEC Q29 Q20 Q23 128 *)
  0x4a050210;       (* arm_EOR W16 W16 W5 *)
  0x6f280703;       (* arm_USHR_VEC Q3 Q24 24 32 128 *)
  0x4a060231;       (* arm_EOR W17 W17 W6 *)
  0x6f280727;       (* arm_USHR_VEC Q7 Q25 24 32 128 *)
  0x4a070273;       (* arm_EOR W19 W19 W7 *)
  0x6f28074b;       (* arm_USHR_VEC Q11 Q26 24 32 128 *)
  0x13944294;       (* arm_ROR W20 W20 16 *)
  0x6f28076f;       (* arm_USHR_VEC Q15 Q27 24 32 128 *)
  0x13904210;       (* arm_ROR W16 W16 16 *)
  0x6f280793;       (* arm_USHR_VEC Q19 Q28 24 32 128 *)
  0x13914231;       (* arm_ROR W17 W17 16 *)
  0x6f2807b7;       (* arm_USHR_VEC Q23 Q29 24 32 128 *)
  0x13934273;       (* arm_ROR W19 W19 16 *)
  0x6f285703;       (* arm_SLI_VEC Q3 Q24 8 128 32 *)
  0x0b1401ce;       (* arm_ADD W14 W14 W20 *)
  0x6f285727;       (* arm_SLI_VEC Q7 Q25 8 128 32 *)
  0x0b1001ef;       (* arm_ADD W15 W15 W16 *)
  0x6f28574b;       (* arm_SLI_VEC Q11 Q26 8 128 32 *)
  0x0b11018c;       (* arm_ADD W12 W12 W17 *)
  0x6f28576f;       (* arm_SLI_VEC Q15 Q27 8 128 32 *)
  0x0b1301ad;       (* arm_ADD W13 W13 W19 *)
  0x6f285793;       (* arm_SLI_VEC Q19 Q28 8 128 32 *)
  0x4a0e0129;       (* arm_EOR W9 W9 W14 *)
  0x6f2857b7;       (* arm_SLI_VEC Q23 Q29 8 128 32 *)
  0x4a0f014a;       (* arm_EOR W10 W10 W15 *)
  0x4ea38442;       (* arm_ADD_VEC Q2 Q2 Q3 32 128 *)
  0x4a0c016b;       (* arm_EOR W11 W11 W12 *)
  0x4ea784c6;       (* arm_ADD_VEC Q6 Q6 Q7 32 128 *)
  0x4a0d0108;       (* arm_EOR W8 W8 W13 *)
  0x4eab854a;       (* arm_ADD_VEC Q10 Q10 Q11 32 128 *)
  0x13895129;       (* arm_ROR W9 W9 20 *)
  0x4eaf85ce;       (* arm_ADD_VEC Q14 Q14 Q15 32 128 *)
  0x138a514a;       (* arm_ROR W10 W10 20 *)
  0x4eb38652;       (* arm_ADD_VEC Q18 Q18 Q19 32 128 *)
  0x138b516b;       (* arm_ROR W11 W11 20 *)
  0x4eb786d6;       (* arm_ADD_VEC Q22 Q22 Q23 32 128 *)
  0x13885108;       (* arm_ROR W8 W8 20 *)
  0x6e211c58;       (* arm_EOR_VEC Q24 Q2 Q1 128 *)
  0x0b090084;       (* arm_ADD W4 W4 W9 *)
  0x6e251cd9;       (* arm_EOR_VEC Q25 Q6 Q5 128 *)
  0x0b0a00a5;       (* arm_ADD W5 W5 W10 *)
  0x6e291d5a;       (* arm_EOR_VEC Q26 Q10 Q9 128 *)
  0x0b0b00c6;       (* arm_ADD W6 W6 W11 *)
  0x6e2d1ddb;       (* arm_EOR_VEC Q27 Q14 Q13 128 *)
  0x0b0800e7;       (* arm_ADD W7 W7 W8 *)
  0x6e311e5c;       (* arm_EOR_VEC Q28 Q18 Q17 128 *)
  0x4a040294;       (* arm_EOR W20 W20 W4 *)
  0x6e351edd;       (* arm_EOR_VEC Q29 Q22 Q21 128 *)
  0x4a050210;       (* arm_EOR W16 W16 W5 *)
  0x6f270701;       (* arm_USHR_VEC Q1 Q24 25 32 128 *)
  0x4a060231;       (* arm_EOR W17 W17 W6 *)
  0x6f270725;       (* arm_USHR_VEC Q5 Q25 25 32 128 *)
  0x4a070273;       (* arm_EOR W19 W19 W7 *)
  0x6f270749;       (* arm_USHR_VEC Q9 Q26 25 32 128 *)
  0x13946294;       (* arm_ROR W20 W20 24 *)
  0x6f27076d;       (* arm_USHR_VEC Q13 Q27 25 32 128 *)
  0x13906210;       (* arm_ROR W16 W16 24 *)
  0x6f270791;       (* arm_USHR_VEC Q17 Q28 25 32 128 *)
  0x13916231;       (* arm_ROR W17 W17 24 *)
  0x6f2707b5;       (* arm_USHR_VEC Q21 Q29 25 32 128 *)
  0x13936273;       (* arm_ROR W19 W19 24 *)
  0x6f275701;       (* arm_SLI_VEC Q1 Q24 7 128 32 *)
  0x0b1401ce;       (* arm_ADD W14 W14 W20 *)
  0x6f275725;       (* arm_SLI_VEC Q5 Q25 7 128 32 *)
  0x0b1001ef;       (* arm_ADD W15 W15 W16 *)
  0x6f275749;       (* arm_SLI_VEC Q9 Q26 7 128 32 *)
  0x0b11018c;       (* arm_ADD W12 W12 W17 *)
  0x6f27576d;       (* arm_SLI_VEC Q13 Q27 7 128 32 *)
  0x0b1301ad;       (* arm_ADD W13 W13 W19 *)
  0x6f275791;       (* arm_SLI_VEC Q17 Q28 7 128 32 *)
  0x4a0e0129;       (* arm_EOR W9 W9 W14 *)
  0x6f2757b5;       (* arm_SLI_VEC Q21 Q29 7 128 32 *)
  0x4a0f014a;       (* arm_EOR W10 W10 W15 *)
  0x6e024042;       (* arm_EXT Q2 Q2 Q2 64 *)
  0x4a0c016b;       (* arm_EOR W11 W11 W12 *)
  0x6e0640c6;       (* arm_EXT Q6 Q6 Q6 64 *)
  0x4a0d0108;       (* arm_EOR W8 W8 W13 *)
  0x6e0a414a;       (* arm_EXT Q10 Q10 Q10 64 *)
  0x13896529;       (* arm_ROR W9 W9 25 *)
  0x6e0e41ce;       (* arm_EXT Q14 Q14 Q14 64 *)
  0x138a654a;       (* arm_ROR W10 W10 25 *)
  0x6e124252;       (* arm_EXT Q18 Q18 Q18 64 *)
  0x138b656b;       (* arm_ROR W11 W11 25 *)
  0x6e1642d6;       (* arm_EXT Q22 Q22 Q22 64 *)
  0x13886508;       (* arm_ROR W8 W8 25 *)
  0x6e036063;       (* arm_EXT Q3 Q3 Q3 96 *)
  0x6e0760e7;       (* arm_EXT Q7 Q7 Q7 96 *)
  0x6e0b616b;       (* arm_EXT Q11 Q11 Q11 96 *)
  0x6e0f61ef;       (* arm_EXT Q15 Q15 Q15 96 *)
  0x6e136273;       (* arm_EXT Q19 Q19 Q19 96 *)
  0x6e1762f7;       (* arm_EXT Q23 Q23 Q23 96 *)
  0x6e012021;       (* arm_EXT Q1 Q1 Q1 32 *)
  0x6e0520a5;       (* arm_EXT Q5 Q5 Q5 32 *)
  0x6e092129;       (* arm_EXT Q9 Q9 Q9 32 *)
  0x6e0d21ad;       (* arm_EXT Q13 Q13 Q13 32 *)
  0x6e112231;       (* arm_EXT Q17 Q17 Q17 32 *)
  0x6e1522b5;       (* arm_EXT Q21 Q21 Q21 32 *)
  0x4ea18400;       (* arm_ADD_VEC Q0 Q0 Q1 32 128 *)
  0x0b080084;       (* arm_ADD W4 W4 W8 *)
  0x4ea58484;       (* arm_ADD_VEC Q4 Q4 Q5 32 128 *)
  0x0b0900a5;       (* arm_ADD W5 W5 W9 *)
  0x4ea98508;       (* arm_ADD_VEC Q8 Q8 Q9 32 128 *)
  0x0b0a00c6;       (* arm_ADD W6 W6 W10 *)
  0x4ead858c;       (* arm_ADD_VEC Q12 Q12 Q13 32 128 *)
  0x0b0b00e7;       (* arm_ADD W7 W7 W11 *)
  0x4eb18610;       (* arm_ADD_VEC Q16 Q16 Q17 32 128 *)
  0x4a040210;       (* arm_EOR W16 W16 W4 *)
  0x4eb58694;       (* arm_ADD_VEC Q20 Q20 Q21 32 128 *)
  0x4a050231;       (* arm_EOR W17 W17 W5 *)
  0x6e231c03;       (* arm_EOR_VEC Q3 Q0 Q3 128 *)
  0x4a060273;       (* arm_EOR W19 W19 W6 *)
  0x6e271c87;       (* arm_EOR_VEC Q7 Q4 Q7 128 *)
  0x4a070294;       (* arm_EOR W20 W20 W7 *)
  0x6e2b1d0b;       (* arm_EOR_VEC Q11 Q8 Q11 128 *)
  0x13904210;       (* arm_ROR W16 W16 16 *)
  0x6e2f1d8f;       (* arm_EOR_VEC Q15 Q12 Q15 128 *)
  0x13914231;       (* arm_ROR W17 W17 16 *)
  0x6e331e13;       (* arm_EOR_VEC Q19 Q16 Q19 128 *)
  0x13934273;       (* arm_ROR W19 W19 16 *)
  0x6e371e97;       (* arm_EOR_VEC Q23 Q20 Q23 128 *)
  0x13944294;       (* arm_ROR W20 W20 16 *)
  0x6e600863;       (* arm_REV32_VEC Q3 Q3 16 *)
  0x0b10018c;       (* arm_ADD W12 W12 W16 *)
  0x6e6008e7;       (* arm_REV32_VEC Q7 Q7 16 *)
  0x0b1101ad;       (* arm_ADD W13 W13 W17 *)
  0x6e60096b;       (* arm_REV32_VEC Q11 Q11 16 *)
  0x0b1301ce;       (* arm_ADD W14 W14 W19 *)
  0x6e6009ef;       (* arm_REV32_VEC Q15 Q15 16 *)
  0x0b1401ef;       (* arm_ADD W15 W15 W20 *)
  0x6e600a73;       (* arm_REV32_VEC Q19 Q19 16 *)
  0x4a0c0108;       (* arm_EOR W8 W8 W12 *)
  0x6e600af7;       (* arm_REV32_VEC Q23 Q23 16 *)
  0x4a0d0129;       (* arm_EOR W9 W9 W13 *)
  0x4ea38442;       (* arm_ADD_VEC Q2 Q2 Q3 32 128 *)
  0x4a0e014a;       (* arm_EOR W10 W10 W14 *)
  0x4ea784c6;       (* arm_ADD_VEC Q6 Q6 Q7 32 128 *)
  0x4a0f016b;       (* arm_EOR W11 W11 W15 *)
  0x4eab854a;       (* arm_ADD_VEC Q10 Q10 Q11 32 128 *)
  0x13885108;       (* arm_ROR W8 W8 20 *)
  0x4eaf85ce;       (* arm_ADD_VEC Q14 Q14 Q15 32 128 *)
  0x13895129;       (* arm_ROR W9 W9 20 *)
  0x4eb38652;       (* arm_ADD_VEC Q18 Q18 Q19 32 128 *)
  0x138a514a;       (* arm_ROR W10 W10 20 *)
  0x4eb786d6;       (* arm_ADD_VEC Q22 Q22 Q23 32 128 *)
  0x138b516b;       (* arm_ROR W11 W11 20 *)
  0x6e211c58;       (* arm_EOR_VEC Q24 Q2 Q1 128 *)
  0x0b080084;       (* arm_ADD W4 W4 W8 *)
  0x6e251cd9;       (* arm_EOR_VEC Q25 Q6 Q5 128 *)
  0x0b0900a5;       (* arm_ADD W5 W5 W9 *)
  0x6e291d5a;       (* arm_EOR_VEC Q26 Q10 Q9 128 *)
  0x0b0a00c6;       (* arm_ADD W6 W6 W10 *)
  0x6e2d1ddb;       (* arm_EOR_VEC Q27 Q14 Q13 128 *)
  0x0b0b00e7;       (* arm_ADD W7 W7 W11 *)
  0x6e311e5c;       (* arm_EOR_VEC Q28 Q18 Q17 128 *)
  0x4a040210;       (* arm_EOR W16 W16 W4 *)
  0x6e351edd;       (* arm_EOR_VEC Q29 Q22 Q21 128 *)
  0x4a050231;       (* arm_EOR W17 W17 W5 *)
  0x6f2c0701;       (* arm_USHR_VEC Q1 Q24 20 32 128 *)
  0x4a060273;       (* arm_EOR W19 W19 W6 *)
  0x6f2c0725;       (* arm_USHR_VEC Q5 Q25 20 32 128 *)
  0x4a070294;       (* arm_EOR W20 W20 W7 *)
  0x6f2c0749;       (* arm_USHR_VEC Q9 Q26 20 32 128 *)
  0x13906210;       (* arm_ROR W16 W16 24 *)
  0x6f2c076d;       (* arm_USHR_VEC Q13 Q27 20 32 128 *)
  0x13916231;       (* arm_ROR W17 W17 24 *)
  0x6f2c0791;       (* arm_USHR_VEC Q17 Q28 20 32 128 *)
  0x13936273;       (* arm_ROR W19 W19 24 *)
  0x6f2c07b5;       (* arm_USHR_VEC Q21 Q29 20 32 128 *)
  0x13946294;       (* arm_ROR W20 W20 24 *)
  0x6f2c5701;       (* arm_SLI_VEC Q1 Q24 12 128 32 *)
  0x0b10018c;       (* arm_ADD W12 W12 W16 *)
  0x6f2c5725;       (* arm_SLI_VEC Q5 Q25 12 128 32 *)
  0x0b1101ad;       (* arm_ADD W13 W13 W17 *)
  0x6f2c5749;       (* arm_SLI_VEC Q9 Q26 12 128 32 *)
  0x0b1301ce;       (* arm_ADD W14 W14 W19 *)
  0x6f2c576d;       (* arm_SLI_VEC Q13 Q27 12 128 32 *)
  0x0b1401ef;       (* arm_ADD W15 W15 W20 *)
  0x6f2c5791;       (* arm_SLI_VEC Q17 Q28 12 128 32 *)
  0x4a0c0108;       (* arm_EOR W8 W8 W12 *)
  0x6f2c57b5;       (* arm_SLI_VEC Q21 Q29 12 128 32 *)
  0x4a0d0129;       (* arm_EOR W9 W9 W13 *)
  0x4ea18400;       (* arm_ADD_VEC Q0 Q0 Q1 32 128 *)
  0x4a0e014a;       (* arm_EOR W10 W10 W14 *)
  0x4ea58484;       (* arm_ADD_VEC Q4 Q4 Q5 32 128 *)
  0x4a0f016b;       (* arm_EOR W11 W11 W15 *)
  0x4ea98508;       (* arm_ADD_VEC Q8 Q8 Q9 32 128 *)
  0x13886508;       (* arm_ROR W8 W8 25 *)
  0x4ead858c;       (* arm_ADD_VEC Q12 Q12 Q13 32 128 *)
  0x13896529;       (* arm_ROR W9 W9 25 *)
  0x4eb18610;       (* arm_ADD_VEC Q16 Q16 Q17 32 128 *)
  0x138a654a;       (* arm_ROR W10 W10 25 *)
  0x4eb58694;       (* arm_ADD_VEC Q20 Q20 Q21 32 128 *)
  0x138b656b;       (* arm_ROR W11 W11 25 *)
  0x6e231c18;       (* arm_EOR_VEC Q24 Q0 Q3 128 *)
  0x0b090084;       (* arm_ADD W4 W4 W9 *)
  0x6e271c99;       (* arm_EOR_VEC Q25 Q4 Q7 128 *)
  0x0b0a00a5;       (* arm_ADD W5 W5 W10 *)
  0x6e2b1d1a;       (* arm_EOR_VEC Q26 Q8 Q11 128 *)
  0x0b0b00c6;       (* arm_ADD W6 W6 W11 *)
  0x6e2f1d9b;       (* arm_EOR_VEC Q27 Q12 Q15 128 *)
  0x0b0800e7;       (* arm_ADD W7 W7 W8 *)
  0x6e331e1c;       (* arm_EOR_VEC Q28 Q16 Q19 128 *)
  0x4a040294;       (* arm_EOR W20 W20 W4 *)
  0x6e371e9d;       (* arm_EOR_VEC Q29 Q20 Q23 128 *)
  0x4a050210;       (* arm_EOR W16 W16 W5 *)
  0x6f280703;       (* arm_USHR_VEC Q3 Q24 24 32 128 *)
  0x4a060231;       (* arm_EOR W17 W17 W6 *)
  0x6f280727;       (* arm_USHR_VEC Q7 Q25 24 32 128 *)
  0x4a070273;       (* arm_EOR W19 W19 W7 *)
  0x6f28074b;       (* arm_USHR_VEC Q11 Q26 24 32 128 *)
  0x13944294;       (* arm_ROR W20 W20 16 *)
  0x6f28076f;       (* arm_USHR_VEC Q15 Q27 24 32 128 *)
  0x13904210;       (* arm_ROR W16 W16 16 *)
  0x6f280793;       (* arm_USHR_VEC Q19 Q28 24 32 128 *)
  0x13914231;       (* arm_ROR W17 W17 16 *)
  0x6f2807b7;       (* arm_USHR_VEC Q23 Q29 24 32 128 *)
  0x13934273;       (* arm_ROR W19 W19 16 *)
  0x6f285703;       (* arm_SLI_VEC Q3 Q24 8 128 32 *)
  0x0b1401ce;       (* arm_ADD W14 W14 W20 *)
  0x6f285727;       (* arm_SLI_VEC Q7 Q25 8 128 32 *)
  0x0b1001ef;       (* arm_ADD W15 W15 W16 *)
  0x6f28574b;       (* arm_SLI_VEC Q11 Q26 8 128 32 *)
  0x0b11018c;       (* arm_ADD W12 W12 W17 *)
  0x6f28576f;       (* arm_SLI_VEC Q15 Q27 8 128 32 *)
  0x0b1301ad;       (* arm_ADD W13 W13 W19 *)
  0x6f285793;       (* arm_SLI_VEC Q19 Q28 8 128 32 *)
  0x4a0e0129;       (* arm_EOR W9 W9 W14 *)
  0x6f2857b7;       (* arm_SLI_VEC Q23 Q29 8 128 32 *)
  0x4a0f014a;       (* arm_EOR W10 W10 W15 *)
  0x4ea38442;       (* arm_ADD_VEC Q2 Q2 Q3 32 128 *)
  0x4a0c016b;       (* arm_EOR W11 W11 W12 *)
  0x4ea784c6;       (* arm_ADD_VEC Q6 Q6 Q7 32 128 *)
  0x4a0d0108;       (* arm_EOR W8 W8 W13 *)
  0x4eab854a;       (* arm_ADD_VEC Q10 Q10 Q11 32 128 *)
  0x13895129;       (* arm_ROR W9 W9 20 *)
  0x4eaf85ce;       (* arm_ADD_VEC Q14 Q14 Q15 32 128 *)
  0x138a514a;       (* arm_ROR W10 W10 20 *)
  0x4eb38652;       (* arm_ADD_VEC Q18 Q18 Q19 32 128 *)
  0x138b516b;       (* arm_ROR W11 W11 20 *)
  0x4eb786d6;       (* arm_ADD_VEC Q22 Q22 Q23 32 128 *)
  0x13885108;       (* arm_ROR W8 W8 20 *)
  0x6e211c58;       (* arm_EOR_VEC Q24 Q2 Q1 128 *)
  0x0b090084;       (* arm_ADD W4 W4 W9 *)
  0x6e251cd9;       (* arm_EOR_VEC Q25 Q6 Q5 128 *)
  0x0b0a00a5;       (* arm_ADD W5 W5 W10 *)
  0x6e291d5a;       (* arm_EOR_VEC Q26 Q10 Q9 128 *)
  0x0b0b00c6;       (* arm_ADD W6 W6 W11 *)
  0x6e2d1ddb;       (* arm_EOR_VEC Q27 Q14 Q13 128 *)
  0x0b0800e7;       (* arm_ADD W7 W7 W8 *)
  0x6e311e5c;       (* arm_EOR_VEC Q28 Q18 Q17 128 *)
  0x4a040294;       (* arm_EOR W20 W20 W4 *)
  0x6e351edd;       (* arm_EOR_VEC Q29 Q22 Q21 128 *)
  0x4a050210;       (* arm_EOR W16 W16 W5 *)
  0x6f270701;       (* arm_USHR_VEC Q1 Q24 25 32 128 *)
  0x4a060231;       (* arm_EOR W17 W17 W6 *)
  0x6f270725;       (* arm_USHR_VEC Q5 Q25 25 32 128 *)
  0x4a070273;       (* arm_EOR W19 W19 W7 *)
  0x6f270749;       (* arm_USHR_VEC Q9 Q26 25 32 128 *)
  0x13946294;       (* arm_ROR W20 W20 24 *)
  0x6f27076d;       (* arm_USHR_VEC Q13 Q27 25 32 128 *)
  0x13906210;       (* arm_ROR W16 W16 24 *)
  0x6f270791;       (* arm_USHR_VEC Q17 Q28 25 32 128 *)
  0x13916231;       (* arm_ROR W17 W17 24 *)
  0x6f2707b5;       (* arm_USHR_VEC Q21 Q29 25 32 128 *)
  0x13936273;       (* arm_ROR W19 W19 24 *)
  0x6f275701;       (* arm_SLI_VEC Q1 Q24 7 128 32 *)
  0x0b1401ce;       (* arm_ADD W14 W14 W20 *)
  0x6f275725;       (* arm_SLI_VEC Q5 Q25 7 128 32 *)
  0x0b1001ef;       (* arm_ADD W15 W15 W16 *)
  0x6f275749;       (* arm_SLI_VEC Q9 Q26 7 128 32 *)
  0x0b11018c;       (* arm_ADD W12 W12 W17 *)
  0x6f27576d;       (* arm_SLI_VEC Q13 Q27 7 128 32 *)
  0x0b1301ad;       (* arm_ADD W13 W13 W19 *)
  0x6f275791;       (* arm_SLI_VEC Q17 Q28 7 128 32 *)
  0x4a0e0129;       (* arm_EOR W9 W9 W14 *)
  0x6f2757b5;       (* arm_SLI_VEC Q21 Q29 7 128 32 *)
  0x4a0f014a;       (* arm_EOR W10 W10 W15 *)
  0x6e024042;       (* arm_EXT Q2 Q2 Q2 64 *)
  0x4a0c016b;       (* arm_EOR W11 W11 W12 *)
  0x6e0640c6;       (* arm_EXT Q6 Q6 Q6 64 *)
  0x4a0d0108;       (* arm_EOR W8 W8 W13 *)
  0x6e0a414a;       (* arm_EXT Q10 Q10 Q10 64 *)
  0x13896529;       (* arm_ROR W9 W9 25 *)
  0x6e0e41ce;       (* arm_EXT Q14 Q14 Q14 64 *)
  0x138a654a;       (* arm_ROR W10 W10 25 *)
  0x6e124252;       (* arm_EXT Q18 Q18 Q18 64 *)
  0x138b656b;       (* arm_ROR W11 W11 25 *)
  0x6e1642d6;       (* arm_EXT Q22 Q22 Q22 64 *)
  0x13886508;       (* arm_ROR W8 W8 25 *)
  0x6e032063;       (* arm_EXT Q3 Q3 Q3 32 *)
  0x6e0720e7;       (* arm_EXT Q7 Q7 Q7 32 *)
  0x6e0b216b;       (* arm_EXT Q11 Q11 Q11 32 *)
  0x6e0f21ef;       (* arm_EXT Q15 Q15 Q15 32 *)
  0x6e132273;       (* arm_EXT Q19 Q19 Q19 32 *)
  0x6e1722f7;       (* arm_EXT Q23 Q23 Q23 32 *)
  0x6e016021;       (* arm_EXT Q1 Q1 Q1 96 *)
  0x6e0560a5;       (* arm_EXT Q5 Q5 Q5 96 *)
  0x6e096129;       (* arm_EXT Q9 Q9 Q9 96 *)
  0x6e0d61ad;       (* arm_EXT Q13 Q13 Q13 96 *)
  0x6e116231;       (* arm_EXT Q17 Q17 Q17 96 *)
  0x6e1562b5;       (* arm_EXT Q21 Q21 Q21 96 *)
  0xf10006b5;       (* arm_SUBS X21 X21 (rvalue (word 1)) *)
  0x54ffcce1;       (* arm_BNE (word 2095516) *)
  0x528f0cb5;       (* arm_MOV W21 (rvalue (word 30821)) *)
  0x72ac2e15;       (* arm_MOVK W21 (word 24944) 16 *)
  0x0b150084;       (* arm_ADD W4 W4 W21 *)
  0x528c8dd5;       (* arm_MOV W21 (rvalue (word 25710)) *)
  0x72a66415;       (* arm_MOVK W21 (word 13088) 16 *)
  0x0b1500a5;       (* arm_ADD W5 W5 W21 *)
  0x5285a655;       (* arm_MOV W21 (rvalue (word 11570)) *)
  0x72af2c55;       (* arm_MOVK W21 (word 31074) 16 *)
  0x0b1500c6;       (* arm_ADD W6 W6 W21 *)
  0x528cae95;       (* arm_MOV W21 (rvalue (word 25972)) *)
  0x72ad6415;       (* arm_MOVK W21 (word 27424) 16 *)
  0x0b1500e7;       (* arm_ADD W7 W7 W21 *)
  0x29405855;       (* arm_LDP W21 W22 X2 (Immediate_Offset (iword (&0))) *)
  0x0b150108;       (* arm_ADD W8 W8 W21 *)
  0x0b160129;       (* arm_ADD W9 W9 W22 *)
  0x29415855;       (* arm_LDP W21 W22 X2 (Immediate_Offset (iword (&8))) *)
  0x0b15014a;       (* arm_ADD W10 W10 W21 *)
  0x0b16016b;       (* arm_ADD W11 W11 W22 *)
  0x29425855;       (* arm_LDP W21 W22 X2 (Immediate_Offset (iword (&16))) *)
  0x0b15018c;       (* arm_ADD W12 W12 W21 *)
  0x0b1601ad;       (* arm_ADD W13 W13 W22 *)
  0x29435855;       (* arm_LDP W21 W22 X2 (Immediate_Offset (iword (&24))) *)
  0x0b1501ce;       (* arm_ADD W14 W14 W21 *)
  0x0b1601ef;       (* arm_ADD W15 W15 W22 *)
  0x29405875;       (* arm_LDP W21 W22 X3 (Immediate_Offset (iword (&0))) *)
  0x0b150210;       (* arm_ADD W16 W16 W21 *)
  0x0b160231;       (* arm_ADD W17 W17 W22 *)
  0x29415875;       (* arm_LDP W21 W22 X3 (Immediate_Offset (iword (&8))) *)
  0x0b150273;       (* arm_ADD W19 W19 W21 *)
  0x0b160294;       (* arm_ADD W20 W20 W22 *)
  0xaa058084;       (* arm_ORR X4 X4 (Shiftedreg X5 LSL 32) *)
  0xaa0780c6;       (* arm_ORR X6 X6 (Shiftedreg X7 LSL 32) *)
  0xaa098108;       (* arm_ORR X8 X8 (Shiftedreg X9 LSL 32) *)
  0xaa0b814a;       (* arm_ORR X10 X10 (Shiftedreg X11 LSL 32) *)
  0xaa0d818c;       (* arm_ORR X12 X12 (Shiftedreg X13 LSL 32) *)
  0xaa0f81ce;       (* arm_ORR X14 X14 (Shiftedreg X15 LSL 32) *)
  0xaa118210;       (* arm_ORR X16 X16 (Shiftedreg X17 LSL 32) *)
  0xaa148273;       (* arm_ORR X19 X19 (Shiftedreg X20 LSL 32) *)
  0xa9001be4;       (* arm_STP X4 X6 SP (Immediate_Offset (iword (&0))) *)
  0xa9012be8;       (* arm_STP X8 X10 SP (Immediate_Offset (iword (&16))) *)
  0xa9023bec;       (* arm_STP X12 X14 SP (Immediate_Offset (iword (&32))) *)
  0xa9034ff0;       (* arm_STP X16 X19 SP (Immediate_Offset (iword (&48))) *)
  0x528f0ca4;       (* arm_MOV W4 (rvalue (word 30821)) *)
  0x72ac2e04;       (* arm_MOVK W4 (word 24944) 16 *)
  0x528c8dc5;       (* arm_MOV W5 (rvalue (word 25710)) *)
  0x72a66405;       (* arm_MOVK W5 (word 13088) 16 *)
  0x5285a646;       (* arm_MOV W6 (rvalue (word 11570)) *)
  0x72af2c46;       (* arm_MOVK W6 (word 31074) 16 *)
  0x528cae87;       (* arm_MOV W7 (rvalue (word 25972)) *)
  0x72ad6407;       (* arm_MOVK W7 (word 27424) 16 *)
  0x29402448;       (* arm_LDP W8 W9 X2 (Immediate_Offset (iword (&0))) *)
  0x29412c4a;       (* arm_LDP W10 W11 X2 (Immediate_Offset (iword (&8))) *)
  0x2942344c;       (* arm_LDP W12 W13 X2 (Immediate_Offset (iword (&16))) *)
  0x29433c4e;       (* arm_LDP W14 W15 X2 (Immediate_Offset (iword (&24))) *)
  0x29404470;       (* arm_LDP W16 W17 X3 (Immediate_Offset (iword (&0))) *)
  0x29415073;       (* arm_LDP W19 W20 X3 (Immediate_Offset (iword (&8))) *)
  0x11000610;       (* arm_ADD W16 W16 (rvalue (word 1)) *)
  0xd28000b5;       (* arm_MOV X21 (rvalue (word 5)) *)
  0x4ea18400;       (* arm_ADD_VEC Q0 Q0 Q1 32 128 *)
  0x0b080084;       (* arm_ADD W4 W4 W8 *)
  0x4ea58484;       (* arm_ADD_VEC Q4 Q4 Q5 32 128 *)
  0x0b0900a5;       (* arm_ADD W5 W5 W9 *)
  0x4ea98508;       (* arm_ADD_VEC Q8 Q8 Q9 32 128 *)
  0x0b0a00c6;       (* arm_ADD W6 W6 W10 *)
  0x4ead858c;       (* arm_ADD_VEC Q12 Q12 Q13 32 128 *)
  0x0b0b00e7;       (* arm_ADD W7 W7 W11 *)
  0x4eb18610;       (* arm_ADD_VEC Q16 Q16 Q17 32 128 *)
  0x4a040210;       (* arm_EOR W16 W16 W4 *)
  0x4eb58694;       (* arm_ADD_VEC Q20 Q20 Q21 32 128 *)
  0x4a050231;       (* arm_EOR W17 W17 W5 *)
  0x6e231c03;       (* arm_EOR_VEC Q3 Q0 Q3 128 *)
  0x4a060273;       (* arm_EOR W19 W19 W6 *)
  0x6e271c87;       (* arm_EOR_VEC Q7 Q4 Q7 128 *)
  0x4a070294;       (* arm_EOR W20 W20 W7 *)
  0x6e2b1d0b;       (* arm_EOR_VEC Q11 Q8 Q11 128 *)
  0x13904210;       (* arm_ROR W16 W16 16 *)
  0x6e2f1d8f;       (* arm_EOR_VEC Q15 Q12 Q15 128 *)
  0x13914231;       (* arm_ROR W17 W17 16 *)
  0x6e331e13;       (* arm_EOR_VEC Q19 Q16 Q19 128 *)
  0x13934273;       (* arm_ROR W19 W19 16 *)
  0x6e371e97;       (* arm_EOR_VEC Q23 Q20 Q23 128 *)
  0x13944294;       (* arm_ROR W20 W20 16 *)
  0x6e600863;       (* arm_REV32_VEC Q3 Q3 16 *)
  0x0b10018c;       (* arm_ADD W12 W12 W16 *)
  0x6e6008e7;       (* arm_REV32_VEC Q7 Q7 16 *)
  0x0b1101ad;       (* arm_ADD W13 W13 W17 *)
  0x6e60096b;       (* arm_REV32_VEC Q11 Q11 16 *)
  0x0b1301ce;       (* arm_ADD W14 W14 W19 *)
  0x6e6009ef;       (* arm_REV32_VEC Q15 Q15 16 *)
  0x0b1401ef;       (* arm_ADD W15 W15 W20 *)
  0x6e600a73;       (* arm_REV32_VEC Q19 Q19 16 *)
  0x4a0c0108;       (* arm_EOR W8 W8 W12 *)
  0x6e600af7;       (* arm_REV32_VEC Q23 Q23 16 *)
  0x4a0d0129;       (* arm_EOR W9 W9 W13 *)
  0x4ea38442;       (* arm_ADD_VEC Q2 Q2 Q3 32 128 *)
  0x4a0e014a;       (* arm_EOR W10 W10 W14 *)
  0x4ea784c6;       (* arm_ADD_VEC Q6 Q6 Q7 32 128 *)
  0x4a0f016b;       (* arm_EOR W11 W11 W15 *)
  0x4eab854a;       (* arm_ADD_VEC Q10 Q10 Q11 32 128 *)
  0x13885108;       (* arm_ROR W8 W8 20 *)
  0x4eaf85ce;       (* arm_ADD_VEC Q14 Q14 Q15 32 128 *)
  0x13895129;       (* arm_ROR W9 W9 20 *)
  0x4eb38652;       (* arm_ADD_VEC Q18 Q18 Q19 32 128 *)
  0x138a514a;       (* arm_ROR W10 W10 20 *)
  0x4eb786d6;       (* arm_ADD_VEC Q22 Q22 Q23 32 128 *)
  0x138b516b;       (* arm_ROR W11 W11 20 *)
  0x6e211c58;       (* arm_EOR_VEC Q24 Q2 Q1 128 *)
  0x0b080084;       (* arm_ADD W4 W4 W8 *)
  0x6e251cd9;       (* arm_EOR_VEC Q25 Q6 Q5 128 *)
  0x0b0900a5;       (* arm_ADD W5 W5 W9 *)
  0x6e291d5a;       (* arm_EOR_VEC Q26 Q10 Q9 128 *)
  0x0b0a00c6;       (* arm_ADD W6 W6 W10 *)
  0x6e2d1ddb;       (* arm_EOR_VEC Q27 Q14 Q13 128 *)
  0x0b0b00e7;       (* arm_ADD W7 W7 W11 *)
  0x6e311e5c;       (* arm_EOR_VEC Q28 Q18 Q17 128 *)
  0x4a040210;       (* arm_EOR W16 W16 W4 *)
  0x6e351edd;       (* arm_EOR_VEC Q29 Q22 Q21 128 *)
  0x4a050231;       (* arm_EOR W17 W17 W5 *)
  0x6f2c0701;       (* arm_USHR_VEC Q1 Q24 20 32 128 *)
  0x4a060273;       (* arm_EOR W19 W19 W6 *)
  0x6f2c0725;       (* arm_USHR_VEC Q5 Q25 20 32 128 *)
  0x4a070294;       (* arm_EOR W20 W20 W7 *)
  0x6f2c0749;       (* arm_USHR_VEC Q9 Q26 20 32 128 *)
  0x13906210;       (* arm_ROR W16 W16 24 *)
  0x6f2c076d;       (* arm_USHR_VEC Q13 Q27 20 32 128 *)
  0x13916231;       (* arm_ROR W17 W17 24 *)
  0x6f2c0791;       (* arm_USHR_VEC Q17 Q28 20 32 128 *)
  0x13936273;       (* arm_ROR W19 W19 24 *)
  0x6f2c07b5;       (* arm_USHR_VEC Q21 Q29 20 32 128 *)
  0x13946294;       (* arm_ROR W20 W20 24 *)
  0x6f2c5701;       (* arm_SLI_VEC Q1 Q24 12 128 32 *)
  0x0b10018c;       (* arm_ADD W12 W12 W16 *)
  0x6f2c5725;       (* arm_SLI_VEC Q5 Q25 12 128 32 *)
  0x0b1101ad;       (* arm_ADD W13 W13 W17 *)
  0x6f2c5749;       (* arm_SLI_VEC Q9 Q26 12 128 32 *)
  0x0b1301ce;       (* arm_ADD W14 W14 W19 *)
  0x6f2c576d;       (* arm_SLI_VEC Q13 Q27 12 128 32 *)
  0x0b1401ef;       (* arm_ADD W15 W15 W20 *)
  0x6f2c5791;       (* arm_SLI_VEC Q17 Q28 12 128 32 *)
  0x4a0c0108;       (* arm_EOR W8 W8 W12 *)
  0x6f2c57b5;       (* arm_SLI_VEC Q21 Q29 12 128 32 *)
  0x4a0d0129;       (* arm_EOR W9 W9 W13 *)
  0x4ea18400;       (* arm_ADD_VEC Q0 Q0 Q1 32 128 *)
  0x4a0e014a;       (* arm_EOR W10 W10 W14 *)
  0x4ea58484;       (* arm_ADD_VEC Q4 Q4 Q5 32 128 *)
  0x4a0f016b;       (* arm_EOR W11 W11 W15 *)
  0x4ea98508;       (* arm_ADD_VEC Q8 Q8 Q9 32 128 *)
  0x13886508;       (* arm_ROR W8 W8 25 *)
  0x4ead858c;       (* arm_ADD_VEC Q12 Q12 Q13 32 128 *)
  0x13896529;       (* arm_ROR W9 W9 25 *)
  0x4eb18610;       (* arm_ADD_VEC Q16 Q16 Q17 32 128 *)
  0x138a654a;       (* arm_ROR W10 W10 25 *)
  0x4eb58694;       (* arm_ADD_VEC Q20 Q20 Q21 32 128 *)
  0x138b656b;       (* arm_ROR W11 W11 25 *)
  0x6e231c18;       (* arm_EOR_VEC Q24 Q0 Q3 128 *)
  0x0b090084;       (* arm_ADD W4 W4 W9 *)
  0x6e271c99;       (* arm_EOR_VEC Q25 Q4 Q7 128 *)
  0x0b0a00a5;       (* arm_ADD W5 W5 W10 *)
  0x6e2b1d1a;       (* arm_EOR_VEC Q26 Q8 Q11 128 *)
  0x0b0b00c6;       (* arm_ADD W6 W6 W11 *)
  0x6e2f1d9b;       (* arm_EOR_VEC Q27 Q12 Q15 128 *)
  0x0b0800e7;       (* arm_ADD W7 W7 W8 *)
  0x6e331e1c;       (* arm_EOR_VEC Q28 Q16 Q19 128 *)
  0x4a040294;       (* arm_EOR W20 W20 W4 *)
  0x6e371e9d;       (* arm_EOR_VEC Q29 Q20 Q23 128 *)
  0x4a050210;       (* arm_EOR W16 W16 W5 *)
  0x6f280703;       (* arm_USHR_VEC Q3 Q24 24 32 128 *)
  0x4a060231;       (* arm_EOR W17 W17 W6 *)
  0x6f280727;       (* arm_USHR_VEC Q7 Q25 24 32 128 *)
  0x4a070273;       (* arm_EOR W19 W19 W7 *)
  0x6f28074b;       (* arm_USHR_VEC Q11 Q26 24 32 128 *)
  0x13944294;       (* arm_ROR W20 W20 16 *)
  0x6f28076f;       (* arm_USHR_VEC Q15 Q27 24 32 128 *)
  0x13904210;       (* arm_ROR W16 W16 16 *)
  0x6f280793;       (* arm_USHR_VEC Q19 Q28 24 32 128 *)
  0x13914231;       (* arm_ROR W17 W17 16 *)
  0x6f2807b7;       (* arm_USHR_VEC Q23 Q29 24 32 128 *)
  0x13934273;       (* arm_ROR W19 W19 16 *)
  0x6f285703;       (* arm_SLI_VEC Q3 Q24 8 128 32 *)
  0x0b1401ce;       (* arm_ADD W14 W14 W20 *)
  0x6f285727;       (* arm_SLI_VEC Q7 Q25 8 128 32 *)
  0x0b1001ef;       (* arm_ADD W15 W15 W16 *)
  0x6f28574b;       (* arm_SLI_VEC Q11 Q26 8 128 32 *)
  0x0b11018c;       (* arm_ADD W12 W12 W17 *)
  0x6f28576f;       (* arm_SLI_VEC Q15 Q27 8 128 32 *)
  0x0b1301ad;       (* arm_ADD W13 W13 W19 *)
  0x6f285793;       (* arm_SLI_VEC Q19 Q28 8 128 32 *)
  0x4a0e0129;       (* arm_EOR W9 W9 W14 *)
  0x6f2857b7;       (* arm_SLI_VEC Q23 Q29 8 128 32 *)
  0x4a0f014a;       (* arm_EOR W10 W10 W15 *)
  0x4ea38442;       (* arm_ADD_VEC Q2 Q2 Q3 32 128 *)
  0x4a0c016b;       (* arm_EOR W11 W11 W12 *)
  0x4ea784c6;       (* arm_ADD_VEC Q6 Q6 Q7 32 128 *)
  0x4a0d0108;       (* arm_EOR W8 W8 W13 *)
  0x4eab854a;       (* arm_ADD_VEC Q10 Q10 Q11 32 128 *)
  0x13895129;       (* arm_ROR W9 W9 20 *)
  0x4eaf85ce;       (* arm_ADD_VEC Q14 Q14 Q15 32 128 *)
  0x138a514a;       (* arm_ROR W10 W10 20 *)
  0x4eb38652;       (* arm_ADD_VEC Q18 Q18 Q19 32 128 *)
  0x138b516b;       (* arm_ROR W11 W11 20 *)
  0x4eb786d6;       (* arm_ADD_VEC Q22 Q22 Q23 32 128 *)
  0x13885108;       (* arm_ROR W8 W8 20 *)
  0x6e211c58;       (* arm_EOR_VEC Q24 Q2 Q1 128 *)
  0x0b090084;       (* arm_ADD W4 W4 W9 *)
  0x6e251cd9;       (* arm_EOR_VEC Q25 Q6 Q5 128 *)
  0x0b0a00a5;       (* arm_ADD W5 W5 W10 *)
  0x6e291d5a;       (* arm_EOR_VEC Q26 Q10 Q9 128 *)
  0x0b0b00c6;       (* arm_ADD W6 W6 W11 *)
  0x6e2d1ddb;       (* arm_EOR_VEC Q27 Q14 Q13 128 *)
  0x0b0800e7;       (* arm_ADD W7 W7 W8 *)
  0x6e311e5c;       (* arm_EOR_VEC Q28 Q18 Q17 128 *)
  0x4a040294;       (* arm_EOR W20 W20 W4 *)
  0x6e351edd;       (* arm_EOR_VEC Q29 Q22 Q21 128 *)
  0x4a050210;       (* arm_EOR W16 W16 W5 *)
  0x6f270701;       (* arm_USHR_VEC Q1 Q24 25 32 128 *)
  0x4a060231;       (* arm_EOR W17 W17 W6 *)
  0x6f270725;       (* arm_USHR_VEC Q5 Q25 25 32 128 *)
  0x4a070273;       (* arm_EOR W19 W19 W7 *)
  0x6f270749;       (* arm_USHR_VEC Q9 Q26 25 32 128 *)
  0x13946294;       (* arm_ROR W20 W20 24 *)
  0x6f27076d;       (* arm_USHR_VEC Q13 Q27 25 32 128 *)
  0x13906210;       (* arm_ROR W16 W16 24 *)
  0x6f270791;       (* arm_USHR_VEC Q17 Q28 25 32 128 *)
  0x13916231;       (* arm_ROR W17 W17 24 *)
  0x6f2707b5;       (* arm_USHR_VEC Q21 Q29 25 32 128 *)
  0x13936273;       (* arm_ROR W19 W19 24 *)
  0x6f275701;       (* arm_SLI_VEC Q1 Q24 7 128 32 *)
  0x0b1401ce;       (* arm_ADD W14 W14 W20 *)
  0x6f275725;       (* arm_SLI_VEC Q5 Q25 7 128 32 *)
  0x0b1001ef;       (* arm_ADD W15 W15 W16 *)
  0x6f275749;       (* arm_SLI_VEC Q9 Q26 7 128 32 *)
  0x0b11018c;       (* arm_ADD W12 W12 W17 *)
  0x6f27576d;       (* arm_SLI_VEC Q13 Q27 7 128 32 *)
  0x0b1301ad;       (* arm_ADD W13 W13 W19 *)
  0x6f275791;       (* arm_SLI_VEC Q17 Q28 7 128 32 *)
  0x4a0e0129;       (* arm_EOR W9 W9 W14 *)
  0x6f2757b5;       (* arm_SLI_VEC Q21 Q29 7 128 32 *)
  0x4a0f014a;       (* arm_EOR W10 W10 W15 *)
  0x6e024042;       (* arm_EXT Q2 Q2 Q2 64 *)
  0x4a0c016b;       (* arm_EOR W11 W11 W12 *)
  0x6e0640c6;       (* arm_EXT Q6 Q6 Q6 64 *)
  0x4a0d0108;       (* arm_EOR W8 W8 W13 *)
  0x6e0a414a;       (* arm_EXT Q10 Q10 Q10 64 *)
  0x13896529;       (* arm_ROR W9 W9 25 *)
  0x6e0e41ce;       (* arm_EXT Q14 Q14 Q14 64 *)
  0x138a654a;       (* arm_ROR W10 W10 25 *)
  0x6e124252;       (* arm_EXT Q18 Q18 Q18 64 *)
  0x138b656b;       (* arm_ROR W11 W11 25 *)
  0x6e1642d6;       (* arm_EXT Q22 Q22 Q22 64 *)
  0x13886508;       (* arm_ROR W8 W8 25 *)
  0x6e036063;       (* arm_EXT Q3 Q3 Q3 96 *)
  0x6e0760e7;       (* arm_EXT Q7 Q7 Q7 96 *)
  0x6e0b616b;       (* arm_EXT Q11 Q11 Q11 96 *)
  0x6e0f61ef;       (* arm_EXT Q15 Q15 Q15 96 *)
  0x6e136273;       (* arm_EXT Q19 Q19 Q19 96 *)
  0x6e1762f7;       (* arm_EXT Q23 Q23 Q23 96 *)
  0x6e012021;       (* arm_EXT Q1 Q1 Q1 32 *)
  0x6e0520a5;       (* arm_EXT Q5 Q5 Q5 32 *)
  0x6e092129;       (* arm_EXT Q9 Q9 Q9 32 *)
  0x6e0d21ad;       (* arm_EXT Q13 Q13 Q13 32 *)
  0x6e112231;       (* arm_EXT Q17 Q17 Q17 32 *)
  0x6e1522b5;       (* arm_EXT Q21 Q21 Q21 32 *)
  0x4ea18400;       (* arm_ADD_VEC Q0 Q0 Q1 32 128 *)
  0x0b080084;       (* arm_ADD W4 W4 W8 *)
  0x4ea58484;       (* arm_ADD_VEC Q4 Q4 Q5 32 128 *)
  0x0b0900a5;       (* arm_ADD W5 W5 W9 *)
  0x4ea98508;       (* arm_ADD_VEC Q8 Q8 Q9 32 128 *)
  0x0b0a00c6;       (* arm_ADD W6 W6 W10 *)
  0x4ead858c;       (* arm_ADD_VEC Q12 Q12 Q13 32 128 *)
  0x0b0b00e7;       (* arm_ADD W7 W7 W11 *)
  0x4eb18610;       (* arm_ADD_VEC Q16 Q16 Q17 32 128 *)
  0x4a040210;       (* arm_EOR W16 W16 W4 *)
  0x4eb58694;       (* arm_ADD_VEC Q20 Q20 Q21 32 128 *)
  0x4a050231;       (* arm_EOR W17 W17 W5 *)
  0x6e231c03;       (* arm_EOR_VEC Q3 Q0 Q3 128 *)
  0x4a060273;       (* arm_EOR W19 W19 W6 *)
  0x6e271c87;       (* arm_EOR_VEC Q7 Q4 Q7 128 *)
  0x4a070294;       (* arm_EOR W20 W20 W7 *)
  0x6e2b1d0b;       (* arm_EOR_VEC Q11 Q8 Q11 128 *)
  0x13904210;       (* arm_ROR W16 W16 16 *)
  0x6e2f1d8f;       (* arm_EOR_VEC Q15 Q12 Q15 128 *)
  0x13914231;       (* arm_ROR W17 W17 16 *)
  0x6e331e13;       (* arm_EOR_VEC Q19 Q16 Q19 128 *)
  0x13934273;       (* arm_ROR W19 W19 16 *)
  0x6e371e97;       (* arm_EOR_VEC Q23 Q20 Q23 128 *)
  0x13944294;       (* arm_ROR W20 W20 16 *)
  0x6e600863;       (* arm_REV32_VEC Q3 Q3 16 *)
  0x0b10018c;       (* arm_ADD W12 W12 W16 *)
  0x6e6008e7;       (* arm_REV32_VEC Q7 Q7 16 *)
  0x0b1101ad;       (* arm_ADD W13 W13 W17 *)
  0x6e60096b;       (* arm_REV32_VEC Q11 Q11 16 *)
  0x0b1301ce;       (* arm_ADD W14 W14 W19 *)
  0x6e6009ef;       (* arm_REV32_VEC Q15 Q15 16 *)
  0x0b1401ef;       (* arm_ADD W15 W15 W20 *)
  0x6e600a73;       (* arm_REV32_VEC Q19 Q19 16 *)
  0x4a0c0108;       (* arm_EOR W8 W8 W12 *)
  0x6e600af7;       (* arm_REV32_VEC Q23 Q23 16 *)
  0x4a0d0129;       (* arm_EOR W9 W9 W13 *)
  0x4ea38442;       (* arm_ADD_VEC Q2 Q2 Q3 32 128 *)
  0x4a0e014a;       (* arm_EOR W10 W10 W14 *)
  0x4ea784c6;       (* arm_ADD_VEC Q6 Q6 Q7 32 128 *)
  0x4a0f016b;       (* arm_EOR W11 W11 W15 *)
  0x4eab854a;       (* arm_ADD_VEC Q10 Q10 Q11 32 128 *)
  0x13885108;       (* arm_ROR W8 W8 20 *)
  0x4eaf85ce;       (* arm_ADD_VEC Q14 Q14 Q15 32 128 *)
  0x13895129;       (* arm_ROR W9 W9 20 *)
  0x4eb38652;       (* arm_ADD_VEC Q18 Q18 Q19 32 128 *)
  0x138a514a;       (* arm_ROR W10 W10 20 *)
  0x4eb786d6;       (* arm_ADD_VEC Q22 Q22 Q23 32 128 *)
  0x138b516b;       (* arm_ROR W11 W11 20 *)
  0x6e211c58;       (* arm_EOR_VEC Q24 Q2 Q1 128 *)
  0x0b080084;       (* arm_ADD W4 W4 W8 *)
  0x6e251cd9;       (* arm_EOR_VEC Q25 Q6 Q5 128 *)
  0x0b0900a5;       (* arm_ADD W5 W5 W9 *)
  0x6e291d5a;       (* arm_EOR_VEC Q26 Q10 Q9 128 *)
  0x0b0a00c6;       (* arm_ADD W6 W6 W10 *)
  0x6e2d1ddb;       (* arm_EOR_VEC Q27 Q14 Q13 128 *)
  0x0b0b00e7;       (* arm_ADD W7 W7 W11 *)
  0x6e311e5c;       (* arm_EOR_VEC Q28 Q18 Q17 128 *)
  0x4a040210;       (* arm_EOR W16 W16 W4 *)
  0x6e351edd;       (* arm_EOR_VEC Q29 Q22 Q21 128 *)
  0x4a050231;       (* arm_EOR W17 W17 W5 *)
  0x6f2c0701;       (* arm_USHR_VEC Q1 Q24 20 32 128 *)
  0x4a060273;       (* arm_EOR W19 W19 W6 *)
  0x6f2c0725;       (* arm_USHR_VEC Q5 Q25 20 32 128 *)
  0x4a070294;       (* arm_EOR W20 W20 W7 *)
  0x6f2c0749;       (* arm_USHR_VEC Q9 Q26 20 32 128 *)
  0x13906210;       (* arm_ROR W16 W16 24 *)
  0x6f2c076d;       (* arm_USHR_VEC Q13 Q27 20 32 128 *)
  0x13916231;       (* arm_ROR W17 W17 24 *)
  0x6f2c0791;       (* arm_USHR_VEC Q17 Q28 20 32 128 *)
  0x13936273;       (* arm_ROR W19 W19 24 *)
  0x6f2c07b5;       (* arm_USHR_VEC Q21 Q29 20 32 128 *)
  0x13946294;       (* arm_ROR W20 W20 24 *)
  0x6f2c5701;       (* arm_SLI_VEC Q1 Q24 12 128 32 *)
  0x0b10018c;       (* arm_ADD W12 W12 W16 *)
  0x6f2c5725;       (* arm_SLI_VEC Q5 Q25 12 128 32 *)
  0x0b1101ad;       (* arm_ADD W13 W13 W17 *)
  0x6f2c5749;       (* arm_SLI_VEC Q9 Q26 12 128 32 *)
  0x0b1301ce;       (* arm_ADD W14 W14 W19 *)
  0x6f2c576d;       (* arm_SLI_VEC Q13 Q27 12 128 32 *)
  0x0b1401ef;       (* arm_ADD W15 W15 W20 *)
  0x6f2c5791;       (* arm_SLI_VEC Q17 Q28 12 128 32 *)
  0x4a0c0108;       (* arm_EOR W8 W8 W12 *)
  0x6f2c57b5;       (* arm_SLI_VEC Q21 Q29 12 128 32 *)
  0x4a0d0129;       (* arm_EOR W9 W9 W13 *)
  0x4ea18400;       (* arm_ADD_VEC Q0 Q0 Q1 32 128 *)
  0x4a0e014a;       (* arm_EOR W10 W10 W14 *)
  0x4ea58484;       (* arm_ADD_VEC Q4 Q4 Q5 32 128 *)
  0x4a0f016b;       (* arm_EOR W11 W11 W15 *)
  0x4ea98508;       (* arm_ADD_VEC Q8 Q8 Q9 32 128 *)
  0x13886508;       (* arm_ROR W8 W8 25 *)
  0x4ead858c;       (* arm_ADD_VEC Q12 Q12 Q13 32 128 *)
  0x13896529;       (* arm_ROR W9 W9 25 *)
  0x4eb18610;       (* arm_ADD_VEC Q16 Q16 Q17 32 128 *)
  0x138a654a;       (* arm_ROR W10 W10 25 *)
  0x4eb58694;       (* arm_ADD_VEC Q20 Q20 Q21 32 128 *)
  0x138b656b;       (* arm_ROR W11 W11 25 *)
  0x6e231c18;       (* arm_EOR_VEC Q24 Q0 Q3 128 *)
  0x0b090084;       (* arm_ADD W4 W4 W9 *)
  0x6e271c99;       (* arm_EOR_VEC Q25 Q4 Q7 128 *)
  0x0b0a00a5;       (* arm_ADD W5 W5 W10 *)
  0x6e2b1d1a;       (* arm_EOR_VEC Q26 Q8 Q11 128 *)
  0x0b0b00c6;       (* arm_ADD W6 W6 W11 *)
  0x6e2f1d9b;       (* arm_EOR_VEC Q27 Q12 Q15 128 *)
  0x0b0800e7;       (* arm_ADD W7 W7 W8 *)
  0x6e331e1c;       (* arm_EOR_VEC Q28 Q16 Q19 128 *)
  0x4a040294;       (* arm_EOR W20 W20 W4 *)
  0x6e371e9d;       (* arm_EOR_VEC Q29 Q20 Q23 128 *)
  0x4a050210;       (* arm_EOR W16 W16 W5 *)
  0x6f280703;       (* arm_USHR_VEC Q3 Q24 24 32 128 *)
  0x4a060231;       (* arm_EOR W17 W17 W6 *)
  0x6f280727;       (* arm_USHR_VEC Q7 Q25 24 32 128 *)
  0x4a070273;       (* arm_EOR W19 W19 W7 *)
  0x6f28074b;       (* arm_USHR_VEC Q11 Q26 24 32 128 *)
  0x13944294;       (* arm_ROR W20 W20 16 *)
  0x6f28076f;       (* arm_USHR_VEC Q15 Q27 24 32 128 *)
  0x13904210;       (* arm_ROR W16 W16 16 *)
  0x6f280793;       (* arm_USHR_VEC Q19 Q28 24 32 128 *)
  0x13914231;       (* arm_ROR W17 W17 16 *)
  0x6f2807b7;       (* arm_USHR_VEC Q23 Q29 24 32 128 *)
  0x13934273;       (* arm_ROR W19 W19 16 *)
  0x6f285703;       (* arm_SLI_VEC Q3 Q24 8 128 32 *)
  0x0b1401ce;       (* arm_ADD W14 W14 W20 *)
  0x6f285727;       (* arm_SLI_VEC Q7 Q25 8 128 32 *)
  0x0b1001ef;       (* arm_ADD W15 W15 W16 *)
  0x6f28574b;       (* arm_SLI_VEC Q11 Q26 8 128 32 *)
  0x0b11018c;       (* arm_ADD W12 W12 W17 *)
  0x6f28576f;       (* arm_SLI_VEC Q15 Q27 8 128 32 *)
  0x0b1301ad;       (* arm_ADD W13 W13 W19 *)
  0x6f285793;       (* arm_SLI_VEC Q19 Q28 8 128 32 *)
  0x4a0e0129;       (* arm_EOR W9 W9 W14 *)
  0x6f2857b7;       (* arm_SLI_VEC Q23 Q29 8 128 32 *)
  0x4a0f014a;       (* arm_EOR W10 W10 W15 *)
  0x4ea38442;       (* arm_ADD_VEC Q2 Q2 Q3 32 128 *)
  0x4a0c016b;       (* arm_EOR W11 W11 W12 *)
  0x4ea784c6;       (* arm_ADD_VEC Q6 Q6 Q7 32 128 *)
  0x4a0d0108;       (* arm_EOR W8 W8 W13 *)
  0x4eab854a;       (* arm_ADD_VEC Q10 Q10 Q11 32 128 *)
  0x13895129;       (* arm_ROR W9 W9 20 *)
  0x4eaf85ce;       (* arm_ADD_VEC Q14 Q14 Q15 32 128 *)
  0x138a514a;       (* arm_ROR W10 W10 20 *)
  0x4eb38652;       (* arm_ADD_VEC Q18 Q18 Q19 32 128 *)
  0x138b516b;       (* arm_ROR W11 W11 20 *)
  0x4eb786d6;       (* arm_ADD_VEC Q22 Q22 Q23 32 128 *)
  0x13885108;       (* arm_ROR W8 W8 20 *)
  0x6e211c58;       (* arm_EOR_VEC Q24 Q2 Q1 128 *)
  0x0b090084;       (* arm_ADD W4 W4 W9 *)
  0x6e251cd9;       (* arm_EOR_VEC Q25 Q6 Q5 128 *)
  0x0b0a00a5;       (* arm_ADD W5 W5 W10 *)
  0x6e291d5a;       (* arm_EOR_VEC Q26 Q10 Q9 128 *)
  0x0b0b00c6;       (* arm_ADD W6 W6 W11 *)
  0x6e2d1ddb;       (* arm_EOR_VEC Q27 Q14 Q13 128 *)
  0x0b0800e7;       (* arm_ADD W7 W7 W8 *)
  0x6e311e5c;       (* arm_EOR_VEC Q28 Q18 Q17 128 *)
  0x4a040294;       (* arm_EOR W20 W20 W4 *)
  0x6e351edd;       (* arm_EOR_VEC Q29 Q22 Q21 128 *)
  0x4a050210;       (* arm_EOR W16 W16 W5 *)
  0x6f270701;       (* arm_USHR_VEC Q1 Q24 25 32 128 *)
  0x4a060231;       (* arm_EOR W17 W17 W6 *)
  0x6f270725;       (* arm_USHR_VEC Q5 Q25 25 32 128 *)
  0x4a070273;       (* arm_EOR W19 W19 W7 *)
  0x6f270749;       (* arm_USHR_VEC Q9 Q26 25 32 128 *)
  0x13946294;       (* arm_ROR W20 W20 24 *)
  0x6f27076d;       (* arm_USHR_VEC Q13 Q27 25 32 128 *)
  0x13906210;       (* arm_ROR W16 W16 24 *)
  0x6f270791;       (* arm_USHR_VEC Q17 Q28 25 32 128 *)
  0x13916231;       (* arm_ROR W17 W17 24 *)
  0x6f2707b5;       (* arm_USHR_VEC Q21 Q29 25 32 128 *)
  0x13936273;       (* arm_ROR W19 W19 24 *)
  0x6f275701;       (* arm_SLI_VEC Q1 Q24 7 128 32 *)
  0x0b1401ce;       (* arm_ADD W14 W14 W20 *)
  0x6f275725;       (* arm_SLI_VEC Q5 Q25 7 128 32 *)
  0x0b1001ef;       (* arm_ADD W15 W15 W16 *)
  0x6f275749;       (* arm_SLI_VEC Q9 Q26 7 128 32 *)
  0x0b11018c;       (* arm_ADD W12 W12 W17 *)
  0x6f27576d;       (* arm_SLI_VEC Q13 Q27 7 128 32 *)
  0x0b1301ad;       (* arm_ADD W13 W13 W19 *)
  0x6f275791;       (* arm_SLI_VEC Q17 Q28 7 128 32 *)
  0x4a0e0129;       (* arm_EOR W9 W9 W14 *)
  0x6f2757b5;       (* arm_SLI_VEC Q21 Q29 7 128 32 *)
  0x4a0f014a;       (* arm_EOR W10 W10 W15 *)
  0x6e024042;       (* arm_EXT Q2 Q2 Q2 64 *)
  0x4a0c016b;       (* arm_EOR W11 W11 W12 *)
  0x6e0640c6;       (* arm_EXT Q6 Q6 Q6 64 *)
  0x4a0d0108;       (* arm_EOR W8 W8 W13 *)
  0x6e0a414a;       (* arm_EXT Q10 Q10 Q10 64 *)
  0x13896529;       (* arm_ROR W9 W9 25 *)
  0x6e0e41ce;       (* arm_EXT Q14 Q14 Q14 64 *)
  0x138a654a;       (* arm_ROR W10 W10 25 *)
  0x6e124252;       (* arm_EXT Q18 Q18 Q18 64 *)
  0x138b656b;       (* arm_ROR W11 W11 25 *)
  0x6e1642d6;       (* arm_EXT Q22 Q22 Q22 64 *)
  0x13886508;       (* arm_ROR W8 W8 25 *)
  0x6e032063;       (* arm_EXT Q3 Q3 Q3 32 *)
  0x6e0720e7;       (* arm_EXT Q7 Q7 Q7 32 *)
  0x6e0b216b;       (* arm_EXT Q11 Q11 Q11 32 *)
  0x6e0f21ef;       (* arm_EXT Q15 Q15 Q15 32 *)
  0x6e132273;       (* arm_EXT Q19 Q19 Q19 32 *)
  0x6e1722f7;       (* arm_EXT Q23 Q23 Q23 32 *)
  0x6e016021;       (* arm_EXT Q1 Q1 Q1 96 *)
  0x6e0560a5;       (* arm_EXT Q5 Q5 Q5 96 *)
  0x6e096129;       (* arm_EXT Q9 Q9 Q9 96 *)
  0x6e0d61ad;       (* arm_EXT Q13 Q13 Q13 96 *)
  0x6e116231;       (* arm_EXT Q17 Q17 Q17 96 *)
  0x6e1562b5;       (* arm_EXT Q21 Q21 Q21 96 *)
  0xf10006b5;       (* arm_SUBS X21 X21 (rvalue (word 1)) *)
  0x54ffcce1;       (* arm_BNE (word 2095516) *)
  0x528f0cb5;       (* arm_MOV W21 (rvalue (word 30821)) *)
  0x72ac2e15;       (* arm_MOVK W21 (word 24944) 16 *)
  0x0b150084;       (* arm_ADD W4 W4 W21 *)
  0x528c8dd5;       (* arm_MOV W21 (rvalue (word 25710)) *)
  0x72a66415;       (* arm_MOVK W21 (word 13088) 16 *)
  0x0b1500a5;       (* arm_ADD W5 W5 W21 *)
  0x5285a655;       (* arm_MOV W21 (rvalue (word 11570)) *)
  0x72af2c55;       (* arm_MOVK W21 (word 31074) 16 *)
  0x0b1500c6;       (* arm_ADD W6 W6 W21 *)
  0x528cae95;       (* arm_MOV W21 (rvalue (word 25972)) *)
  0x72ad6415;       (* arm_MOVK W21 (word 27424) 16 *)
  0x0b1500e7;       (* arm_ADD W7 W7 W21 *)
  0x29405855;       (* arm_LDP W21 W22 X2 (Immediate_Offset (iword (&0))) *)
  0x0b150108;       (* arm_ADD W8 W8 W21 *)
  0x0b160129;       (* arm_ADD W9 W9 W22 *)
  0x29415855;       (* arm_LDP W21 W22 X2 (Immediate_Offset (iword (&8))) *)
  0x0b15014a;       (* arm_ADD W10 W10 W21 *)
  0x0b16016b;       (* arm_ADD W11 W11 W22 *)
  0x29425855;       (* arm_LDP W21 W22 X2 (Immediate_Offset (iword (&16))) *)
  0x0b15018c;       (* arm_ADD W12 W12 W21 *)
  0x0b1601ad;       (* arm_ADD W13 W13 W22 *)
  0x29435855;       (* arm_LDP W21 W22 X2 (Immediate_Offset (iword (&24))) *)
  0x0b1501ce;       (* arm_ADD W14 W14 W21 *)
  0x0b1601ef;       (* arm_ADD W15 W15 W22 *)
  0x29405875;       (* arm_LDP W21 W22 X3 (Immediate_Offset (iword (&0))) *)
  0x110006b5;       (* arm_ADD W21 W21 (rvalue (word 1)) *)
  0x0b150210;       (* arm_ADD W16 W16 W21 *)
  0x0b160231;       (* arm_ADD W17 W17 W22 *)
  0x29415875;       (* arm_LDP W21 W22 X3 (Immediate_Offset (iword (&8))) *)
  0x0b150273;       (* arm_ADD W19 W19 W21 *)
  0x0b160294;       (* arm_ADD W20 W20 W22 *)
  0xaa058084;       (* arm_ORR X4 X4 (Shiftedreg X5 LSL 32) *)
  0xaa0780c6;       (* arm_ORR X6 X6 (Shiftedreg X7 LSL 32) *)
  0xaa098108;       (* arm_ORR X8 X8 (Shiftedreg X9 LSL 32) *)
  0xaa0b814a;       (* arm_ORR X10 X10 (Shiftedreg X11 LSL 32) *)
  0xaa0d818c;       (* arm_ORR X12 X12 (Shiftedreg X13 LSL 32) *)
  0xaa0f81ce;       (* arm_ORR X14 X14 (Shiftedreg X15 LSL 32) *)
  0xaa118210;       (* arm_ORR X16 X16 (Shiftedreg X17 LSL 32) *)
  0xaa148273;       (* arm_ORR X19 X19 (Shiftedreg X20 LSL 32) *)
  0xad406458;       (* arm_LDP Q24 Q25 X2 (Immediate_Offset (iword (&0))) *)
  0x3dc0007a;       (* arm_LDR Q26 X3 (Immediate_Offset (word 0)) *)
  0x4ebf875a;       (* arm_ADD_VEC Q26 Q26 Q31 32 128 *)
  0x4ebf875a;       (* arm_ADD_VEC Q26 Q26 Q31 32 128 *)
  0x4ebe8400;       (* arm_ADD_VEC Q0 Q0 Q30 32 128 *)
  0x4eb88421;       (* arm_ADD_VEC Q1 Q1 Q24 32 128 *)
  0x4eb98442;       (* arm_ADD_VEC Q2 Q2 Q25 32 128 *)
  0x4eba8463;       (* arm_ADD_VEC Q3 Q3 Q26 32 128 *)
  0x4ebf875a;       (* arm_ADD_VEC Q26 Q26 Q31 32 128 *)
  0x4ebe8484;       (* arm_ADD_VEC Q4 Q4 Q30 32 128 *)
  0x4eb884a5;       (* arm_ADD_VEC Q5 Q5 Q24 32 128 *)
  0x4eb984c6;       (* arm_ADD_VEC Q6 Q6 Q25 32 128 *)
  0x4eba84e7;       (* arm_ADD_VEC Q7 Q7 Q26 32 128 *)
  0x4ebf875a;       (* arm_ADD_VEC Q26 Q26 Q31 32 128 *)
  0x4ebe8508;       (* arm_ADD_VEC Q8 Q8 Q30 32 128 *)
  0x4eb88529;       (* arm_ADD_VEC Q9 Q9 Q24 32 128 *)
  0x4eb9854a;       (* arm_ADD_VEC Q10 Q10 Q25 32 128 *)
  0x4eba856b;       (* arm_ADD_VEC Q11 Q11 Q26 32 128 *)
  0x4ebf875a;       (* arm_ADD_VEC Q26 Q26 Q31 32 128 *)
  0x4ebe858c;       (* arm_ADD_VEC Q12 Q12 Q30 32 128 *)
  0x4eb885ad;       (* arm_ADD_VEC Q13 Q13 Q24 32 128 *)
  0x4eb985ce;       (* arm_ADD_VEC Q14 Q14 Q25 32 128 *)
  0x4eba85ef;       (* arm_ADD_VEC Q15 Q15 Q26 32 128 *)
  0x4ebf875a;       (* arm_ADD_VEC Q26 Q26 Q31 32 128 *)
  0x4ebe8610;       (* arm_ADD_VEC Q16 Q16 Q30 32 128 *)
  0x4eb88631;       (* arm_ADD_VEC Q17 Q17 Q24 32 128 *)
  0x4eb98652;       (* arm_ADD_VEC Q18 Q18 Q25 32 128 *)
  0x4eba8673;       (* arm_ADD_VEC Q19 Q19 Q26 32 128 *)
  0x4ebf875a;       (* arm_ADD_VEC Q26 Q26 Q31 32 128 *)
  0x4ebe8694;       (* arm_ADD_VEC Q20 Q20 Q30 32 128 *)
  0x4eb886b5;       (* arm_ADD_VEC Q21 Q21 Q24 32 128 *)
  0x4eb986d6;       (* arm_ADD_VEC Q22 Q22 Q25 32 128 *)
  0x4eba86f7;       (* arm_ADD_VEC Q23 Q23 Q26 32 128 *)
  0xa9445835;       (* arm_LDP X21 X22 X1 (Immediate_Offset (iword (&64))) *)
  0xca150084;       (* arm_EOR X4 X4 X21 *)
  0xca1600c6;       (* arm_EOR X6 X6 X22 *)
  0xa9041804;       (* arm_STP X4 X6 X0 (Immediate_Offset (iword (&64))) *)
  0xa9455835;       (* arm_LDP X21 X22 X1 (Immediate_Offset (iword (&80))) *)
  0xca150108;       (* arm_EOR X8 X8 X21 *)
  0xca16014a;       (* arm_EOR X10 X10 X22 *)
  0xa9052808;       (* arm_STP X8 X10 X0 (Immediate_Offset (iword (&80))) *)
  0xa9465835;       (* arm_LDP X21 X22 X1 (Immediate_Offset (iword (&96))) *)
  0xca15018c;       (* arm_EOR X12 X12 X21 *)
  0xca1601ce;       (* arm_EOR X14 X14 X22 *)
  0xa906380c;       (* arm_STP X12 X14 X0 (Immediate_Offset (iword (&96))) *)
  0xa9475835;       (* arm_LDP X21 X22 X1 (Immediate_Offset (iword (&112))) *)
  0xca150210;       (* arm_EOR X16 X16 X21 *)
  0xca160273;       (* arm_EOR X19 X19 X22 *)
  0xa9074c10;       (* arm_STP X16 X19 X0 (Immediate_Offset (iword (&112))) *)
  0xa94017e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&0))) *)
  0xa9405835;       (* arm_LDP X21 X22 X1 (Immediate_Offset (iword (&0))) *)
  0xca150084;       (* arm_EOR X4 X4 X21 *)
  0xca1600a5;       (* arm_EOR X5 X5 X22 *)
  0xa9001404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  0xa94117e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&16))) *)
  0xa9415835;       (* arm_LDP X21 X22 X1 (Immediate_Offset (iword (&16))) *)
  0xca150084;       (* arm_EOR X4 X4 X21 *)
  0xca1600a5;       (* arm_EOR X5 X5 X22 *)
  0xa9011404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  0xa94217e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&32))) *)
  0xa9425835;       (* arm_LDP X21 X22 X1 (Immediate_Offset (iword (&32))) *)
  0xca150084;       (* arm_EOR X4 X4 X21 *)
  0xca1600a5;       (* arm_EOR X5 X5 X22 *)
  0xa9021404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  0xa94317e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&48))) *)
  0xa9435835;       (* arm_LDP X21 X22 X1 (Immediate_Offset (iword (&48))) *)
  0xca150084;       (* arm_EOR X4 X4 X21 *)
  0xca1600a5;       (* arm_EOR X5 X5 X22 *)
  0xa9031404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  0xad44703b;       (* arm_LDP Q27 Q28 X1 (Immediate_Offset (iword (&128))) *)
  0xad45783d;       (* arm_LDP Q29 Q30 X1 (Immediate_Offset (iword (&160))) *)
  0x6e3b1c00;       (* arm_EOR_VEC Q0 Q0 Q27 128 *)
  0x6e3c1c21;       (* arm_EOR_VEC Q1 Q1 Q28 128 *)
  0x6e3d1c42;       (* arm_EOR_VEC Q2 Q2 Q29 128 *)
  0x6e3e1c63;       (* arm_EOR_VEC Q3 Q3 Q30 128 *)
  0xad040400;       (* arm_STP Q0 Q1 X0 (Immediate_Offset (iword (&128))) *)
  0xad050c02;       (* arm_STP Q2 Q3 X0 (Immediate_Offset (iword (&160))) *)
  0xad46703b;       (* arm_LDP Q27 Q28 X1 (Immediate_Offset (iword (&192))) *)
  0xad47783d;       (* arm_LDP Q29 Q30 X1 (Immediate_Offset (iword (&224))) *)
  0x6e3b1c84;       (* arm_EOR_VEC Q4 Q4 Q27 128 *)
  0x6e3c1ca5;       (* arm_EOR_VEC Q5 Q5 Q28 128 *)
  0x6e3d1cc6;       (* arm_EOR_VEC Q6 Q6 Q29 128 *)
  0x6e3e1ce7;       (* arm_EOR_VEC Q7 Q7 Q30 128 *)
  0xad061404;       (* arm_STP Q4 Q5 X0 (Immediate_Offset (iword (&192))) *)
  0xad071c06;       (* arm_STP Q6 Q7 X0 (Immediate_Offset (iword (&224))) *)
  0xad48703b;       (* arm_LDP Q27 Q28 X1 (Immediate_Offset (iword (&256))) *)
  0xad49783d;       (* arm_LDP Q29 Q30 X1 (Immediate_Offset (iword (&288))) *)
  0x6e3b1d08;       (* arm_EOR_VEC Q8 Q8 Q27 128 *)
  0x6e3c1d29;       (* arm_EOR_VEC Q9 Q9 Q28 128 *)
  0x6e3d1d4a;       (* arm_EOR_VEC Q10 Q10 Q29 128 *)
  0x6e3e1d6b;       (* arm_EOR_VEC Q11 Q11 Q30 128 *)
  0xad082408;       (* arm_STP Q8 Q9 X0 (Immediate_Offset (iword (&256))) *)
  0xad092c0a;       (* arm_STP Q10 Q11 X0 (Immediate_Offset (iword (&288))) *)
  0xad4a703b;       (* arm_LDP Q27 Q28 X1 (Immediate_Offset (iword (&320))) *)
  0xad4b783d;       (* arm_LDP Q29 Q30 X1 (Immediate_Offset (iword (&352))) *)
  0x6e3b1d8c;       (* arm_EOR_VEC Q12 Q12 Q27 128 *)
  0x6e3c1dad;       (* arm_EOR_VEC Q13 Q13 Q28 128 *)
  0x6e3d1dce;       (* arm_EOR_VEC Q14 Q14 Q29 128 *)
  0x6e3e1def;       (* arm_EOR_VEC Q15 Q15 Q30 128 *)
  0xad0a340c;       (* arm_STP Q12 Q13 X0 (Immediate_Offset (iword (&320))) *)
  0xad0b3c0e;       (* arm_STP Q14 Q15 X0 (Immediate_Offset (iword (&352))) *)
  0xad4c703b;       (* arm_LDP Q27 Q28 X1 (Immediate_Offset (iword (&384))) *)
  0xad4d783d;       (* arm_LDP Q29 Q30 X1 (Immediate_Offset (iword (&416))) *)
  0x6e3b1e10;       (* arm_EOR_VEC Q16 Q16 Q27 128 *)
  0x6e3c1e31;       (* arm_EOR_VEC Q17 Q17 Q28 128 *)
  0x6e3d1e52;       (* arm_EOR_VEC Q18 Q18 Q29 128 *)
  0x6e3e1e73;       (* arm_EOR_VEC Q19 Q19 Q30 128 *)
  0xad0c4410;       (* arm_STP Q16 Q17 X0 (Immediate_Offset (iword (&384))) *)
  0xad0d4c12;       (* arm_STP Q18 Q19 X0 (Immediate_Offset (iword (&416))) *)
  0xad4e703b;       (* arm_LDP Q27 Q28 X1 (Immediate_Offset (iword (&448))) *)
  0xad4f783d;       (* arm_LDP Q29 Q30 X1 (Immediate_Offset (iword (&480))) *)
  0x6e3b1e94;       (* arm_EOR_VEC Q20 Q20 Q27 128 *)
  0x6e3c1eb5;       (* arm_EOR_VEC Q21 Q21 Q28 128 *)
  0x6e3d1ed6;       (* arm_EOR_VEC Q22 Q22 Q29 128 *)
  0x6e3e1ef7;       (* arm_EOR_VEC Q23 Q23 Q30 128 *)
  0xad0e5414;       (* arm_STP Q20 Q21 X0 (Immediate_Offset (iword (&448))) *)
  0xad0f5c16;       (* arm_STP Q22 Q23 X0 (Immediate_Offset (iword (&480))) *)
  0xa9495bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&144))) *)
  0xa94853f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&128))) *)
  0x6d473fee;       (* arm_LDP D14 D15 SP (Immediate_Offset (iword (&112))) *)
  0x6d4637ec;       (* arm_LDP D12 D13 SP (Immediate_Offset (iword (&96))) *)
  0x6d452fea;       (* arm_LDP D10 D11 SP (Immediate_Offset (iword (&80))) *)
  0x6d4427e8;       (* arm_LDP D8 D9 SP (Immediate_Offset (iword (&64))) *)
  0x910283ff;       (* arm_ADD SP SP (rvalue (word 160)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let CHACHA20_8BLOCK_XOR_EXEC = ARM_MK_EXEC_RULE chacha20_8block_xor_mc;;

(* ------------------------------------------------------------------------- *)
(* Simulation normal forms. A vector register holds one row of a block, lane *)
(* j word 4r+j, as a join of its four lanes; the shift idioms are turned     *)
(* back into rotations. A general-purpose register holds a state word as     *)
(* word_zx of a 32-bit term. Then the lanes and words come out syntactically *)
(* as the terms of the spec.                                                 *)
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
let CHACHA20_ROL8 = prove
 (`!x:int32. word_or (word_shl x 8) (word_and (word_ushr x 24) (word 255)) =
             word_rol x 8`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_ROR_ROL = prove
 (`!x:int32.
     word_subword (word_join x x:int64) (16,32):int32 = word_rol x 16 /\
     word_subword (word_join x x:int64) (20,32):int32 = word_rol x 12 /\
     word_subword (word_join x x:int64) (24,32):int32 = word_rol x 8 /\
     word_subword (word_join x x:int64) (25,32):int32 = word_rol x 7`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_ORR_JOIN = prove
 (`!(a:int32) (b:int32). word_or (word_zx a:int64) (word_shl (word_zx b) 32) =
               word_join b a`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_EXT_32,CHACHA20_EXT_64,CHACHA20_EXT_96 =
  let mk n tm = prove(tm, CONV_TAC WORD_BLAST) in
  mk 32
  `!(a3:int32) (a2:int32) (a1:int32) (a0:int32) (b3:int32) (b2:int32) (b1:int32) (b0:int32).
     word_subword
      (word_join (word_join (word_join a3 a2:int64) (word_join a1 a0:int64):int128)
                 (word_join (word_join b3 b2:int64) (word_join b1 b0:int64):int128)
       :(256)word) (32,128):int128 =
     word_join (word_join a0 b3:int64) (word_join b2 b1:int64)`,
  mk 64
  `!(a3:int32) (a2:int32) (a1:int32) (a0:int32) (b3:int32) (b2:int32) (b1:int32) (b0:int32).
     word_subword
      (word_join (word_join (word_join a3 a2:int64) (word_join a1 a0:int64):int128)
                 (word_join (word_join b3 b2:int64) (word_join b1 b0:int64):int128)
       :(256)word) (64,128):int128 =
     word_join (word_join a1 a0:int64) (word_join b3 b2:int64)`,
  mk 96
  `!(a3:int32) (a2:int32) (a1:int32) (a0:int32) (b3:int32) (b2:int32) (b1:int32) (b0:int32).
     word_subword
      (word_join (word_join (word_join a3 a2:int64) (word_join a1 a0:int64):int128)
                 (word_join (word_join b3 b2:int64) (word_join b1 b0:int64):int128)
       :(256)word) (96,128):int128 =
     word_join (word_join a2 a1:int64) (word_join a0 b3:int64)`;;

let CHACHA20_SIMD_CONV =
  REWRITE_CONV[CHACHA20_WORD_ZX_ZX; CHACHA20_WORD_DUPLICATE] THENC
  TOP_DEPTH_CONV
   (REWR_CONV CHACHA20_WORD_XOR_JOIN_128 ORELSEC
    REWR_CONV CHACHA20_WORD_XOR_JOIN_64 ORELSEC
    REWR_CONV WORD_SUBWORD_XOR ORELSEC
    REWR_CONV CHACHA20_EXT_32 ORELSEC
    REWR_CONV CHACHA20_EXT_64 ORELSEC
    REWR_CONV CHACHA20_EXT_96 ORELSEC
    WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV THENC
  REWRITE_CONV[CHACHA20_ROL16; CHACHA20_ROL12; CHACHA20_ROL8; CHACHA20_ROL7];;

let CHACHA20_SCALAR_CONV =
  REWRITE_CONV[CHACHA20_WORD_ZX_ZX; CHACHA20_ROR_ROL; CHACHA20_ORR_JOIN;
               CHACHA20_WORD_XOR_JOIN_64];;

(*** A step can leave the newest assumption on a register other than the one
     it wrote, so normalize every register read that is not yet in normal
     form: four 32-bit lanes for vectors, checked two levels deep since a
     new result has normal operands. ***)

let CHACHA20_SIMD_NORMAL =
  let heads = ["word_add"; "word_xor"; "word_rol"; "EL"; "word"; "NUMERAL"] in
  let head_ok t = is_var t ||
    (try mem (fst(dest_const(fst(strip_comb t)))) heads with _ -> false) in
  let lane t = head_ok t && forall head_ok (snd(strip_comb t)) in
  let join t = match t with
      Comb(Comb(Const("word_join",_),h),l) -> Some(h,l) | _ -> None in
  fun t ->
    (try fst(dest_const(rator t)) = "word" with _ -> false) ||
    match join t with
      Some(h,l) ->
       (match join h,join l with
          Some(a,b),Some(c,d) -> forall lane [a;b;c;d]
        | _ -> false)
    | None -> false;;

let CHACHA20_SIMD_TAC =
  let simdable = can (term_match [] `read X (s:armstate):int128 = whatever`)
  and scalar = can (term_match [] `read X (s:armstate):int64 = whatever`) in
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if simdable c && not(CHACHA20_SIMD_NORMAL(rand c))
    then CONV_RULE(RAND_CONV CHACHA20_SIMD_CONV) th
    else if scalar c then CONV_RULE(RAND_CONV CHACHA20_SCALAR_CONV) th
    else th);;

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
let CHACHA20_LIST_EXPAND_128 = CHACHA20_LIST_EXPAND_RULE 128;;

let CHACHA20_KEYSTREAM_8 = prove
 (`!key counter nonce.
     chacha20_keystream key counter nonce 8 =
     APPEND (chacha20_block key (word_add counter (word 0)) nonce)
      (APPEND (chacha20_block key (word_add counter (word 1)) nonce)
       (APPEND (chacha20_block key (word_add counter (word 2)) nonce)
        (APPEND (chacha20_block key (word_add counter (word 3)) nonce)
         (APPEND (chacha20_block key (word_add counter (word 4)) nonce)
          (APPEND (chacha20_block key (word_add counter (word 5)) nonce)
           (APPEND (chacha20_block key (word_add counter (word 6)) nonce)
                   (chacha20_block key (word_add counter (word 7))
                     nonce)))))))`,
  REWRITE_TAC[num_CONV `8`; num_CONV `7`; num_CONV `6`; num_CONV `5`;
              num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`] THEN
  REWRITE_TAC[chacha20_keystream; APPEND; GSYM APPEND_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(*** The state of block b after i double rounds, and its row r as a vector ***)

let chacha20_st = new_definition
 `chacha20_st key counter nonce i b =
    chacha20_doublerounds i
     (chacha20_init key (word_add counter (word b)) nonce)`;;

let chacha20_row = new_definition
 `chacha20_row key counter nonce i b r : int128 =
    word_join
     (word_join (EL (4 * r + 3) (chacha20_st key counter nonce i b))
                (EL (4 * r + 2) (chacha20_st key counter nonce i b)):int64)
     (word_join (EL (4 * r + 1) (chacha20_st key counter nonce i b))
                (EL (4 * r) (chacha20_st key counter nonce i b)):int64)`;;

(* ------------------------------------------------------------------------- *)
(* Loop invariants: blocks 2..7 by rows in Q0..Q23, the scalar block in      *)
(* X4..X17, X19, X20; in the second loop block 0's keystream is on the stack. *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_8BLOCK_XOR_INV0 = `\i s.
        (read X0 s = out /\
         read X1 s = inp /\
         read X2 s = key /\
         read X3 s = ctr /\
         read SP s = stackpointer /\
         read (memory :> bytes(inp,512)) s = num_of_wordlist (m:int32 list) /\
         read (memory :> bytes32 (key)) s = EL 0 k /\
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
         read Q30 s = word 0x6b20657479622d323320646e61707865 /\
         read Q31 s = word 1 /\
         read X21 s = word(5 - i) /\
         read Q0 s = chacha20_row k counter nonce (i) 2 0 /\
         read Q1 s = chacha20_row k counter nonce (i) 2 1 /\
         read Q2 s = chacha20_row k counter nonce (i) 2 2 /\
         read Q3 s = chacha20_row k counter nonce (i) 2 3 /\
         read Q4 s = chacha20_row k counter nonce (i) 3 0 /\
         read Q5 s = chacha20_row k counter nonce (i) 3 1 /\
         read Q6 s = chacha20_row k counter nonce (i) 3 2 /\
         read Q7 s = chacha20_row k counter nonce (i) 3 3 /\
         read Q8 s = chacha20_row k counter nonce (i) 4 0 /\
         read Q9 s = chacha20_row k counter nonce (i) 4 1 /\
         read Q10 s = chacha20_row k counter nonce (i) 4 2 /\
         read Q11 s = chacha20_row k counter nonce (i) 4 3 /\
         read Q12 s = chacha20_row k counter nonce (i) 5 0 /\
         read Q13 s = chacha20_row k counter nonce (i) 5 1 /\
         read Q14 s = chacha20_row k counter nonce (i) 5 2 /\
         read Q15 s = chacha20_row k counter nonce (i) 5 3 /\
         read Q16 s = chacha20_row k counter nonce (i) 6 0 /\
         read Q17 s = chacha20_row k counter nonce (i) 6 1 /\
         read Q18 s = chacha20_row k counter nonce (i) 6 2 /\
         read Q19 s = chacha20_row k counter nonce (i) 6 3 /\
         read Q20 s = chacha20_row k counter nonce (i) 7 0 /\
         read Q21 s = chacha20_row k counter nonce (i) 7 1 /\
         read Q22 s = chacha20_row k counter nonce (i) 7 2 /\
         read Q23 s = chacha20_row k counter nonce (i) 7 3 /\
         read X4 s = word_zx(EL 0 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X5 s = word_zx(EL 1 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X6 s = word_zx(EL 2 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X7 s = word_zx(EL 3 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X8 s = word_zx(EL 4 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X9 s = word_zx(EL 5 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X10 s = word_zx(EL 6 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X11 s = word_zx(EL 7 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X12 s = word_zx(EL 8 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X13 s = word_zx(EL 9 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X14 s = word_zx(EL 10 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X15 s = word_zx(EL 11 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X16 s = word_zx(EL 12 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X17 s = word_zx(EL 13 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X19 s = word_zx(EL 14 (chacha20_st k counter nonce (2 * i) 0)) /\
         read X20 s = word_zx(EL 15 (chacha20_st k counter nonce (2 * i) 0))) /\
        (read ZF s <=> i = 5)`;;

let CHACHA20_8BLOCK_XOR_MID = `\s.
        read X0 s = out /\
        read X1 s = inp /\
        read X2 s = key /\
        read X3 s = ctr /\
        read SP s = stackpointer /\
        read (memory :> bytes(inp,512)) s = num_of_wordlist (m:int32 list) /\
        read (memory :> bytes32 (key)) s = EL 0 k /\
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
        read Q30 s = word 0x6b20657479622d323320646e61707865 /\
        read Q31 s = word 1 /\
        read (memory :> bytes64 (stackpointer)) s = word_join (EL 1 (chacha20_block k counter nonce)) (EL 0 (chacha20_block k counter nonce)) /\
        read (memory :> bytes64 (word_add stackpointer (word 8))) s = word_join (EL 3 (chacha20_block k counter nonce)) (EL 2 (chacha20_block k counter nonce)) /\
        read (memory :> bytes64 (word_add stackpointer (word 16))) s = word_join (EL 5 (chacha20_block k counter nonce)) (EL 4 (chacha20_block k counter nonce)) /\
        read (memory :> bytes64 (word_add stackpointer (word 24))) s = word_join (EL 7 (chacha20_block k counter nonce)) (EL 6 (chacha20_block k counter nonce)) /\
        read (memory :> bytes64 (word_add stackpointer (word 32))) s = word_join (EL 9 (chacha20_block k counter nonce)) (EL 8 (chacha20_block k counter nonce)) /\
        read (memory :> bytes64 (word_add stackpointer (word 40))) s = word_join (EL 11 (chacha20_block k counter nonce)) (EL 10 (chacha20_block k counter nonce)) /\
        read (memory :> bytes64 (word_add stackpointer (word 48))) s = word_join (EL 13 (chacha20_block k counter nonce)) (EL 12 (chacha20_block k counter nonce)) /\
        read (memory :> bytes64 (word_add stackpointer (word 56))) s = word_join (EL 15 (chacha20_block k counter nonce)) (EL 14 (chacha20_block k counter nonce)) /\
        read Q0 s = chacha20_row k counter nonce (5) 2 0 /\
        read Q1 s = chacha20_row k counter nonce (5) 2 1 /\
        read Q2 s = chacha20_row k counter nonce (5) 2 2 /\
        read Q3 s = chacha20_row k counter nonce (5) 2 3 /\
        read Q4 s = chacha20_row k counter nonce (5) 3 0 /\
        read Q5 s = chacha20_row k counter nonce (5) 3 1 /\
        read Q6 s = chacha20_row k counter nonce (5) 3 2 /\
        read Q7 s = chacha20_row k counter nonce (5) 3 3 /\
        read Q8 s = chacha20_row k counter nonce (5) 4 0 /\
        read Q9 s = chacha20_row k counter nonce (5) 4 1 /\
        read Q10 s = chacha20_row k counter nonce (5) 4 2 /\
        read Q11 s = chacha20_row k counter nonce (5) 4 3 /\
        read Q12 s = chacha20_row k counter nonce (5) 5 0 /\
        read Q13 s = chacha20_row k counter nonce (5) 5 1 /\
        read Q14 s = chacha20_row k counter nonce (5) 5 2 /\
        read Q15 s = chacha20_row k counter nonce (5) 5 3 /\
        read Q16 s = chacha20_row k counter nonce (5) 6 0 /\
        read Q17 s = chacha20_row k counter nonce (5) 6 1 /\
        read Q18 s = chacha20_row k counter nonce (5) 6 2 /\
        read Q19 s = chacha20_row k counter nonce (5) 6 3 /\
        read Q20 s = chacha20_row k counter nonce (5) 7 0 /\
        read Q21 s = chacha20_row k counter nonce (5) 7 1 /\
        read Q22 s = chacha20_row k counter nonce (5) 7 2 /\
        read Q23 s = chacha20_row k counter nonce (5) 7 3 /\
        read X4 s = word_zx(EL 0 (chacha20_st k counter nonce (0) 1)) /\
        read X5 s = word_zx(EL 1 (chacha20_st k counter nonce (0) 1)) /\
        read X6 s = word_zx(EL 2 (chacha20_st k counter nonce (0) 1)) /\
        read X7 s = word_zx(EL 3 (chacha20_st k counter nonce (0) 1)) /\
        read X8 s = word_zx(EL 4 (chacha20_st k counter nonce (0) 1)) /\
        read X9 s = word_zx(EL 5 (chacha20_st k counter nonce (0) 1)) /\
        read X10 s = word_zx(EL 6 (chacha20_st k counter nonce (0) 1)) /\
        read X11 s = word_zx(EL 7 (chacha20_st k counter nonce (0) 1)) /\
        read X12 s = word_zx(EL 8 (chacha20_st k counter nonce (0) 1)) /\
        read X13 s = word_zx(EL 9 (chacha20_st k counter nonce (0) 1)) /\
        read X14 s = word_zx(EL 10 (chacha20_st k counter nonce (0) 1)) /\
        read X15 s = word_zx(EL 11 (chacha20_st k counter nonce (0) 1)) /\
        read X16 s = word_zx(EL 12 (chacha20_st k counter nonce (0) 1)) /\
        read X17 s = word_zx(EL 13 (chacha20_st k counter nonce (0) 1)) /\
        read X19 s = word_zx(EL 14 (chacha20_st k counter nonce (0) 1)) /\
        read X20 s = word_zx(EL 15 (chacha20_st k counter nonce (0) 1))`;;

let CHACHA20_8BLOCK_XOR_INV1 = `\i s.
        (read X0 s = out /\
         read X1 s = inp /\
         read X2 s = key /\
         read X3 s = ctr /\
         read SP s = stackpointer /\
         read (memory :> bytes(inp,512)) s = num_of_wordlist (m:int32 list) /\
         read (memory :> bytes32 (key)) s = EL 0 k /\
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
         read Q30 s = word 0x6b20657479622d323320646e61707865 /\
         read Q31 s = word 1 /\
         read X21 s = word(5 - i) /\
         read (memory :> bytes64 (stackpointer)) s = word_join (EL 1 (chacha20_block k counter nonce)) (EL 0 (chacha20_block k counter nonce)) /\
         read (memory :> bytes64 (word_add stackpointer (word 8))) s = word_join (EL 3 (chacha20_block k counter nonce)) (EL 2 (chacha20_block k counter nonce)) /\
         read (memory :> bytes64 (word_add stackpointer (word 16))) s = word_join (EL 5 (chacha20_block k counter nonce)) (EL 4 (chacha20_block k counter nonce)) /\
         read (memory :> bytes64 (word_add stackpointer (word 24))) s = word_join (EL 7 (chacha20_block k counter nonce)) (EL 6 (chacha20_block k counter nonce)) /\
         read (memory :> bytes64 (word_add stackpointer (word 32))) s = word_join (EL 9 (chacha20_block k counter nonce)) (EL 8 (chacha20_block k counter nonce)) /\
         read (memory :> bytes64 (word_add stackpointer (word 40))) s = word_join (EL 11 (chacha20_block k counter nonce)) (EL 10 (chacha20_block k counter nonce)) /\
         read (memory :> bytes64 (word_add stackpointer (word 48))) s = word_join (EL 13 (chacha20_block k counter nonce)) (EL 12 (chacha20_block k counter nonce)) /\
         read (memory :> bytes64 (word_add stackpointer (word 56))) s = word_join (EL 15 (chacha20_block k counter nonce)) (EL 14 (chacha20_block k counter nonce)) /\
         read Q0 s = chacha20_row k counter nonce (5 + i) 2 0 /\
         read Q1 s = chacha20_row k counter nonce (5 + i) 2 1 /\
         read Q2 s = chacha20_row k counter nonce (5 + i) 2 2 /\
         read Q3 s = chacha20_row k counter nonce (5 + i) 2 3 /\
         read Q4 s = chacha20_row k counter nonce (5 + i) 3 0 /\
         read Q5 s = chacha20_row k counter nonce (5 + i) 3 1 /\
         read Q6 s = chacha20_row k counter nonce (5 + i) 3 2 /\
         read Q7 s = chacha20_row k counter nonce (5 + i) 3 3 /\
         read Q8 s = chacha20_row k counter nonce (5 + i) 4 0 /\
         read Q9 s = chacha20_row k counter nonce (5 + i) 4 1 /\
         read Q10 s = chacha20_row k counter nonce (5 + i) 4 2 /\
         read Q11 s = chacha20_row k counter nonce (5 + i) 4 3 /\
         read Q12 s = chacha20_row k counter nonce (5 + i) 5 0 /\
         read Q13 s = chacha20_row k counter nonce (5 + i) 5 1 /\
         read Q14 s = chacha20_row k counter nonce (5 + i) 5 2 /\
         read Q15 s = chacha20_row k counter nonce (5 + i) 5 3 /\
         read Q16 s = chacha20_row k counter nonce (5 + i) 6 0 /\
         read Q17 s = chacha20_row k counter nonce (5 + i) 6 1 /\
         read Q18 s = chacha20_row k counter nonce (5 + i) 6 2 /\
         read Q19 s = chacha20_row k counter nonce (5 + i) 6 3 /\
         read Q20 s = chacha20_row k counter nonce (5 + i) 7 0 /\
         read Q21 s = chacha20_row k counter nonce (5 + i) 7 1 /\
         read Q22 s = chacha20_row k counter nonce (5 + i) 7 2 /\
         read Q23 s = chacha20_row k counter nonce (5 + i) 7 3 /\
         read X4 s = word_zx(EL 0 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X5 s = word_zx(EL 1 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X6 s = word_zx(EL 2 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X7 s = word_zx(EL 3 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X8 s = word_zx(EL 4 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X9 s = word_zx(EL 5 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X10 s = word_zx(EL 6 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X11 s = word_zx(EL 7 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X12 s = word_zx(EL 8 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X13 s = word_zx(EL 9 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X14 s = word_zx(EL 10 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X15 s = word_zx(EL 11 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X16 s = word_zx(EL 12 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X17 s = word_zx(EL 13 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X19 s = word_zx(EL 14 (chacha20_st k counter nonce (2 * i) 1)) /\
         read X20 s = word_zx(EL 15 (chacha20_st k counter nonce (2 * i) 1))) /\
        (read ZF s <=> i = 5)`;;

(* ------------------------------------------------------------------------- *)
(* Tactics for the pieces of the proof.                                      *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_LOOP_ARITH_TAC =
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `5 - i < 2 EXP 64`;
           ARITH_RULE `5 - SUC i < 2 EXP 64`;
           ARITH_RULE `1 < 2 EXP 64`] THEN
  ASM_ARITH_TAC;;

(*** ENSURES_FINAL_STATE_TAC, but discharging each conjunct separately: its
     CONJ_ACI_RULE step overflows the stack on goals this large ***)

let CHACHA20_FINAL_STATE_TAC =
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN
  GEN_REWRITE_TAC TRY_CONV [BETA_THM] THEN REPEAT CONJ_TAC THEN
  W(fun (_,w) ->
    if maychange_term w then MONOTONE_MAYCHANGE_TAC
    else ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_REDUCE_CONV) THEN
         TRY CHACHA20_LOOP_ARITH_TAC THEN NO_TAC);;

(*** One loop iteration: a vector double round on blocks 2..7 starting from
     double round n, two scalar double rounds on block sb. The scalar values
     are renamed to the words of z = doubleround y at the halfway point, since
     two double rounds written out in full are too big. ***)

let CHACHA20_BODY_TAC sb n =
  let yv = mk_var("y"^string_of_int sb,`:int32 list`)
  and zv = mk_var("z"^string_of_int sb,`:int32 list`) in
  let zdef = mk_eq(mk_comb(`chacha20_doubleround`,yv),zv) in
  let zths =
    let th = CONV_RULE(LAND_CONV(REWR_CONV CHACHA20_DOUBLEROUND_EXPLICIT))
                      (ASSUME zdef) in
    map (fun j -> CONV_RULE(LAND_CONV EL_CONV)
           (AP_TERM (mk_comb(`EL:num->int32 list->int32`,mk_small_numeral j)) th))
        (0--15) in
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[chacha20_row; chacha20_st;
              ARITH_RULE `2 * (i + 1) = SUC(SUC(2 * i))`;
              ARITH_RULE `5 + (i + 1) = SUC(5 + i)`; GSYM ADD1;
              CONJUNCT2 chacha20_doublerounds] THEN
  MAP_EVERY (fun (b,m) ->
    ABBREV_TAC(subst [mk_var("y"^string_of_int b,`:int32 list`),`y:int32 list`;
                      mk_small_numeral b,`b:num`; m,`n:num`]
     `y = chacha20_doublerounds n
            (chacha20_init k (word_add counter (word b)) nonce)`))
   ((sb,`2 * i`) :: map (fun b -> (b,n)) (2--7)) THEN
  ABBREV_TAC(mk_eq(zv,mk_comb(`chacha20_doubleround`,yv))) THEN
  REWRITE_TAC[ASSUME zdef] THEN
  REWRITE_TAC[CHACHA20_DOUBLEROUND_EXPLICIT] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV THENC TOP_DEPTH_CONV EL_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  CHACHA20_STEPS_TAC CHACHA20_8BLOCK_XOR_EXEC (1--204) THEN
  RULE_ASSUM_TAC(REWRITE_RULE zths) THEN
  CHACHA20_STEPS_TAC CHACHA20_8BLOCK_XOR_EXEC (205--409) THEN
  CHACHA20_FINAL_STATE_TAC;;

(*** Loop exit with the block-0 finish and block-1 setup (58 steps) ***)

let CHACHA20_MID_TAC =
  REWRITE_TAC[chacha20_st; chacha20_block; CONJUNCT1 chacha20_doublerounds;
              WORD_ADD_0] THEN
  CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
  ABBREV_TAC `z0 = chacha20_doublerounds 10
                     (chacha20_init k counter nonce)` THEN
  SUBGOAL_THEN `LENGTH(z0:int32 list) = 16` ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN
    ASM_SIMP_TAC[LENGTH_CHACHA20_DOUBLEROUNDS; LENGTH_CHACHA20_INIT];
    ALL_TAC] THEN
  SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_16
   (ASSUME `LENGTH(z0:int32 list) = 16`)) THEN
  SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_8
   (ASSUME `LENGTH(k:int32 list) = 8`)) THEN
  SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_3
   (ASSUME `LENGTH(nonce:int32 list) = 3`)) THEN
  REWRITE_TAC[chacha20_init; chacha20_constants; APPEND; MAP2; WORD_ADD_0] THEN
  CONV_TAC(TOP_DEPTH_CONV EL_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  CHACHA20_STEPS_TAC CHACHA20_8BLOCK_XOR_EXEC (1--58) THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN
  CHACHA20_FINAL_STATE_TAC;;

let CHACHA20_LOOPBACK_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ARM_SIM_TAC CHACHA20_8BLOCK_XOR_EXEC [1];;

(*** The tail: block 1 and the vector blocks get the input state added,
     everything is XORed with the input and stored ***)

let CHACHA20_TAIL_CLOSE_TAC =
  W(fun (_,w) ->
    if maychange_term w then MONOTONE_MAYCHANGE_TAC
    else ASM_REWRITE_TAC[] THEN NO_TAC ORELSE
         (ONCE_REWRITE_TAC[WORD_XOR_SYM] THEN ASM_REWRITE_TAC[] THEN NO_TAC));;

let CHACHA20_BYTES_512_WORDLIST = prove
 (`!a s (l:int32 list).
     LENGTH l = 128
     ==> (read (memory :> bytes(a,512)) s = num_of_wordlist l <=>
          wordlist_from_memory(a,128) s = l)`,
  SIMP_TAC[MATCH_MP WORDLIST_FROM_MEMORY_EQ_ALT
   (prove(`dimindex(:32) * 128 = 8 * 512`,
          REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC))]);;

let CHACHA20_TAIL_TAC =
  REWRITE_TAC[CHACHA20_KEYSTREAM_8; WORD_ADD_0] THEN
  ABBREV_TAC `w0 = chacha20_block k counter nonce` THEN
  REWRITE_TAC[chacha20_row; chacha20_st; chacha20_block] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  MAP_EVERY (fun b ->
    ABBREV_TAC(subst [mk_var("z"^string_of_int b,`:int32 list`),`z:int32 list`;
                      mk_small_numeral b,`b:num`]
     `z = chacha20_doublerounds 10
            (chacha20_init k (word_add counter (word b)) nonce)`))
   (1--7) THEN
  SUBGOAL_THEN
   `LENGTH(w0:int32 list) = 16 /\ LENGTH(z1:int32 list) = 16 /\
    LENGTH(z2:int32 list) = 16 /\ LENGTH(z3:int32 list) = 16 /\
    LENGTH(z4:int32 list) = 16 /\ LENGTH(z5:int32 list) = 16 /\
    LENGTH(z6:int32 list) = 16 /\ LENGTH(z7:int32 list) = 16`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w0"; "z1"; "z2"; "z3"; "z4"; "z5"; "z6"; "z7"] THEN
    ASM_SIMP_TAC[LENGTH_CHACHA20_BLOCK; LENGTH_CHACHA20_DOUBLEROUNDS;
                 LENGTH_CHACHA20_INIT];
    ALL_TAC] THEN
  MAP_EVERY (fun v ->
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_16
     (ASSUME(subst [mk_var(v,`:int32 list`),`z:int32 list`]
              `LENGTH(z:int32 list) = 16`))))
   ["w0"; "z1"; "z2"; "z3"; "z4"; "z5"; "z6"; "z7"] THEN
  SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_8
   (ASSUME `LENGTH(k:int32 list) = 8`)) THEN
  SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_3
   (ASSUME `LENGTH(nonce:int32 list) = 3`)) THEN
  REWRITE_TAC[chacha20_init; chacha20_constants; APPEND; MAP2; WORD_ADD_0] THEN
  CONV_TAC(TOP_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  SIMP_TAC[CHACHA20_BYTES_512_WORDLIST; ASSUME `LENGTH(m:int32 list) = 128`] THEN
  SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_128
   (ASSUME `LENGTH(m:int32 list) = 128`)) THEN
  REWRITE_TAC[MAP2] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[CONS_11] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o
                check (is_disj o concl)) THEN
  ENSURES_INIT_TAC "s0" THEN
  MEMORY_64_FROM_32_TAC "inp" 0 16 THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  MEMORY_128_FROM_32_TAC "inp" 128 24 THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  MEMORY_128_FROM_32_TAC "key" 0 2 THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  MEMORY_128_FROM_32_TAC "ctr" 0 1 THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  CHACHA20_STEPS_TAC CHACHA20_8BLOCK_XOR_EXEC (1--157) THEN
  RULE_ASSUM_TAC(GEN_REWRITE_RULE (TRY_CONV o REDEPTH_CONV)
   [el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);
    el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)]) THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0; GSYM WORD_ADD_ASSOC]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN
  GEN_REWRITE_TAC TRY_CONV [BETA_THM] THEN REPEAT CONJ_TAC THEN
  CHACHA20_TAIL_CLOSE_TAC;;

let CHACHA20_INIT_TAC =
  REWRITE_TAC[chacha20_row; chacha20_st; MULT_CLAUSES; chacha20_doublerounds] THEN
  REWRITE_TAC[MATCH_MP WORDLIST_FROM_MEMORY_EQ_ALT
   (prove(`dimindex(:32) * 128 = 8 * 512`,
          REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC))] THEN
  ASM_REWRITE_TAC[] THEN
  SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_8
   (ASSUME `LENGTH(k:int32 list) = 8`)) THEN
  SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_3
   (ASSUME `LENGTH(nonce:int32 list) = 3`)) THEN
  REWRITE_TAC[chacha20_init; chacha20_constants; APPEND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[CONS_11] THEN
  ENSURES_INIT_TAC "s0" THEN
  MEMORY_128_FROM_32_TAC "key" 0 2 THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  MEMORY_128_FROM_32_TAC "ctr" 0 1 THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  CHACHA20_STEPS_TAC CHACHA20_8BLOCK_XOR_EXEC (1--52) THEN
  ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
  RULE_ASSUM_TAC(CONV_RULE CHACHA20_SCALAR_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0; GSYM WORD_ADD_ASSOC]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* Correctness of the core, without the register saves and the return.       *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_8BLOCK_XOR_CORRECT = prove
 (`!out inp key ctr m k counter nonce pc stackpointer.
    aligned 16 stackpointer /\
    ALL (nonoverlapping (stackpointer,64))
        [(word pc,0x1134); (out,512); (inp,512); (key,32); (ctr,16)] /\
    nonoverlapping (word pc,0x1134) (out,512) /\
    (out = inp \/ nonoverlapping (out,512) (inp,512))
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) chacha20_8block_xor_mc /\
              read PC s = word(pc + 0x1c) /\
              read SP s = stackpointer /\
              C_ARGUMENTS [out; inp; key; ctr] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce)
         (\s. read PC s = word(pc + 0x1114) /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8))
         (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                     X15; X16; X17; X19; X20; X21; X22] ,,
          MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10;
                     Q11; Q12; Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20;
                     Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(out,512);
                     memory :> bytes(stackpointer,64)])`,
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `inp:int64`; `key:int64`; `ctr:int64`; `m:int32 list`;
    `k:int32 list`; `counter:int32`; `nonce:int32 list`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; ALL; NONOVERLAPPING_CLAUSES;
              fst CHACHA20_8BLOCK_XOR_EXEC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC
   `LENGTH(m:int32 list) = 128 /\ LENGTH(k:int32 list) = 8 /\
    LENGTH(nonce:int32 list) = 3`
  THENL
   [FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);
    ENSURES_INIT_TAC "s0" THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:int32 list->num`)) THEN
    CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN
    REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x838` CHACHA20_8BLOCK_XOR_MID THEN CONJ_TAC THENL
   [ENSURES_WHILE_PUP_TAC `5` `pc + 0xec` `pc + 0x750`
      CHACHA20_8BLOCK_XOR_INV0 THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      CHACHA20_INIT_TAC;
      CHACHA20_BODY_TAC 0 `i:num`;
      CHACHA20_LOOPBACK_TAC;
      CHACHA20_MID_TAC];
    ENSURES_WHILE_PUP_TAC `5` `pc + 0x83c` `pc + 0xea0`
      CHACHA20_8BLOCK_XOR_INV1 THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
      ARM_SIM_TAC CHACHA20_8BLOCK_XOR_EXEC [1];
      CHACHA20_BODY_TAC 1 `5 + i`;
      CHACHA20_LOOPBACK_TAC;
      CHACHA20_TAIL_TAC]]);;
(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, with the register saves and the return.    *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_8BLOCK_XOR_SUBROUTINE_CORRECT = time prove
 (`!out inp key ctr m k counter nonce pc stackpointer returnaddress.
    aligned 16 stackpointer /\
    ALL (nonoverlapping (word_sub stackpointer (word 160),160))
        [(word pc,0x1134); (out,512); (inp,512); (key,32); (ctr,16)] /\
    nonoverlapping (word pc,0x1134) (out,512) /\
    (out = inp \/ nonoverlapping (out,512) (inp,512))
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) chacha20_8block_xor_mc /\
              read PC s = word pc /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS [out; inp; key; ctr] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce)
         (\s. read PC s = returnaddress /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8))
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,512);
                     memory :> bytes(word_sub stackpointer (word 160),160)])`,
  let TWEAK_CONV =
    ONCE_DEPTH_CONV
     (WORDLIST_FROM_MEMORY_CONV THENC
      ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) in
  CONV_TAC TWEAK_CONV THEN
  ARM_ADD_RETURN_STACK_TAC CHACHA20_8BLOCK_XOR_EXEC
    (CONV_RULE TWEAK_CONV CHACHA20_8BLOCK_XOR_CORRECT)
    `[D8; D9; D10; D11; D12; D13; D14; D15; X19; X20; X21; X22]` 160);;
(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let CHACHA20_8BLOCK_XOR_CORE_SAFE = time prove
 (`exists f_events.
     forall e out inp key ctr pc stackpointer.
       aligned 16 stackpointer /\
       ALL (nonoverlapping (stackpointer,64))
           [(word pc,0x1134); (out,512); (inp,512); (key,32); (ctr,16)] /\
       nonoverlapping (word pc,0x1134) (out,512) /\
       (out = inp \/ nonoverlapping (out,512) (inp,512))
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) chacha20_8block_xor_mc /\
                 read PC s = word(pc + 0x1c) /\
                 read SP s = stackpointer /\
                 C_ARGUMENTS [out; inp; key; ctr] s /\
                 read events s = e)
            (\s. read PC s = word(pc + 0x1114) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events inp key ctr out pc stackpointer /\
                    memaccess_inbounds e2
                     [inp,512; key,32; ctr,16; out,512; stackpointer,64]
                     [out,512; stackpointer,64]))
            (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                        X15; X16; X17; X19; X20; X21; X22] ,,
             MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10;
                        Q11; Q12; Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20;
                        Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29; Q30;
                        Q31] ,,
             MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
             MAYCHANGE [memory :> bytes(out,512);
                        memory :> bytes(stackpointer,64)])`,
  PROVE_SAFETY_SPEC_TAC CHACHA20_8BLOCK_XOR_EXEC);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "chacha20_8block_xor" subroutine_signatures)
    CHACHA20_8BLOCK_XOR_SUBROUTINE_CORRECT
    CHACHA20_8BLOCK_XOR_EXEC;;

let CHACHA20_8BLOCK_XOR_SUBROUTINE_SAFE = time prove
 (`exists f_events.
     forall e out inp key ctr pc stackpointer returnaddress.
       aligned 16 stackpointer /\
       ALL (nonoverlapping (word_sub stackpointer (word 160),160))
           [(word pc,0x1134); (out,512); (inp,512); (key,32); (ctr,16)] /\
       nonoverlapping (word pc,0x1134) (out,512) /\
       (out = inp \/ nonoverlapping (out,512) (inp,512))
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) chacha20_8block_xor_mc /\
                 read PC s = word pc /\
                 read SP s = stackpointer /\
                 read X30 s = returnaddress /\
                 C_ARGUMENTS [out; inp; key; ctr] s /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events inp key ctr out pc
                           (word_sub stackpointer (word 160)) returnaddress /\
                    memaccess_inbounds e2
                     [inp,512; key,32; ctr,16; out,512;
                      word_sub stackpointer (word 160),160]
                     [out,512; word_sub stackpointer (word 160),160]))
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [memory :> bytes(out,512);
                        memory :> bytes(word_sub stackpointer (word 160),160)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ARM_ADD_RETURN_STACK_TAC CHACHA20_8BLOCK_XOR_EXEC
    CHACHA20_8BLOCK_XOR_CORE_SAFE
    `[D8; D9; D10; D11; D12; D13; D14; D15; X19; X20; X21; X22]` 160 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
