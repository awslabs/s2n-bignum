(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)
(* ========================================================================= *)
(* AES-256-XTS decryption.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/utils/aes_xts_common.ml";;

(* print_literal_from_elf "arm/aes-xts/aes_xts_decrypt.o";; *)
let aes_xts_decrypt_mc = define_assert_from_elf "aes_xts_decrypt_mc" "arm/aes-xts/aes_xts_decrypt.o"
[
  0xd10183ff;       (* arm_SUB SP SP (rvalue (word 0x60)) *)
  0x6d0227e8;       (* arm_STP D8 D9 SP (Immediate_Offset (iword (&0x20))) *)
  0x6d032fea;       (* arm_STP D10 D11 SP (Immediate_Offset (iword (&0x30))) *)
  0x6d0437ec;       (* arm_STP D12 D13 SP (Immediate_Offset (iword (&0x40))) *)
  0x6d053fee;       (* arm_STP D14 D15 SP (Immediate_Offset (iword (&0x50))) *)
  0xa90053f3;       (* arm_STP X19 X20 SP (Immediate_Offset (iword (&0x0))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&0x10))) *)
  0xf100405f;       (* arm_CMP X2 (rvalue (word 0x10)) *)
  0x540059cb;       (* arm_BLT (word 0xb38) *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0x92400c55;       (* arm_AND X21 X2 (rvalue (word 0xf)) *)
  0x927cec42;       (* arm_AND X2 X2 (rvalue (word 0xfffffffffffffff0)) *)
  0xb940f086;       (* arm_LDR W6 X4 (Immediate_Offset (word 0xf0)) *)
  0x4cdf7880;       (* arm_LDR Q0 X4 (Postimmediate_Offset (word 0x10)) *)
  0x4c4070a6;       (* arm_LDR Q6 X5 No_Offset *)
  0x510008c6;       (* arm_SUB W6 W6 (rvalue (word 0x2)) *)
  0x4cdf7881;       (* arm_LDR Q1 X4 (Postimmediate_Offset (word 0x10)) *)
  0x4e284806;       (* arm_AESE Q6 Q0 *)
  0x4e2868c6;       (* arm_AESMC Q6 Q6 *)
  0x4cdf7880;       (* arm_LDR Q0 X4 (Postimmediate_Offset (word 0x10)) *)
  0x710008c6;       (* arm_SUBS W6 W6 (rvalue (word 0x2)) *)
  0x4e284826;       (* arm_AESE Q6 Q1 *)
  0x4e2868c6;       (* arm_AESMC Q6 Q6 *)
  0x4cdf7881;       (* arm_LDR Q1 X4 (Postimmediate_Offset (word 0x10)) *)
  0x54ffff2c;       (* arm_BGT (word 0x1fffe4) *)
  0x4e284806;       (* arm_AESE Q6 Q0 *)
  0x4e2868c6;       (* arm_AESMC Q6 Q6 *)
  0x4c407880;       (* arm_LDR Q0 X4 No_Offset *)
  0x4e284826;       (* arm_AESE Q6 Q1 *)
  0x6e201cc6;       (* arm_EOR_VEC Q6 Q6 Q0 0x80 *)
  0x9e6600c9;       (* arm_FMOV_FtoI X9 Q6 0x0 0x40 *)
  0x9eae00ca;       (* arm_FMOV_FtoI X10 Q6 0x1 0x40 *)
  0x528010f3;       (* arm_MOV W19 (rvalue (word 0x87)) *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670128;       (* arm_FMOV_ItoF Q8 X9 0x0 *)
  0x9eaf0148;       (* arm_FMOV_ItoF Q8 X10 0x1 *)
  0xaa0303e7;       (* arm_MOV X7 X3 *)
  0x4cdfa8f0;       (* arm_LDP Q16 Q17 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8ec;       (* arm_LDP Q12 Q13 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8ee;       (* arm_LDP Q14 Q15 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8e4;       (* arm_LDP Q4 Q5 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8f2;       (* arm_LDP Q18 Q19 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8f4;       (* arm_LDP Q20 Q21 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8f6;       (* arm_LDP Q22 Q23 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4c4078e7;       (* arm_LDR Q7 X7 No_Offset *)
  0xf2400ebf;       (* arm_TST X21 (rvalue (word 0xf)) *)
  0x54000080;       (* arm_BEQ (word 0x10) *)
  0xd1004042;       (* arm_SUB X2 X2 (rvalue (word 0x10)) *)
  0xf100405f;       (* arm_CMP X2 (rvalue (word 0x10)) *)
  0x5400492b;       (* arm_BLT (word 0x924) *)
  0xb202e7e8;       (* arm_MOV X8 (rvalue (word 0xcccccccccccccccc)) *)
  0xf29999a8;       (* arm_MOVK X8 (word 0xcccd) 0x0 *)
  0x9bc87c48;       (* arm_UMULH X8 X2 X8 *)
  0xd346fd08;       (* arm_LSR X8 X8 0x6 *)
  0xf100805f;       (* arm_CMP X2 (rvalue (word 0x20)) *)
  0x54004343;       (* arm_BCC (word 0x868) *)
  0xf100c05f;       (* arm_CMP X2 (rvalue (word 0x30)) *)
  0x54003a23;       (* arm_BCC (word 0x744) *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670129;       (* arm_FMOV_ItoF Q9 X9 0x0 *)
  0x9eaf0149;       (* arm_FMOV_ItoF Q9 X10 0x1 *)
  0xf101005f;       (* arm_CMP X2 (rvalue (word 0x40)) *)
  0x54002c43;       (* arm_BCC (word 0x588) *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e67012a;       (* arm_FMOV_ItoF Q10 X9 0x0 *)
  0x9eaf014a;       (* arm_FMOV_ItoF Q10 X10 0x1 *)
  0xf101405f;       (* arm_CMP X2 (rvalue (word 0x50)) *)
  0x54001a43;       (* arm_BCC (word 0x348) *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e67012b;       (* arm_FMOV_ItoF Q11 X9 0x0 *)
  0x9eaf014b;       (* arm_FMOV_ItoF Q11 X10 0x1 *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0xacc28400;       (* arm_LDP Q0 Q1 X0 (Postimmediate_Offset (iword (&0x50))) *)
  0xad7ee418;       (* arm_LDP Q24 Q25 X0 (Immediate_Offset (iword (-- &0x30))) *)
  0x3cdf001a;       (* arm_LDR Q26 X0 (Immediate_Offset (word 0xfffffffffffffff0)) *)
  0x6e301cc2;       (* arm_EOR_VEC Q2 Q6 Q16 0x80 *)
  0x6e301d03;       (* arm_EOR_VEC Q3 Q8 Q16 0x80 *)
  0x6e301d3b;       (* arm_EOR_VEC Q27 Q9 Q16 0x80 *)
  0x6e301d5c;       (* arm_EOR_VEC Q28 Q10 Q16 0x80 *)
  0x6e301d7d;       (* arm_EOR_VEC Q29 Q11 Q16 0x80 *)
  0x4e285840;       (* arm_AESD Q0 Q2 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285861;       (* arm_AESD Q1 Q3 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285b78;       (* arm_AESD Q24 Q27 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285b99;       (* arm_AESD Q25 Q28 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285bba;       (* arm_AESD Q26 Q29 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x6e271cc2;       (* arm_EOR_VEC Q2 Q6 Q7 0x80 *)
  0x6e271d03;       (* arm_EOR_VEC Q3 Q8 Q7 0x80 *)
  0x6e271d3b;       (* arm_EOR_VEC Q27 Q9 Q7 0x80 *)
  0x6e271d5c;       (* arm_EOR_VEC Q28 Q10 Q7 0x80 *)
  0x6e271d7d;       (* arm_EOR_VEC Q29 Q11 Q7 0x80 *)
  0x4e285a20;       (* arm_AESD Q0 Q17 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a21;       (* arm_AESD Q1 Q17 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a38;       (* arm_AESD Q24 Q17 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a39;       (* arm_AESD Q25 Q17 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285a3a;       (* arm_AESD Q26 Q17 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670126;       (* arm_FMOV_ItoF Q6 X9 0x0 *)
  0x9eaf0146;       (* arm_FMOV_ItoF Q6 X10 0x1 *)
  0x4e285980;       (* arm_AESD Q0 Q12 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285981;       (* arm_AESD Q1 Q12 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285998;       (* arm_AESD Q24 Q12 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285999;       (* arm_AESD Q25 Q12 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e28599a;       (* arm_AESD Q26 Q12 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670128;       (* arm_FMOV_ItoF Q8 X9 0x0 *)
  0x9eaf0148;       (* arm_FMOV_ItoF Q8 X10 0x1 *)
  0x4e2859a0;       (* arm_AESD Q0 Q13 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859a1;       (* arm_AESD Q1 Q13 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859b8;       (* arm_AESD Q24 Q13 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2859b9;       (* arm_AESD Q25 Q13 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e2859ba;       (* arm_AESD Q26 Q13 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670129;       (* arm_FMOV_ItoF Q9 X9 0x0 *)
  0x9eaf0149;       (* arm_FMOV_ItoF Q9 X10 0x1 *)
  0x4e2859c0;       (* arm_AESD Q0 Q14 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859c1;       (* arm_AESD Q1 Q14 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859d8;       (* arm_AESD Q24 Q14 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2859d9;       (* arm_AESD Q25 Q14 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e2859da;       (* arm_AESD Q26 Q14 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e67012a;       (* arm_FMOV_ItoF Q10 X9 0x0 *)
  0x9eaf014a;       (* arm_FMOV_ItoF Q10 X10 0x1 *)
  0x4e2859e0;       (* arm_AESD Q0 Q15 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859e1;       (* arm_AESD Q1 Q15 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859f8;       (* arm_AESD Q24 Q15 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2859f9;       (* arm_AESD Q25 Q15 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e2859fa;       (* arm_AESD Q26 Q15 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e67012b;       (* arm_FMOV_ItoF Q11 X9 0x0 *)
  0x9eaf014b;       (* arm_FMOV_ItoF Q11 X10 0x1 *)
  0x4e285880;       (* arm_AESD Q0 Q4 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285881;       (* arm_AESD Q1 Q4 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285898;       (* arm_AESD Q24 Q4 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285899;       (* arm_AESD Q25 Q4 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e28589a;       (* arm_AESD Q26 Q4 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e2858a0;       (* arm_AESD Q0 Q5 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2858a1;       (* arm_AESD Q1 Q5 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2858b8;       (* arm_AESD Q24 Q5 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2858b9;       (* arm_AESD Q25 Q5 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e2858ba;       (* arm_AESD Q26 Q5 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285a40;       (* arm_AESD Q0 Q18 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a41;       (* arm_AESD Q1 Q18 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a58;       (* arm_AESD Q24 Q18 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a59;       (* arm_AESD Q25 Q18 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285a5a;       (* arm_AESD Q26 Q18 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285a60;       (* arm_AESD Q0 Q19 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a61;       (* arm_AESD Q1 Q19 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a78;       (* arm_AESD Q24 Q19 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a79;       (* arm_AESD Q25 Q19 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285a7a;       (* arm_AESD Q26 Q19 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285a80;       (* arm_AESD Q0 Q20 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a81;       (* arm_AESD Q1 Q20 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a98;       (* arm_AESD Q24 Q20 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a99;       (* arm_AESD Q25 Q20 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285a9a;       (* arm_AESD Q26 Q20 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285aa0;       (* arm_AESD Q0 Q21 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285aa1;       (* arm_AESD Q1 Q21 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285ab8;       (* arm_AESD Q24 Q21 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285ab9;       (* arm_AESD Q25 Q21 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285aba;       (* arm_AESD Q26 Q21 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285ac0;       (* arm_AESD Q0 Q22 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285ac1;       (* arm_AESD Q1 Q22 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285ad8;       (* arm_AESD Q24 Q22 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285ad9;       (* arm_AESD Q25 Q22 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285ada;       (* arm_AESD Q26 Q22 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285ae0;       (* arm_AESD Q0 Q23 *)
  0x4e285ae1;       (* arm_AESD Q1 Q23 *)
  0x4e285af8;       (* arm_AESD Q24 Q23 *)
  0x4e285af9;       (* arm_AESD Q25 Q23 *)
  0x4e285afa;       (* arm_AESD Q26 Q23 *)
  0x6e221c00;       (* arm_EOR_VEC Q0 Q0 Q2 0x80 *)
  0x6e231c21;       (* arm_EOR_VEC Q1 Q1 Q3 0x80 *)
  0x6e3b1f18;       (* arm_EOR_VEC Q24 Q24 Q27 0x80 *)
  0x6e3c1f39;       (* arm_EOR_VEC Q25 Q25 Q28 0x80 *)
  0x6e3d1f5a;       (* arm_EOR_VEC Q26 Q26 Q29 0x80 *)
  0xac828420;       (* arm_STP Q0 Q1 X1 (Postimmediate_Offset (iword (&0x50))) *)
  0xad3ee438;       (* arm_STP Q24 Q25 X1 (Immediate_Offset (iword (-- &0x30))) *)
  0x3c9f003a;       (* arm_STR Q26 X1 (Immediate_Offset (word 0xfffffffffffffff0)) *)
  0xd1014042;       (* arm_SUB X2 X2 (rvalue (word 0x50)) *)
  0xf1000508;       (* arm_SUBS X8 X8 (rvalue (word 0x1)) *)
  0xb5ffe888;       (* arm_CBNZ X8 (word 0x1ffd10) *)
  0xf101005f;       (* arm_CMP X2 (rvalue (word 0x40)) *)
  0x54000140;       (* arm_BEQ (word 0x28) *)
  0xf100c05f;       (* arm_CMP X2 (rvalue (word 0x30)) *)
  0x54001200;       (* arm_BEQ (word 0x240) *)
  0xf100805f;       (* arm_CMP X2 (rvalue (word 0x20)) *)
  0x54001ea0;       (* arm_BEQ (word 0x3d4) *)
  0xf100405f;       (* arm_CMP X2 (rvalue (word 0x10)) *)
  0x54002740;       (* arm_BEQ (word 0x4e8) *)
  0x14000162;       (* arm_B (word 0x588) *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0x4cdfa000;       (* arm_LDP Q0 Q1 X0 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa018;       (* arm_LDP Q24 Q25 X0 (Postimmediate_Offset (word 0x20)) *)
  0x6e261c00;       (* arm_EOR_VEC Q0 Q0 Q6 0x80 *)
  0x6e281c21;       (* arm_EOR_VEC Q1 Q1 Q8 0x80 *)
  0x6e291f18;       (* arm_EOR_VEC Q24 Q24 Q9 0x80 *)
  0x6e2a1f39;       (* arm_EOR_VEC Q25 Q25 Q10 0x80 *)
  0x4e285a00;       (* arm_AESD Q0 Q16 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a01;       (* arm_AESD Q1 Q16 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a18;       (* arm_AESD Q24 Q16 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a19;       (* arm_AESD Q25 Q16 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285a20;       (* arm_AESD Q0 Q17 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a21;       (* arm_AESD Q1 Q17 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a38;       (* arm_AESD Q24 Q17 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a39;       (* arm_AESD Q25 Q17 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285980;       (* arm_AESD Q0 Q12 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285981;       (* arm_AESD Q1 Q12 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285998;       (* arm_AESD Q24 Q12 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285999;       (* arm_AESD Q25 Q12 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e2859a0;       (* arm_AESD Q0 Q13 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859a1;       (* arm_AESD Q1 Q13 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859b8;       (* arm_AESD Q24 Q13 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2859b9;       (* arm_AESD Q25 Q13 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e2859c0;       (* arm_AESD Q0 Q14 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859c1;       (* arm_AESD Q1 Q14 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859d8;       (* arm_AESD Q24 Q14 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2859d9;       (* arm_AESD Q25 Q14 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e2859e0;       (* arm_AESD Q0 Q15 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859e1;       (* arm_AESD Q1 Q15 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859f8;       (* arm_AESD Q24 Q15 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2859f9;       (* arm_AESD Q25 Q15 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285880;       (* arm_AESD Q0 Q4 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285881;       (* arm_AESD Q1 Q4 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285898;       (* arm_AESD Q24 Q4 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285899;       (* arm_AESD Q25 Q4 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e2858a0;       (* arm_AESD Q0 Q5 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2858a1;       (* arm_AESD Q1 Q5 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2858b8;       (* arm_AESD Q24 Q5 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2858b9;       (* arm_AESD Q25 Q5 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285a40;       (* arm_AESD Q0 Q18 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a41;       (* arm_AESD Q1 Q18 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a58;       (* arm_AESD Q24 Q18 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a59;       (* arm_AESD Q25 Q18 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285a60;       (* arm_AESD Q0 Q19 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a61;       (* arm_AESD Q1 Q19 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a78;       (* arm_AESD Q24 Q19 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a79;       (* arm_AESD Q25 Q19 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285a80;       (* arm_AESD Q0 Q20 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a81;       (* arm_AESD Q1 Q20 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a98;       (* arm_AESD Q24 Q20 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a99;       (* arm_AESD Q25 Q20 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285aa0;       (* arm_AESD Q0 Q21 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285aa1;       (* arm_AESD Q1 Q21 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285ab8;       (* arm_AESD Q24 Q21 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285ab9;       (* arm_AESD Q25 Q21 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285ac0;       (* arm_AESD Q0 Q22 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285ac1;       (* arm_AESD Q1 Q22 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285ad8;       (* arm_AESD Q24 Q22 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285ad9;       (* arm_AESD Q25 Q22 *)
  0x4e287b39;       (* arm_AESIMC Q25 Q25 *)
  0x4e285ae0;       (* arm_AESD Q0 Q23 *)
  0x4e285ae1;       (* arm_AESD Q1 Q23 *)
  0x4e285af8;       (* arm_AESD Q24 Q23 *)
  0x4e285af9;       (* arm_AESD Q25 Q23 *)
  0x6e271c00;       (* arm_EOR_VEC Q0 Q0 Q7 0x80 *)
  0x6e261c00;       (* arm_EOR_VEC Q0 Q0 Q6 0x80 *)
  0x6e271c21;       (* arm_EOR_VEC Q1 Q1 Q7 0x80 *)
  0x6e281c21;       (* arm_EOR_VEC Q1 Q1 Q8 0x80 *)
  0x6e271f18;       (* arm_EOR_VEC Q24 Q24 Q7 0x80 *)
  0x6e291f18;       (* arm_EOR_VEC Q24 Q24 Q9 0x80 *)
  0x6e271f39;       (* arm_EOR_VEC Q25 Q25 Q7 0x80 *)
  0x6e2a1f39;       (* arm_EOR_VEC Q25 Q25 Q10 0x80 *)
  0x9e660149;       (* arm_FMOV_FtoI X9 Q10 0x0 0x40 *)
  0x9eae014a;       (* arm_FMOV_FtoI X10 Q10 0x1 0x40 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670126;       (* arm_FMOV_ItoF Q6 X9 0x0 *)
  0x9eaf0146;       (* arm_FMOV_ItoF Q6 X10 0x1 *)
  0x4c9fa020;       (* arm_STP Q0 Q1 X1 (Postimmediate_Offset (word 0x20)) *)
  0x4c9fa038;       (* arm_STP Q24 Q25 X1 (Postimmediate_Offset (word 0x20)) *)
  0x140000db;       (* arm_B (word 0x36c) *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0x4cdfa000;       (* arm_LDP Q0 Q1 X0 (Postimmediate_Offset (word 0x20)) *)
  0x4cdf7018;       (* arm_LDR Q24 X0 (Postimmediate_Offset (word 0x10)) *)
  0x6e261c00;       (* arm_EOR_VEC Q0 Q0 Q6 0x80 *)
  0x6e281c21;       (* arm_EOR_VEC Q1 Q1 Q8 0x80 *)
  0x6e291f18;       (* arm_EOR_VEC Q24 Q24 Q9 0x80 *)
  0x4e285a00;       (* arm_AESD Q0 Q16 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a01;       (* arm_AESD Q1 Q16 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a18;       (* arm_AESD Q24 Q16 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a20;       (* arm_AESD Q0 Q17 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a21;       (* arm_AESD Q1 Q17 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a38;       (* arm_AESD Q24 Q17 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285980;       (* arm_AESD Q0 Q12 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285981;       (* arm_AESD Q1 Q12 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285998;       (* arm_AESD Q24 Q12 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2859a0;       (* arm_AESD Q0 Q13 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859a1;       (* arm_AESD Q1 Q13 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859b8;       (* arm_AESD Q24 Q13 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2859c0;       (* arm_AESD Q0 Q14 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859c1;       (* arm_AESD Q1 Q14 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859d8;       (* arm_AESD Q24 Q14 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2859e0;       (* arm_AESD Q0 Q15 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859e1;       (* arm_AESD Q1 Q15 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859f8;       (* arm_AESD Q24 Q15 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285880;       (* arm_AESD Q0 Q4 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285881;       (* arm_AESD Q1 Q4 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285898;       (* arm_AESD Q24 Q4 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e2858a0;       (* arm_AESD Q0 Q5 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2858a1;       (* arm_AESD Q1 Q5 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2858b8;       (* arm_AESD Q24 Q5 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a40;       (* arm_AESD Q0 Q18 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a41;       (* arm_AESD Q1 Q18 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a58;       (* arm_AESD Q24 Q18 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a60;       (* arm_AESD Q0 Q19 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a61;       (* arm_AESD Q1 Q19 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a78;       (* arm_AESD Q24 Q19 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285a80;       (* arm_AESD Q0 Q20 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a81;       (* arm_AESD Q1 Q20 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a98;       (* arm_AESD Q24 Q20 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285aa0;       (* arm_AESD Q0 Q21 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285aa1;       (* arm_AESD Q1 Q21 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285ab8;       (* arm_AESD Q24 Q21 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285ac0;       (* arm_AESD Q0 Q22 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285ac1;       (* arm_AESD Q1 Q22 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285ad8;       (* arm_AESD Q24 Q22 *)
  0x4e287b18;       (* arm_AESIMC Q24 Q24 *)
  0x4e285ae0;       (* arm_AESD Q0 Q23 *)
  0x4e285ae1;       (* arm_AESD Q1 Q23 *)
  0x4e285af8;       (* arm_AESD Q24 Q23 *)
  0x6e271c00;       (* arm_EOR_VEC Q0 Q0 Q7 0x80 *)
  0x6e261c00;       (* arm_EOR_VEC Q0 Q0 Q6 0x80 *)
  0x6e271c21;       (* arm_EOR_VEC Q1 Q1 Q7 0x80 *)
  0x6e281c21;       (* arm_EOR_VEC Q1 Q1 Q8 0x80 *)
  0x6e271f18;       (* arm_EOR_VEC Q24 Q24 Q7 0x80 *)
  0x6e291f18;       (* arm_EOR_VEC Q24 Q24 Q9 0x80 *)
  0x9e660129;       (* arm_FMOV_FtoI X9 Q9 0x0 0x40 *)
  0x9eae012a;       (* arm_FMOV_FtoI X10 Q9 0x1 0x40 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670126;       (* arm_FMOV_ItoF Q6 X9 0x0 *)
  0x9eaf0146;       (* arm_FMOV_ItoF Q6 X10 0x1 *)
  0x4c9fa020;       (* arm_STP Q0 Q1 X1 (Postimmediate_Offset (word 0x20)) *)
  0x4c9f7038;       (* arm_STR Q24 X1 (Postimmediate_Offset (word 0x10)) *)
  0x14000071;       (* arm_B (word 0x1c4) *)
  0x4cdfa000;       (* arm_LDP Q0 Q1 X0 (Postimmediate_Offset (word 0x20)) *)
  0x6e261c00;       (* arm_EOR_VEC Q0 Q0 Q6 0x80 *)
  0x6e281c21;       (* arm_EOR_VEC Q1 Q1 Q8 0x80 *)
  0x4e285a00;       (* arm_AESD Q0 Q16 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a01;       (* arm_AESD Q1 Q16 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a20;       (* arm_AESD Q0 Q17 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a21;       (* arm_AESD Q1 Q17 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285980;       (* arm_AESD Q0 Q12 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285981;       (* arm_AESD Q1 Q12 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859a0;       (* arm_AESD Q0 Q13 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859a1;       (* arm_AESD Q1 Q13 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859c0;       (* arm_AESD Q0 Q14 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859c1;       (* arm_AESD Q1 Q14 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2859e0;       (* arm_AESD Q0 Q15 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859e1;       (* arm_AESD Q1 Q15 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285880;       (* arm_AESD Q0 Q4 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285881;       (* arm_AESD Q1 Q4 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e2858a0;       (* arm_AESD Q0 Q5 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2858a1;       (* arm_AESD Q1 Q5 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a40;       (* arm_AESD Q0 Q18 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a41;       (* arm_AESD Q1 Q18 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a60;       (* arm_AESD Q0 Q19 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a61;       (* arm_AESD Q1 Q19 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285a80;       (* arm_AESD Q0 Q20 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a81;       (* arm_AESD Q1 Q20 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285aa0;       (* arm_AESD Q0 Q21 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285aa1;       (* arm_AESD Q1 Q21 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285ac0;       (* arm_AESD Q0 Q22 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285ac1;       (* arm_AESD Q1 Q22 *)
  0x4e287821;       (* arm_AESIMC Q1 Q1 *)
  0x4e285ae0;       (* arm_AESD Q0 Q23 *)
  0x4e285ae1;       (* arm_AESD Q1 Q23 *)
  0x6e271c00;       (* arm_EOR_VEC Q0 Q0 Q7 0x80 *)
  0x6e261c00;       (* arm_EOR_VEC Q0 Q0 Q6 0x80 *)
  0x6e271c21;       (* arm_EOR_VEC Q1 Q1 Q7 0x80 *)
  0x6e281c21;       (* arm_EOR_VEC Q1 Q1 Q8 0x80 *)
  0x4c9fa020;       (* arm_STP Q0 Q1 X1 (Postimmediate_Offset (word 0x20)) *)
  0x9e660109;       (* arm_FMOV_FtoI X9 Q8 0x0 0x40 *)
  0x9eae010a;       (* arm_FMOV_FtoI X10 Q8 0x1 0x40 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670126;       (* arm_FMOV_ItoF Q6 X9 0x0 *)
  0x9eaf0146;       (* arm_FMOV_ItoF Q6 X10 0x1 *)
  0x1400002a;       (* arm_B (word 0xa8) *)
  0x4cdf7000;       (* arm_LDR Q0 X0 (Postimmediate_Offset (word 0x10)) *)
  0x6e261c00;       (* arm_EOR_VEC Q0 Q0 Q6 0x80 *)
  0x4e285a00;       (* arm_AESD Q0 Q16 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a20;       (* arm_AESD Q0 Q17 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285980;       (* arm_AESD Q0 Q12 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859a0;       (* arm_AESD Q0 Q13 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859c0;       (* arm_AESD Q0 Q14 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2859e0;       (* arm_AESD Q0 Q15 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285880;       (* arm_AESD Q0 Q4 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e2858a0;       (* arm_AESD Q0 Q5 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a40;       (* arm_AESD Q0 Q18 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a60;       (* arm_AESD Q0 Q19 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285a80;       (* arm_AESD Q0 Q20 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285aa0;       (* arm_AESD Q0 Q21 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285ac0;       (* arm_AESD Q0 Q22 *)
  0x4e287800;       (* arm_AESIMC Q0 Q0 *)
  0x4e285ae0;       (* arm_AESD Q0 Q23 *)
  0x6e271c00;       (* arm_EOR_VEC Q0 Q0 Q7 0x80 *)
  0x6e261c00;       (* arm_EOR_VEC Q0 Q0 Q6 0x80 *)
  0x4c9f7020;       (* arm_STR Q0 X1 (Postimmediate_Offset (word 0x10)) *)
  0x9e6600c9;       (* arm_FMOV_FtoI X9 Q6 0x0 0x40 *)
  0x9eae00ca;       (* arm_FMOV_FtoI X10 Q6 0x1 0x40 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670126;       (* arm_FMOV_ItoF Q6 X9 0x0 *)
  0x9eaf0146;       (* arm_FMOV_ItoF Q6 X10 0x1 *)
  0x14000001;       (* arm_B (word 0x4) *)
  0xf2400ebf;       (* arm_TST X21 (rvalue (word 0xf)) *)
  0x54000a40;       (* arm_BEQ (word 0x148) *)
  0xaa0303e7;       (* arm_MOV X7 X3 *)
  0x9e6600c9;       (* arm_FMOV_FtoI X9 Q6 0x0 0x40 *)
  0x9eae00ca;       (* arm_FMOV_FtoI X10 Q6 0x1 0x40 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670128;       (* arm_FMOV_ItoF Q8 X9 0x0 *)
  0x9eaf0148;       (* arm_FMOV_ItoF Q8 X10 0x1 *)
  0x4cdf7800;       (* arm_LDR Q0 X0 (Postimmediate_Offset (word 0x10)) *)
  0x6e281c1a;       (* arm_EOR_VEC Q26 Q0 Q8 0x80 *)
  0x4e285a1a;       (* arm_AESD Q26 Q16 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285a3a;       (* arm_AESD Q26 Q17 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e28599a;       (* arm_AESD Q26 Q12 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e2859ba;       (* arm_AESD Q26 Q13 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e2859da;       (* arm_AESD Q26 Q14 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e2859fa;       (* arm_AESD Q26 Q15 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e28589a;       (* arm_AESD Q26 Q4 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e2858ba;       (* arm_AESD Q26 Q5 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285a5a;       (* arm_AESD Q26 Q18 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285a7a;       (* arm_AESD Q26 Q19 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285a9a;       (* arm_AESD Q26 Q20 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285aba;       (* arm_AESD Q26 Q21 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285ada;       (* arm_AESD Q26 Q22 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285afa;       (* arm_AESD Q26 Q23 *)
  0x6e271f5a;       (* arm_EOR_VEC Q26 Q26 Q7 0x80 *)
  0x6e281f5a;       (* arm_EOR_VEC Q26 Q26 Q8 0x80 *)
  0x4c00703a;       (* arm_STR Q26 X1 No_Offset *)
  0xaa0003f4;       (* arm_MOV X20 X0 *)
  0x9100402d;       (* arm_ADD X13 X1 (rvalue (word 0x10)) *)
  0xf10006b5;       (* arm_SUBS X21 X21 (rvalue (word 0x1)) *)
  0x3875682f;       (* arm_LDRB W15 X1 (Register_Offset X21) *)
  0x38756a8e;       (* arm_LDRB W14 X20 (Register_Offset X21) *)
  0x383569af;       (* arm_STRB W15 X13 (Register_Offset X21) *)
  0x3835682e;       (* arm_STRB W14 X1 (Register_Offset X21) *)
  0x54ffff6c;       (* arm_BGT (word 0x1fffec) *)
  0x4c40703a;       (* arm_LDR Q26 X1 No_Offset *)
  0x6e261f5a;       (* arm_EOR_VEC Q26 Q26 Q6 0x80 *)
  0x4e285a1a;       (* arm_AESD Q26 Q16 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285a3a;       (* arm_AESD Q26 Q17 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e28599a;       (* arm_AESD Q26 Q12 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e2859ba;       (* arm_AESD Q26 Q13 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e2859da;       (* arm_AESD Q26 Q14 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e2859fa;       (* arm_AESD Q26 Q15 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e28589a;       (* arm_AESD Q26 Q4 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e2858ba;       (* arm_AESD Q26 Q5 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285a5a;       (* arm_AESD Q26 Q18 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285a7a;       (* arm_AESD Q26 Q19 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285a9a;       (* arm_AESD Q26 Q20 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285aba;       (* arm_AESD Q26 Q21 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285ada;       (* arm_AESD Q26 Q22 *)
  0x4e287b5a;       (* arm_AESIMC Q26 Q26 *)
  0x4e285afa;       (* arm_AESD Q26 Q23 *)
  0x6e271f5a;       (* arm_EOR_VEC Q26 Q26 Q7 0x80 *)
  0x6e261f5a;       (* arm_EOR_VEC Q26 Q26 Q6 0x80 *)
  0x4c00703a;       (* arm_STR Q26 X1 No_Offset *)
  0x6d4227e8;       (* arm_LDP D8 D9 SP (Immediate_Offset (iword (&0x20))) *)
  0x6d432fea;       (* arm_LDP D10 D11 SP (Immediate_Offset (iword (&0x30))) *)
  0x6d4437ec;       (* arm_LDP D12 D13 SP (Immediate_Offset (iword (&0x40))) *)
  0x6d453fee;       (* arm_LDP D14 D15 SP (Immediate_Offset (iword (&0x50))) *)
  0xa94053f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&0x0))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&0x10))) *)
  0x910183ff;       (* arm_ADD SP SP (rvalue (word 0x60)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let AES_XTS_DECRYPT_EXEC = ARM_MK_EXEC_RULE aes_xts_decrypt_mc;;

(* ------------------------------------------------------------------------- *)
(* Decrypt-specific lemmas.                                                  *)
(* ------------------------------------------------------------------------- *)

let LENGTH_OF_AES256_XTS_DECRYPT_REC = prove(
  `!(i:num) (m:num) (C:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
    LENGTH(aes256_xts_decrypt_rec i m C iv key1 key2) = (if m < i then 0 else (m - i + 1) * 0x10)`,
    REPEAT GEN_TAC THEN
    (* Wellfounded induction with measure (m + 1) - i
       Note that the parentheses are essential because of the precedence of + and - *)
    WF_INDUCT_TAC `(m + 1) - i` THEN
    ONCE_REWRITE_TAC[aes256_xts_decrypt_rec] THEN
    COND_CASES_TAC THENL
    [ SIMP_TAC[LENGTH_EQ_NIL];
      CONV_TAC (DEPTH_CONV let_CONV) THEN
      REWRITE_TAC[LENGTH_APPEND] THEN
      SUBGOAL_THEN `~(m < i) ==> (m + 1) - (i + 1) < (m + 1) - i` ASSUME_TAC THENL
      [ ASM_ARITH_TAC ; ALL_TAC ] THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[LENGTH_OF_INT128_TO_BYTES] THEN
      COND_CASES_TAC THENL
      [ASM_ARITH_TAC; ASM_ARITH_TAC]]
);;

let LENGTH_OF_FST_OF_CIPHER_STEALING = prove(
  `!(block:byte list) (tail:byte list) (tail_len:num)
    (iv:int128) (i:num) (key1:int128 list) (key2:int128 list).
  LENGTH (FST (cipher_stealing block tail tail_len iv i key1 key2)) = 16`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cipher_stealing] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[LENGTH_OF_INT128_TO_BYTES]
);;

let LENGTH_OF_SND_OF_CIPHER_STEALING = prove(
  `!(block:byte list) (tail:byte list) (tail_len:num)
    (iv:int128) (i:num) (key1:int128 list) (key2:int128 list).
  LENGTH (SND (cipher_stealing block tail tail_len iv i key1 key2)) = MIN tail_len 16`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cipher_stealing] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[LENGTH_SUB_LIST] THEN
  REWRITE_TAC[LENGTH_OF_INT128_TO_BYTES] THEN
  REWRITE_TAC[MIN] THEN
  CONV_TAC NUM_REDUCE_CONV
);;

let LENGTH_OF_AES256_XTS_DECRYPT_TAIL = prove(
  `! (i:num) (tail_len:num) (C:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
  LENGTH(aes256_xts_decrypt_tail i tail_len C iv key1 key2) = 0x10 + MIN tail_len 16`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[aes256_xts_decrypt_tail] THEN
  COND_CASES_TAC THENL [
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[LENGTH_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[ADD_CLAUSES; MIN] THEN
    CONV_TAC NUM_REDUCE_CONV;

    REWRITE_TAC[LET_DEF; LET_END_DEF; LENGTH_APPEND] THEN
    REWRITE_TAC[LENGTH_OF_FST_OF_CIPHER_STEALING] THEN
    REWRITE_TAC[LENGTH_OF_SND_OF_CIPHER_STEALING]]
);;

let LENGTH_OF_AES256_XTS_DECRYPT_REC_TRIVIAL = prove(
  `!(ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
   LENGTH (aes256_xts_decrypt_rec 0x0 0x0 ct iv key1 key2) = 16`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LENGTH_OF_AES256_XTS_DECRYPT_REC] THEN
  CONV_TAC NUM_REDUCE_CONV
);;

let LENGTH_OF_AES256_XTS_DECRYPT_TAIL_TRIVIAL = prove(
  `!(ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
  LENGTH(aes256_xts_decrypt_tail 0 0 ct iv key1 key2) = 16`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LENGTH_OF_AES256_XTS_DECRYPT_TAIL] THEN
  CONV_TAC NUM_REDUCE_CONV
);;

let AES256_XTS_DECRYPT_REC_EQ_TAIL_TRIVIAL = prove(
  `!(ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
   aes256_xts_decrypt_rec 0x0 0x0 ct iv key1 key2 =
   aes256_xts_decrypt_tail 0x0 0x0 ct iv key1 key2`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[aes256_xts_decrypt_rec] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ONCE_REWRITE_TAC[aes256_xts_decrypt_rec] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[APPEND_NIL] THEN

  REWRITE_TAC[aes256_xts_decrypt_tail] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV
);;

let LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS = prove(
  `! (i:num) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
  LENGTH(aes256_xts_decrypt ct (0x10 * i) iv key1 key2) = 0x10 * i`,
  REPEAT STRIP_TAC THEN
  SPEC_TAC (`i:num`, `i:num`) THEN
  INDUCT_TAC THENL
  [
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[aes256_xts_decrypt] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LENGTH_EQ_NIL];
    ALL_TAC] THEN

  REWRITE_TAC[ADD1; LEFT_ADD_DISTRIB] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[aes256_xts_decrypt] THEN

  ASM_CASES_TAC `i = 0` THENL
  [ ASM_SIMP_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    IMP_REWRITE_TAC[LET_DEF;LET_END_DEF;SUB_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LENGTH_OF_AES256_XTS_DECRYPT_TAIL_TRIVIAL]
    ; ALL_TAC
  ] THEN

  SUBGOAL_THEN `~(0x10 * i + 0x10 < 0x10)` ASSUME_TAC THENL
  [ ASM_ARITH_TAC; ALL_TAC ] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `0x10 * i + 0x10 = 0x10 * (i + 1)`; MOD_MULT] THEN
  IMP_REWRITE_TAC[LET_DEF; LET_END_DEF;SUB_0;DIV_MULT] THEN
  CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  SUBGOAL_THEN `~(i + 0x1 < 0x2)` ASSUME_TAC THENL
  [ ASM_ARITH_TAC; ALL_TAC] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[LENGTH_APPEND] THEN
  REWRITE_TAC[LENGTH_OF_AES256_XTS_DECRYPT_REC] THEN
  REWRITE_TAC[LENGTH_OF_AES256_XTS_DECRYPT_TAIL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_ARITH_TAC
);;

let LENGTH_OF_AES256_XTS_DECRYPT = prove(
  `! (i:num) (tail_len:num) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
  ~(tail_len = 0) /\ tail_len < 16 ==>
  LENGTH(aes256_xts_decrypt ct (16 * i + 16 + tail_len) iv key1 key2) = 16 * i + 16 + tail_len`,
  REPEAT STRIP_TAC THEN
  (* Case 1: i = 0 *)
  ASM_CASES_TAC `i = 0` THENL
  [
    ASM_SIMP_TAC[ADD_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[aes256_xts_decrypt] THEN
    SUBGOAL_THEN `~(0x10 + tail_len < 0x10)` ASSUME_TAC THENL
    [ ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(0x10 + tail_len) MOD 0x10 = tail_len` ASSUME_TAC THENL
    [ REWRITE_TAC[ARITH_RULE `0x10 + tail_len = 1 * 16 + tail_len`] THEN
      IMP_REWRITE_TAC[MOD_MULT_ADD; MOD_LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    SUBGOAL_THEN `((0x10 + tail_len) - tail_len) DIV 0x10 = 1` SUBST1_TAC THENL
    [ ASM_ARITH_TAC; ALL_TAC ] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LENGTH_OF_AES256_XTS_DECRYPT_TAIL] THEN
    ASM_ARITH_TAC;
    ALL_TAC
  ] THEN

  (* Case 2: i >= 1 *)
  ASM_CASES_TAC `i >= 1` THENL
  [
    REWRITE_TAC[aes256_xts_decrypt] THEN
    SUBGOAL_THEN `(0x10 * i + 0x10 + tail_len) MOD 0x10 = tail_len` SUBST1_TAC THENL
    [ REWRITE_TAC[ADD_ASSOC; ARITH_RULE `0x10 * i + 0x10 = 16 * (i + 1)`] THEN
      IMP_REWRITE_TAC[MOD_MULT_ADD; MOD_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `~(0x10 * i + 0x10 + tail_len < 0x10)` ASSUME_TAC THENL
    [ ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    SUBGOAL_THEN `((0x10 * i + 0x10 + tail_len) - tail_len) DIV 0x10 = i + 1` SUBST1_TAC THENL
    [ REWRITE_TAC[ARITH_RULE `(0x10 * i + 0x10 + tail_len) - tail_len = 16 * (i + 1)`] THEN
      IMP_REWRITE_TAC[DIV_MULT] THEN
      ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(i + 1 < 2)` ASSUME_TAC THENL
    [ ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    IMP_REWRITE_TAC[ARITH_RULE `(i + 1) - 2 = i - 1`; ADD_SUB] THEN
    REWRITE_TAC[LENGTH_APPEND] THEN
    IMP_REWRITE_TAC[LENGTH_OF_AES256_XTS_DECRYPT_REC] THEN
    IMP_REWRITE_TAC[LENGTH_OF_AES256_XTS_DECRYPT_TAIL] THEN
    ASM_ARITH_TAC;
    ALL_TAC
  ] THEN

  ASM_ARITH_TAC
);;

let AES256_XTS_DECRYPT_TAIL_WHEN_1BLOCK = prove(
  `!(n:num) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
   bytes_to_int128
     (aes256_xts_decrypt_tail n 0x0 ct iv key1 key2) =
   aes256_xts_decrypt_round
     (bytes_to_int128 (SUB_LIST (n * 0x10,0x10) ct))
     (calculate_tweak n iv key2) key1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[aes256_xts_decrypt_tail] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[BYTES_TO_INT128_OF_INT128_TO_BYTES]
);;

let AES256_XTS_DECRYPT_REC_EQ_TAIL = prove(
  `!(i:num) (k:num) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
  k >= i ==>
  aes256_xts_decrypt_rec i (k + 1) ct iv key1 key2 =
  APPEND (aes256_xts_decrypt_rec i k ct iv key1 key2)
         (aes256_xts_decrypt_tail (k + 1) 0x0 ct iv key1 key2)`,
  REPEAT GEN_TAC THEN
  WF_INDUCT_TAC `(k + 1) - i` THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o ONCE_DEPTH_CONV) [aes256_xts_decrypt_rec] THEN
  SUBGOAL_THEN `~(k + 0x1 < i)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `(k + 1) - (i + 1) < (k + 1) - i` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`k:num`; `i + 1:num`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `k >= i + 1` THENL
  [
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[APPEND_ASSOC] THEN
    AP_THM_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [aes256_xts_decrypt_rec] THEN
    SUBGOAL_THEN `~(k < i)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF]; ALL_TAC
  ] THEN
  SUBGOAL_THEN `k:num = i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[aes256_xts_decrypt_rec] THEN
  REWRITE_TAC[LT_REFL; LET_DEF; LET_END_DEF] THEN
  ONCE_REWRITE_TAC[aes256_xts_decrypt_rec] THEN
  REWRITE_TAC[ARITH_RULE `i < i + 1`; APPEND_NIL] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[aes256_xts_decrypt_tail; LET_DEF; LET_END_DEF]
);;


let SUB_LIST_OF_AES256_XTS_DECRYPT_FULL_BLOCKS = prove(
  `!(i:num) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
    (SUB_LIST (0,16 * i)
      (aes256_xts_decrypt ct (16 * i + 16) iv key1 key2))
    = aes256_xts_decrypt ct (16 * i) iv key1 key2`,
  REPEAT STRIP_TAC THEN

  (* when i = 0, trivial *)
  ASM_CASES_TAC `i = 0` THENL
  [
    ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[CONJUNCT1 SUB_LIST; aes256_xts_decrypt] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC
  ] THEN

  (* when i = 1, using aes256_xts_decrypt_tail *)
  ASM_CASES_TAC `i = 1` THENL
  [
    ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[aes256_xts_decrypt] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC (SPECL [`ct:byte list`; `iv:int128`; `key1: int128 list`; `key2: int128 list`]
      LENGTH_OF_AES256_XTS_DECRYPT_REC_TRIVIAL) THEN
    DISCH_TAC THEN
    IMP_REWRITE_TAC[SUB_LIST_APPEND_LEFT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    IMP_REWRITE_TAC[SUB_LIST_LENGTH_IMPLIES] THEN
    REWRITE_TAC[AES256_XTS_DECRYPT_REC_EQ_TAIL_TRIVIAL];
    ALL_TAC
  ] THEN

  (* when i >= 2, using aes256_xts_decrypt_rec *)
  REWRITE_TAC[aes256_xts_decrypt] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `~(0x10 * i < 0x10)` ASSUME_TAC THENL
  [ ASM_ARITH_TAC ; ALL_TAC] THEN
  SUBGOAL_THEN `~(0x10 * i + 0x10 < 0x10)` ASSUME_TAC THENL
  [ ASM_ARITH_TAC ; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `16 * i + 16 = 16 * (i + 1)`; MOD_MULT] THEN
  IMP_REWRITE_TAC[LET_DEF;LET_END_DEF;SUB_0;DIV_MULT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `~(i < 0x2)` ASSUME_TAC THENL
  [ ASM_ARITH_TAC ; ALL_TAC] THEN
  SUBGOAL_THEN `~(i + 1 < 0x2)` ASSUME_TAC THENL
  [ ASM_ARITH_TAC ; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `(i + 0x1) - 0x2 = i - 1`; ADD_SUB] THEN
  SUBGOAL_THEN `LENGTH (aes256_xts_decrypt_rec 0x0 (i - 0x1) ct iv key1 key2) = 16 * i` ASSUME_TAC THENL
  [ REWRITE_TAC[LENGTH_OF_AES256_XTS_DECRYPT_REC] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  IMP_REWRITE_TAC[SUB_LIST_APPEND_LEFT; SUB_LIST_LENGTH_IMPLIES] THEN
  CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  SUBGOAL_THEN `i - 1 = i - 2 + 1` ASSUME_TAC THENL
  [ ASM_ARITH_TAC; ALL_TAC ] THEN
  ASM_REWRITE_TAC[] THEN
  IMP_REWRITE_TAC[AES256_XTS_DECRYPT_REC_EQ_TAIL] THEN
  ASM_ARITH_TAC
);;

(* With a tail, the decryption of 16 * n + 16 + t bytes is that of the first
   16 * n bytes followed by the cipher-stealing tail. *)
let AES256_XTS_DECRYPT_APPEND_TAIL = prove
 (`!n t ct iv key1 key2.
     ~(t = 0) /\ t < 16
     ==> aes256_xts_decrypt ct (16 * n + 16 + t) iv key1 key2 =
         APPEND (aes256_xts_decrypt ct (16 * n) iv key1 key2)
                (aes256_xts_decrypt_tail n t ct iv key1 key2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[aes256_xts_decrypt; ARITH_RULE `~(16 * n + 16 + t < 16)`;
              ARITH_RULE `16 * n + 16 + t = 16 * (n + 1) + t`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[MOD_MULT_ADD; MOD_LT; MOD_MULT; ADD_SUB; SUB_0; DIV_MULT; ARITH_EQ] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[APPEND; ARITH] THEN
  ASM_CASES_TAC `n = 1` THEN
  ASM_REWRITE_TAC[ARITH; AES256_XTS_DECRYPT_REC_EQ_TAIL_TRIVIAL] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) /\ ~(n = 1)
    ==> ~(n + 1 < 2) /\ ~(16 * n < 16) /\ ~(n < 2) /\
        (n + 1) - 2 = (n - 2) + 1 /\ n - 1 = (n - 2) + 1`] THEN
  SIMP_TAC[AES256_XTS_DECRYPT_REC_EQ_TAIL; LE_0; GE; APPEND_ASSOC]);;

let READ_BYTES_EQ_READ_BYTE128_1BLOCK = prove(
  `!(ptr:int64) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list) s.
    (read (memory :> bytes128 pt_ptr) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x0,0x10) ct))
      (calculate_tweak 0x0 iv key2)
      key1) ==>
    read (memory :> bytes (pt_ptr,0x10)) s =
      num_of_bytelist (SUB_LIST (0x0,0x10) (aes256_xts_decrypt ct 0x10 iv key1 key2))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_MEMORY_BYTES_BYTES128] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[aes256_xts_decrypt] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[aes256_xts_decrypt_tail] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[SUB_LIST_OF_INT128_TO_BYTES] THEN
  REWRITE_TAC[NUM_OF_BYTELIST_OF_INT128_TO_BYTES]
);;

let READ_BYTES_EQ_READ_BYTE128_2BLOCKS = prove(
  `!(ptr:int64) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list) s.
    (read (memory :> bytes128 pt_ptr) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x0,0x10) ct))
      (calculate_tweak 0x0 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x10))) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x10,0x10) ct))
      (calculate_tweak 0x1 iv key2)
      key1) ==>
    read (memory :> bytes (pt_ptr,0x20)) s =
      num_of_bytelist (SUB_LIST (0x0,0x20) (aes256_xts_decrypt ct 0x20 iv key1 key2))`,
  REPEAT STRIP_TAC THEN
  IMP_REWRITE_TAC[ARITH_RULE `0x20 = 0x10 + 0x10`; READ_BYTES_AND_BYTE128_SPLIT] THEN
  EXISTS_TAC `aes256_xts_decrypt ct 0x20 iv key1 key2` THEN
  REPEAT CONJ_TAC THENL
  [
    CONV_TAC NUM_REDUCE_CONV;

    MP_TAC (SPECL [`2:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
    ARITH_TAC;

    REWRITE_TAC[aes256_xts_decrypt] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC (SPECL [`ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_DECRYPT_REC_TRIVIAL) THEN
    IMP_REWRITE_TAC[SUB_LIST_APPEND_RIGHT_LEMMA] THEN DISCH_TAC THEN
    REWRITE_TAC[aes256_xts_decrypt_tail] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[SUB_LIST_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[NUM_OF_BYTELIST_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[BYTES_TO_INT128_OF_INT128_TO_BYTES] THEN
    CONV_TAC NUM_REDUCE_CONV;

    MP_TAC (SPECL [`1:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      SUB_LIST_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SIMP_TAC[] THEN DISCH_TAC THEN
    IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_1BLOCK] THEN
    MP_TAC (SPECL [`1:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
    IMP_REWRITE_TAC[SUB_LIST_LENGTH_IMPLIES]
  ]
);;

let READ_BYTES_EQ_READ_BYTE128_3BLOCKS = prove(
  `!(ptr:int64) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list) s.
    (read (memory :> bytes128 pt_ptr) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x0,0x10) ct))
      (calculate_tweak 0x0 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x10))) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x10,0x10) ct))
      (calculate_tweak 0x1 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x20))) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x20,0x10) ct))
      (calculate_tweak 0x2 iv key2)
      key1) ==>
    read (memory :> bytes (pt_ptr,0x30)) s =
      num_of_bytelist (SUB_LIST (0x0,0x30) (aes256_xts_decrypt ct 0x30 iv key1 key2))`,
  REPEAT STRIP_TAC THEN
  IMP_REWRITE_TAC[ARITH_RULE `0x30 = 0x20 + 0x10`; READ_BYTES_AND_BYTE128_SPLIT] THEN
  EXISTS_TAC `aes256_xts_decrypt ct 0x30 iv key1 key2` THEN
  REPEAT CONJ_TAC THENL
  [
    CONV_TAC NUM_REDUCE_CONV;

    MP_TAC (SPECL [`3:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
    ARITH_TAC;

    REWRITE_TAC[aes256_xts_decrypt] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC (SPECL [`0:num`; `1:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_DECRYPT_REC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    IMP_REWRITE_TAC[SUB_LIST_APPEND_RIGHT_LEMMA] THEN DISCH_TAC THEN
    REWRITE_TAC[aes256_xts_decrypt_tail] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[SUB_LIST_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[NUM_OF_BYTELIST_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[BYTES_TO_INT128_OF_INT128_TO_BYTES] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  MP_TAC (SPECL [`2:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
    SUB_LIST_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[] THEN DISCH_TAC THEN
  IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_2BLOCKS] THEN
  MP_TAC (SPECL [`2:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
    LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  IMP_REWRITE_TAC[SUB_LIST_LENGTH_IMPLIES]
);;

let READ_BYTES_EQ_READ_BYTE128_4BLOCKS = prove(
  `!(ptr:int64) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list) s.
    (read (memory :> bytes128 pt_ptr) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x0,0x10) ct))
      (calculate_tweak 0x0 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x10))) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x10,0x10) ct))
      (calculate_tweak 0x1 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x20))) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x20,0x10) ct))
      (calculate_tweak 0x2 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x30))) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x30,0x10) ct))
      (calculate_tweak 0x3 iv key2)
      key1) ==>
    read (memory :> bytes (pt_ptr,0x40)) s =
      num_of_bytelist (SUB_LIST (0x0,0x40) (aes256_xts_decrypt ct 0x40 iv key1 key2))`,
  REPEAT STRIP_TAC THEN
  IMP_REWRITE_TAC[ARITH_RULE `0x40 = 0x30 + 0x10`; READ_BYTES_AND_BYTE128_SPLIT] THEN
  EXISTS_TAC `aes256_xts_decrypt ct 0x40 iv key1 key2` THEN
  REPEAT CONJ_TAC THENL
  [
    CONV_TAC NUM_REDUCE_CONV;

    MP_TAC (SPECL [`4:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
    ARITH_TAC;

    REWRITE_TAC[aes256_xts_decrypt] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC (SPECL [`0:num`; `2:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_DECRYPT_REC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    IMP_REWRITE_TAC[SUB_LIST_APPEND_RIGHT_LEMMA] THEN DISCH_TAC THEN
    REWRITE_TAC[aes256_xts_decrypt_tail] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[SUB_LIST_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[BYTES_TO_INT128_OF_INT128_TO_BYTES] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  MP_TAC (SPECL [`3:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
    SUB_LIST_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[] THEN DISCH_TAC THEN
  IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_3BLOCKS] THEN
  MP_TAC (SPECL [`3:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
    LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  IMP_REWRITE_TAC[SUB_LIST_LENGTH_IMPLIES]
);;


let READ_BYTES_EQ_READ_BYTE128_5BLOCKS = prove(
  `!(ptr:int64) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list) s.
    (read (memory :> bytes128 pt_ptr) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x0,0x10) ct))
      (calculate_tweak 0x0 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x10))) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x10,0x10) ct))
      (calculate_tweak 0x1 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x20))) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x20,0x10) ct))
      (calculate_tweak 0x2 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x30))) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x30,0x10) ct))
      (calculate_tweak 0x3 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x40))) s =
      aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (0x40,0x10) ct))
      (calculate_tweak 0x4 iv key2)
      key1) ==>
    read (memory :> bytes (pt_ptr,0x50)) s =
      num_of_bytelist (SUB_LIST (0x0,0x50) (aes256_xts_decrypt ct 0x50 iv key1 key2))`,
  REPEAT STRIP_TAC THEN
  IMP_REWRITE_TAC[ARITH_RULE `0x50 = 0x40 + 0x10`; READ_BYTES_AND_BYTE128_SPLIT] THEN
  EXISTS_TAC `aes256_xts_decrypt ct 0x50 iv key1 key2` THEN
  REPEAT CONJ_TAC THENL
  [
    CONV_TAC NUM_REDUCE_CONV;

    MP_TAC (SPECL [`5:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
    ARITH_TAC;

    REWRITE_TAC[aes256_xts_decrypt] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC (SPECL [`0:num`; `3:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_DECRYPT_REC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    IMP_REWRITE_TAC[SUB_LIST_APPEND_RIGHT_LEMMA] THEN DISCH_TAC THEN
    REWRITE_TAC[aes256_xts_decrypt_tail] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[SUB_LIST_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[BYTES_TO_INT128_OF_INT128_TO_BYTES] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  MP_TAC (SPECL [`4:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
    SUB_LIST_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[] THEN DISCH_TAC THEN
  IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_4BLOCKS] THEN
  MP_TAC (SPECL [`4:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
    LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  IMP_REWRITE_TAC[SUB_LIST_LENGTH_IMPLIES]
);;

(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                  *)
(* ------------------------------------------------------------------------- *)

let AESENC_TAC =
  REWRITE_TAC [aes256_encrypt] THEN
  REWRITE_TAC EL_15_128_CLAUSES THEN
  REWRITE_TAC [aes256_encrypt_round] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC [aese;aesmc] THEN
  GEN_REWRITE_TAC LAND_CONV [WORD_XOR_SYM] THEN
  REFL_TAC;;

let AESDEC_TAC =
  REWRITE_TAC [aes256_decrypt] THEN
  REWRITE_TAC EL_15_128_CLAUSES THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC [aes256_decrypt_round] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC [aesd;aesimc] THEN
  (* NOTE: BITBLAST_TAC couldn't handle this goal *)
  GEN_REWRITE_TAC LAND_CONV [WORD_XOR_SYM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [WORD_XOR_SYM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REPLICATE_TAC 13 (AP_THM_TAC THEN (REPLICATE_TAC 4 AP_TERM_TAC)) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [WORD_XOR_SYM] THEN REFL_TAC;;

let TWEAK_UPDATE_CONV =
 let thms = CONJUNCTS
  ((REWRITE_RULE[ARITH; ADD_0] o
    CONV_RULE EXPAND_CASES_CONV o ARITH_RULE)
    `forall i. i < 9 ==> forall n. n + SUC i = SUC (n + i)`) in
  NUM_REDUCE_CONV THENC
  RATOR_CONV (LAND_CONV (num_CONV ORELSEC
    FIRST_CONV
    (map (fun th -> CHANGED_CONV (ONCE_REWRITE_CONV [th])) thms))) THENC
  REWRITE_CONV [CONJUNCT2 calculate_tweak] THENC
  GF_128_MULT_BY_PRIMITIVE_CONV;;

let TWEAK_TAC reg ind indm1 =
  let lower_term = subst [ind,`ind:num`] `(word_zx:int128->int64) (calculate_tweak ind iv key2)` in
  let upper_term = subst [ind,`ind:num`] `(word_subword:int128->num#num->int64) (calculate_tweak ind iv key2) (64,64)` in
  let full_term = subst [ind,`ind:num`] `calculate_tweak ind iv key2` in
  let full_lemma = subst [reg,`reg:(armstate,int128)component`] `read (reg:(armstate,int128)component) (s:armstate) = a ==> !a'. a = a' ==> read reg s = a'` in
  let abbrev_term = subst [indm1,`indm1:num`] `tweak_pre:int128 = (calculate_tweak indm1 iv key2)` in
  FIRST_X_ASSUM(MP_TAC o SPEC lower_term
    o  MATCH_MP (MESON[] `read X9 s = a ==> !a'. a = a' ==> read X9 s = a'`)) THEN
    ANTS_TAC THENL [CONV_TAC (RAND_CONV (RAND_CONV TWEAK_UPDATE_CONV)) THEN
      ABBREV_TAC abbrev_term THEN
      BITBLAST_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC upper_term
    o  MATCH_MP (MESON[] `read X10 s = a ==> !a'. a = a' ==> read X10 s = a'`)) THEN
    ANTS_TAC THENL [CONV_TAC (RAND_CONV (RATOR_CONV (RAND_CONV TWEAK_UPDATE_CONV))) THEN
      ABBREV_TAC abbrev_term THEN
      BITBLAST_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC full_term
    o  MATCH_MP (MESON[] full_lemma)) THEN
    ANTS_TAC THENL [CONV_TAC (RAND_CONV TWEAK_UPDATE_CONV) THEN
      ABBREV_TAC abbrev_term THEN
      BITBLAST_TAC; DISCH_TAC];;

(* The simulated value of reg is tm, an aes256_xts_decrypt_round of some
   block with the key schedule key1 = [k00; ...; k0e]. *)
let XTSDEC_ROUND_TAC reg tm =
  let lemma = subst [reg, `reg:(armstate,int128)component`]
            `read (reg:(armstate,int128)component) (s:armstate) = a ==> !a'. a = a' ==> read reg s = a'` in
  FIRST_X_ASSUM(MP_TAC o SPEC tm o  MATCH_MP (MESON[] lemma)) THEN
      ANTS_TAC THENL
      [ CONV_TAC (LAND_CONV (REWRITE_CONV [AESD_XOR_KEY; WORD_XOR_XOR_KEY])) THEN
        EXPAND_TAC "key1" THEN
        CONV_TAC (RAND_CONV (
          REWRITE_CONV [AES256_XTS_DECRYPT_ROUND_AES256_DECRYPT] THENC
          DEPTH_CONV let_CONV)) THEN
        AESDEC_TAC; DISCH_TAC ];;

(* The same for the input block at offset ind, with tweak number ind_tweak. *)
let XTSDEC_TAC reg ind ind_tweak =
  XTSDEC_ROUND_TAC reg (subst [ind, `ind:num`; ind_tweak, `ind_tweak:num`]
    `aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (ind,0x10) (ct:byte list)))
      (calculate_tweak ind_tweak iv key2) key1`);;

let TAIL_SWAP_CASE_TAC case =
  let c_tm = `case:num` in
  let v_tm = `v:num` in
  let v = rand (concl (NUM_RED_CONV (subst [case,c_tm] `0x10 + case`))) in
  let r1 = subst [case,c_tm; v,v_tm] `curr_len + 0x10 + case = curr_len + v` in
  let t1 = subst [case,c_tm] `(cipher_stealing_inv case curr_len (val (tail_len:int64)) PP ct):int128` in
  POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  (* Simplify so that symbolic execution could match up, but couldn't use
     CONV_TAC NUM_REDUCE_CONV because of non-overlapping *)
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE r1]) THEN
  ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--5) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ADD_ASSOC]) THEN
  RULE_ASSUM_TAC (CONV_RULE NUM_REDUCE_CONV) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
  [
    MATCH_MP_TAC (snd (EQ_IMP_RULE (SPECL [`(word_add pt_ptr (word curr_len)):int64`;
      `s5:armstate`; t1] BREAK_ONE_BLOCK_INTO_BYTES))) THEN
    REWRITE_TAC[
      WORD_RULE `!(a:int64) b c. word_add (word_add a b) c = word_add a (word_add b c)`;
      WORD_RULE `!a b. word_add ((word a):int64) (word b) = word (a + b)`] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN

    MP_TAC (SPECL [case; `curr_len:num`; `tail_len:int64`; `PP:int128`; `ct:byte list`]
      CIPHER_STEALING_BYTE_EQUAL) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN

    MAP_EVERY (fun i -> CONJ_TAC THENL
      [CIPHER_STEALING_INV_SIMP_TAC (mk_numeral (num i)); ALL_TAC])
      (0--0xe) THEN
    CIPHER_STEALING_INV_SIMP_TAC `0xf:num`;

    MP_TAC (SPECL [`pt_ptr:int64`; case; `val (tail_len:int64)`;
      `curr_len:num`; `(int128_to_bytes PP):byte list`; `s5:armstate`]
      BYTE_LIST_AT_SPLIT_BACKWARDS) THEN
    REWRITE_TAC[LENGTH_OF_INT128_TO_BYTES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[] THEN
    ANTS_TAC THENL
    [ IMP_REWRITE_TAC[WORD_ZX_ZX] THEN
      REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
      MP_TAC (SPECL [case; `curr_len:num`; `tail_len:int64`; `PP:int128`; `ct:byte list`]
        CIPHER_STEALING_INV_SELECT) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[]
      ; ALL_TAC ] THEN
    MESON_TAC[]
    ];;

let TAIL_SWAP_ASM_CASES_TAC case =
  let c_tm = `case:num` in
  let asm_case = subst [case, c_tm] `(i:num) = case` in
  ASM_CASES_TAC asm_case THENL [ TAIL_SWAP_CASE_TAC case; ALL_TAC] THEN
  MP_TAC (SPECL [case; `i:num`] LE_LT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC (SPECL [case; `i:num`] LE_SUC_LT) THEN
  ASM_SIMP_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[] THEN
  DISCH_TAC;;


(* ------------------------------------------------------------------------- *)
(* Proofs.                                                                   *)
(* ------------------------------------------------------------------------- *)


(* Proof: Cipher stealing *)
let CIPHER_STEALING_CORRECT = time prove(
  `!ct_ptr pt_ptr ct key1_ptr iv len pc
    k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e
    tail_len num_blocks key1 num_blocks_adjusted num_5blocks_adjusted.
    nonoverlapping (word pc, LENGTH aes_xts_decrypt_mc) (pt_ptr, val len)
    /\ xts_compatible_buffers ct_ptr pt_ptr (val len)
    /\ nonoverlapping (key1_ptr, 244) (pt_ptr, val len)
    /\ val len >= 16 /\ val len <= 2 EXP 24 /\ LENGTH ct = val len
    /\ word_add tail_len num_blocks = len
    /\ word_and len (word 0xfffffffffffffff0) = num_blocks
    /\ word_and len (word 0xf) = tail_len
    /\ [k00; k01; k02; k03; k04; k05; k06; k07; k08; k09; k0a; k0b; k0c; k0d; k0e] = key1
    /\ (if val tail_len = 0x0 then num_blocks else word_sub num_blocks (word 0x10)) = num_blocks_adjusted
    /\ word (val num_blocks_adjusted DIV 0x50) = num_5blocks_adjusted
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes_xts_decrypt_mc /\
         read PC s = word (pc + 0xa0c) /\
         read X0 s = word_add ct_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
         read X1 s = word_add pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
         read X3 s = key1_ptr /\
         read X21 s = tail_len /\
         read Q6 s = calculate_tweak (acc_blocks num_5blocks_adjusted num_blocks_adjusted T) iv key2 /\
         read X19 s = word 0x87 /\
         read Q16 s = k00 /\ read Q17 s = k01 /\ read Q12 s = k02 /\ read Q13 s = k03 /\
         read Q14 s = k04 /\ read Q15 s = k05 /\ read Q4 s = k06 /\ read Q5 s = k07 /\
         read Q18 s = k08 /\ read Q19 s = k09 /\ read Q20 s = k0a /\ read Q21 s = k0b /\
         read Q22 s = k0c /\ read Q23 s = k0d /\ read Q7 s = k0e /\
         xts_unread ct ct_ptr (acc_len num_5blocks_adjusted num_blocks_adjusted) (val (len:int64)) s /\
         byte_list_at (aes256_xts_decrypt ct (acc_len num_5blocks_adjusted num_blocks_adjusted) iv key1 key2)
            pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) s)
    (\s. read PC s = word (pc + 0xb58) /\
         byte_list_at (aes256_xts_decrypt ct (val len) iv key1 key2) pt_ptr len s
         )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(pt_ptr, val len)])
    `,
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`;
    NONOVERLAPPING_CLAUSES; byte_list_at; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  (* The lengths as numbers. The bytes the code has processed before the tst
     of X21 are the adjusted full blocks: all the full blocks when there is
     no tail, and all but the last one, which cipher stealing processes with
     the tail, when there is one. *)
  MP_TAC(BITBLAST_RULE
   `word_and (len:int64) (word 0xfffffffffffffff0) = num_blocks ==>
    word_and len (word 0xf) = tail_len ==> val len >= 16 ==>
    (if val tail_len = 0 then num_blocks else word_sub num_blocks (word 16)) =
    num_blocks_adjusted
    ==> val tail_len < 16 /\ word_and tail_len (word 15) = tail_len /\
        val num_blocks_adjusted MOD 16 = 0 /\
        (if val tail_len = 0 then val num_blocks_adjusted
         else val num_blocks_adjusted + 16 + val tail_len) = val len`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val (num_blocks_adjusted:int64) =
                acc_len num_5blocks_adjusted num_blocks_adjusted` ASSUME_TAC THENL
   [MATCH_MP_TAC(GSYM(REWRITE_RULE[IMP_IMP] VALUE_OF_ACC_LEN)) THEN
    EXPAND_TAC "num_5blocks_adjusted" THEN
    ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64; VAL_BOUND_64; DIVIDES_MOD;
                 ARITH_RULE `x < 2 EXP 64 ==> x DIV 80 < 2 EXP 64`] THEN
    ARITH_TAC; ALL_TAC] THEN

  (* If there is no tail, the tst of X21 exits *)
  ASM_CASES_TAC `val (tail_len:int64) = 0` THENL
  [ SUBGOAL_THEN `acc_len num_5blocks_adjusted num_blocks_adjusted = val (len:int64)`
      SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[WORD_VAL] THEN ARM_SIM_TAC AES_XTS_DECRYPT_EXEC (1--2)]
  ; ALL_TAC] THEN

  (* The cipher stealing branch *)
  MAP_EVERY ABBREV_TAC
   [`curr_len = (acc_len (num_5blocks_adjusted:int64) (num_blocks_adjusted:int64)):num`;
    `curr_blocks = (acc_blocks (num_5blocks_adjusted:int64) (num_blocks_adjusted:int64) T):num`] THEN
  SUBGOAL_THEN `curr_len + 16 + val (tail_len:int64) = val (len:int64) /\
                curr_len + 16 <= val len /\ val (word curr_len:int64) = curr_len`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN

  (* PP of cipher_stealing: the last full block decrypted with the last tweak *)
  ABBREV_TAC `PP = aes256_xts_decrypt_round
    (bytes_to_int128 (SUB_LIST (curr_len,0x10) (ct:byte list)))
    (calculate_tweak (curr_blocks + 0x1) (iv:int128) (key2:int128 list))
    (key1:int128 list)` THEN
  (* Invariant proof for .composite_dec_loop *)
  (* Invariant:
    X0 points to tail of ct
    X1 points to starting of last full block of pt
    X13 points to tail of pt
    X20 points to tail of ct
    X21 holds decreasing tail_len
    Q6 holds second to last tweak
    Q16 ... Q7 holds the key schedule for encryption

    Memory: ct_ptr points to the input
    Memory: Up to the second to last block, the output matches the specification
    Memory: For the last block, for each byte
      [0,i) -- previous decryption result
      [i,tail_len) -- equal corresponding ct tail bytes, Cm
      [tail_len,16] -- previous decryption result
    Memory: For the tail, for each byte
      [i,tail_len) -- copied over from Pm block
  *)
  ENSURES_WHILE_PADOWN_TAC
    `val (tail_len:int64)`
    `0`
    `pc + 0xac0`
    `pc + 0xad4`
    `\i s.
    ( read X0 s = word_add (word_add ct_ptr (word curr_len)) (word 0x10) /\
      read X1 s = word_add pt_ptr (word curr_len) /\
      read X13 s = word_add pt_ptr (word (curr_len + 0x10)) /\
      read X20 s = word_add (word_add ct_ptr (word curr_len)) (word 0x10) /\
      read X21 s = (word i):int64 /\
      read Q6 s = calculate_tweak curr_blocks iv key2 /\
      read Q16 s = k00 /\ read Q17 s = k01 /\ read Q12 s = k02 /\ read Q13 s = k03 /\
      read Q14 s = k04 /\ read Q15 s = k05 /\ read Q4 s = k06 /\ read Q5 s = k07 /\
      read Q18 s = k08 /\ read Q19 s = k09 /\ read Q20 s = k0a /\ read Q21 s = k0b /\
      read Q22 s = k0c /\ read Q23 s = k0d /\ read Q7 s = k0e /\
      xts_unread ct ct_ptr (curr_len + 16) (curr_len + 16 + i) s /\
      byte_list_at (aes256_xts_decrypt ct curr_len iv key1 key2) pt_ptr (word curr_len) s /\

      read (memory :> bytes128 (word_add pt_ptr (word curr_len))) s =
        cipher_stealing_inv i curr_len (val (tail_len:int64)) PP ct /\

      (!j. j < val tail_len - i
           ==> read (memory :> bytes8
                 (word_add (word_add pt_ptr (word (curr_len + 0x10 + i))) (word j))) s =
               EL j (SUB_LIST (i, val tail_len - i) (int128_to_bytes PP)))) /\
      // loop backedge condition: the subs of X21 sets NF and VF to false
      (read ZF s <=> i = 0) /\ ~read NF s /\ ~read VF s` THEN
  REPEAT CONJ_TAC THENL
  [
    (* Subgoal1: 0 < val tail_len *)
    ASM_ARITH_TAC;

    (* Subgoal2: the tst of X21 does not exit. Decrypt the last full block
       into PP, store it, and enter the loop *)
    ASM_REWRITE_TAC[byte_list_at] THEN ENSURES_INIT_TAC "s0" THEN
    XTS_CAPTURE_INPUT_TAC `ct:byte list` (fun src initial ->
    MP_TAC (SPECL [`ct:byte list`; `ct_ptr:int64`; `curr_len:num`; `val (len:int64)`;
                   `curr_len:num`; `s0:armstate`] XTS_UNREAD_LOAD_BLOCK) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--11) THEN
    TWEAK_TAC `Q8:(armstate,int128)component` `(curr_blocks + 1):num` `curr_blocks:num` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (12--42) THEN
    XTSDEC_TAC `Q26:(armstate,int128)component` `curr_len:num` `(curr_blocks + 1):num` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (43--45) THEN
    (* The store leaves the input after this block unread. The frame check
       shows the store is inside the output buffer with SIMPLE_ARITH_TAC,
       which ignores facts about val terms, so val len is named. *)
    XTS_FINAL_UNREAD_TAC src initial THEN
    ABBREV_TAC `vallen = val (len:int64)` THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_VAL; LT; cipher_stealing_inv; SUB_REFL; SUB_LIST_CLAUSES;
      APPEND; BYTES_TO_INT128_OF_INT128_TO_BYTES;
      WORD_RULE `word_add (word_add (pt_ptr:int64) (word curr_len)) (word 16) =
                 word_add pt_ptr (word (curr_len + 16))`;
      REWRITE_RULE[LENGTH_OF_INT128_TO_BYTES] (ISPEC `int128_to_bytes PP` SUB_LIST_TOPSPLIT)]);

    (* Subgoal 3: inductive step *)
    REPEAT STRIP_TAC THEN

    (* For non-overlapping and MAYCHANGE address reasoning *)
    SUBGOAL_THEN `curr_len + 16 + i < val (len:int64)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN

    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [X19; X20; X21; X22],,
        MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
        MAYCHANGE [memory :> bytes8 (word_add pt_ptr (word (curr_len + 0x10 + i)))],,
        MAYCHANGE [memory :> bytes8 (word_add pt_ptr (word (curr_len + i)))]` THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONJ_TAC THENL [
      ABBREV_TAC `vallen = val (len:int64)` THEN
      SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN

    XTS_KEEP_UNREAD_TAC THEN
    ASM_REWRITE_TAC[byte_list_at; xts_unread] THEN ENSURES_INIT_TAC "s0" THEN

    ASSUME_TAC(WORD_RULE `word_sub (word (i + 1)) (word 1):int64 = word i`) THEN

    SUBGOAL_THEN `read (memory :> bytes8 (word_add ct_ptr (word (curr_len + 16 + i)))) s0 =
                  EL (curr_len + 16 + i) ct` ASSUME_TAC THENL
      [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN

    (* Break the block at pt_ptr + curr_len into bytes, with the addresses in
       the form the stores to it are simulated in *)
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[WORD_RULE `!x. word_add (word_add (pt_ptr:int64) (word curr_len)) (word x) =
                                  word_add pt_ptr (word (curr_len + x))`] o
      GEN_REWRITE_RULE I [BREAK_ONE_BLOCK_INTO_BYTES]) THEN

    (* case analysis based on i = 0 ... 14, because symbolic execution
       needs to know which byte is being overwritten in pt_ptr to properly update the state. *)
    MAP_EVERY (fun i -> TAIL_SWAP_ASM_CASES_TAC (mk_numeral (num i))) (0--14) THEN
    MAP_EVERY UNDISCH_TAC
      [`15 <= i`; `i < val (tail_len:int64)`; `val (tail_len:int64) < 16`] THEN
    ARITH_TAC;

    (* Subgoal 4: the backedge is taken *)
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[byte_list_at; xts_unread] THEN
    ARM_SIM_TAC AES_XTS_DECRYPT_EXEC (1--1);

    (* Subgoal 5: after the loop, decrypt the block it assembled, the
       ciphertext tail followed by the end of PP, and store it over the
       last full block *)
    ASM_REWRITE_TAC[byte_list_at; cipher_stealing_inv; SUB_LIST_CLAUSES; APPEND;
                    SUB_0; ADD_0; WORD_VAL; SUB_LIST_IDEMPOTENT_P] THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--32) THEN
    ABBREV_TAC `combinedPP = bytes_to_int128
                  (APPEND (SUB_LIST (curr_len + 16,val (tail_len:int64)) (ct:byte list))
                  (SUB_LIST (val tail_len,0x10 - val tail_len)
                  (int128_to_bytes (PP:int128))))` THEN
    XTSDEC_ROUND_TAC `Q26:(armstate,int128)component`
      `aes256_xts_decrypt_round combinedPP (calculate_tweak curr_blocks iv key2) key1` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (33--33) THEN
    (* The frame check shows the store is inside the output buffer with
       SIMPLE_ARITH_TAC, which ignores facts about val terms *)
    ABBREV_TAC `vallen = val (len:int64)` THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[] THEN

    UNDISCH_THEN `curr_len + 16 + val (tail_len:int64) = vallen` (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `curr_len = 16 * curr_blocks` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`acc_len num_5blocks_adjusted num_blocks_adjusted = curr_len`;
        `acc_blocks num_5blocks_adjusted num_blocks_adjusted T = curr_blocks`] THEN
      REWRITE_TAC[acc_len; acc_blocks] THEN ARITH_TAC;
      ALL_TAC] THEN

    (* The output is the decryption of the first curr_len bytes, the block
       just stored, and the first tail_len bytes of PP, which the loop moved
       behind it *)
    MATCH_MP_TAC BREAK_DATA_INTO_PARTS_DECRYPT THEN
    ASM_SIMP_TAC[LENGTH_OF_AES256_XTS_DECRYPT; LE_REFL; AES256_XTS_DECRYPT_APPEND_TAIL;
                 aes256_xts_decrypt_tail; cipher_stealing; LET_DEF; LET_END_DEF;
                 CALCULATE_TWEAK_EXPAND; ARITH_RULE `curr_blocks * 16 = 16 * curr_blocks`;
                 ARITH_RULE `(curr_blocks + 1) * 16 = 16 * curr_blocks + 16`;
                 EL_APPEND; LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS] THEN
    (* The length and the prefix are done; left are the stored block and the tail *)
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SUB_LIST_APPEND_RIGHT_LEMMA; SUB_LIST_REFL; LENGTH_APPEND; LENGTH_SUB_LIST;
                   LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS; LENGTH_OF_INT128_TO_BYTES;
                   LE_ADD_LCANCEL; SUB_0; ARITH_RULE `MIN a b <= a`; EL_APPEND] THEN
      ASM_SIMP_TAC[BYTE_LIST_TO_NUM_THM; LENGTH_OF_INT128_TO_BYTES; LE_REFL;
                   READ_MEMORY_BYTES_BYTES128; SUB_LIST_OF_INT128_TO_BYTES;
                   NUM_OF_BYTELIST_OF_INT128_TO_BYTES];
      ASM_SIMP_TAC[APPEND_ASSOC; SUB_LIST_APPEND_RIGHT_LEMMA; LENGTH_APPEND;
                   LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS; LENGTH_OF_INT128_TO_BYTES;
                   SUB_LIST_IDEMPOTENT]]

  ]
);;

(* Proof: Less than 2 blocks *)
let AES_XTS_DECRYPT_LT_2BLOCK_CORRECT = time prove(
  `!ct_ptr pt_ptr ct key1_ptr key2_ptr iv_ptr iv len
    k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e
    k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e
    pc.
    nonoverlapping (word pc, LENGTH aes_xts_decrypt_mc) (pt_ptr, val len)
    /\ xts_compatible_buffers ct_ptr pt_ptr (val len)
    /\ nonoverlapping (key1_ptr, 244) (pt_ptr, val len)
    /\ val len >= 16 /\ val len < 0x20 /\ LENGTH ct = val len
    /\ [k00; k01; k02; k03; k04; k05; k06; k07; k08; k09; k0a; k0b; k0c; k0d; k0e] = key1
    /\ [k10; k11; k12; k13; k14; k15; k16; k17; k18; k19; k1a; k1b; k1c; k1d; k1e] = key2
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes_xts_decrypt_mc /\
         read PC s = word (pc + 0x1c) /\
         C_ARGUMENTS [ct_ptr; pt_ptr; len; key1_ptr; key2_ptr; iv_ptr] s /\
         byte_list_at ct ct_ptr len s /\
         read(memory :> bytes128 iv_ptr) s = iv /\
         set_key_schedule s key1_ptr k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e /\
         set_key_schedule s key2_ptr k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e)
    (\s. read PC s = word (pc + 0xb58) /\
         byte_list_at (aes256_xts_decrypt ct (val len) iv key1 key2) pt_ptr len s
         )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(pt_ptr, val len)])
    `,
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
    NONOVERLAPPING_CLAUSES; byte_list_at;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  SUBGOAL_THEN `word_add (word_and len (word 0xf))
    (word_and len (word 0xfffffffffffffff0)) = len:int64` ASSUME_TAC THENL
  [REWRITE_TAC[word_split_lemma]; ALL_TAC] THEN
  ABBREV_TAC `num_blocks:int64 = word_and len (word 0xfffffffffffffff0)` THEN
  ABBREV_TAC `tail_len:int64 = word_and len (word 0xf)` THEN
  ABBREV_TAC `num_blocks_adjusted = if val (tail_len:int64) = 0
        then num_blocks else word_sub (num_blocks:int64) (word 0x10)` THEN
  ABBREV_TAC `num_5blocks_adjusted = (word (val (num_blocks_adjusted:int64) DIV 0x50)):int64` THEN

  SUBGOAL_THEN `val (num_blocks:int64) = 16` ASSUME_TAC THENL
  [ EXPAND_TAC "num_blocks" THEN
    REWRITE_TAC[NUM_BLOCKS_TO_VAL] THEN
    IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val (len:int64) DIV 16 = 1` SUBST1_TAC THENL
    [ MATCH_MP_TAC(MESON[LE_ANTISYM] `m <= n /\ n <= m ==> m = n`) THEN
      CONJ_TAC THENL [ ASM_ARITH_TAC; ASM_ARITH_TAC];
      ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val (num_blocks_adjusted:int64) < 0x20` ASSUME_TAC THENL
  [ EXPAND_TAC "num_blocks_adjusted" THEN
    COND_CASES_TAC THENL[
      ASM_ARITH_TAC;
      UNDISCH_TAC `val (num_blocks:int64) = 0x10` THEN
      WORD_ARITH_TAC]
     ; ALL_TAC] THEN

  (* Prove property until start of cipher stealing. *)
  ENSURES_SEQUENCE_TAC `pc + 0xa0c`
  `\s.
    read X0 s = word_add ct_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
    read X1 s = word_add pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
    read X3 s = key1_ptr /\
    read X21 s = tail_len /\
    read Q6 s = calculate_tweak (acc_blocks num_5blocks_adjusted num_blocks_adjusted T) iv key2 /\
    read X19 s = word 0x87 /\
    read Q16 s = k00 /\ read Q17 s = k01 /\ read Q12 s = k02 /\ read Q13 s = k03 /\
    read Q14 s = k04 /\ read Q15 s = k05 /\ read Q4 s = k06 /\ read Q5 s = k07 /\
    read Q18 s = k08 /\ read Q19 s = k09 /\ read Q20 s = k0a /\ read Q21 s = k0b /\
    read Q22 s = k0c /\ read Q23 s = k0d /\ read Q7 s = k0e /\
    xts_unread ct ct_ptr (acc_len num_5blocks_adjusted num_blocks_adjusted) (val (len:int64)) s /\
    byte_list_at (aes256_xts_decrypt ct (acc_len num_5blocks_adjusted num_blocks_adjusted) iv key1 key2)
      pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) s` THEN
  CONJ_TAC THENL
  [
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X19; X20; X21; X22],,
      MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
      MAYCHANGE [memory :> bytes128 pt_ptr]` THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONJ_TAC THENL [
    REPEAT (GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM SEQ_ASSOC] THEN
            MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
    ABBREV_TAC `vallen = val (len:int64)` THEN
    SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN

    REWRITE_TAC[byte_list_at] THEN
    ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `ct:byte list` (fun src initial ->
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--2) THEN

    (* Discharge if condition *)
    SUBGOAL_THEN
      `ival (word_sub (len:int64) (word 0x10)) < &0x0
      <=> ~(ival (len:int64) - &0x10 = ival (word_sub (len:int64) (word 0x10)))` MP_TAC THENL
    [ MP_TAC (BITBLAST_RULE
        `val (len:int64)  >= 0x10 ==> val len < 0x20 ==>
        ival (word_sub len (word 0x10)) >= &0x0`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC (BITBLAST_RULE
        `val (len:int64)  >= 0x10 ==> val len < 0x20 ==>
         ival (len:int64) - &0x10 = ival (word_sub len (word 0x10))`) THEN
      ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN

    MP_TAC (SPECL [`ct_ptr:int64`; `len:int64`; `ct:byte list`; `s2:armstate`] READ_LT_2BLOCK) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN

    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (3--69) THEN
    (* Prove Q6 stores initial tweak *)
    FIRST_X_ASSUM(MP_TAC o SPEC `(calculate_tweak 0 iv key2)`
      o  MATCH_MP (MESON[] `read Q6 s = a ==> !a'. a = a' ==> read Q6 s = a'`)) THEN
    ANTS_TAC THENL
    [ REWRITE_TAC[CONJUNCT1 calculate_tweak] THEN
      EXPAND_TAC "key2" THEN
      REWRITE_TAC[XTS_INIT_TWEAK_AES256_ENCRYPT] THEN AESENC_TAC; DISCH_TAC] THEN

    (* Simulating until branch for num_blocks adjustment *)
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (70--89) THEN

    (* Case split on whether there is a tail *)
    FIRST_X_ASSUM MP_TAC THEN
    COND_CASES_TAC THENL
    [
      DISCH_TAC THEN

      SUBGOAL_THEN `val (tail_len:int64) = 0` SUBST_ALL_TAC THENL
      [ UNDISCH_TAC `val (word_and (tail_len:int64) (word 0xf)) = 0x0` THEN
        MP_TAC (SPECL [`len:int64`; `tail_len:int64`] TAIL_LEN_BOUND_THM) THEN
        ASM_SIMP_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `val (word_and (tail_len:int64) (word 15)) = val tail_len` SUBST1_TAC THENL
        [ REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `15 = 2 EXP 4 - 1`] THEN
          CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
          IMP_REWRITE_TAC[MOD_LT];
          ALL_TAC] THEN
        SIMP_TAC[]; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN

      SUBGOAL_THEN `val (num_blocks_adjusted:int64) = 16` ASSUME_TAC THENL
      [ EXPAND_TAC "num_blocks_adjusted" THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[]
        ; ALL_TAC ] THEN
      SUBGOAL_THEN `val (num_5blocks_adjusted:int64) = 0` ASSUME_TAC THENL
      [ EXPAND_TAC "num_5blocks_adjusted" THEN
        UNDISCH_TAC `val (num_blocks_adjusted:int64) = 16` THEN
        SIMP_TAC[] THEN DISCH_TAC THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[VAL_WORD_0]
        ; ALL_TAC ] THEN

      TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--126) THEN
      XTSDEC_TAC `Q0:(armstate,int128)component` `0` `0` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (127--136) THEN
      TWEAK_TAC `Q6:(armstate,int128)component` `1:num` `0:num` THEN

      XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
      [
        ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[acc_blocks] THEN CONV_TAC NUM_REDUCE_CONV;

        ASM_REWRITE_TAC[acc_len] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        MP_TAC (SPECL [`16:num`; `pt_ptr:int64`; `(aes256_xts_decrypt ct 16 iv key1 key2):byte list`; `s136:armstate`] BYTE_LIST_TO_NUM_THM) THEN
        ANTS_TAC THENL[
          MP_TAC (SPECL [`1`; `ct:byte list`; `iv:int128`;
            `key1:int128 list`; `key2:int128 list`] LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
          ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
        ASM_REWRITE_TAC[] THEN
        IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_1BLOCK]
      ]
    ; ALL_TAC] THEN

    (* There is a tail *)
    DISCH_TAC THEN
    (* Prove ~ tail_len = 0 *)
    SUBGOAL_THEN `~(val (tail_len:int64) = 0)` ASSUME_TAC THENL
    [ UNDISCH_TAC `~(val (word_and (tail_len:int64) (word 0xf)) = 0x0)` THEN
      MP_TAC (SPECL [`len:int64`; `tail_len:int64`] TAIL_LEN_BOUND_THM) THEN
      ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(ARITH_RULE `0xf = 2 EXP 4 - 1`) THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
      NUM_REDUCE_TAC THEN IMP_REWRITE_TAC[MOD_LT]
    ; ALL_TAC] THEN
    (* Prove num_blocks_adjusted = word_sub num_blocks (word 0x10) *)
    SUBGOAL_THEN `word_sub num_blocks (word 0x10) = num_blocks_adjusted:int64` ASSUME_TAC THENL
    [ UNDISCH_TAC `(if val (tail_len:int64) = 0x0
        then (num_blocks:int64)
        else word_sub num_blocks (word 0x10)) = num_blocks_adjusted` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `val (num_blocks_adjusted:int64) = 0` ASSUME_TAC THENL
    [ EXPAND_TAC "num_blocks_adjusted" THEN
      UNDISCH_TAC `val (num_blocks:int64) = 16` THEN
      WORD_ARITH_TAC
    ; ALL_TAC ] THEN
    SUBGOAL_THEN `val (num_5blocks_adjusted:int64) = 0` ASSUME_TAC THENL
    [ EXPAND_TAC "num_5blocks_adjusted" THEN
      REWRITE_TAC[ASSUME `val (num_blocks_adjusted:int64) = 0`] THEN
      WORD_ARITH_TAC
      ; ALL_TAC ] THEN

    TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--92) THEN
    (* Discharge if condition *)
    SUBGOAL_THEN
      `~(ival (word_sub (num_blocks_adjusted:int64) (word 0x10)) < &0x0 <=>
      ~(ival (num_blocks_adjusted:int64) - &0x10 =
        ival (word_sub (num_blocks_adjusted:int64) (word 0x10))))` MP_TAC THENL
    [ SUBGOAL_THEN `num_blocks_adjusted:int64 = (word 0)` SUBST1_TAC THENL
      [ UNDISCH_TAC `val (num_blocks_adjusted:int64) = 0` THEN
        WORD_ARITH_TAC; ALL_TAC] THEN
      WORD_ARITH_TAC
      ; ALL_TAC] THEN
    DISCH_TAC THEN
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN

    XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
    [
      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[WORD_ADD_0];
      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[WORD_ADD_0];
      ASM_REWRITE_TAC[acc_blocks] THEN CONV_TAC NUM_REDUCE_CONV;

      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      MESON_TAC[ARITH_RULE `~(i < 0)`]
    ]
  ); ALL_TAC] THEN

  (* Reuse the cipher stealing proof *)
  MP_TAC CIPHER_STEALING_CORRECT THEN
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
    NONOVERLAPPING_CLAUSES; byte_list_at;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `(word 16):int64` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `num_blocks:int64 = word 0x10` ASSUME_TAC THENL
  [ UNDISCH_TAC `val (num_blocks:int64) = 16` THEN
    WORD_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [
    ASM_ARITH_TAC;
    EXPAND_TAC "len" THEN AP_TERM_TAC THEN
    UNDISCH_TAC `val (num_blocks:int64) = 16` THEN
    WORD_ARITH_TAC;
    ASM_SIMP_TAC[];
    EXPAND_TAC "num_blocks_adjusted" THEN
    REWRITE_TAC[ASSUME `num_blocks:int64 = word 16`]
  ]
);;


(* Proof: less than 3 blocks *)
let AES_XTS_DECRYPT_LT_3BLOCK_CORRECT = time prove(
  `!ct_ptr pt_ptr ct key1_ptr key2_ptr iv_ptr iv len
    k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e
    k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e
    pc.
    nonoverlapping (word pc, LENGTH aes_xts_decrypt_mc) (pt_ptr, val len)
    /\ xts_compatible_buffers ct_ptr pt_ptr (val len)
    /\ nonoverlapping (key1_ptr, 244) (pt_ptr, val len)
    /\ ~(val len < 0x20) /\ val len < 0x30 /\ LENGTH ct = val len
    /\ [k00; k01; k02; k03; k04; k05; k06; k07; k08; k09; k0a; k0b; k0c; k0d; k0e] = key1
    /\ [k10; k11; k12; k13; k14; k15; k16; k17; k18; k19; k1a; k1b; k1c; k1d; k1e] = key2
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes_xts_decrypt_mc /\
         read PC s = word (pc + 0x1c) /\
         C_ARGUMENTS [ct_ptr; pt_ptr; len; key1_ptr; key2_ptr; iv_ptr] s /\
         byte_list_at ct ct_ptr len s /\
         read(memory :> bytes128 iv_ptr) s = iv /\
         set_key_schedule s key1_ptr k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e /\
         set_key_schedule s key2_ptr k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e)
    (\s. read PC s = word (pc + 0xb58) /\
         byte_list_at (aes256_xts_decrypt ct (val len) iv key1 key2) pt_ptr len s
         )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(pt_ptr, val len)])
    `,
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
    NONOVERLAPPING_CLAUSES; byte_list_at;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  SUBGOAL_THEN `word_add (word_and len (word 0xf))
    (word_and len (word 0xfffffffffffffff0)) = len:int64` ASSUME_TAC THENL
  [REWRITE_TAC[word_split_lemma]; ALL_TAC] THEN
  ABBREV_TAC `num_blocks:int64 = word_and len (word 0xfffffffffffffff0)` THEN
  ABBREV_TAC `tail_len:int64 = word_and len (word 0xf)` THEN
  ABBREV_TAC `num_blocks_adjusted = if val (tail_len:int64) = 0
        then num_blocks else word_sub (num_blocks:int64) (word 0x10)` THEN
  ABBREV_TAC `num_5blocks_adjusted = (word (val (num_blocks_adjusted:int64) DIV 0x50)):int64` THEN

  SUBGOAL_THEN `val (num_blocks:int64) = 32` ASSUME_TAC THENL
  [ EXPAND_TAC "num_blocks" THEN
    REWRITE_TAC[NUM_BLOCKS_TO_VAL] THEN
    IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val (len:int64) DIV 16 = 2` SUBST1_TAC THENL
    [ MATCH_MP_TAC(MESON[LE_ANTISYM] `m <= n /\ n <= m ==> m = n`) THEN
      CONJ_TAC THENL [ ASM_ARITH_TAC; ASM_ARITH_TAC];
      ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val (num_blocks_adjusted:int64) < 0x30` ASSUME_TAC THENL
  [ EXPAND_TAC "num_blocks_adjusted" THEN
    COND_CASES_TAC THENL[
      ASM_ARITH_TAC;
      UNDISCH_TAC `val (num_blocks:int64) = 0x20` THEN
      WORD_ARITH_TAC]
     ; ALL_TAC] THEN

  ENSURES_SEQUENCE_TAC `pc + 0xa0c`
  `\s.
    read X0 s = word_add ct_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
    read X1 s = word_add pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
    read X3 s = key1_ptr /\
    read X21 s = tail_len /\
    read Q6 s = calculate_tweak (acc_blocks num_5blocks_adjusted num_blocks_adjusted T) iv key2 /\
    read X19 s = word 0x87 /\
    read Q16 s = k00 /\ read Q17 s = k01 /\ read Q12 s = k02 /\ read Q13 s = k03 /\
    read Q14 s = k04 /\ read Q15 s = k05 /\ read Q4 s = k06 /\ read Q5 s = k07 /\
    read Q18 s = k08 /\ read Q19 s = k09 /\ read Q20 s = k0a /\ read Q21 s = k0b /\
    read Q22 s = k0c /\ read Q23 s = k0d /\ read Q7 s = k0e /\
    xts_unread ct ct_ptr (acc_len num_5blocks_adjusted num_blocks_adjusted) (val (len:int64)) s /\
    byte_list_at (aes256_xts_decrypt ct (acc_len num_5blocks_adjusted num_blocks_adjusted) iv key1 key2)
      pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) s` THEN
  CONJ_TAC THENL
  [
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X19; X20; X21; X22],,
      MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
      MAYCHANGE [memory :> bytes128 pt_ptr; memory :> bytes128 (word_add pt_ptr (word 16))]` THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONJ_TAC THENL [
    REPEAT (GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM SEQ_ASSOC] THEN
            MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
    ABBREV_TAC `vallen = val (len:int64)` THEN
    SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN

    REWRITE_TAC[byte_list_at] THEN
    ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `ct:byte list` (fun src initial ->
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--2) THEN

    (* Discharge if condition *)
    SUBGOAL_THEN
      `ival (word_sub (len:int64) (word 0x10)) < &0x0
      <=> ~(ival (len:int64) - &0x10 = ival (word_sub (len:int64) (word 0x10)))` MP_TAC THENL
    [ MP_TAC (BITBLAST_RULE
        `~(val (len:int64) < 0x20) ==> val len < 0x30 ==>
        ival (word_sub len (word 0x10)) >= &0x0`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC (BITBLAST_RULE
        `~(val (len:int64) < 0x20) ==> val len < 0x30 ==>
         ival (len:int64) - &0x10 = ival (word_sub len (word 0x10))`) THEN
      ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN

    MP_TAC (SPECL [`ct_ptr:int64`; `len:int64`; `ct:byte list`; `s2:armstate`] READ_LT_3BLOCK) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN

    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (3--69) THEN
    (* Prove Q6 stores initial tweak *)
    FIRST_X_ASSUM(MP_TAC o SPEC `(calculate_tweak 0 iv key2)`
      o  MATCH_MP (MESON[] `read Q6 s = a ==> !a'. a = a' ==> read Q6 s = a'`)) THEN
    ANTS_TAC THENL
    [ REWRITE_TAC[CONJUNCT1 calculate_tweak] THEN
      EXPAND_TAC "key2" THEN
      REWRITE_TAC[XTS_INIT_TWEAK_AES256_ENCRYPT] THEN AESENC_TAC; DISCH_TAC] THEN

    (* Simulating until branch for num_blocks adjustment *)
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (70--89) THEN

    (* Case split on whether there is a tail *)
    FIRST_X_ASSUM MP_TAC THEN
    COND_CASES_TAC THENL
    [
      DISCH_TAC THEN

      SUBGOAL_THEN `val (tail_len:int64) = 0` SUBST_ALL_TAC THENL
      [ UNDISCH_TAC `val (word_and (tail_len:int64) (word 0xf)) = 0x0` THEN
        MP_TAC (SPECL [`len:int64`; `tail_len:int64`] TAIL_LEN_BOUND_THM) THEN
        ASM_SIMP_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `val (word_and (tail_len:int64) (word 15)) = val tail_len` SUBST1_TAC THENL
        [ REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `15 = 2 EXP 4 - 1`] THEN
          CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
          IMP_REWRITE_TAC[MOD_LT];
          ALL_TAC] THEN
        SIMP_TAC[]; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN

      SUBGOAL_THEN `val (num_blocks_adjusted:int64) = 0x20` ASSUME_TAC THENL
      [ EXPAND_TAC "num_blocks_adjusted" THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[]
        ; ALL_TAC ] THEN
      SUBGOAL_THEN `val (num_5blocks_adjusted:int64) = 0` ASSUME_TAC THENL
      [ EXPAND_TAC "num_5blocks_adjusted" THEN
        UNDISCH_TAC `val (num_blocks_adjusted:int64) = 0x20` THEN
        SIMP_TAC[] THEN DISCH_TAC THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[VAL_WORD_0]
        ; ALL_TAC ] THEN

      TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--158) THEN
      XTSDEC_TAC `Q0:(armstate,int128)component` `0` `0` THEN
      XTSDEC_TAC `Q1:(armstate,int128)component` `0x10` `0x1` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (159--168) THEN
      TWEAK_TAC `Q6:(armstate,int128)component` `2:num` `1:num` THEN

      XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
      [
        ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[acc_blocks] THEN CONV_TAC NUM_REDUCE_CONV;

        ASM_REWRITE_TAC[acc_len] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        MP_TAC (SPECL [`0x20:num`; `pt_ptr:int64`; `(aes256_xts_decrypt ct 0x20 iv key1 key2):byte list`;
          `s168:armstate`] BYTE_LIST_TO_NUM_THM) THEN
        ANTS_TAC THENL[
          MP_TAC (SPECL [`2`; `ct:byte list`; `iv:int128`;
            `key1:int128 list`; `key2:int128 list`] LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
          ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
        IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_2BLOCKS]
      ]; ALL_TAC] THEN

    (* There is a tail *)
    DISCH_TAC THEN
    (* Prove ~ tail_len = 0 *)
    SUBGOAL_THEN `~(val (tail_len:int64) = 0)` ASSUME_TAC THENL
    [ UNDISCH_TAC `~(val (word_and (tail_len:int64) (word 0xf)) = 0x0)` THEN
      MP_TAC (SPECL [`len:int64`; `tail_len:int64`] TAIL_LEN_BOUND_THM) THEN
      ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(ARITH_RULE `0xf = 2 EXP 4 - 1`) THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
      NUM_REDUCE_TAC THEN IMP_REWRITE_TAC[MOD_LT]
    ; ALL_TAC] THEN
    (* Prove num_blocks_adjusted = word_sub num_blocks (word 0x10) *)
    SUBGOAL_THEN `word_sub num_blocks (word 0x10) = num_blocks_adjusted:int64` ASSUME_TAC THENL
    [ UNDISCH_TAC `(if val (tail_len:int64) = 0x0
        then (num_blocks:int64)
        else word_sub num_blocks (word 0x10)) = num_blocks_adjusted` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `val (num_blocks_adjusted:int64) = 0x10` ASSUME_TAC THENL
    [ EXPAND_TAC "num_blocks_adjusted" THEN
      UNDISCH_TAC `val (num_blocks:int64) = 0x20` THEN
      WORD_ARITH_TAC
    ; ALL_TAC ] THEN
    SUBGOAL_THEN `val (num_5blocks_adjusted:int64) = 0` ASSUME_TAC THENL
    [ EXPAND_TAC "num_5blocks_adjusted" THEN
      REWRITE_TAC[ASSUME `val (num_blocks_adjusted:int64) = 0x10`] THEN
      WORD_ARITH_TAC
      ; ALL_TAC ] THEN

    TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--92) THEN
    (* Discharge if condition *)
    SUBGOAL_THEN
      `ival (word_sub (num_blocks_adjusted:int64) (word 0x10)) < &0x0 <=>
      ~(ival (num_blocks_adjusted:int64) - &0x10 =
        ival (word_sub (num_blocks_adjusted:int64) (word 0x10)))` MP_TAC THENL
    [ SUBGOAL_THEN `num_blocks_adjusted:int64 = (word 0x10)` SUBST1_TAC THENL
      [ UNDISCH_TAC `val (num_blocks_adjusted:int64) = 0x10` THEN
        WORD_ARITH_TAC; ALL_TAC] THEN
      WORD_ARITH_TAC
      ; ALL_TAC] THEN
    DISCH_TAC THEN
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN

    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (93--129) THEN
    XTSDEC_TAC `Q0:(armstate,int128)component` `0` `0` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (130--139) THEN
    TWEAK_TAC `Q6:(armstate,int128)component` `1:num` `0:num` THEN

    XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
    [
      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[WORD_ADD_0];
      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[WORD_ADD_0];
      ASM_REWRITE_TAC[acc_blocks] THEN CONV_TAC NUM_REDUCE_CONV;

      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC (SPECL [`16:num`; `pt_ptr:int64`; `(aes256_xts_decrypt ct 16 iv key1 key2):byte list`;
        `s139:armstate`] BYTE_LIST_TO_NUM_THM) THEN
      ANTS_TAC THENL[
        MP_TAC (SPECL [`1`; `ct:byte list`; `iv:int128`;
          `key1:int128 list`; `key2:int128 list`] LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
        ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
      IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_1BLOCK]
    ]
  ); ALL_TAC] THEN

  (* Reuse the cipher stealing proof *)
  MP_TAC CIPHER_STEALING_CORRECT THEN
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
    NONOVERLAPPING_CLAUSES; byte_list_at;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `(word 0x20):int64` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `num_blocks:int64 = word 0x20` ASSUME_TAC THENL
  [ UNDISCH_TAC `val (num_blocks:int64) = 0x20` THEN
    WORD_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    EXPAND_TAC "len" THEN AP_TERM_TAC THEN
    UNDISCH_TAC `val (num_blocks:int64) = 0x20` THEN
    WORD_ARITH_TAC;
    ASM_SIMP_TAC[];
    EXPAND_TAC "num_blocks_adjusted" THEN
    REWRITE_TAC[ASSUME `num_blocks:int64 = word 0x20`]
  ]
);;


(* Proof: less than 4 blocks *)
let AES_XTS_DECRYPT_LT_4BLOCK_CORRECT = time prove(
  `!ct_ptr pt_ptr ct key1_ptr key2_ptr iv_ptr iv len
    k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e
    k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e
    pc.
    nonoverlapping (word pc, LENGTH aes_xts_decrypt_mc) (pt_ptr, val len)
    /\ xts_compatible_buffers ct_ptr pt_ptr (val len)
    /\ nonoverlapping (key1_ptr, 244) (pt_ptr, val len)
    /\ ~(val len < 0x30) /\ val len < 0x40 /\ LENGTH ct = val len
    /\ [k00; k01; k02; k03; k04; k05; k06; k07; k08; k09; k0a; k0b; k0c; k0d; k0e] = key1
    /\ [k10; k11; k12; k13; k14; k15; k16; k17; k18; k19; k1a; k1b; k1c; k1d; k1e] = key2
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes_xts_decrypt_mc /\
         read PC s = word (pc + 0x1c) /\
         C_ARGUMENTS [ct_ptr; pt_ptr; len; key1_ptr; key2_ptr; iv_ptr] s /\
         byte_list_at ct ct_ptr len s /\
         read(memory :> bytes128 iv_ptr) s = iv /\
         set_key_schedule s key1_ptr k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e /\
         set_key_schedule s key2_ptr k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e)
    (\s. read PC s = word (pc + 0xb58) /\
         byte_list_at (aes256_xts_decrypt ct (val len) iv key1 key2) pt_ptr len s
         )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(pt_ptr, val len)])
    `,
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
    NONOVERLAPPING_CLAUSES; byte_list_at;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  SUBGOAL_THEN `word_add (word_and len (word 0xf))
    (word_and len (word 0xfffffffffffffff0)) = len:int64` ASSUME_TAC THENL
  [REWRITE_TAC[word_split_lemma]; ALL_TAC] THEN
  ABBREV_TAC `num_blocks:int64 = word_and len (word 0xfffffffffffffff0)` THEN
  ABBREV_TAC `tail_len:int64 = word_and len (word 0xf)` THEN
  ABBREV_TAC `num_blocks_adjusted = if val (tail_len:int64) = 0
        then num_blocks else word_sub (num_blocks:int64) (word 0x10)` THEN
  ABBREV_TAC `num_5blocks_adjusted = (word (val (num_blocks_adjusted:int64) DIV 0x50)):int64` THEN

  SUBGOAL_THEN `val (num_blocks:int64) = 0x30` ASSUME_TAC THENL
  [ EXPAND_TAC "num_blocks" THEN
    REWRITE_TAC[NUM_BLOCKS_TO_VAL] THEN
    IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val (len:int64) DIV 16 = 3` SUBST1_TAC THENL
    [ MATCH_MP_TAC(MESON[LE_ANTISYM] `m <= n /\ n <= m ==> m = n`) THEN
      CONJ_TAC THENL [ ASM_ARITH_TAC; ASM_ARITH_TAC];
      ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val (num_blocks_adjusted:int64) < 0x40` ASSUME_TAC THENL
  [ EXPAND_TAC "num_blocks_adjusted" THEN
    COND_CASES_TAC THENL[
      ASM_ARITH_TAC;
      UNDISCH_TAC `val (num_blocks:int64) = 0x30` THEN
      WORD_ARITH_TAC]
     ; ALL_TAC] THEN

  ENSURES_SEQUENCE_TAC `pc + 0xa0c`
  `\s.
    read X0 s = word_add ct_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
    read X1 s = word_add pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
    read X3 s = key1_ptr /\
    read X21 s = tail_len /\
    read Q6 s = calculate_tweak (acc_blocks num_5blocks_adjusted num_blocks_adjusted T) iv key2 /\
    read X19 s = word 0x87 /\
    read Q16 s = k00 /\ read Q17 s = k01 /\ read Q12 s = k02 /\ read Q13 s = k03 /\
    read Q14 s = k04 /\ read Q15 s = k05 /\ read Q4 s = k06 /\ read Q5 s = k07 /\
    read Q18 s = k08 /\ read Q19 s = k09 /\ read Q20 s = k0a /\ read Q21 s = k0b /\
    read Q22 s = k0c /\ read Q23 s = k0d /\ read Q7 s = k0e /\
    xts_unread ct ct_ptr (acc_len num_5blocks_adjusted num_blocks_adjusted) (val (len:int64)) s /\
    byte_list_at (aes256_xts_decrypt ct (acc_len num_5blocks_adjusted num_blocks_adjusted) iv key1 key2)
      pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) s` THEN
  CONJ_TAC THENL
  [
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X19; X20; X21; X22],,
      MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
      MAYCHANGE [ memory :> bytes128 pt_ptr;
                  memory :> bytes128 (word_add pt_ptr (word 16));
                  memory :> bytes128 (word_add pt_ptr (word 32))]` THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONJ_TAC THENL [
    REPEAT (GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM SEQ_ASSOC] THEN
            MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
    ABBREV_TAC `vallen = val (len:int64)` THEN
    SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN

    REWRITE_TAC[byte_list_at] THEN
    ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `ct:byte list` (fun src initial ->
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--2) THEN

    (* Discharge if condition *)
    SUBGOAL_THEN
      `ival (word_sub (len:int64) (word 0x10)) < &0x0
      <=> ~(ival (len:int64) - &0x10 = ival (word_sub (len:int64) (word 0x10)))` MP_TAC THENL
    [ MP_TAC (BITBLAST_RULE
        `~(val (len:int64) < 0x30) ==> val len < 0x40 ==>
        ival (word_sub len (word 0x10)) >= &0x0`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC (BITBLAST_RULE
        `~(val (len:int64) < 0x30) ==> val len < 0x40 ==>
         ival (len:int64) - &0x10 = ival (word_sub len (word 0x10))`) THEN
      ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN

    MP_TAC (SPECL [`ct_ptr:int64`; `len:int64`; `ct:byte list`; `s2:armstate`] READ_LT_4BLOCK) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN

    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (3--69) THEN
    (* Prove Q6 stores initial tweak *)
    FIRST_X_ASSUM(MP_TAC o SPEC `(calculate_tweak 0 iv key2)`
      o  MATCH_MP (MESON[] `read Q6 s = a ==> !a'. a = a' ==> read Q6 s = a'`)) THEN
    ANTS_TAC THENL
    [ REWRITE_TAC[CONJUNCT1 calculate_tweak] THEN
      EXPAND_TAC "key2" THEN
      REWRITE_TAC[XTS_INIT_TWEAK_AES256_ENCRYPT] THEN AESENC_TAC; DISCH_TAC] THEN

    (* Simulating until branch for num_blocks adjustment *)
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (70--89) THEN

    (* Case split on whether there is a tail *)
    FIRST_X_ASSUM MP_TAC THEN
    COND_CASES_TAC THENL
    [
      DISCH_TAC THEN

      SUBGOAL_THEN `val (tail_len:int64) = 0` SUBST_ALL_TAC THENL
      [ UNDISCH_TAC `val (word_and (tail_len:int64) (word 0xf)) = 0x0` THEN
        MP_TAC (SPECL [`len:int64`; `tail_len:int64`] TAIL_LEN_BOUND_THM) THEN
        ASM_SIMP_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `val (word_and (tail_len:int64) (word 15)) = val tail_len` SUBST1_TAC THENL
        [ REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `15 = 2 EXP 4 - 1`] THEN
          CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
          IMP_REWRITE_TAC[MOD_LT];
          ALL_TAC] THEN
        SIMP_TAC[]; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN

      SUBGOAL_THEN `val (num_blocks_adjusted:int64) = 0x30` ASSUME_TAC THENL
      [ EXPAND_TAC "num_blocks_adjusted" THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[]
        ; ALL_TAC ] THEN
      SUBGOAL_THEN `val (num_5blocks_adjusted:int64) = 0` ASSUME_TAC THENL
      [ EXPAND_TAC "num_5blocks_adjusted" THEN
        UNDISCH_TAC `val (num_blocks_adjusted:int64) = 0x30` THEN
        SIMP_TAC[] THEN DISCH_TAC THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[VAL_WORD_0]
        ; ALL_TAC ] THEN

      TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--105) THEN
      TWEAK_TAC `Q9:(armstate,int128)component` `2:num` `1:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (106--197) THEN
      XTSDEC_TAC `Q0:(armstate,int128)component` `0` `0` THEN
      XTSDEC_TAC `Q1:(armstate,int128)component` `0x10` `1` THEN
      XTSDEC_TAC `Q24:(armstate,int128)component` `0x20` `2` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (198--208) THEN
      TWEAK_TAC `Q6:(armstate,int128)component` `3:num` `2:num` THEN

      XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
      [
        ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[acc_blocks] THEN CONV_TAC NUM_REDUCE_CONV;

        ASM_REWRITE_TAC[acc_len] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        MP_TAC (SPECL [`0x30:num`; `pt_ptr:int64`; `(aes256_xts_decrypt ct 0x30 iv key1 key2):byte list`;
          `s208:armstate`] BYTE_LIST_TO_NUM_THM) THEN
        ANTS_TAC THENL[
          MP_TAC (SPECL [`3`; `ct:byte list`; `iv:int128`; `key1:int128 list`;
            `key2:int128 list`] LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
          ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
        IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_3BLOCKS]
      ]; ALL_TAC
    ] THEN

    (* There is a tail *)
    DISCH_TAC THEN
    (* Prove ~ tail_len = 0 *)
    SUBGOAL_THEN `~(val (tail_len:int64) = 0)` ASSUME_TAC THENL
    [ UNDISCH_TAC `~(val (word_and (tail_len:int64) (word 0xf)) = 0x0)` THEN
      MP_TAC (SPECL [`len:int64`; `tail_len:int64`] TAIL_LEN_BOUND_THM) THEN
      ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(ARITH_RULE `0xf = 2 EXP 4 - 1`) THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
      NUM_REDUCE_TAC THEN IMP_REWRITE_TAC[MOD_LT]
    ; ALL_TAC] THEN
    (* Prove num_blocks_adjusted = word_sub num_blocks (word 0x10) *)
    SUBGOAL_THEN `word_sub num_blocks (word 0x10) = num_blocks_adjusted:int64` ASSUME_TAC THENL
    [ UNDISCH_TAC `(if val (tail_len:int64) = 0x0
        then (num_blocks:int64)
        else word_sub num_blocks (word 0x10)) = num_blocks_adjusted` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `val (num_blocks_adjusted:int64) = 0x20` ASSUME_TAC THENL
    [ EXPAND_TAC "num_blocks_adjusted" THEN
      UNDISCH_TAC `val (num_blocks:int64) = 0x30` THEN
      WORD_ARITH_TAC
    ; ALL_TAC ] THEN
    SUBGOAL_THEN `val (num_5blocks_adjusted:int64) = 0` ASSUME_TAC THENL
    [ EXPAND_TAC "num_5blocks_adjusted" THEN
      REWRITE_TAC[ASSUME `val (num_blocks_adjusted:int64) = 0x20`] THEN
      WORD_ARITH_TAC
      ; ALL_TAC ] THEN

    TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--92) THEN
    (* Discharge if condition *)
    SUBGOAL_THEN
      `ival (word_sub (num_blocks_adjusted:int64) (word 0x10)) < &0x0 <=>
      ~(ival (num_blocks_adjusted:int64) - &0x10 =
        ival (word_sub (num_blocks_adjusted:int64) (word 0x10)))` MP_TAC THENL
    [ SUBGOAL_THEN `num_blocks_adjusted:int64 = (word 0x20)` SUBST1_TAC THENL
      [ UNDISCH_TAC `val (num_blocks_adjusted:int64) = 0x20` THEN
        WORD_ARITH_TAC; ALL_TAC] THEN
      WORD_ARITH_TAC
      ; ALL_TAC] THEN
    DISCH_TAC THEN
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN

    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (93--161) THEN
    XTSDEC_TAC `Q0:(armstate,int128)component` `0` `0` THEN
    XTSDEC_TAC `Q1:(armstate,int128)component` `0x10` `1` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (162--171) THEN
    TWEAK_TAC `Q6:(armstate,int128)component` `2:num` `1:num` THEN

    XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
    [
      ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[acc_blocks] THEN CONV_TAC NUM_REDUCE_CONV;

      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC (SPECL [`0x20:num`; `pt_ptr:int64`; `(aes256_xts_decrypt ct 0x20 iv key1 key2):byte list`;
        `s171:armstate`] BYTE_LIST_TO_NUM_THM) THEN
      ANTS_TAC THENL[
        MP_TAC (SPECL [`2`; `ct:byte list`; `iv:int128`;
          `key1:int128 list`; `key2:int128 list`] LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
        ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
      IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_2BLOCKS]
    ]); ALL_TAC] THEN

  (* Reuse the cipher stealing proof *)
  MP_TAC CIPHER_STEALING_CORRECT THEN
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
    NONOVERLAPPING_CLAUSES; byte_list_at;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `(word 0x30):int64` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `num_blocks:int64 = word 0x30` ASSUME_TAC THENL
  [ UNDISCH_TAC `val (num_blocks:int64) = 0x30` THEN
    WORD_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    EXPAND_TAC "len" THEN AP_TERM_TAC THEN
    UNDISCH_TAC `val (num_blocks:int64) = 0x30` THEN
    WORD_ARITH_TAC;
    ASM_SIMP_TAC[];
    EXPAND_TAC "num_blocks_adjusted" THEN
    REWRITE_TAC[ASSUME `num_blocks:int64 = word 0x30`]
  ]
);;


(* Proof: less than 5 blocks *)
let AES_XTS_DECRYPT_LT_5BLOCK_CORRECT = time prove(
  `!ct_ptr pt_ptr ct key1_ptr key2_ptr iv_ptr iv len
    k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e
    k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e
    pc.
    nonoverlapping (word pc, LENGTH aes_xts_decrypt_mc) (pt_ptr, val len)
    /\ xts_compatible_buffers ct_ptr pt_ptr (val len)
    /\ nonoverlapping (key1_ptr, 244) (pt_ptr, val len)
    /\ ~(val len < 0x40) /\ val len < 0x50 /\ LENGTH ct = val len
    /\ [k00; k01; k02; k03; k04; k05; k06; k07; k08; k09; k0a; k0b; k0c; k0d; k0e] = key1
    /\ [k10; k11; k12; k13; k14; k15; k16; k17; k18; k19; k1a; k1b; k1c; k1d; k1e] = key2
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes_xts_decrypt_mc /\
         read PC s = word (pc + 0x1c) /\
         C_ARGUMENTS [ct_ptr; pt_ptr; len; key1_ptr; key2_ptr; iv_ptr] s /\
         byte_list_at ct ct_ptr len s /\
         read(memory :> bytes128 iv_ptr) s = iv /\
         set_key_schedule s key1_ptr k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e /\
         set_key_schedule s key2_ptr k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e)
    (\s. read PC s = word (pc + 0xb58) /\
         byte_list_at (aes256_xts_decrypt ct (val len) iv key1 key2) pt_ptr len s
         )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(pt_ptr, val len)])
    `,
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
    NONOVERLAPPING_CLAUSES; byte_list_at;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  SUBGOAL_THEN `word_add (word_and len (word 0xf))
    (word_and len (word 0xfffffffffffffff0)) = len:int64` ASSUME_TAC THENL
  [REWRITE_TAC[word_split_lemma]; ALL_TAC] THEN
  ABBREV_TAC `num_blocks:int64 = word_and len (word 0xfffffffffffffff0)` THEN
  ABBREV_TAC `tail_len:int64 = word_and len (word 0xf)` THEN
  ABBREV_TAC `num_blocks_adjusted = if val (tail_len:int64) = 0
        then num_blocks else word_sub (num_blocks:int64) (word 0x10)` THEN
  ABBREV_TAC `num_5blocks_adjusted = (word (val (num_blocks_adjusted:int64) DIV 0x50)):int64` THEN

  SUBGOAL_THEN `val (num_blocks:int64) = 0x40` ASSUME_TAC THENL
  [ EXPAND_TAC "num_blocks" THEN
    REWRITE_TAC[NUM_BLOCKS_TO_VAL] THEN
    IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val (len:int64) DIV 16 = 4` SUBST1_TAC THENL
    [ MATCH_MP_TAC(MESON[LE_ANTISYM] `m <= n /\ n <= m ==> m = n`) THEN
      CONJ_TAC THENL [ ASM_ARITH_TAC; ASM_ARITH_TAC];
      ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val (num_blocks_adjusted:int64) < 0x50` ASSUME_TAC THENL
  [ EXPAND_TAC "num_blocks_adjusted" THEN
    COND_CASES_TAC THENL[
      ASM_ARITH_TAC;
      UNDISCH_TAC `val (num_blocks:int64) = 0x40` THEN
      WORD_ARITH_TAC]
     ; ALL_TAC] THEN

  ENSURES_SEQUENCE_TAC `pc + 0xa0c`
  `\s.
    read X0 s = word_add ct_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
    read X1 s = word_add pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
    read X3 s = key1_ptr /\
    read X21 s = tail_len /\
    read Q6 s = calculate_tweak (acc_blocks num_5blocks_adjusted num_blocks_adjusted T) iv key2 /\
    read X19 s = word 0x87 /\
    read Q16 s = k00 /\ read Q17 s = k01 /\ read Q12 s = k02 /\ read Q13 s = k03 /\
    read Q14 s = k04 /\ read Q15 s = k05 /\ read Q4 s = k06 /\ read Q5 s = k07 /\
    read Q18 s = k08 /\ read Q19 s = k09 /\ read Q20 s = k0a /\ read Q21 s = k0b /\
    read Q22 s = k0c /\ read Q23 s = k0d /\ read Q7 s = k0e /\
    xts_unread ct ct_ptr (acc_len num_5blocks_adjusted num_blocks_adjusted) (val (len:int64)) s /\
    byte_list_at (aes256_xts_decrypt ct (acc_len num_5blocks_adjusted num_blocks_adjusted) iv key1 key2)
      pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) s` THEN
  CONJ_TAC THENL
  [
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X19; X20; X21; X22],,
      MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
      MAYCHANGE [ memory :> bytes128 pt_ptr;
                  memory :> bytes128 (word_add pt_ptr (word 16));
                  memory :> bytes128 (word_add pt_ptr (word 32));
                  memory :> bytes128 (word_add pt_ptr (word 48))]` THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONJ_TAC THENL [
    REPEAT (GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM SEQ_ASSOC] THEN
            MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
    ABBREV_TAC `vallen = val (len:int64)` THEN
    SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN

    REWRITE_TAC[byte_list_at] THEN
    ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `ct:byte list` (fun src initial ->
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--2) THEN

    (* Discharge if condition *)
    SUBGOAL_THEN
      `ival (word_sub (len:int64) (word 0x10)) < &0x0
      <=> ~(ival (len:int64) - &0x10 = ival (word_sub (len:int64) (word 0x10)))` MP_TAC THENL
    [ MP_TAC (BITBLAST_RULE
        `~(val (len:int64) < 0x40) ==> val len < 0x50 ==>
        ival (word_sub len (word 0x10)) >= &0x0`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC (BITBLAST_RULE
        `~(val (len:int64) < 0x40) ==> val len < 0x50 ==>
         ival (len:int64) - &0x10 = ival (word_sub len (word 0x10))`) THEN
      ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN

    MP_TAC (SPECL [`ct_ptr:int64`; `len:int64`; `ct:byte list`; `s2:armstate`] READ_LT_5BLOCK) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN

    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (3--69) THEN
    (* Prove Q6 stores initial tweak *)
    FIRST_X_ASSUM(MP_TAC o SPEC `(calculate_tweak 0 iv key2)`
      o  MATCH_MP (MESON[] `read Q6 s = a ==> !a'. a = a' ==> read Q6 s = a'`)) THEN
    ANTS_TAC THENL
    [ REWRITE_TAC[CONJUNCT1 calculate_tweak] THEN
      EXPAND_TAC "key2" THEN
      REWRITE_TAC[XTS_INIT_TWEAK_AES256_ENCRYPT] THEN AESENC_TAC; DISCH_TAC] THEN

    (* Simulating until branch for num_blocks adjustment *)
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (70--89) THEN

    (* Case split on whether there is a tail *)
    FIRST_X_ASSUM MP_TAC THEN
    COND_CASES_TAC THENL
    [
      DISCH_TAC THEN

      SUBGOAL_THEN `val (tail_len:int64) = 0` SUBST_ALL_TAC THENL
      [ UNDISCH_TAC `val (word_and (tail_len:int64) (word 0xf)) = 0x0` THEN
        MP_TAC (SPECL [`len:int64`; `tail_len:int64`] TAIL_LEN_BOUND_THM) THEN
        ASM_SIMP_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `val (word_and (tail_len:int64) (word 15)) = val tail_len` SUBST1_TAC THENL
        [ REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `15 = 2 EXP 4 - 1`] THEN
          CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
          IMP_REWRITE_TAC[MOD_LT];
          ALL_TAC] THEN
        SIMP_TAC[]; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN

      SUBGOAL_THEN `val (num_blocks_adjusted:int64) = 0x40` ASSUME_TAC THENL
      [ EXPAND_TAC "num_blocks_adjusted" THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[]
        ; ALL_TAC ] THEN
      SUBGOAL_THEN `val (num_5blocks_adjusted:int64) = 0` ASSUME_TAC THENL
      [ EXPAND_TAC "num_5blocks_adjusted" THEN
        UNDISCH_TAC `val (num_blocks_adjusted:int64) = 0x40` THEN
        SIMP_TAC[] THEN DISCH_TAC THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[VAL_WORD_0]
        ; ALL_TAC ] THEN

      TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--105) THEN
      TWEAK_TAC `Q9:(armstate,int128)component` `2:num` `1:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (106--113) THEN
      TWEAK_TAC `Q10:(armstate,int128)component` `3:num` `2:num` THEN

      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (114--235) THEN
      XTSDEC_TAC `Q0:(armstate,int128)component` `0` `0` THEN
      XTSDEC_TAC `Q1:(armstate,int128)component` `0x10` `1` THEN
      XTSDEC_TAC `Q24:(armstate,int128)component` `0x20` `2` THEN
      XTSDEC_TAC `Q25:(armstate,int128)component` `0x30` `3` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (236--246) THEN
      TWEAK_TAC `Q6:(armstate,int128)component` `4:num` `3:num` THEN

      XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
      [
        ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[acc_blocks] THEN CONV_TAC NUM_REDUCE_CONV;

        ASM_REWRITE_TAC[acc_len] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        MP_TAC (SPECL [`0x40:num`; `pt_ptr:int64`; `(aes256_xts_decrypt ct 0x40 iv key1 key2):byte list`;
          `s246:armstate`] BYTE_LIST_TO_NUM_THM) THEN
        ANTS_TAC THENL[
          MP_TAC (SPECL [`4`; `ct:byte list`; `iv:int128`; `key1:int128 list`;
            `key2:int128 list`] LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
          ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
        IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_4BLOCKS] ]
      ; ALL_TAC
    ] THEN

    (* There is a tail *)
    DISCH_TAC THEN
    (* Prove ~ tail_len = 0 *)
    SUBGOAL_THEN `~(val (tail_len:int64) = 0)` ASSUME_TAC THENL
    [ UNDISCH_TAC `~(val (word_and (tail_len:int64) (word 0xf)) = 0x0)` THEN
      MP_TAC (SPECL [`len:int64`; `tail_len:int64`] TAIL_LEN_BOUND_THM) THEN
      ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(ARITH_RULE `0xf = 2 EXP 4 - 1`) THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
      NUM_REDUCE_TAC THEN IMP_REWRITE_TAC[MOD_LT]
    ; ALL_TAC] THEN
    (* Prove num_blocks_adjusted = word_sub num_blocks (word 0x10) *)
    SUBGOAL_THEN `word_sub num_blocks (word 0x10) = num_blocks_adjusted:int64` ASSUME_TAC THENL
    [ UNDISCH_TAC `(if val (tail_len:int64) = 0x0
        then (num_blocks:int64)
        else word_sub num_blocks (word 0x10)) = num_blocks_adjusted` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `val (num_blocks_adjusted:int64) = 0x30` ASSUME_TAC THENL
    [ EXPAND_TAC "num_blocks_adjusted" THEN
      UNDISCH_TAC `val (num_blocks:int64) = 0x40` THEN
      WORD_ARITH_TAC
    ; ALL_TAC ] THEN
    SUBGOAL_THEN `val (num_5blocks_adjusted:int64) = 0` ASSUME_TAC THENL
    [ EXPAND_TAC "num_5blocks_adjusted" THEN
      REWRITE_TAC[ASSUME `val (num_blocks_adjusted:int64) = 0x30`] THEN
      WORD_ARITH_TAC
      ; ALL_TAC ] THEN

    TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--92) THEN
    (* Discharge if condition *)
    SUBGOAL_THEN
      `ival (word_sub (num_blocks_adjusted:int64) (word 0x10)) < &0x0 <=>
      ~(ival (num_blocks_adjusted:int64) - &0x10 =
        ival (word_sub (num_blocks_adjusted:int64) (word 0x10)))` MP_TAC THENL
    [ SUBGOAL_THEN `num_blocks_adjusted:int64 = (word 0x30)` SUBST1_TAC THENL
      [ UNDISCH_TAC `val (num_blocks_adjusted:int64) = 0x30` THEN
        WORD_ARITH_TAC; ALL_TAC] THEN
      WORD_ARITH_TAC
      ; ALL_TAC] THEN
    DISCH_TAC THEN
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN

    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (93--108) THEN
    TWEAK_TAC `Q9:(armstate,int128)component` `2:num` `1:num` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (109--200) THEN
    XTSDEC_TAC `Q0:(armstate,int128)component` `0` `0` THEN
    XTSDEC_TAC `Q1:(armstate,int128)component` `0x10` `1` THEN
    XTSDEC_TAC `Q24:(armstate,int128)component` `0x20` `2` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (201--211) THEN
    TWEAK_TAC `Q6:(armstate,int128)component` `3:num` `2:num` THEN

    XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
    [
      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[acc_blocks] THEN CONV_TAC NUM_REDUCE_CONV;

      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC (SPECL [`0x30:num`; `pt_ptr:int64`; `(aes256_xts_decrypt ct 0x30 iv key1 key2):byte list`;
        `s211:armstate`] BYTE_LIST_TO_NUM_THM) THEN
      ANTS_TAC THENL[
        MP_TAC (SPECL [`3`; `ct:byte list`; `iv:int128`;
          `key1:int128 list`; `key2:int128 list`] LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
        ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
      IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_3BLOCKS]
  ]); ALL_TAC] THEN

  (* Reuse the cipher stealing proof *)
  MP_TAC CIPHER_STEALING_CORRECT THEN
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
    NONOVERLAPPING_CLAUSES; byte_list_at;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `(word 0x40):int64` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `num_blocks:int64 = word 0x40` ASSUME_TAC THENL
  [ UNDISCH_TAC `val (num_blocks:int64) = 0x40` THEN
    WORD_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    EXPAND_TAC "len" THEN AP_TERM_TAC THEN
    UNDISCH_TAC `val (num_blocks:int64) = 0x40` THEN
    WORD_ARITH_TAC;
    ASM_SIMP_TAC[];
    EXPAND_TAC "num_blocks_adjusted" THEN
    REWRITE_TAC[ASSUME `num_blocks:int64 = word 0x40`]
  ]
);;


(* Proof: less than 6 blocks *)
let AES_XTS_DECRYPT_LT_6BLOCK_CORRECT = time prove(
  `!ct_ptr pt_ptr ct key1_ptr key2_ptr iv_ptr iv len
    k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e
    k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e
    pc.
    nonoverlapping (word pc, LENGTH aes_xts_decrypt_mc) (pt_ptr, val len)
    /\ xts_compatible_buffers ct_ptr pt_ptr (val len)
    /\ nonoverlapping (key1_ptr, 244) (pt_ptr, val len)
    /\ ~(val len < 0x50) /\ val len < 0x60 /\ LENGTH ct = val len
    /\ [k00; k01; k02; k03; k04; k05; k06; k07; k08; k09; k0a; k0b; k0c; k0d; k0e] = key1
    /\ [k10; k11; k12; k13; k14; k15; k16; k17; k18; k19; k1a; k1b; k1c; k1d; k1e] = key2
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes_xts_decrypt_mc /\
         read PC s = word (pc + 0x1c) /\
         C_ARGUMENTS [ct_ptr; pt_ptr; len; key1_ptr; key2_ptr; iv_ptr] s /\
         byte_list_at ct ct_ptr len s /\
         read(memory :> bytes128 iv_ptr) s = iv /\
         set_key_schedule s key1_ptr k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e /\
         set_key_schedule s key2_ptr k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e)
    (\s. read PC s = word (pc + 0xb58) /\
         byte_list_at (aes256_xts_decrypt ct (val len) iv key1 key2) pt_ptr len s
         )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(pt_ptr, val len)])
    `,
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
    NONOVERLAPPING_CLAUSES; byte_list_at;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  SUBGOAL_THEN `word_add (word_and len (word 0xf))
    (word_and len (word 0xfffffffffffffff0)) = len:int64` ASSUME_TAC THENL
  [REWRITE_TAC[word_split_lemma]; ALL_TAC] THEN
  ABBREV_TAC `num_blocks:int64 = word_and len (word 0xfffffffffffffff0)` THEN
  ABBREV_TAC `tail_len:int64 = word_and len (word 0xf)` THEN
  ABBREV_TAC `num_blocks_adjusted = if val (tail_len:int64) = 0
        then num_blocks else word_sub (num_blocks:int64) (word 0x10)` THEN
  ABBREV_TAC `num_5blocks_adjusted = (word (val (num_blocks_adjusted:int64) DIV 0x50)):int64` THEN

  SUBGOAL_THEN `val (num_blocks:int64) = 0x50` ASSUME_TAC THENL
  [ EXPAND_TAC "num_blocks" THEN
    REWRITE_TAC[NUM_BLOCKS_TO_VAL] THEN
    IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val (len:int64) DIV 16 = 5` SUBST1_TAC THENL
    [ MATCH_MP_TAC(MESON[LE_ANTISYM] `m <= n /\ n <= m ==> m = n`) THEN
      CONJ_TAC THENL [ ASM_ARITH_TAC; ASM_ARITH_TAC];
      ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val (num_blocks_adjusted:int64) < 0x60` ASSUME_TAC THENL
  [ EXPAND_TAC "num_blocks_adjusted" THEN
    COND_CASES_TAC THENL[
      ASM_ARITH_TAC;
      UNDISCH_TAC `val (num_blocks:int64) = 0x50` THEN
      WORD_ARITH_TAC]
     ; ALL_TAC] THEN

  ENSURES_SEQUENCE_TAC `pc + 0xa0c`
  `\s.
    read X0 s = word_add ct_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
    read X1 s = word_add pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
    read X3 s = key1_ptr /\
    read X21 s = tail_len /\
    read Q6 s = calculate_tweak (acc_blocks num_5blocks_adjusted num_blocks_adjusted T) iv key2 /\
    read X19 s = word 0x87 /\
    read Q16 s = k00 /\ read Q17 s = k01 /\ read Q12 s = k02 /\ read Q13 s = k03 /\
    read Q14 s = k04 /\ read Q15 s = k05 /\ read Q4 s = k06 /\ read Q5 s = k07 /\
    read Q18 s = k08 /\ read Q19 s = k09 /\ read Q20 s = k0a /\ read Q21 s = k0b /\
    read Q22 s = k0c /\ read Q23 s = k0d /\ read Q7 s = k0e /\
    xts_unread ct ct_ptr (acc_len num_5blocks_adjusted num_blocks_adjusted) (val (len:int64)) s /\
    byte_list_at (aes256_xts_decrypt ct (acc_len num_5blocks_adjusted num_blocks_adjusted) iv key1 key2)
      pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) s` THEN
  CONJ_TAC THENL
  [
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X19; X20; X21; X22],,
      MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
      MAYCHANGE [ memory :> bytes128 pt_ptr;
                  memory :> bytes128 (word_add pt_ptr (word 16));
                  memory :> bytes128 (word_add pt_ptr (word 32));
                  memory :> bytes128 (word_add pt_ptr (word 48));
                  memory :> bytes128 (word_add pt_ptr (word 64))]` THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONJ_TAC THENL [
    REPEAT (GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM SEQ_ASSOC] THEN
            MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
    ABBREV_TAC `vallen = val (len:int64)` THEN
    SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN

    REWRITE_TAC[byte_list_at] THEN
    ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `ct:byte list` (fun src initial ->
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--2) THEN

    (* Discharge if condition *)
    SUBGOAL_THEN
      `ival (word_sub (len:int64) (word 0x10)) < &0x0
      <=> ~(ival (len:int64) - &0x10 = ival (word_sub (len:int64) (word 0x10)))` MP_TAC THENL
    [ MP_TAC (BITBLAST_RULE
        `~(val (len:int64) < 0x50) ==> val len < 0x60 ==>
        ival (word_sub len (word 0x10)) >= &0x0`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC (BITBLAST_RULE
        `~(val (len:int64) < 0x50) ==> val len < 0x60 ==>
         ival (len:int64) - &0x10 = ival (word_sub len (word 0x10))`) THEN
      ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN

    MP_TAC (SPECL [`ct_ptr:int64`; `len:int64`; `ct:byte list`; `s2:armstate`] READ_LT_6BLOCK) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN

    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (3--69) THEN
    (* Prove Q6 stores initial tweak *)
    FIRST_X_ASSUM(MP_TAC o SPEC `(calculate_tweak 0 iv key2)`
      o  MATCH_MP (MESON[] `read Q6 s = a ==> !a'. a = a' ==> read Q6 s = a'`)) THEN
    ANTS_TAC THENL
    [ REWRITE_TAC[CONJUNCT1 calculate_tweak] THEN
      EXPAND_TAC "key2" THEN
      REWRITE_TAC[XTS_INIT_TWEAK_AES256_ENCRYPT] THEN AESENC_TAC; DISCH_TAC] THEN

    (* Simulating until branch for num_blocks adjustment *)
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (70--89) THEN

    (* Case split on whether there is a tail *)
    FIRST_X_ASSUM MP_TAC THEN
    COND_CASES_TAC THENL
    [
      DISCH_TAC THEN

      SUBGOAL_THEN `val (tail_len:int64) = 0` SUBST_ALL_TAC THENL
      [ UNDISCH_TAC `val (word_and (tail_len:int64) (word 0xf)) = 0x0` THEN
        MP_TAC (SPECL [`len:int64`; `tail_len:int64`] TAIL_LEN_BOUND_THM) THEN
        ASM_SIMP_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `val (word_and (tail_len:int64) (word 15)) = val tail_len` SUBST1_TAC THENL
        [ REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `15 = 2 EXP 4 - 1`] THEN
          CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
          IMP_REWRITE_TAC[MOD_LT];
          ALL_TAC] THEN
        SIMP_TAC[]; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN

      SUBGOAL_THEN `val (num_blocks_adjusted:int64) = 0x50` ASSUME_TAC THENL
      [ EXPAND_TAC "num_blocks_adjusted" THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[]
        ; ALL_TAC ] THEN
      SUBGOAL_THEN `val (num_5blocks_adjusted:int64) = 1` ASSUME_TAC THENL
      [ EXPAND_TAC "num_5blocks_adjusted" THEN
        UNDISCH_TAC `val (num_blocks_adjusted:int64) = 0x50` THEN
        SIMP_TAC[] THEN DISCH_TAC THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[VAL_WORD_1]
        ; ALL_TAC ] THEN
      SUBGOAL_THEN `~(val (word_sub (word_sub (num_blocks:int64) (word 0x50)) (word 0x40)) = 0x0)` ASSUME_TAC THENL
      [ SUBGOAL_THEN `num_blocks:int64 = word 0x50` ASSUME_TAC THENL
        [ UNDISCH_TAC `val (num_blocks:int64) = 0x50` THEN
          WORD_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        WORD_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `~(val (word_sub (word_sub (num_blocks:int64) (word 0x50)) (word 0x30)) = 0x0)` ASSUME_TAC THENL
      [ SUBGOAL_THEN `num_blocks:int64 = word 0x50` ASSUME_TAC THENL
        [ UNDISCH_TAC `val (num_blocks:int64) = 0x50` THEN
          WORD_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        WORD_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `~(val (word_sub (word_sub (num_blocks:int64) (word 0x50)) (word 0x20)) = 0x0)` ASSUME_TAC THENL
      [ SUBGOAL_THEN `num_blocks:int64 = word 0x50` ASSUME_TAC THENL
        [ UNDISCH_TAC `val (num_blocks:int64) = 0x50` THEN
          WORD_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        WORD_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `~(val (word_sub (word_sub (num_blocks:int64) (word 0x50)) (word 0x10)) = 0x0)` ASSUME_TAC THENL
      [ SUBGOAL_THEN `num_blocks:int64 = word 0x50` ASSUME_TAC THENL
        [ UNDISCH_TAC `val (num_blocks:int64) = 0x50` THEN
          WORD_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        WORD_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `val (word_sub (num_blocks:int64) (word 0x50)) = 0x0` ASSUME_TAC THENL
      [ SUBGOAL_THEN `num_blocks:int64 = word 0x50` ASSUME_TAC THENL
        [ UNDISCH_TAC `val (num_blocks:int64) = 0x50` THEN
          WORD_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        WORD_ARITH_TAC; ALL_TAC] THEN

      TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--105) THEN
      TWEAK_TAC `Q9:(armstate,int128)component` `2:num` `1:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (106--113) THEN
      TWEAK_TAC `Q10:(armstate,int128)component` `3:num` `2:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (114--119) THEN
      TWEAK_TAC `Q11:(armstate,int128)component` `4:num` `3:num` THEN

      (* The one iteration of the 5x loop is steps 123-311: its tweak updates end
         at steps 161, 177, 193, 209 and 225, and its five blocks are done at step
         305 (loop steps 39, 55, 71, 87, 103 and 183 of AES_XTS_DECRYPT_CORRECT). *)
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (120--161) THEN
      TWEAK_TAC `Q6:(armstate,int128)component` `5:num` `4:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (162--177) THEN
      TWEAK_TAC `Q8:(armstate,int128)component` `6:num` `5:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (178--193) THEN
      TWEAK_TAC `Q9:(armstate,int128)component` `7:num` `6:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (194--209) THEN
      TWEAK_TAC `Q10:(armstate,int128)component` `8:num` `7:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (210--225) THEN
      TWEAK_TAC `Q11:(armstate,int128)component` `9:num` `8:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (226--305) THEN
      XTSDEC_TAC `Q0:(armstate,int128)component` `0` `0` THEN
      XTSDEC_TAC `Q1:(armstate,int128)component` `0x10` `1` THEN
      XTSDEC_TAC `Q24:(armstate,int128)component` `0x20` `2` THEN
      XTSDEC_TAC `Q25:(armstate,int128)component` `0x30` `3` THEN
      XTSDEC_TAC `Q26:(armstate,int128)component` `0x40` `4` THEN

      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (306--320) THEN

      XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
      [
        ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[acc_len] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[acc_blocks] THEN CONV_TAC NUM_REDUCE_CONV;

        ASM_REWRITE_TAC[acc_len] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        MP_TAC (SPECL [`0x50:num`; `pt_ptr:int64`; `(aes256_xts_decrypt ct 0x50 iv key1 key2):byte list`;
          `s320:armstate`] BYTE_LIST_TO_NUM_THM) THEN
        ANTS_TAC THENL[
          MP_TAC (SPECL [`5`; `ct:byte list`; `iv:int128`; `key1:int128 list`;
            `key2:int128 list`] LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
          ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
        IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_5BLOCKS] ]
      ; ALL_TAC
    ] THEN

    (* There is a tail *)
    DISCH_TAC THEN
    (* Prove ~ tail_len = 0 *)
    SUBGOAL_THEN `~(val (tail_len:int64) = 0)` ASSUME_TAC THENL
    [ UNDISCH_TAC `~(val (word_and (tail_len:int64) (word 0xf)) = 0x0)` THEN
      MP_TAC (SPECL [`len:int64`; `tail_len:int64`] TAIL_LEN_BOUND_THM) THEN
      ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(ARITH_RULE `0xf = 2 EXP 4 - 1`) THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
      NUM_REDUCE_TAC THEN IMP_REWRITE_TAC[MOD_LT]
    ; ALL_TAC] THEN
    (* Prove num_blocks_adjusted = word_sub num_blocks (word 0x10) *)
    SUBGOAL_THEN `word_sub num_blocks (word 0x10) = num_blocks_adjusted:int64` ASSUME_TAC THENL
    [ UNDISCH_TAC `(if val (tail_len:int64) = 0x0
        then (num_blocks:int64)
        else word_sub num_blocks (word 0x10)) = num_blocks_adjusted` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `val (num_blocks_adjusted:int64) = 0x40` ASSUME_TAC THENL
    [ EXPAND_TAC "num_blocks_adjusted" THEN
      UNDISCH_TAC `val (num_blocks:int64) = 0x50` THEN
      WORD_ARITH_TAC
    ; ALL_TAC ] THEN
    SUBGOAL_THEN `val (num_5blocks_adjusted:int64) = 0` ASSUME_TAC THENL
    [ EXPAND_TAC "num_5blocks_adjusted" THEN
      REWRITE_TAC[ASSUME `val (num_blocks_adjusted:int64) = 0x40`] THEN
      WORD_ARITH_TAC
      ; ALL_TAC ] THEN

    TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--92) THEN
    (* Discharge if condition *)
    SUBGOAL_THEN
      `ival (word_sub (num_blocks_adjusted:int64) (word 0x10)) < &0x0 <=>
      ~(ival (num_blocks_adjusted:int64) - &0x10 =
        ival (word_sub (num_blocks_adjusted:int64) (word 0x10)))` MP_TAC THENL
    [ SUBGOAL_THEN `num_blocks_adjusted:int64 = (word 0x40)` SUBST1_TAC THENL
      [ UNDISCH_TAC `val (num_blocks_adjusted:int64) = 0x40` THEN
        WORD_ARITH_TAC; ALL_TAC] THEN
      WORD_ARITH_TAC
      ; ALL_TAC] THEN
    DISCH_TAC THEN
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN

    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (93--108) THEN
    TWEAK_TAC `Q9:(armstate,int128)component` `2:num` `1:num` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (109--116) THEN
    TWEAK_TAC `Q10:(armstate,int128)component` `3:num` `2:num` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (117--238) THEN
    XTSDEC_TAC `Q0:(armstate,int128)component` `0` `0` THEN
    XTSDEC_TAC `Q1:(armstate,int128)component` `0x10` `1` THEN
    XTSDEC_TAC `Q24:(armstate,int128)component` `0x20` `2` THEN
    XTSDEC_TAC `Q25:(armstate,int128)component` `0x30` `3` THEN
    ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (239--249) THEN
    TWEAK_TAC `Q6:(armstate,int128)component` `4:num` `3:num` THEN

    XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
    [
      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[acc_blocks] THEN CONV_TAC NUM_REDUCE_CONV;

      ASM_REWRITE_TAC[acc_len] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC (SPECL [`0x40:num`; `pt_ptr:int64`; `(aes256_xts_decrypt ct 0x40 iv key1 key2):byte list`;
        `s249:armstate`] BYTE_LIST_TO_NUM_THM) THEN
      ANTS_TAC THENL[
        MP_TAC (SPECL [`4`; `ct:byte list`; `iv:int128`;
          `key1:int128 list`; `key2:int128 list`] LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS) THEN
        ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
      IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_4BLOCKS]
    ]) ; ALL_TAC
  ] THEN

  (* Reuse the cipher stealing proof *)
  MP_TAC CIPHER_STEALING_CORRECT THEN
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
    NONOVERLAPPING_CLAUSES; byte_list_at;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `(word 0x50):int64` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `num_blocks:int64 = word 0x50` ASSUME_TAC THENL
  [ UNDISCH_TAC `val (num_blocks:int64) = 0x50` THEN
    WORD_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    EXPAND_TAC "len" THEN AP_TERM_TAC THEN
    UNDISCH_TAC `val (num_blocks:int64) = 0x50` THEN
    WORD_ARITH_TAC;
    ASM_SIMP_TAC[];
    EXPAND_TAC "num_blocks_adjusted" THEN
    REWRITE_TAC[ASSUME `num_blocks:int64 = word 0x50`]
  ]
);;



(* Storing the decryption of block k at offset 16 * k extends a correct
   output prefix of 16 * k bytes to one of 16 * k + 16 bytes. The equations
   on m, a and b let the caller keep the offsets in the forms the symbolic
   simulation produced. *)
let AES256_XTS_DECRYPT_PREFIX_STEP = prove
 (`!pt_ptr ct iv key1 key2 s m a b k.
     read (memory :> bytes128 (word_add pt_ptr (word a))) s =
     aes256_xts_decrypt_round (bytes_to_int128 (SUB_LIST (b,16) ct))
       (calculate_tweak k iv key2) key1
     ==> (m = a + 16 /\ a = 16 * k /\ b = a) /\
         (!j. j < a
              ==> read (memory :> bytes8 (word_add pt_ptr (word j))) s =
                  EL j (aes256_xts_decrypt ct a iv key1 key2))
     ==> (!j. j < m
              ==> read (memory :> bytes8 (word_add pt_ptr (word j))) s =
                  EL j (aes256_xts_decrypt ct m iv key1 key2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY UNDISCH_TAC [`b:num = a`; `a = 16 * k`; `m = a + 16`] THEN
  REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`16 * k + 16`; `pt_ptr:int64`;
    `aes256_xts_decrypt ct (16 * k + 16) iv key1 key2`; `s:armstate`]
    BYTE_LIST_TO_NUM_THM) THEN
  MP_TAC(ISPECL [`16 * k`; `pt_ptr:int64`;
    `aes256_xts_decrypt ct (16 * k) iv key1 key2`; `s:armstate`]
    BYTE_LIST_TO_NUM_THM) THEN
  REWRITE_TAC[ARITH_RULE `16 * k + 16 = 16 * (k + 1)`;
              LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS; LE_REFL] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `16 * (k + 1) = 16 * k + 16`] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] READ_BYTES_AND_BYTE128_SPLIT) THEN
  ASM_REWRITE_TAC[SUB_LIST_OF_AES256_XTS_DECRYPT_FULL_BLOCKS;
    ARITH_RULE `16 * k + 16 = 16 * (k + 1)`;
    LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS; LE_REFL] THEN
  SIMP_TAC[SUB_LIST_LENGTH_IMPLIES; LENGTH_OF_AES256_XTS_DECRYPT_FULL_BLOCKS] THEN
  REWRITE_TAC[aes256_xts_decrypt; ARITH_RULE `~(16 * (k + 1) < 16)`] THEN
  SIMP_TAC[MOD_MULT; DIV_MULT; ARITH_EQ; SUB_0] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SIMP_TAC[MOD_MULT; DIV_MULT; ARITH_EQ; SUB_0; ADD_SUB] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `k = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[SUB_LIST_LENGTH_IMPLIES; LENGTH_OF_AES256_XTS_DECRYPT_TAIL;
             ARITH_RULE `16 * 0 = 0 /\ 16 + MIN 0 16 = 16`] THEN
    REWRITE_TAC[AES256_XTS_DECRYPT_TAIL_WHEN_1BLOCK; MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH (aes256_xts_decrypt_rec 0 ((k + 1) - 2) ct iv key1 key2) = 16 * k`
  ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_OF_AES256_XTS_DECRYPT_REC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUB_LIST_APPEND_RIGHT_LEMMA; SUB_LIST_LENGTH_IMPLIES;
               LENGTH_OF_AES256_XTS_DECRYPT_TAIL; ARITH_RULE `16 + MIN 0 16 = 16`] THEN
  REWRITE_TAC[AES256_XTS_DECRYPT_TAIL_WHEN_1BLOCK; MULT_SYM]);;

(* Extend the output prefix in the goal by one of the stored blocks. *)
let DECRYPT_PREFIX_STEP_TAC =
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP AES256_XTS_DECRYPT_PREFIX_STEP th) THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC]);;

(* Split on the tail-dispatch comparison just simulated, in that form. *)
let TAIL_DISPATCH_TAC =
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[MATCH_MP TAIL_DISPATCH_CONDITIONS (ASSUME
    `val (num_5blocks_adjusted:int64) * 0x50 <= val (num_blocks_adjusted:int64)`)]) THEN
  COND_CASES_TAC THEN DISCH_TAC;;

(* An input shorter than 0x60 bytes: the case is the theorem th for its
   length range, AES_XTS_DECRYPT_LT_<n>BLOCK_CORRECT. *)
let LT_BLOCKS_TAC th =
  MP_TAC th THEN
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV)
               `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
              NONOVERLAPPING_CLAUSES; byte_list_at;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];;

let AES_XTS_DECRYPT_CORRECT = time prove(
  `!ct_ptr pt_ptr ct key1_ptr key2_ptr iv_ptr iv len
    k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e
    k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e
    pc.
    nonoverlapping (word pc, LENGTH aes_xts_decrypt_mc) (pt_ptr, val len)
    /\ (ct_ptr = pt_ptr \/ nonoverlapping (ct_ptr, val len) (pt_ptr, val len))
    /\ nonoverlapping (key1_ptr, 244) (pt_ptr, val len)
    /\ val len >= 16 /\ val len <= 2 EXP 24 /\ LENGTH ct = val len
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes_xts_decrypt_mc /\
         read PC s = word (pc + 0x1c) /\
         C_ARGUMENTS [ct_ptr; pt_ptr; len; key1_ptr; key2_ptr; iv_ptr] s /\
         byte_list_at ct ct_ptr len s /\
         read(memory :> bytes128 iv_ptr) s = iv /\
         set_key_schedule s key1_ptr k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e /\
         set_key_schedule s key2_ptr k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e)
    (\s. read PC s = word (pc + 0xb58) /\
         byte_list_at (aes256_xts_decrypt ct (val len) iv
              [k00; k01; k02; k03; k04; k05; k06; k07; k08; k09; k0a; k0b; k0c; k0d; k0e]
              [k10; k11; k12; k13; k14; k15; k16; k17; k18; k19; k1a; k1b; k1c; k1d; k1e])
              pt_ptr len s
         )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(pt_ptr, val len)])
    `,
    REWRITE_TAC[GSYM xts_compatible_buffers] THEN
    REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
    REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
      NONOVERLAPPING_CLAUSES; byte_list_at;
      MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT STRIP_TAC THEN

    (* Break len into full blocks and tail *)
    SUBGOAL_THEN `word_add (word_and len (word 0xf))
      (word_and len (word 0xfffffffffffffff0)) = len:int64` ASSUME_TAC THENL
    [REWRITE_TAC[word_split_lemma]; ALL_TAC] THEN
    ABBREV_TAC `num_blocks:int64 = word_and len (word 0xfffffffffffffff0)` THEN
    ABBREV_TAC `tail_len:int64 = word_and len (word 0xf)` THEN
    ABBREV_TAC `key1:int128 list = [k00; k01; k02; k03; k04; k05; k06; k07; k08; k09; k0a; k0b; k0c; k0d; k0e]` THEN
    ABBREV_TAC `key2:int128 list = [k10; k11; k12; k13; k14; k15; k16; k17; k18; k19; k1a; k1b; k1c; k1d; k1e]` THEN

    (* Case splits on length:
      len < 16 -- error case
      len < 32 -- one block, or one block and a tail
      len < 48 -- two blocks, or two blocks and a tail
      len < 64 -- three blocks, or three blocks and a tail
      len < 80 -- four blocks, or four blocks and a tail
      len < 96 -- five blocks, or five blocks and a tail
      len >= 96 -- six blocks and up

      Note: for decrypt, because of cipherstealing, there needs to be one extra
      block at the end together with the tail to be processed for cipherstealing
     *)
    ASM_CASES_TAC `val (len:int64) < 0x60` THENL [
      ASM_CASES_TAC `val (len:int64) < 0x20` THENL
      [
        LT_BLOCKS_TAC AES_XTS_DECRYPT_LT_2BLOCK_CORRECT;
        ALL_TAC
      ] THEN

      ASM_CASES_TAC `val (len:int64) < 0x30` THENL
      [
        LT_BLOCKS_TAC AES_XTS_DECRYPT_LT_3BLOCK_CORRECT;
        ALL_TAC
      ] THEN

      ASM_CASES_TAC `val (len:int64) < 0x40` THENL
      [
        LT_BLOCKS_TAC AES_XTS_DECRYPT_LT_4BLOCK_CORRECT;
        ALL_TAC
      ] THEN

      ASM_CASES_TAC `val (len:int64) < 0x50` THENL
      [
        LT_BLOCKS_TAC AES_XTS_DECRYPT_LT_5BLOCK_CORRECT;
        ALL_TAC
      ] THEN

      ASM_CASES_TAC `val (len:int64) < 0x60` THENL
      [
        LT_BLOCKS_TAC AES_XTS_DECRYPT_LT_6BLOCK_CORRECT;
        ALL_TAC
      ] THEN

      ASM_ARITH_TAC
      ; ALL_TAC] THEN

    ABBREV_TAC `num_blocks_adjusted = if val (tail_len:int64) = 0
          then num_blocks else word_sub (num_blocks:int64) (word 0x10)` THEN
    ABBREV_TAC `num_5blocks_adjusted = (word (val (num_blocks_adjusted:int64) DIV 0x50)):int64` THEN

    (* Prove once and for all the bounds for num_blocks, num_blocks_adjusted
       and num_5blocks_adjusted *)
    SUBGOAL_THEN `~(val (num_blocks:int64) < 96) /\ val num_blocks <= 2 EXP 24 /\
                  val num_blocks <= val (len:int64) /\ val (tail_len:int64) < 16`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`len:int64`; `num_blocks:int64`] NUM_BLOCKS_LO_BOUND_THM) THEN
      MP_TAC(SPECL [`len:int64`; `num_blocks:int64`] NUM_BLOCKS_HI_BOUND_THM) THEN
      MP_TAC(SPEC `len:int64` NUM_BLOCKS_LT_LEN_THM) THEN
      MP_TAC(SPECL [`len:int64`; `tail_len:int64`] TAIL_LEN_BOUND_THM) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(val (num_blocks_adjusted:int64) < 80) /\
                  val num_blocks_adjusted <= 2 EXP 24 /\
                  val num_blocks_adjusted <= val (len:int64)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`num_blocks:int64`; `tail_len:int64`; `num_blocks_adjusted:int64`]
        NUM_BLOCKS_ADJUSTED_LO_BOUND_THM) THEN
      MP_TAC(SPECL [`num_blocks:int64`; `tail_len:int64`; `num_blocks_adjusted:int64`]
        NUM_BLOCKS_ADJUSTED_HI_BOUND_THM) THEN
      MP_TAC(SPECL [`len:int64`; `num_blocks:int64`] NUM_BLOCKS_ADJUSTED_LT_LEN_THM) THEN
      EXPAND_TAC "num_blocks_adjusted" THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `~(n < 96) ==> ~(n < 16)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `0 < val (num_5blocks_adjusted:int64) /\
                  val num_5blocks_adjusted * 0x50 <= val (num_blocks_adjusted:int64) /\
                  val num_5blocks_adjusted * 0x50 <= val (len:int64)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`num_blocks_adjusted:int64`; `num_5blocks_adjusted:int64`]
        NUM_5BLOCKS_ADJUSTED_LO_BOUND_THM) THEN
      EXPAND_TAC "num_5blocks_adjusted" THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN

    (* Verify properties of the program until the beginning of the loop.
       The properties include the invariant, and a bunch of other initial setup.
     *)
    ENSURES_SEQUENCE_TAC `pc + 0x170`
    `\s.
        read X0 s = ct_ptr /\
        read X1 s = pt_ptr /\
        read X2 s = num_blocks_adjusted /\
        read X3 s = key1_ptr /\
        read X21 s = tail_len /\
        read X8 s = num_5blocks_adjusted /\
        read Q6 s = calculate_tweak 0 iv key2 /\
        read Q8 s = calculate_tweak 1 iv key2 /\
        read Q9 s = calculate_tweak 2 iv key2 /\
        read Q10 s = calculate_tweak 3 iv key2 /\
        read Q11 s = calculate_tweak 4 iv key2 /\
        read X19 s = word 0x87 /\
        read X10 s = word_subword (calculate_tweak 4 iv key2) (64,64) /\
        read X9 s = word_zx (calculate_tweak 4 iv key2) /\
        read Q16 s = k00 /\ read Q17 s = k01 /\ read Q12 s = k02 /\ read Q13 s = k03 /\
        read Q14 s = k04 /\ read Q15 s = k05 /\ read Q4 s = k06 /\ read Q5 s = k07 /\
        read Q18 s = k08 /\ read Q19 s = k09 /\ read Q20 s = k0a /\ read Q21 s = k0b /\
        read Q22 s = k0c /\ read Q23 s = k0d /\ read Q7 s = k0e /\
        byte_list_at ct ct_ptr len s /\
        byte_list_at (aes256_xts_decrypt ct 0 iv key1 key2) pt_ptr (word 0) s /\
        set_key_schedule s key1_ptr k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e` THEN
    CONJ_TAC THENL
    [
      (* None of the length checks before the five-block loop is taken. *)
      SUBGOAL_THEN `~(val (num_blocks:int64) < 0x20) /\ ~(val num_blocks < 0x30) /\
                    ~(val num_blocks < 0x40) /\ ~(val num_blocks < 0x50) /\
                    ~(val (num_blocks_adjusted:int64) < 0x20) /\
                    ~(val num_blocks_adjusted < 0x30) /\ ~(val num_blocks_adjusted < 0x40)`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      (* ===> Symbolic Simulation: Start symbolic simulation*)
      ENSURES_INIT_TAC "s0" THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--2) THEN
      (* Discharge if condition *)
      SUBGOAL_THEN
        `ival (word_sub (len:int64) (word 0x10)) < &0x0
        <=> ~(ival (len:int64) - &0x10 = ival (word_sub (len:int64) (word 0x10)))` MP_TAC THENL
      [
        MP_TAC (BITBLAST_RULE
          `val (len:int64)  >= 0x10 ==> val len <= 2 EXP 0x18 ==>
           ival (word_sub len (word 0x10)) >= &0x0`) THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC (BITBLAST_RULE
          `val (len:int64)  >= 0x10 ==> val len <= 2 EXP 0x18 ==>
           ival (len:int64) - &0x10 = ival (word_sub len (word 0x10))`) THEN
        ASM_REWRITE_TAC[] THEN
        ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
      (* ===> Symbolic Simulation: Symbolic execution for initialization of tweak *)
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (3--69) THEN
      (* Prove Q6 stores initial tweak *)
      FIRST_X_ASSUM(MP_TAC o SPEC `(calculate_tweak 0 iv key2)`
        o  MATCH_MP (MESON[] `read Q6 s = a ==> !a'. a = a' ==> read Q6 s = a'`)) THEN
      ANTS_TAC THENL
      [REWRITE_TAC[CONJUNCT1 calculate_tweak] THEN
       EXPAND_TAC "key2" THEN
       REWRITE_TAC[XTS_INIT_TWEAK_AES256_ENCRYPT] THEN AESENC_TAC; DISCH_TAC] THEN
      (* ===> Symbolic Simulation: Symbolic simulating until next branch *)
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (70--89) THEN
      (* Case split on whether there is a tail: the tst of X21 = tail_len
         with 0xf is the test val tail_len = 0. *)
      SUBGOAL_THEN `word_and (tail_len:int64) (word 0xf) = tail_len`
       (fun th -> FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th])) THENL
       [UNDISCH_THEN `word_and len (word 0xf) = tail_len:int64` (SUBST1_TAC o SYM) THEN
        CONV_TAC WORD_BLAST;
        ALL_TAC] THEN
      COND_CASES_TAC THENL
      [
        (* If there is no tail *)
        DISCH_TAC THEN
        (* Prove num_blocks = num_blocks_adjusted *)
        SUBGOAL_THEN `num_blocks_adjusted:int64 = num_blocks:int64` ASSUME_TAC THENL
        [ UNDISCH_TAC `(if val (tail_len:int64) = 0x0
            then (num_blocks:int64)
            else word_sub num_blocks (word 0x10)) =
            num_blocks_adjusted` THEN
          UNDISCH_TAC `val (tail_len:int64) = 0` THEN
          SIMP_TAC[]; ALL_TAC] THEN
        (* Prove x9, x10 stores lower and upper halves and Q8 stores the full tweak *)
        TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--93) THEN
        (* Prove the optimized udiv is basically udiv *)
        SUBGOAL_THEN `word_ushr
            ((word ((val (num_blocks:int64) * 0xcccccccccccccccd) DIV 0x2 EXP 0x40)):int64)
            0x6 =
          word ((val num_blocks) DIV 0x50)` ASSUME_TAC THENL
        [ MP_TAC (BITBLAST_RULE `val (num_blocks:int64) < 2 EXP 64`) THEN
          REWRITE_TAC[word_ushr] THEN
          MP_TAC (SPECL [`val (num_blocks:int64)`] UDIV_OPT_THM) THEN SIMP_TAC[]
         ; ALL_TAC] THEN
        POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
        (* Eliminate 1 block case *)
        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (94--95) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(val (num_blocks:int64) < 0x20)`]) THEN
        (* Eliminate 2 blocks case *)
        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (96--97) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(val (num_blocks:int64) < 0x30)`]) THEN
        (* Eliminate 3 blocks case and prove Q9 stores tweak 2 *)
        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (98--105) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(val (num_blocks:int64) < 0x40)`]) THEN
        TWEAK_TAC `Q9:(armstate,int128)component` `2:num` `1:num` THEN
        (* Eliminate 4 blocks case and Q10 stores tweak 3 *)
        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (106--113) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(val (num_blocks:int64) < 0x50)`]) THEN
        TWEAK_TAC `Q10:(armstate,int128)component` `3:num` `2:num` THEN
        (* Must have 5 blocks, execute until start of loop. Q11 stores tweak 4 *)
        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (114--122) THEN
        TWEAK_TAC `Q11:(armstate,int128)component` `4:num` `3:num` THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THENL
        [
          EXPAND_TAC "num_5blocks_adjusted" THEN
          EXPAND_TAC "num_blocks_adjusted" THEN
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[byte_list_at];
          REWRITE_TAC[aes256_xts_decrypt] THEN
          CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN
          ASM_REWRITE_TAC[byte_list_at] THEN
          REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
          ASM_REWRITE_TAC[set_key_schedule]]
        ; ALL_TAC
      ] THEN
      (* If there is a tail *)
      DISCH_TAC THEN
      (* Prove num_blocks_adjusted = word_sub num_blocks (word 0x10) *)
      SUBGOAL_THEN `word_sub num_blocks (word 0x10) = num_blocks_adjusted:int64` ASSUME_TAC THENL
      [ UNDISCH_TAC `(if val (tail_len:int64) = 0x0
          then (num_blocks:int64)
          else word_sub num_blocks (word 0x10)) = num_blocks_adjusted` THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (90--92) THEN
      (* Discharge if condition *)
      SUBGOAL_THEN
        `ival (word_sub (num_blocks_adjusted:int64) (word 0x10)) < &0x0 <=>
        ~(ival (num_blocks_adjusted:int64) - &0x10 =
          ival (word_sub (num_blocks_adjusted:int64) (word 0x10)))` MP_TAC THENL
      [
        MP_TAC (BITBLAST_RULE
          `~(val (num_blocks_adjusted:int64) < 0x50) ==>
           val num_blocks_adjusted <= 2 EXP 0x18 ==>
           ival (word_sub num_blocks_adjusted (word 0x10)) >= &0x0`) THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC (BITBLAST_RULE
          `~(val (num_blocks_adjusted:int64) < 0x50) ==>
           val num_blocks_adjusted <= 2 EXP 0x18 ==>
           ival (num_blocks_adjusted:int64) - &0x10 = ival (word_sub num_blocks_adjusted (word 0x10))`) THEN
        ASM_REWRITE_TAC[] THEN
        ARITH_TAC;
        ALL_TAC] THEN
      DISCH_TAC THEN
      POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
      (* Prove x9, x10 stores lower and upper halves and Q8 stores the full tweak *)
      TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (93--96) THEN
      (* Prove the optimized udiv is basically udiv *)
      SUBGOAL_THEN `word_ushr
        ((word ((val (num_blocks_adjusted:int64) * 0xcccccccccccccccd) DIV 0x2 EXP 0x40)):int64)
        0x6 = word ((val num_blocks_adjusted) DIV 0x50)` ASSUME_TAC THENL
      [ MP_TAC (BITBLAST_RULE `val (num_blocks_adjusted:int64) < 2 EXP 64`) THEN
        REWRITE_TAC[word_ushr] THEN
        MP_TAC (SPECL [`val (num_blocks_adjusted:int64)`] UDIV_OPT_THM) THEN SIMP_TAC[]
        ; ALL_TAC] THEN
      POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
      (* Eliminate 1 block case *)
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (97--98) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(val (num_blocks_adjusted:int64) < 0x20)`]) THEN
      (* Eliminate 2 blocks case *)
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (99--100) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(val (num_blocks_adjusted:int64) < 0x30)`]) THEN
      (* Eliminate 3 blocks case and prove Q9 stores tweak 2 *)
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (101--108) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(val (num_blocks_adjusted:int64) < 0x40)`]) THEN
      TWEAK_TAC `Q9:(armstate,int128)component` `2:num` `1:num` THEN
      (* Eliminate 4 blocks case and Q10 stores tweak 3 *)
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (109--116) THEN
      TWEAK_TAC `Q10:(armstate,int128)component` `3:num` `2:num` THEN
      (* Must have 5 blocks, execute until start of loop. Q11 stores tweak 4 *)
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (117--125) THEN
      TWEAK_TAC `Q11:(armstate,int128)component` `4:num` `3:num` THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
      [ ASM_REWRITE_TAC[byte_list_at];
        REWRITE_TAC[aes256_xts_decrypt] THEN
        CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN
        ASM_REWRITE_TAC[byte_list_at] THEN
        REWRITE_TAC [VAL_WORD_0] THEN ARITH_TAC;
        ASM_REWRITE_TAC[set_key_schedule]]
      ; ALL_TAC
    ] THEN

    (* Prove property until right before cipher stealing *)
    ENSURES_SEQUENCE_TAC `pc + 0xa0c`
    `\s.
        read X0 s = word_add ct_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
        read X1 s = word_add pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) /\
        read X3 s = key1_ptr /\
        read X21 s = tail_len /\
        read Q6 s = calculate_tweak (acc_blocks num_5blocks_adjusted num_blocks_adjusted T) iv key2 /\
        read X19 s = word 0x87 /\
        read Q16 s = k00 /\ read Q17 s = k01 /\ read Q12 s = k02 /\ read Q13 s = k03 /\
        read Q14 s = k04 /\ read Q15 s = k05 /\ read Q4 s = k06 /\ read Q5 s = k07 /\
        read Q18 s = k08 /\ read Q19 s = k09 /\ read Q20 s = k0a /\ read Q21 s = k0b /\
        read Q22 s = k0c /\ read Q23 s = k0d /\ read Q7 s = k0e /\
      xts_unread ct ct_ptr (acc_len num_5blocks_adjusted num_blocks_adjusted) (val (len:int64)) s /\
        byte_list_at (aes256_xts_decrypt ct (acc_len num_5blocks_adjusted num_blocks_adjusted) iv key1 key2)
           pt_ptr (word (acc_len num_5blocks_adjusted num_blocks_adjusted)) s` THEN
    CONJ_TAC THENL
    [
    (* Setting up the loop invariant *)

    (* Invariant:
      X0 holds ct_ptr + i*0x50
      X1 hols pt_ptr + i*0x50
      X3 holds key1_ptr
      X21 holds tail_len

      X2 holds number of blocks left
      X8 holds number of 5xblocks left
      Q6, Q8, Q9, Q10, Q11 holds the next 5 tweaks
      X10 stores upper half of last tweak
      X9 stores lower half of last tweak
      X19 holds 0x87
      Q16, Q17, Q12, Q13, Q14, Q15, Q4, Q5, Q18, Q19, Q20, Q21, Q22, Q23, Q7 stores the key1
      Memory: ct_ptr points to the input data blocks
      Memory: Up to the new five blocks in output pt_ptr matche the specification
    *)

    ENSURES_WHILE_PAUP_TAC
      `0`
      `val (num_5blocks_adjusted:int64)`
      `pc + 0x170`
      `pc + 0x460`
      `\i s.
        (read X0 s = word_add ct_ptr (word_mul (word 0x50) (word i)) /\
         read X1 s = word_add pt_ptr (word_mul (word 0x50) (word i)) /\
         read X3 s = key1_ptr /\
         read X21 s = tail_len /\
         read X2 s = word_sub num_blocks_adjusted (word_mul (word 0x50) (word i)) /\
         read X8 s = word_sub num_5blocks_adjusted (word i) /\
         read Q6 s = calculate_tweak (i * 5) iv key2 /\
         read Q8 s = calculate_tweak (i * 5 + 1) iv key2 /\
         read Q9 s = calculate_tweak (i * 5 + 2) iv key2 /\
         read Q10 s = calculate_tweak (i * 5 + 3) iv key2 /\
         read Q11 s = calculate_tweak (i * 5 + 4) iv key2 /\
         read X19 s = word 0x87 /\
         read X10 s = word_subword (calculate_tweak (i * 5 + 4) iv key2) (64,64) /\
         read X9 s = word_zx (calculate_tweak (i * 5 + 4) iv key2) /\
         read Q16 s = k00 /\ read Q17 s = k01 /\ read Q12 s = k02 /\ read Q13 s = k03 /\
         read Q14 s = k04 /\ read Q15 s = k05 /\ read Q4 s = k06 /\ read Q5 s = k07 /\
         read Q18 s = k08 /\ read Q19 s = k09 /\ read Q20 s = k0a /\ read Q21 s = k0b /\
         read Q22 s = k0c /\ read Q23 s = k0d /\ read Q7 s = k0e /\
          xts_unread ct ct_ptr (i*80) (val (len:int64)) s /\
         byte_list_at (aes256_xts_decrypt ct (80 * i) iv key1 key2) pt_ptr (word (80 * i)) s) /\
        // loop backedge condition
        (read ZF s <=> i = val (num_5blocks_adjusted:int64))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    [
      (* Subgoal 1. Bound of loop is not zero -- automatically discharged by asm *)
      (* Subgoal 2. Invariant holds before entering the loop *)
      REWRITE_TAC[byte_list_at; xts_unread; ARITH_RULE `0 * 80 <= j <=> T`] THEN
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_0; LT] THEN
      REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;

      (* Subgoal 3: loop body *)
      REPEAT STRIP_TAC THEN

      (* An arithmetic rule for discharging subgoal in the following ENSURES_FRAME_SUBSUMED tactic *)
      SUBGOAL_THEN `i * 0x50 + 0x50 <= val (len:int64)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      (* The bounds of the output prefix and the new loop count as numbers:
         the quantified prefix assumption survives the stores of the body only
         in that form. See:
         https://hol-light.zulipchat.com/#narrow/channel/474190-s2n-bignum/topic/.E2.9C.94.20Symbolic.20simulation.20removed.20assumption/with/541554894 *)
      SUBGOAL_THEN `val (word (0x50 * i):int64) = 0x50 * i /\
                    val (word (0x50 * (i + 1)):int64) = 0x50 * (i + 1) /\
                    val (word (i + 1):int64) = i + 1`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN

      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
      EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X19; X20; X21; X22],,
          MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
          MAYCHANGE [memory :> bytes128 (word_add pt_ptr (word (0x50 * i)));
                     memory :> bytes128 (word_add pt_ptr (word (0x50 * i + 0x10)));
                     memory :> bytes128 (word_add pt_ptr (word (0x50 * i + 0x20)));
                     memory :> bytes128 (word_add pt_ptr (word (0x50 * i + 0x30)));
                     memory :> bytes128 (word_add pt_ptr (word (0x50 * i + 0x40)))]` THEN
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      CONJ_TAC THENL [
        REPEAT (GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM SEQ_ASSOC] THEN
                MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
        ABBREV_TAC `vallen = val (len:int64)` THEN
        SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN

      (* ===> Symbolic Simulation: Start symbolic simulation*)
      ASM_REWRITE_TAC[byte_list_at] THEN

      XTS_KEEP_UNREAD_TAC THEN REWRITE_TAC[xts_unread] THEN
      ENSURES_INIT_TAC "s0" THEN
      (* List values for ct_ptr + [0 .. 0x40] *)
      MP_TAC (SPECL [`ct_ptr:int64`; `i:num`; `len:int64`; `ct:byte list`; `s0:armstate`] READ_BL_LEMMA) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      (* Steps 1-23: loads, T ^ k0 for round 0, round 0, T ^ k14. Then each of
         rounds 1 to 5 is followed by the update of one tweak register (Q6, Q8,
         Q9, Q10, Q11 in turn, 6 steps each), whose old value no step reads
         after the T ^ k14 XORs; steps 104-183 are rounds 6 to 13 and the final
         XORs, after which the five blocks are in their registers. *)
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--39) THEN
      TWEAK_TAC `Q6:(armstate,int128)component` `i * 5 + 5` `i * 5 + 4` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (40--55) THEN
      TWEAK_TAC `Q8:(armstate,int128)component` `i * 5 + 6` `i * 5 + 5` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (56--71) THEN
      TWEAK_TAC `Q9:(armstate,int128)component` `i * 5 + 7` `i * 5 + 6` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (72--87) THEN
      TWEAK_TAC `Q10:(armstate,int128)component` `i * 5 + 8` `i * 5 + 7` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (88--103) THEN
      TWEAK_TAC `Q11:(armstate,int128)component` `i * 5 + 9` `i * 5 + 8` THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (104--183) THEN
      XTSDEC_TAC `Q0:(armstate,int128)component` `i * 0x50` `i * 0x5` THEN
      XTSDEC_TAC `Q1:(armstate,int128)component` `i * 0x50 + 0x10` `i * 0x5 + 0x1` THEN
      XTSDEC_TAC `Q24:(armstate,int128)component` `i * 0x50 + 0x20` `i * 0x5 + 0x2` THEN
      XTSDEC_TAC `Q25:(armstate,int128)component` `i * 0x50 + 0x30` `i * 0x5 + 0x3` THEN
      XTSDEC_TAC `Q26:(armstate,int128)component` `i * 0x50 + 0x40` `i * 0x5 + 0x4` THEN

      (* The following lemmas are for NONSELFMODIFYING_STATE_UPDATE_TAC when store back to pt_ptr,
         and for the MAYCHANGE clauses *)
      RULE_ASSUM_TAC(REWRITE_RULE
        [WORD_RULE `word_mul (word 0x50) (word i):int64 = word(0x50 * i)`]) THEN

      (* Simulate until end of loop *)
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (184--188) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `(i + 1) * 5 = i * 5 + 5 /\ (i + 1) * 5 + 1 = i * 5 + 6 /\
                              (i + 1) * 5 + 2 = i * 5 + 7 /\ (i + 1) * 5 + 3 = i * 5 + 8 /\
                              (i + 1) * 5 + 4 = i * 5 + 9`;
                  WORD_RULE `word_sub (word_sub x (word j)) (word k):int64 =
                             word_sub x (word (j + k))`;
                  ARITH_RULE `0x50 * (i + 1) = 0x50 * i + 0x50`] THEN
      ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC WORD_RULE) THEN TRY ARITH_TAC THEN
      (* The five blocks just stored extend the correct output prefix. *)
      REPEAT DECRYPT_PREFIX_STEP_TAC THEN ASM_REWRITE_TAC[];


      (* Subgoal 4: prove backedge is taken if i != val num_5blocks_adjusted *)
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[byte_list_at] THEN
      REWRITE_TAC[xts_unread] THEN
      ENSURES_INIT_TAC "s0" THEN
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--1) THEN
      SUBGOAL_THEN `~(val (word_sub (num_5blocks_adjusted:int64) (word i)) = 0x0)` ASSUME_TAC THENL
      [ UNDISCH_TAC `i < val (num_5blocks_adjusted:int64)` THEN WORD_ARITH_TAC; ALL_TAC] THEN
      POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[];


      (* Subgoal 5: Prove the invariant implies post-condition
                    Backedge instruction is executed here *)
      REPEAT STRIP_TAC THEN
      (* The bounds of the output prefix before and after the tail, as
         numbers: the quantified prefix assumption survives the stores of the
         tail only in that form, and the stored blocks then extend it with
         DECRYPT_PREFIX_STEP_TAC. See:
         https://hol-light.zulipchat.com/#narrow/channel/474190-s2n-bignum/topic/.E2.9C.94.20Symbolic.20simulation.20removed.20assumption/with/541554894 *)
      SUBGOAL_THEN `val (word (0x50 * val (num_5blocks_adjusted:int64)):int64) =
                    0x50 * val num_5blocks_adjusted /\
                    val (word (acc_len num_5blocks_adjusted num_blocks_adjusted):int64) =
                    acc_len num_5blocks_adjusted num_blocks_adjusted` ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN
        REWRITE_TAC[DIMINDEX_64; acc_len] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[byte_list_at] THEN
      SUBST_ALL_TAC (WORD_RULE `(word (val (num_5blocks_adjusted:int64))):int64 = num_5blocks_adjusted`) THEN

      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
      EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X19; X20; X21; X22],,
          MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
          if val (num_5blocks_adjusted:int64) * 0x50 + 0x40 = val (num_blocks_adjusted:int64)
          then
          MAYCHANGE [memory :> bytes128 (word_add pt_ptr (word (0x50 * val (num_5blocks_adjusted:int64))));
                     memory :> bytes128 (word_add pt_ptr (word (0x50 * val num_5blocks_adjusted + 0x10)));
                     memory :> bytes128 (word_add pt_ptr (word (0x50 * val num_5blocks_adjusted + 0x20)));
                     memory :> bytes128 (word_add pt_ptr (word (0x50 * val num_5blocks_adjusted + 0x30)))]
          else
          (if val (num_5blocks_adjusted:int64) * 0x50 + 0x30 = val (num_blocks_adjusted:int64)
           then
           MAYCHANGE [memory :> bytes128 (word_add pt_ptr (word (0x50 * val (num_5blocks_adjusted:int64))));
                     memory :> bytes128 (word_add pt_ptr (word (0x50 * val num_5blocks_adjusted + 0x10)));
                     memory :> bytes128 (word_add pt_ptr (word (0x50 * val num_5blocks_adjusted + 0x20)))]
           else
           (if val (num_5blocks_adjusted:int64) * 0x50 + 0x20 = val (num_blocks_adjusted:int64)
            then
            MAYCHANGE [memory :> bytes128 (word_add pt_ptr (word (0x50 * val (num_5blocks_adjusted:int64))));
                       memory :> bytes128 (word_add pt_ptr (word (0x50 * val num_5blocks_adjusted + 0x10)))]
            else
            (if val (num_5blocks_adjusted:int64) * 0x50 + 0x10 = val (num_blocks_adjusted:int64)
             then
             MAYCHANGE [memory :> bytes128 (word_add pt_ptr (word (0x50 * val (num_5blocks_adjusted:int64))))]
             else
             MAYCHANGE [])))` THEN
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      CONJ_TAC THENL [
        REPEAT (GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM SEQ_ASSOC] THEN
                MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
        REPEAT COND_CASES_TAC THENL
        [ SUBGOAL_THEN `0x50 * val (num_5blocks_adjusted:int64) + 0x40 <= val (len:int64)` ASSUME_TAC THENL
          [ ASM_ARITH_TAC; ALL_TAC] THEN
          ABBREV_TAC `val5blocks = val (num_5blocks_adjusted:int64)` THEN
          ABBREV_TAC `vallen = val (len:int64)` THEN
          SUBSUMED_MAYCHANGE_TAC;
          SUBGOAL_THEN `0x50 * val (num_5blocks_adjusted:int64) + 0x30 <= val (len:int64)` ASSUME_TAC THENL
          [ ASM_ARITH_TAC; ALL_TAC] THEN
          ABBREV_TAC `val5blocks = val (num_5blocks_adjusted:int64)` THEN
          ABBREV_TAC `vallen = val (len:int64)` THEN
          SUBSUMED_MAYCHANGE_TAC;
          SUBGOAL_THEN `0x50 * val (num_5blocks_adjusted:int64) + 0x20 <= val (len:int64)` ASSUME_TAC THENL
          [ ASM_ARITH_TAC; ALL_TAC] THEN
          ABBREV_TAC `val5blocks = val (num_5blocks_adjusted:int64)` THEN
          ABBREV_TAC `vallen = val (len:int64)` THEN
          SUBSUMED_MAYCHANGE_TAC;
          SUBGOAL_THEN `0x50 * val (num_5blocks_adjusted:int64) + 0x10 <= val (len:int64)` ASSUME_TAC THENL
          [ ASM_ARITH_TAC; ALL_TAC] THEN
          ABBREV_TAC `val5blocks = val (num_5blocks_adjusted:int64)` THEN
          ABBREV_TAC `vallen = val (len:int64)` THEN
          SUBSUMED_MAYCHANGE_TAC;
          SUBSUMED_MAYCHANGE_TAC]
       ; ALL_TAC] THEN

      CONV_TAC (RATOR_CONV (RATOR_CONV (RAND_CONV (DEPTH_CONV (REWR_CONV xts_unread))))) THEN
      ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `ct:byte list` (fun src initial ->
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (1--3) THEN
      TAIL_DISPATCH_TAC THENL
      [ (* Case: len % 0x50 = 0x40 *)
        SUBGOAL_THEN `val (num_5blocks_adjusted:int64) * 0x50 + 0x40 <= val (len:int64)` ASSUME_TAC THENL
        [ UNDISCH_TAC `val (num_5blocks_adjusted:int64) * 0x50 + 0x40 = val (num_blocks_adjusted:int64)` THEN
          UNDISCH_TAC `val (num_blocks_adjusted:int64) <= val (len:int64)` THEN
          ARITH_TAC; ALL_TAC] THEN
        MP_TAC (SPECL [`ct_ptr:int64`; `num_5blocks_adjusted:int64`; `len:int64`; `ct:byte list`; `s3:armstate`] READ_TAIL4_LEMMA) THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (4--125) THEN
        XTSDEC_TAC `Q0:(armstate,int128)component`
          `val (num_5blocks_adjusted:int64) * 0x50` `val (num_5blocks_adjusted:int64) * 0x5` THEN
        XTSDEC_TAC `Q1:(armstate,int128)component`
          `val (num_5blocks_adjusted:int64) * 0x50 + 0x10` `val (num_5blocks_adjusted:int64) * 0x5 + 0x1` THEN
        XTSDEC_TAC `Q24:(armstate,int128)component`
          `val (num_5blocks_adjusted:int64) * 0x50 + 0x20` `val (num_5blocks_adjusted:int64) * 0x5 + 0x2` THEN
        XTSDEC_TAC `Q25:(armstate,int128)component`
          `val (num_5blocks_adjusted:int64) * 0x50 + 0x30` `val (num_5blocks_adjusted:int64) * 0x5 + 0x3` THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (126--133) THEN
        TWEAK_TAC `Q6:(armstate,int128)component` `val (num_5blocks_adjusted:int64) * 0x5 + 0x4` `val (num_5blocks_adjusted:int64) * 0x5 + 0x3` THEN

        (* The following lemmas are for NONSELFMODIFYING_STATE_UPDATE_TAC when store back to pt_ptr *)
        CHANGED_TAC (RULE_ASSUM_TAC(REWRITE_RULE
          [WORD_RULE `word_mul (word 0x50) num_5blocks_adjusted:int64 = word(0x50 * val num_5blocks_adjusted)`])) THEN
        CHANGED_TAC (RULE_ASSUM_TAC(REWRITE_RULE
          [WORD_RULE `!base m n. word_add (word_add base (word m)) (word n) = word_add base (word(m + n))`])) THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (134--134) THEN
        (* Need to simplify the expression for X1 after the first store instruction *)
        CHANGED_TAC (RULE_ASSUM_TAC(REWRITE_RULE
          [WORD_RULE `!base m n. word_add (word_add base (word m)) (word n) = word_add base (word(m + n))`])) THEN
        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (135--136) THEN
        XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[acc_len; acc_blocks] THEN REPEAT CONJ_TAC THEN
        TRY(CONV_TAC WORD_RULE) THEN
        (* The blocks just stored extend the correct output prefix. *)
        REPEAT DECRYPT_PREFIX_STEP_TAC THEN ASM_REWRITE_TAC[]
        ; ALL_TAC] THEN

      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (4--5) THEN
      TAIL_DISPATCH_TAC THENL
      [ (* Case: len % 0x50 = 0x30 *)
        SUBGOAL_THEN `val (num_5blocks_adjusted:int64) * 0x50 + 0x30 <= val (len:int64)` ASSUME_TAC THENL
        [ UNDISCH_TAC `val (num_5blocks_adjusted:int64) * 0x50 + 0x30 = val (num_blocks_adjusted:int64)` THEN
          UNDISCH_TAC `val (num_blocks_adjusted:int64) <= val (len:int64)` THEN
          ARITH_TAC; ALL_TAC] THEN
        MP_TAC (SPECL [`ct_ptr:int64`; `num_5blocks_adjusted:int64`; `len:int64`; `ct:byte list`; `s5:armstate`] READ_TAIL3_LEMMA) THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (6--97) THEN
        XTSDEC_TAC `Q0:(armstate,int128)component`
          `val (num_5blocks_adjusted:int64) * 0x50` `val (num_5blocks_adjusted:int64) * 0x5` THEN
        XTSDEC_TAC `Q1:(armstate,int128)component`
          `val (num_5blocks_adjusted:int64) * 0x50 + 0x10` `val (num_5blocks_adjusted:int64) * 0x5 + 0x1` THEN
        XTSDEC_TAC `Q24:(armstate,int128)component`
          `val (num_5blocks_adjusted:int64) * 0x50 + 0x20` `val (num_5blocks_adjusted:int64) * 0x5 + 0x2` THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (98--105) THEN
        TWEAK_TAC `Q6:(armstate,int128)component` `val (num_5blocks_adjusted:int64) * 0x5 + 0x3` `val (num_5blocks_adjusted:int64) * 0x5 + 0x2` THEN

        (* The following lemmas are for NONSELFMODIFYING_STATE_UPDATE_TAC when store back to pt_ptr *)
        RULE_ASSUM_TAC(REWRITE_RULE
          [WORD_RULE `word_mul (word 0x50) num_5blocks_adjusted:int64 = word(0x50 * val num_5blocks_adjusted)`]) THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (106--108) THEN
        XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[acc_len; acc_blocks] THEN REPEAT CONJ_TAC THEN
        TRY(CONV_TAC WORD_RULE) THEN
        (* The blocks just stored extend the correct output prefix. *)
        REPEAT DECRYPT_PREFIX_STEP_TAC THEN ASM_REWRITE_TAC[]
      ; ALL_TAC ] THEN

      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (6--7) THEN
      TAIL_DISPATCH_TAC THENL
      [ (* Case: len % 0x50 = 0x20 *)
        SUBGOAL_THEN `val (num_5blocks_adjusted:int64) * 0x50 + 0x20 <= val (len:int64)` ASSUME_TAC THENL
        [ UNDISCH_TAC `val (num_5blocks_adjusted:int64) * 0x50 + 0x20 = val (num_blocks_adjusted:int64)` THEN
          UNDISCH_TAC `val (num_blocks_adjusted:int64) <= val (len:int64)` THEN
          ARITH_TAC; ALL_TAC] THEN
        MP_TAC (SPECL [`ct_ptr:int64`; `num_5blocks_adjusted:int64`; `len:int64`; `ct:byte list`; `s7:armstate`] READ_TAIL2_LEMMA) THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (8--68) THEN
        XTSDEC_TAC `Q0:(armstate,int128)component`
          `val (num_5blocks_adjusted:int64) * 0x50` `val (num_5blocks_adjusted:int64) * 0x5` THEN
        XTSDEC_TAC `Q1:(armstate,int128)component`
          `val (num_5blocks_adjusted:int64) * 0x50 + 0x10` `val (num_5blocks_adjusted:int64) * 0x5 + 0x1` THEN

        (* The following lemmas are for NONSELFMODIFYING_STATE_UPDATE_TAC when store back to pt_ptr *)
        RULE_ASSUM_TAC(REWRITE_RULE
          [WORD_RULE `word_mul (word 0x50) num_5blocks_adjusted:int64 = word(0x50 * val num_5blocks_adjusted)`]) THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (69--77) THEN
        TWEAK_TAC `Q6:(armstate,int128)component` `val (num_5blocks_adjusted:int64) * 0x5 + 0x2` `val (num_5blocks_adjusted:int64) * 0x5 + 0x1` THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (78--78) THEN
        XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[acc_len; acc_blocks] THEN REPEAT CONJ_TAC THEN
        TRY(CONV_TAC WORD_RULE) THEN
        (* The blocks just stored extend the correct output prefix. *)
        REPEAT DECRYPT_PREFIX_STEP_TAC THEN ASM_REWRITE_TAC[]
      ; ALL_TAC] THEN

      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (8--9) THEN
      TAIL_DISPATCH_TAC THENL
      [ (* Case: len % 0x50 = 0x10 *)
        SUBGOAL_THEN `val (num_5blocks_adjusted:int64) * 0x50 + 0x10 <= val (len:int64)` ASSUME_TAC THENL
        [ UNDISCH_TAC `val (num_5blocks_adjusted:int64) * 0x50 + 0x10 = val (num_blocks_adjusted:int64)` THEN
          UNDISCH_TAC `val (num_blocks_adjusted:int64) <= val (len:int64)` THEN
          ARITH_TAC; ALL_TAC] THEN
        MP_TAC (SPECL [`ct_ptr:int64`; `num_5blocks_adjusted:int64`; `len:int64`; `ct:byte list`; `s9:armstate`] READ_TAIL1_LEMMA) THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (10--40) THEN
        XTSDEC_TAC `Q0:(armstate,int128)component`
          `val (num_5blocks_adjusted:int64) * 0x50` `val (num_5blocks_adjusted:int64) * 0x5` THEN

        (* The following lemmas are for NONSELFMODIFYING_STATE_UPDATE_TAC when store back to pt_ptr *)
        RULE_ASSUM_TAC(REWRITE_RULE
          [WORD_RULE `word_mul (word 0x50) num_5blocks_adjusted:int64 = word(0x50 * val num_5blocks_adjusted)`]) THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (41--49) THEN
        TWEAK_TAC `Q6:(armstate,int128)component` `val (num_5blocks_adjusted:int64) * 0x5 + 0x1` `val (num_5blocks_adjusted:int64) * 0x5` THEN

        ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (50--50) THEN
        XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[acc_len; acc_blocks] THEN REPEAT CONJ_TAC THEN
        TRY(CONV_TAC WORD_RULE) THEN
        (* The blocks just stored extend the correct output prefix. *)
        REPEAT DECRYPT_PREFIX_STEP_TAC THEN ASM_REWRITE_TAC[]
      ; ALL_TAC] THEN

      (* Case: len % 0x50 = 0 *)
      ARM_ACCSTEPS_TAC AES_XTS_DECRYPT_EXEC [] (10--10) THEN
      XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[acc_len; acc_blocks] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE
    ) ] (* End of loop invariant proof *)
    ; ALL_TAC] THEN

  MP_TAC CIPHER_STEALING_CORRECT THEN
  REWRITE_TAC [(REWRITE_CONV [aes_xts_decrypt_mc] THENC LENGTH_CONV) `LENGTH aes_xts_decrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; C_ARGUMENTS; SOME_FLAGS;
    NONOVERLAPPING_CLAUSES; byte_list_at;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `num_blocks:int64` THEN
  ASM_SIMP_TAC[]
);;

let AES_XTS_DECRYPT_SUBROUTINE_ROUNDKEYS_CORRECT = time prove
 (`!ct_ptr pt_ptr ct key1_ptr key2_ptr iv_ptr iv len
    k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e
    k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e
    pc stackpointer returnaddress.
    aligned 16 stackpointer
    /\ ALL (nonoverlapping (word_sub stackpointer (word 96), 96))
        [ (word pc, LENGTH aes_xts_decrypt_mc);
          (ct_ptr, val len); (key1_ptr, 244);
          (key2_ptr, 244); (iv_ptr, 16);
          (pt_ptr, val len)]
    /\ nonoverlapping (word pc, LENGTH aes_xts_decrypt_mc) (pt_ptr, val len)
    /\ (ct_ptr = pt_ptr \/ nonoverlapping (ct_ptr, val len) (pt_ptr, val len))
    /\ nonoverlapping (key1_ptr, 244) (pt_ptr, val len)
    /\ val len >= 16 /\ val len <= 2 EXP 24 /\ LENGTH ct = val len
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes_xts_decrypt_mc /\
         read PC s = word pc /\
         read SP s = stackpointer /\
         read X30 s = returnaddress /\
         C_ARGUMENTS [ct_ptr; pt_ptr; len; key1_ptr; key2_ptr; iv_ptr] s /\
         byte_list_at ct ct_ptr len s /\
         read(memory :> bytes128 iv_ptr) s = iv /\
         set_key_schedule s key1_ptr k00 k01 k02 k03 k04 k05 k06 k07 k08 k09 k0a k0b k0c k0d k0e /\
         set_key_schedule s key2_ptr k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e)
    (\s. read PC s = returnaddress /\
         byte_list_at (aes256_xts_decrypt ct (val len) iv
              [k00; k01; k02; k03; k04; k05; k06; k07; k08; k09; k0a; k0b; k0c; k0d; k0e]
              [k10; k11; k12; k13; k14; k15; k16; k17; k18; k19; k1a; k1b; k1c; k1d; k1e])
              pt_ptr len s
         )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [memory :> bytes(pt_ptr, val len);
                memory :> bytes(word_sub stackpointer (word 96), 96)])`,
  REWRITE_TAC[byte_list_at; set_key_schedule;
    fst AES_XTS_DECRYPT_EXEC] THEN
  (* ~pre_post_nsteps:(7,7): 7 instructions before and after program body
      for handling stack.
    96: the byte size occupied on stack for storing preserved registers *)
  ARM_ADD_RETURN_STACK_TAC
    ~pre_post_nsteps:(7,7) AES_XTS_DECRYPT_EXEC
    (REWRITE_RULE[byte_list_at; set_key_schedule;
      fst AES_XTS_DECRYPT_EXEC] AES_XTS_DECRYPT_CORRECT)
   `[X19; X20; X21; X22; D8; D9; D10; D11; D12; D13; D14; D15]` 96
  );;

(* The same over the two key schedules as lists of round keys, with the
   arguments and hypotheses in the order of the encrypt theorem. *)
let AES_XTS_DECRYPT_SUBROUTINE_CORRECT = prove
 (`!ctxt_p ptxt_p len key1_p key2_p iv_p ct_in iv key1 key2
    pc stackpointer returnaddress.
    aligned 16 stackpointer /\
    PAIRWISE nonoverlapping
    [(word_sub stackpointer (word 96), 96);
     (word pc, LENGTH aes_xts_decrypt_mc);
     (ptxt_p, val len);
     (iv_p, 16);
     (key1_p, 244);
     (key2_p, 244)] /\
    ALL (nonoverlapping (ctxt_p, val len))
        [(word_sub stackpointer (word 96), 96);
         (word pc, LENGTH aes_xts_decrypt_mc);
         (iv_p, 16);
         (key1_p, 244);
         (key2_p, 244)] /\
    (ctxt_p = ptxt_p \/ nonoverlapping (ctxt_p, val len) (ptxt_p, val len)) /\
    val len >= 16 /\ val len <= 2 EXP 24 /\ LENGTH ct_in = val len
  ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aes_xts_decrypt_mc /\
           read PC s = word pc /\
           read SP s = stackpointer /\
           read X30 s = returnaddress /\
           C_ARGUMENTS [ctxt_p; ptxt_p; len; key1_p; key2_p; iv_p] s /\
           byte_list_at ct_in ctxt_p len s /\
           read(memory :> bytes128 iv_p) s = iv /\
           wordlist_from_memory(key1_p, 15) s = key1 /\
           read(memory :> bytes32(word_add key1_p (word 240))) s = word 14 /\
           wordlist_from_memory(key2_p, 15) s = key2 /\
           read(memory :> bytes32(word_add key2_p (word 240))) s = word 14)
      (\s. read PC s = returnaddress /\
           byte_list_at (aes256_xts_decrypt ct_in (val len) iv key1 key2)
                        ptxt_p len s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
       MAYCHANGE [memory :> bytes(ptxt_p, val len);
                  memory :> bytes(word_sub stackpointer (word 96), 96)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN XTS_KEY_LISTS_TAC THEN
  MP_TAC(SPECL
    [`ctxt_p:int64`; `ptxt_p:int64`; `ct_in:byte list`; `key1_p:int64`;
     `key2_p:int64`; `iv_p:int64`; `iv:int128`; `len:int64`;
     `k1_0:int128`; `k1_1:int128`; `k1_2:int128`; `k1_3:int128`; `k1_4:int128`;
       `k1_5:int128`; `k1_6:int128`; `k1_7:int128`; `k1_8:int128`; `k1_9:int128`;
       `k1_10:int128`; `k1_11:int128`; `k1_12:int128`; `k1_13:int128`; `k1_14:int128`;
     `k2_0:int128`; `k2_1:int128`; `k2_2:int128`; `k2_3:int128`; `k2_4:int128`;
       `k2_5:int128`; `k2_6:int128`; `k2_7:int128`; `k2_8:int128`; `k2_9:int128`;
       `k2_10:int128`; `k2_11:int128`; `k2_12:int128`; `k2_13:int128`; `k2_14:int128`;
     `pc:num`; `stackpointer:int64`; `returnaddress:int64`]
    AES_XTS_DECRYPT_SUBROUTINE_ROUNDKEYS_CORRECT) THEN
  ANTS_TAC THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN
    MESON_TAC[NONOVERLAPPING_SYM];
    XTS_KEY_PRECONDITION_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(*                                                                           *)
(* The number of rounds in the key2 schedule (the int at offset 240 of the   *)
(* key structure) controls the loop that encrypts the IV, so it is fixed to  *)
(* its AES-256 value 14 in the precondition; without that, the event trace   *)
(* would depend on memory contents and the key2 reads could leave the        *)
(* structure. Everything else depends only on the length: whether there is a *)
(* partial last block (in which case one full block is held back for cipher  *)
(* stealing), the dispatch on the number of blocks, the 5-block main loop,   *)
(* the 1-4 block tails and the byte loop of cipher stealing. Unlike the      *)
(* functional correctness theorem, which needs 16 <= len <= 2^24, the safety *)
(* theorem has no length hypothesis. The only early exit is the signed test  *)
(* len < 16 at entry, which lengths below 16 and lengths of 2^63 or more     *)
(* take. Every other length, those above 2^24 included, runs the cipher, and *)
(* the theorem covers it too.                                                *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

needs "arm/proofs/utils/aes_xts_safety.ml";;

(* Decryption of one to four blocks before the final (tail) part; b says
   whether there is a partial last block, in which case one block is held
   back for cipher stealing.                                                *)

let AES_XTS_DEC_SHORT_TAC b k n =
  let d = if b then k + 1 else k in
  let dth = mk_eq(`val (len:int64) DIV 16`, mk_small_numeral d) in
  let NUM_CONV = ONCE_DEPTH_CONV NUM_SUB_CONV THENC ONCE_DEPTH_CONV NUM_MULT_CONV in
  SUBGOAL_THEN dth ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC (mk_binary "-" (`val (len:int64)`, mk_small_numeral (16 * d))) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME dth]) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_CONV) THEN
  CONV_TAC NUM_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  (if k = 0 then ALL_TAC else
   AES_XTS_NARROW_FRAME_TAC
    (subst [mk_small_numeral (16 * k), `n:num`]
       `MAYCHANGE [memory :> bytes (pt_ptr:int64,n)]`)) THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (1--2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[AES_XTS_BLT_LEMMA;
    ASSUME `~(ival (len:int64) < &16)`]) THEN
  (if b then
     ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (3--92) THEN
     RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV WORD_REDUCE_CONV)) THEN
     ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (93--n)
   else ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (3--n)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  AES_XTS_DISCHARGE_TAC;;

(* The 0 to 4 blocks left after the main loop, with q blocks in total.      *)

let AES_XTS_DEC_AFTER_TAC qt k n =
  let inst t = subst [qt,`q:num`] t in
  REWRITE_TAC[ASSUME (inst `16 * q - 80 * q DIV 5 = 16 * q MOD 5`)] THEN
  REWRITE_TAC[ASSUME (inst `16 * q = 80 * q DIV 5 + 16 * q MOD 5`)] THEN
  ASM_REWRITE_TAC[SUB_REFL; ADD_CLAUSES; ARITH_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  (if k = 0 then ALL_TAC else
   SUBGOAL_THEN
    (subst [mk_small_numeral (16 * k), `n:num`]
       (inst `80 * q DIV 5 + n <= val (len:int64)`))
   ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   AES_XTS_NARROW_FRAME_TAC
    (subst [mk_small_numeral (16 * k), `n:num`]
       (inst `MAYCHANGE [memory :> bytes (word_add pt_ptr
                          (word (80 * q DIV 5)),n)]`))) THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (1--n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  AES_XTS_PEEL_TAC THEN AES_XTS_DISCHARGE_TAC;;

(* At least five blocks before the final part: the 5-block main loop.       *)

let AES_XTS_DEC_LONG_TAC b qt npre =
  let inst t = subst [qt,`q:num`] t in
  let lim = mk_small_numeral (if b then 96 else 80) in
  SUBGOAL_THEN (inst `80 <= 16 * q /\ 16 * q <= val (len:int64)`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [lim; `val (len:int64)`; `16`] DIV_MONO) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      MP_TAC(SPECL [`val (len:int64)`; `16`] (CONJUNCT2 DIVISION_SIMP)) THEN
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN (inst `(16 * q) DIV 80 = q DIV 5`) ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `80 = 16 * 5`; GSYM DIV_DIV] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN (inst `val (word (16 * q):int64) = 16 * q`) ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
   `80 <= n ==> ~(n < 32) /\ ~(n < 48) /\ ~(n < 64) /\ ~(n < 80)`)) THEN
  ENSURES_EVENTS_WHILE_UP2_TAC (inst `q DIV 5`) `pc + 0x170` `pc + 0x464`
   (inst `\i s. read X0 s = word_add ct_ptr (word (80 * i)) /\
                read X1 s = word_add pt_ptr (word (80 * i)) /\
                read X2 s = (word (16 * q - 80 * i):int64) /\
                read X8 s = (word (q DIV 5 - i):int64) /\
                read X19 s = (word 0x87:int64) /\
                read X21 s = (word (val (len:int64) MOD 16):int64)`) THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[DIV_EQ_0; ARITH_EQ] THEN ASM_ARITH_TAC;

    (*** Loop pre-leg ***)

    REWRITE_TAC[MULT_CLAUSES; SUB_0; ENUMERATEL_APPEND_ZERO; WORD_ADD_0] THEN
    SUBGOAL_THEN
     (inst `word_ushr (word (((16 * q) * 14757395258967641293) DIV 2 EXP 64):int64)
                      6 = word (q DIV 5)`)
    ASSUME_TAC THENL
     [REWRITE_TAC[word_ushr] THEN
      MP_TAC(SPEC (inst `16 * q`) UDIV_OPT_THM) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ANTS_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    (if b then
       SUBGOAL_THEN (inst `~(ival (word (16 * q):int64) < &16)`) ASSUME_TAC THENL
        [SUBGOAL_THEN (inst `ival (word (16 * q):int64) = &(16 * q)`)
         SUBST1_TAC THENL
          [MATCH_MP_TAC IVAL_WORD_LT THEN ASM_ARITH_TAC;
           REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC];
         ALL_TAC]
     else ALL_TAC) THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (1--2) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[AES_XTS_BLT_LEMMA;
      ASSUME `~(ival (len:int64) < &16)`]) THEN
    (if b then
       ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (3--92) THEN
       SAFETY_REWRITE_READS_TAC ["PC"; "events"]
        [AES_XTS_BLT_LEMMA; ASSUME (inst `~(ival (word (16 * q):int64) < &16)`)] THEN
       ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (93--npre)
     else ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (3--npre)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    AES_XTS_DISCHARGE_TAC;

    (*** Loop body: five blocks ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN (inst `i + 1 <= q DIV 5`) ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (inst `80 * (i + 1) <= 16 * q /\ 80 * (i + 1) <= val (len:int64)`)
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [inst `16 * q`; `80`] (CONJUNCT2 DIVISION_SIMP)) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    AES_XTS_NARROW_FRAME_TAC
     `MAYCHANGE [memory :> bytes128 (word_add pt_ptr (word (80 * i)));
                 memory :> bytes128 (word_add pt_ptr (word (80 * i + 16)));
                 memory :> bytes128 (word_add pt_ptr (word (80 * i + 32)));
                 memory :> bytes128 (word_add pt_ptr (word (80 * i + 48)));
                 memory :> bytes128 (word_add pt_ptr (word (80 * i + 64)))]` THEN
    SUBGOAL_THEN
     (inst `word_sub (word (q DIV 5 - i)) (word 1):int64 = word (q DIV 5 - (i + 1))`)
    ASSUME_TAC THENL
     [SUBGOAL_THEN (inst `q DIV 5 - i = (q DIV 5 - (i + 1)) + 1`)
      SUBST1_TAC THENL [ASM_ARITH_TAC; CONV_TAC WORD_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (inst `word_sub (word (16 * q - 80 * i)) (word 80):int64 =
            word (16 * q - 80 * (i + 1))`)
    ASSUME_TAC THENL
     [SUBGOAL_THEN (inst `16 * q - 80 * i = (16 * q - 80 * (i + 1)) + 80`)
      SUBST1_TAC THENL [ASM_ARITH_TAC; CONV_TAC WORD_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (inst `(~(val (word (q DIV 5 - (i + 1)):int64) = 0) <=> i + 1 < q DIV 5)`)
    ASSUME_TAC THENL
     [SUBGOAL_THEN (inst `val (word (q DIV 5 - (i + 1)):int64) = q DIV 5 - (i + 1)`)
      SUBST1_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (1--189) THEN
    SAFETY_REWRITE_READS_TAC ["X0"; "X1"]
     [WORD_RULE `word_add (word_add (p:int64) (word (80 * i))) (word 80) =
                 word_add p (word (80 * (i + 1)))`] THEN
    SAFETY_REWRITE_READS_TAC ["PC"] [SAFETY_COND_WORD_LIFT] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    AES_XTS_DISCHARGE_TAC;

    (*** Loop post-leg: dispatch on the number of remaining blocks ***)

    SUBGOAL_THEN (inst `16 * q = 80 * q DIV 5 + 16 * q MOD 5`) ASSUME_TAC THENL
     [MP_TAC(SPECL [qt; `5`] (CONJUNCT2 DIVISION_SIMP)) THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (inst `16 * q - 80 * q DIV 5 = 16 * q MOD 5`) ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     (inst `q MOD 5 = 4 \/ q MOD 5 = 3 \/ q MOD 5 = 2 \/ q MOD 5 = 1 \/ q MOD 5 = 0`)
    MP_TAC THENL
     [MP_TAC(SPECL [qt; `5`] MOD_LT_EQ) THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THENL
     [AES_XTS_DEC_AFTER_TAC qt 4 135; AES_XTS_DEC_AFTER_TAC qt 3 107;
      AES_XTS_DEC_AFTER_TAC qt 2 77; AES_XTS_DEC_AFTER_TAC qt 1 49;
      AES_XTS_DEC_AFTER_TAC qt 0 9]];;

let AES_XTS_DECRYPT_SAFE = time prove
 (`exists f_events.
       forall e ct_ptr pt_ptr len key1_ptr key2_ptr iv_ptr pc.
           nonoverlapping (word pc,LENGTH aes_xts_decrypt_mc) (pt_ptr,val len) /\
           nonoverlapping (key1_ptr, 244) (pt_ptr,val len)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) aes_xts_decrypt_mc /\
                    read PC s = word (pc + 28) /\
                    C_ARGUMENTS [ct_ptr; pt_ptr; len; key1_ptr; key2_ptr; iv_ptr] s /\
                    read(memory :> bytes32(word_add key2_ptr (word 240))) s =
                    word 14 /\
                    read events s = e)
               (\s. read PC s = word (pc + 2904) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc /\
                         memaccess_inbounds e2
                         [ct_ptr,val len; key1_ptr,244; key2_ptr,244;
                          iv_ptr,16; pt_ptr,val len]
                         [pt_ptr,val len]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X19; X20; X21; X22] ,,
                MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
                MAYCHANGE [memory :> bytes (pt_ptr,val len)])`,
  CONCRETIZE_F_EVENTS_TAC
   `\(ct_ptr:int64) (key1_ptr:int64) (key2_ptr:int64) (iv_ptr:int64)
     (pt_ptr:int64) (len:int64) (pc:num).
      if ival len < &16
      then f_ev_abort ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
      else if val len MOD 16 = 0 then
       APPEND (f_ev_exit ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc)
        (if val len < 32 then f_ev_at1 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
         else if val len < 48
         then f_ev_at2 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
         else if val len < 64
         then f_ev_at3 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
         else if val len < 80
         then f_ev_at4 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
         else
         APPEND
          (if (val len DIV 16) MOD 5 = 4
           then f_ev_aa4 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
           else if (val len DIV 16) MOD 5 = 3
           then f_ev_aa3 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
           else if (val len DIV 16) MOD 5 = 2
           then f_ev_aa2 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
           else if (val len DIV 16) MOD 5 = 1
           then f_ev_aa1 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
           else f_ev_aa0 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc)
          (APPEND
            (ENUMERATEL ((val len DIV 16) DIV 5)
               (f_ev_aloop ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc))
            (f_ev_apre ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc)))
      else
       APPEND
        (APPEND (f_ev_cspost ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc)
          (APPEND
            (ENUMERATEL (val len MOD 16)
               (f_ev_csloop ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc))
            (f_ev_cspre ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc)))
        (if val len < 32 then f_ev_b0 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
         else if val len < 48
         then f_ev_bt1 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
         else if val len < 64
         then f_ev_bt2 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
         else if val len < 80
         then f_ev_bt3 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
         else if val len < 96
         then f_ev_bt4 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
         else
         APPEND
          (if (val len DIV 16 - 1) MOD 5 = 4
           then f_ev_ba4 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
           else if (val len DIV 16 - 1) MOD 5 = 3
           then f_ev_ba3 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
           else if (val len DIV 16 - 1) MOD 5 = 2
           then f_ev_ba2 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
           else if (val len DIV 16 - 1) MOD 5 = 1
           then f_ev_ba1 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc
           else f_ev_ba0 ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc)
          (APPEND
            (ENUMERATEL ((val len DIV 16 - 1) DIV 5)
               (f_ev_bloop ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc))
            (f_ev_bpre ct_ptr key1_ptr key2_ptr iv_ptr pt_ptr len pc)))
      :(uarch_event) list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`ct_ptr:int64`; `pt_ptr:int64`; `len:int64`; `key1_ptr:int64`;
    `key2_ptr:int64`; `iv_ptr:int64`; `pc:num`] THEN
  REWRITE_TAC[fst AES_XTS_DECRYPT_EXEC] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN

  (*** Length below one block (as a signed number): straight to the exit ***)

  ASM_CASES_TAC `ival (len:int64) < &16` THENL
   [ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (1--2) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[AES_XTS_BLT_LEMMA]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `ival (len:int64) < &16`]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP AES_XTS_LEN_BOUND_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `len:int64` NUM_BLOCKS_TO_VAL) THEN DISCH_TAC THEN
  MP_TAC(SPEC `len:int64` AES_XTS_TAIL_LEMMA) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `16 <= 16 * val (len:int64) DIV 16 /\
    16 * val len DIV 16 + val len MOD 16 = val len /\
    val len MOD 16 < 16`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`val (len:int64)`; `16`] (CONJUNCT2 DIVISION_SIMP)) THEN
    MP_TAC(SPECL [`val (len:int64)`; `16`] MOD_LT_EQ) THEN
    MP_TAC(SPECL [`16`; `val (len:int64)`; `16`] DIV_MONO) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `val (len:int64) MOD 16` AES_XTS_TAIL_AND_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `val (len:int64) MOD 16 = 0` THENL
   [(*** Whole number of blocks: no cipher stealing ***)

    ASM_REWRITE_TAC[] THEN
    ENSURES_EVENTS_SEQUENCE_TAC `pc + 0xa0c`
     `\s. read X0 s = word_add ct_ptr (word (16 * (val (len:int64) DIV 16))) /\
          read X1 s = word_add pt_ptr (word (16 * (val len DIV 16))) /\
          read X21 s = (word (val len MOD 16):int64)` THEN
    CONJ_TAC THENL
     [ASM_CASES_TAC `val (len:int64) < 80` THENL
       [ASM_CASES_TAC `val (len:int64) < 32` THENL
         [AES_XTS_DEC_SHORT_TAC false 1 136; ALL_TAC] THEN
        ASM_CASES_TAC `val (len:int64) < 48` THENL
         [AES_XTS_DEC_SHORT_TAC false 2 168; ALL_TAC] THEN
        ASM_CASES_TAC `val (len:int64) < 64` THENL
         [AES_XTS_DEC_SHORT_TAC false 3 208; AES_XTS_DEC_SHORT_TAC false 4 246];
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
         `~(n < 80) ==> ~(n < 32) /\ ~(n < 48) /\ ~(n < 64)`)) THEN
        ASM_REWRITE_TAC[] THEN
        AES_XTS_DEC_LONG_TAC false `val (len:int64) DIV 16` 122];
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
      ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (1--2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      AES_XTS_DISCHARGE_TAC];

    (*** Partial last block: hold one full block back for cipher stealing ***)

    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `word_sub (word (16 * val (len:int64) DIV 16)) (word 16):int64 =
      word (16 * (val len DIV 16 - 1))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `16 * val (len:int64) DIV 16 = 16 * (val len DIV 16 - 1) + 16`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; CONV_TAC WORD_RULE];
      ALL_TAC] THEN
    ENSURES_EVENTS_SEQUENCE_TAC `pc + 0xa0c`
     `\s. read X0 s = word_add ct_ptr (word (16 * (val (len:int64) DIV 16 - 1))) /\
          read X1 s = word_add pt_ptr (word (16 * (val len DIV 16 - 1))) /\
          read X21 s = (word (val len MOD 16):int64)` THEN
    CONJ_TAC THENL
     [ASM_CASES_TAC `val (len:int64) < 32` THENL
       [AES_XTS_DEC_SHORT_TAC true 0 92; ALL_TAC] THEN
      ASM_CASES_TAC `val (len:int64) < 96` THENL
       [ASM_CASES_TAC `val (len:int64) < 48` THENL
         [AES_XTS_DEC_SHORT_TAC true 1 139; ALL_TAC] THEN
        ASM_CASES_TAC `val (len:int64) < 64` THENL
         [AES_XTS_DEC_SHORT_TAC true 2 171; ALL_TAC] THEN
        ASM_CASES_TAC `val (len:int64) < 80` THENL
         [AES_XTS_DEC_SHORT_TAC true 3 211; AES_XTS_DEC_SHORT_TAC true 4 249];
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
         `~(n < 96) ==> ~(n < 32) /\ ~(n < 48) /\ ~(n < 64) /\ ~(n < 80)`)) THEN
        ASM_REWRITE_TAC[] THEN
        AES_XTS_DEC_LONG_TAC true `val (len:int64) DIV 16 - 1` 125];

      (*** Cipher stealing ***)

    SUBGOAL_THEN
     `word_add (word_add ct_ptr (word (16 * (val (len:int64) DIV 16 - 1)))) (word 16):int64 =
      word_add ct_ptr (word (16 * val len DIV 16)) /\
      word_add (word_add pt_ptr (word (16 * (val len DIV 16 - 1)))) (word 16):int64 =
      word_add pt_ptr (word (16 * val len DIV 16))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `16 * val (len:int64) DIV 16 = 16 * (val len DIV 16 - 1) + 16`
      SUBST1_TAC THENL [ASM_ARITH_TAC; CONJ_TAC THEN CONV_TAC WORD_RULE];
      ALL_TAC] THEN
    ENSURES_EVENTS_WHILE_UP2_TAC `val (len:int64) MOD 16` `pc + 0xac0` `pc + 0xad8`
     `\i s. read X1 s = word_add pt_ptr (word (16 * (val (len:int64) DIV 16 - 1))) /\
            read X20 s = word_add ct_ptr (word (16 * val len DIV 16)) /\
            read X13 s = word_add pt_ptr (word (16 * val len DIV 16)) /\
            read X21 s = (word (val len MOD 16 - i):int64)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];

      REWRITE_TAC[SUB_0; ENUMERATEL_APPEND_ZERO] THEN
      AES_XTS_NARROW_FRAME_TAC
       `MAYCHANGE [memory :> bytes128
         (word_add pt_ptr (word (16 * (val (len:int64) DIV 16 - 1))))]` THEN
      ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
      ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (1--45) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      AES_XTS_DISCHARGE_TAC;

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      AES_XTS_CS_BODY_TAC AES_XTS_DECRYPT_EXEC `pt_ptr:int64`
        `16 * (val (len:int64) DIV 16 - 1)`;

      AES_XTS_NARROW_FRAME_TAC
       `MAYCHANGE [memory :> bytes128
         (word_add pt_ptr (word (16 * (val (len:int64) DIV 16 - 1))))]` THEN
      ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
      ARM_STEPS_TAC AES_XTS_DECRYPT_EXEC (1--32) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      AES_XTS_DISCHARGE_TAC]]]);;

let AES_XTS_DECRYPT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e ctxt_p ptxt_p len key1_p key2_p iv_p pc stackpointer
              returnaddress.
           aligned 16 stackpointer /\
           PAIRWISE nonoverlapping
           [(word_sub stackpointer (word 96),96);
            (word pc,LENGTH aes_xts_decrypt_mc); (ptxt_p,val len);
            (iv_p,16); (key1_p,244); (key2_p,244)] /\
           ALL (nonoverlapping (ctxt_p,val len))
               [(word_sub stackpointer (word 96),96);
                (word pc,LENGTH aes_xts_decrypt_mc); (iv_p,16);
                (key1_p,244); (key2_p,244)] /\
           (ctxt_p = ptxt_p \/
            nonoverlapping (ctxt_p,val len) (ptxt_p,val len))
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) aes_xts_decrypt_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [ctxt_p; ptxt_p; len; key1_p; key2_p; iv_p] s /\
                    read(memory :> bytes32(word_add key2_p (word 240))) s =
                    word 14 /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events ctxt_p key1_p key2_p iv_p ptxt_p len pc
                              (word_sub stackpointer (word 96))
                              returnaddress /\
                         memaccess_inbounds e2
                         [ctxt_p,val len; key1_p,244; key2_p,244; iv_p,16;
                          ptxt_p,val len; word_sub stackpointer (word 96),96]
                         [ptxt_p,val len; word_sub stackpointer (word 96),96]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(ptxt_p,val len);
                           memory :> bytes(word_sub stackpointer (word 96),96)])`,
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(7,7) AES_XTS_DECRYPT_EXEC
    AES_XTS_DECRYPT_SAFE
    `[X19; X20; X21; X22; D8; D9; D10; D11; D12; D13; D14; D15]` 96 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
