(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)
(* ========================================================================= *)
(* AES-256-XTS encryption.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/utils/aes_xts_common.ml";;

(* print_literal_from_elf "arm/aes-xts/aes_xts_encrypt.o";; *)
let aes256_xts_encrypt_mc = define_assert_from_elf "aes256_xts_encrypt_mc" "arm/aes-xts/aes_xts_encrypt.o"
[
  0xd10183ff;       (* arm_SUB SP SP (rvalue (word 0x60)) *)
  0x6d0227e8;       (* arm_STP D8 D9 SP (Immediate_Offset (iword (&0x20))) *)
  0x6d032fea;       (* arm_STP D10 D11 SP (Immediate_Offset (iword (&0x30))) *)
  0x6d0437ec;       (* arm_STP D12 D13 SP (Immediate_Offset (iword (&0x40))) *)
  0x6d053fee;       (* arm_STP D14 D15 SP (Immediate_Offset (iword (&0x50))) *)
  0xa90053f3;       (* arm_STP X19 X20 SP (Immediate_Offset (iword (&0x0))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&0x10))) *)
  0xf100405f;       (* arm_CMP X2 (rvalue (word 0x10)) *)
  0x5400536b;       (* arm_BLT (word 0xa6c) *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)

  (* // Lxts_enc_big_size: *)
  0x92400c55;       (* arm_AND X21 X2 (rvalue (word 0xf)) *)
  0x927cec42;       (* arm_AND X2 X2 (rvalue (word 0xfffffffffffffff0)) *)

  (* // Firstly, encrypt the iv with key2 *)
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

  (* Load key schedule *)
  (* pc + 0x80 *)
  0xaa0303e7;       (* arm_MOV X7 X3 *)
  0x4cdfa8f0;       (* arm_LDP Q16 Q17 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8ec;       (* arm_LDP Q12 Q13 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8ee;       (* arm_LDP Q14 Q15 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8e4;       (* arm_LDP Q4 Q5 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8f2;       (* arm_LDP Q18 Q19 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8f4;       (* arm_LDP Q20 Q21 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4cdfa8f6;       (* arm_LDP Q22 Q23 X7 (Postimmediate_Offset (word 0x20)) *)
  0x4c4078e7;       (* arm_LDR Q7 X7 No_Offset *)

  (* Lxts_enc: *)
  (* pc + 0xa4 *)
  0x528010f3;       (* arm_MOV W19 (rvalue (word 0x87)) *)
  0xf100805f;       (* arm_CMP X2 (rvalue (word 0x20)) *)
  0x54004463;       (* arm_BCC (word 0x88c) *)
  0x9e6600c9;       (* arm_FMOV_FtoI X9 Q6 0x0 0x40 *)
  0x9eae00ca;       (* arm_FMOV_FtoI X10 Q6 0x1 0x40 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670128;       (* arm_FMOV_ItoF Q8 X9 0x0 *)
  0x9eaf0148;       (* arm_FMOV_ItoF Q8 X10 0x1 *)
  0xf100c05f;       (* arm_CMP X2 (rvalue (word 0x30)) *)
  0x54003a43;       (* arm_BCC (word 0x748) *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670129;       (* arm_FMOV_ItoF Q9 X9 0x0 *)
  0x9eaf0149;       (* arm_FMOV_ItoF Q9 X10 0x1 *)
  0xf101005f;       (* arm_CMP X2 (rvalue (word 0x40)) *)
  0x54002c63;       (* arm_BCC (word 0x58c) *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e67012a;       (* arm_FMOV_ItoF Q10 X9 0x0 *)
  0x9eaf014a;       (* arm_FMOV_ItoF Q10 X10 0x1 *)
  0xf101405f;       (* arm_CMP X2 (rvalue (word 0x50)) *)
  0x54001a63;       (* arm_BCC (word 0x34c) *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e67012b;       (* arm_FMOV_ItoF Q11 X9 0x0 *)
  0x9eaf014b;       (* arm_FMOV_ItoF Q11 X10 0x1 *)
  0xb202e7e8;       (* arm_MOV X8 (rvalue (word 0xcccccccccccccccc)) *)
  0xf29999a8;       (* arm_MOVK X8 (word 0xcccd) 0x0 *)
  0x9bc87c48;       (* arm_UMULH X8 X2 X8 *)
  0xd346fd08;       (* arm_LSR X8 X8 0x6 *)

  (* .Loop5x_xts_enc: *)
  (* pc + 0x140 *)
  0xacc28400;       (* arm_LDP Q0 Q1 X0 (Postimmediate_Offset (iword (&0x50))) *)
  0xad7ee418;       (* arm_LDP Q24 Q25 X0 (Immediate_Offset (iword (-- &0x30))) *)
  0x3cdf001a;       (* arm_LDR Q26 X0 (Immediate_Offset (word 0xfffffffffffffff0)) *)
  0x6e301cc2;       (* arm_EOR_VEC Q2 Q6 Q16 0x80 *)
  0x6e301d03;       (* arm_EOR_VEC Q3 Q8 Q16 0x80 *)
  0x6e301d3b;       (* arm_EOR_VEC Q27 Q9 Q16 0x80 *)
  0x6e301d5c;       (* arm_EOR_VEC Q28 Q10 Q16 0x80 *)
  0x6e301d7d;       (* arm_EOR_VEC Q29 Q11 Q16 0x80 *)
  0x4e284840;       (* arm_AESE Q0 Q2 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284861;       (* arm_AESE Q1 Q3 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284b78;       (* arm_AESE Q24 Q27 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284b99;       (* arm_AESE Q25 Q28 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284bba;       (* arm_AESE Q26 Q29 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x6e271cc2;       (* arm_EOR_VEC Q2 Q6 Q7 0x80 *)
  0x6e271d03;       (* arm_EOR_VEC Q3 Q8 Q7 0x80 *)
  0x6e271d3b;       (* arm_EOR_VEC Q27 Q9 Q7 0x80 *)
  0x6e271d5c;       (* arm_EOR_VEC Q28 Q10 Q7 0x80 *)
  0x6e271d7d;       (* arm_EOR_VEC Q29 Q11 Q7 0x80 *)
  0x4e284a20;       (* arm_AESE Q0 Q17 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a21;       (* arm_AESE Q1 Q17 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a38;       (* arm_AESE Q24 Q17 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a39;       (* arm_AESE Q25 Q17 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284a3a;       (* arm_AESE Q26 Q17 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670126;       (* arm_FMOV_ItoF Q6 X9 0x0 *)
  0x9eaf0146;       (* arm_FMOV_ItoF Q6 X10 0x1 *)
  0x4e284980;       (* arm_AESE Q0 Q12 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284981;       (* arm_AESE Q1 Q12 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284998;       (* arm_AESE Q24 Q12 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284999;       (* arm_AESE Q25 Q12 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e28499a;       (* arm_AESE Q26 Q12 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670128;       (* arm_FMOV_ItoF Q8 X9 0x0 *)
  0x9eaf0148;       (* arm_FMOV_ItoF Q8 X10 0x1 *)
  0x4e2849a0;       (* arm_AESE Q0 Q13 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849a1;       (* arm_AESE Q1 Q13 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849b8;       (* arm_AESE Q24 Q13 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2849b9;       (* arm_AESE Q25 Q13 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e2849ba;       (* arm_AESE Q26 Q13 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670129;       (* arm_FMOV_ItoF Q9 X9 0x0 *)
  0x9eaf0149;       (* arm_FMOV_ItoF Q9 X10 0x1 *)
  0x4e2849c0;       (* arm_AESE Q0 Q14 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849c1;       (* arm_AESE Q1 Q14 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849d8;       (* arm_AESE Q24 Q14 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2849d9;       (* arm_AESE Q25 Q14 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e2849da;       (* arm_AESE Q26 Q14 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e67012a;       (* arm_FMOV_ItoF Q10 X9 0x0 *)
  0x9eaf014a;       (* arm_FMOV_ItoF Q10 X10 0x1 *)
  0x4e2849e0;       (* arm_AESE Q0 Q15 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849e1;       (* arm_AESE Q1 Q15 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849f8;       (* arm_AESE Q24 Q15 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2849f9;       (* arm_AESE Q25 Q15 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e2849fa;       (* arm_AESE Q26 Q15 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e67012b;       (* arm_FMOV_ItoF Q11 X9 0x0 *)
  0x9eaf014b;       (* arm_FMOV_ItoF Q11 X10 0x1 *)
  0x4e284880;       (* arm_AESE Q0 Q4 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284881;       (* arm_AESE Q1 Q4 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284898;       (* arm_AESE Q24 Q4 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284899;       (* arm_AESE Q25 Q4 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e28489a;       (* arm_AESE Q26 Q4 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e2848a0;       (* arm_AESE Q0 Q5 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2848a1;       (* arm_AESE Q1 Q5 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2848b8;       (* arm_AESE Q24 Q5 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2848b9;       (* arm_AESE Q25 Q5 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e2848ba;       (* arm_AESE Q26 Q5 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284a40;       (* arm_AESE Q0 Q18 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a41;       (* arm_AESE Q1 Q18 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a58;       (* arm_AESE Q24 Q18 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a59;       (* arm_AESE Q25 Q18 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284a5a;       (* arm_AESE Q26 Q18 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284a60;       (* arm_AESE Q0 Q19 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a61;       (* arm_AESE Q1 Q19 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a78;       (* arm_AESE Q24 Q19 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a79;       (* arm_AESE Q25 Q19 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284a7a;       (* arm_AESE Q26 Q19 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284a80;       (* arm_AESE Q0 Q20 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a81;       (* arm_AESE Q1 Q20 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a98;       (* arm_AESE Q24 Q20 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a99;       (* arm_AESE Q25 Q20 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284a9a;       (* arm_AESE Q26 Q20 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284aa0;       (* arm_AESE Q0 Q21 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284aa1;       (* arm_AESE Q1 Q21 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284ab8;       (* arm_AESE Q24 Q21 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284ab9;       (* arm_AESE Q25 Q21 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284aba;       (* arm_AESE Q26 Q21 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284ac0;       (* arm_AESE Q0 Q22 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284ac1;       (* arm_AESE Q1 Q22 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284ad8;       (* arm_AESE Q24 Q22 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284ad9;       (* arm_AESE Q25 Q22 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284ada;       (* arm_AESE Q26 Q22 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284ae0;       (* arm_AESE Q0 Q23 *)
  0x4e284ae1;       (* arm_AESE Q1 Q23 *)
  0x4e284af8;       (* arm_AESE Q24 Q23 *)
  0x4e284af9;       (* arm_AESE Q25 Q23 *)
  0x4e284afa;       (* arm_AESE Q26 Q23 *)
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

  (* .Loop5x_enc_after: *)
  (* pc +  0x434 *)
  0xf101005f;       (* arm_CMP X2 (rvalue (word 0x40)) *)
  0x54000140;       (* arm_BEQ (word 0x28) *)
  0xf100c05f;       (* arm_CMP X2 (rvalue (word 0x30)) *)
  0x54001200;       (* arm_BEQ (word 0x240) *)
  0xf100805f;       (* arm_CMP X2 (rvalue (word 0x20)) *)
  0x54001ea0;       (* arm_BEQ (word 0x3d4) *)
  0xf100405f;       (* arm_CMP X2 (rvalue (word 0x10)) *)
  0x54002740;       (* arm_BEQ (word 0x4e8) *)
  0x14000163;       (* arm_B (word 0x58c) *)
  0xd503201f;       (* arm_NOP *)
  0xd503201f;       (* arm_NOP *)
  0x4cdf7000;       (* arm_LDR Q0 X0 (Postimmediate_Offset (word 0x10)) *)
  0x4cdf7001;       (* arm_LDR Q1 X0 (Postimmediate_Offset (word 0x10)) *)
  0x4cdf7018;       (* arm_LDR Q24 X0 (Postimmediate_Offset (word 0x10)) *)
  0x4cdf7019;       (* arm_LDR Q25 X0 (Postimmediate_Offset (word 0x10)) *)
  0x6e301cc2;       (* arm_EOR_VEC Q2 Q6 Q16 0x80 *)
  0x6e301d03;       (* arm_EOR_VEC Q3 Q8 Q16 0x80 *)
  0x6e301d3b;       (* arm_EOR_VEC Q27 Q9 Q16 0x80 *)
  0x6e301d5c;       (* arm_EOR_VEC Q28 Q10 Q16 0x80 *)
  0x4e284840;       (* arm_AESE Q0 Q2 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284861;       (* arm_AESE Q1 Q3 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284b78;       (* arm_AESE Q24 Q27 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284b99;       (* arm_AESE Q25 Q28 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284a20;       (* arm_AESE Q0 Q17 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a21;       (* arm_AESE Q1 Q17 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a38;       (* arm_AESE Q24 Q17 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a39;       (* arm_AESE Q25 Q17 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284980;       (* arm_AESE Q0 Q12 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284981;       (* arm_AESE Q1 Q12 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284998;       (* arm_AESE Q24 Q12 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284999;       (* arm_AESE Q25 Q12 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e2849a0;       (* arm_AESE Q0 Q13 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849a1;       (* arm_AESE Q1 Q13 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849b8;       (* arm_AESE Q24 Q13 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2849b9;       (* arm_AESE Q25 Q13 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e2849c0;       (* arm_AESE Q0 Q14 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849c1;       (* arm_AESE Q1 Q14 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849d8;       (* arm_AESE Q24 Q14 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2849d9;       (* arm_AESE Q25 Q14 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e2849e0;       (* arm_AESE Q0 Q15 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849e1;       (* arm_AESE Q1 Q15 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849f8;       (* arm_AESE Q24 Q15 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2849f9;       (* arm_AESE Q25 Q15 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284880;       (* arm_AESE Q0 Q4 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284881;       (* arm_AESE Q1 Q4 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284898;       (* arm_AESE Q24 Q4 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284899;       (* arm_AESE Q25 Q4 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e2848a0;       (* arm_AESE Q0 Q5 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2848a1;       (* arm_AESE Q1 Q5 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2848b8;       (* arm_AESE Q24 Q5 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2848b9;       (* arm_AESE Q25 Q5 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284a40;       (* arm_AESE Q0 Q18 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a41;       (* arm_AESE Q1 Q18 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a58;       (* arm_AESE Q24 Q18 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a59;       (* arm_AESE Q25 Q18 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284a60;       (* arm_AESE Q0 Q19 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a61;       (* arm_AESE Q1 Q19 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a78;       (* arm_AESE Q24 Q19 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a79;       (* arm_AESE Q25 Q19 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284a80;       (* arm_AESE Q0 Q20 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a81;       (* arm_AESE Q1 Q20 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a98;       (* arm_AESE Q24 Q20 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a99;       (* arm_AESE Q25 Q20 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284aa0;       (* arm_AESE Q0 Q21 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284aa1;       (* arm_AESE Q1 Q21 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284ab8;       (* arm_AESE Q24 Q21 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284ab9;       (* arm_AESE Q25 Q21 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284ac0;       (* arm_AESE Q0 Q22 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284ac1;       (* arm_AESE Q1 Q22 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284ad8;       (* arm_AESE Q24 Q22 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284ad9;       (* arm_AESE Q25 Q22 *)
  0x4e286b39;       (* arm_AESMC Q25 Q25 *)
  0x4e284ae0;       (* arm_AESE Q0 Q23 *)
  0x4e284ae1;       (* arm_AESE Q1 Q23 *)
  0x4e284af8;       (* arm_AESE Q24 Q23 *)
  0x4e284af9;       (* arm_AESE Q25 Q23 *)
  0x6e271cc2;       (* arm_EOR_VEC Q2 Q6 Q7 0x80 *)
  0x6e221c00;       (* arm_EOR_VEC Q0 Q0 Q2 0x80 *)
  0x6e271d03;       (* arm_EOR_VEC Q3 Q8 Q7 0x80 *)
  0x6e231c21;       (* arm_EOR_VEC Q1 Q1 Q3 0x80 *)
  0x6e271d3b;       (* arm_EOR_VEC Q27 Q9 Q7 0x80 *)
  0x6e3b1f18;       (* arm_EOR_VEC Q24 Q24 Q27 0x80 *)
  0x6e271d5c;       (* arm_EOR_VEC Q28 Q10 Q7 0x80 *)
  0x6e3c1f39;       (* arm_EOR_VEC Q25 Q25 Q28 0x80 *)
  0x4c9fa020;       (* arm_STP Q0 Q1 X1 (Postimmediate_Offset (word 0x20)) *)
  0x4c9fa038;       (* arm_STP Q24 Q25 X1 (Postimmediate_Offset (word 0x20)) *)
  0x9e660149;       (* arm_FMOV_FtoI X9 Q10 0x0 0x40 *)
  0x9eae014a;       (* arm_FMOV_FtoI X10 Q10 0x1 0x40 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670126;       (* arm_FMOV_ItoF Q6 X9 0x0 *)
  0x9eaf0146;       (* arm_FMOV_ItoF Q6 X10 0x1 *)
  0x140000da;       (* arm_B (word 0x368) *)
  0xd503201f;       (* arm_NOP *)
  0x4cdfa000;       (* arm_LDP Q0 Q1 X0 (Postimmediate_Offset (word 0x20)) *)
  0x4cdf7018;       (* arm_LDR Q24 X0 (Postimmediate_Offset (word 0x10)) *)
  0x6e301cc2;       (* arm_EOR_VEC Q2 Q6 Q16 0x80 *)
  0x6e301d03;       (* arm_EOR_VEC Q3 Q8 Q16 0x80 *)
  0x6e301d3b;       (* arm_EOR_VEC Q27 Q9 Q16 0x80 *)
  0x4e284840;       (* arm_AESE Q0 Q2 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284861;       (* arm_AESE Q1 Q3 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284b78;       (* arm_AESE Q24 Q27 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a20;       (* arm_AESE Q0 Q17 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a21;       (* arm_AESE Q1 Q17 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a38;       (* arm_AESE Q24 Q17 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284980;       (* arm_AESE Q0 Q12 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284981;       (* arm_AESE Q1 Q12 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284998;       (* arm_AESE Q24 Q12 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2849a0;       (* arm_AESE Q0 Q13 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849a1;       (* arm_AESE Q1 Q13 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849b8;       (* arm_AESE Q24 Q13 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2849c0;       (* arm_AESE Q0 Q14 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849c1;       (* arm_AESE Q1 Q14 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849d8;       (* arm_AESE Q24 Q14 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2849e0;       (* arm_AESE Q0 Q15 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849e1;       (* arm_AESE Q1 Q15 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849f8;       (* arm_AESE Q24 Q15 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284880;       (* arm_AESE Q0 Q4 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284881;       (* arm_AESE Q1 Q4 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284898;       (* arm_AESE Q24 Q4 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e2848a0;       (* arm_AESE Q0 Q5 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2848a1;       (* arm_AESE Q1 Q5 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2848b8;       (* arm_AESE Q24 Q5 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a40;       (* arm_AESE Q0 Q18 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a41;       (* arm_AESE Q1 Q18 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a58;       (* arm_AESE Q24 Q18 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a60;       (* arm_AESE Q0 Q19 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a61;       (* arm_AESE Q1 Q19 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a78;       (* arm_AESE Q24 Q19 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284a80;       (* arm_AESE Q0 Q20 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a81;       (* arm_AESE Q1 Q20 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a98;       (* arm_AESE Q24 Q20 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284aa0;       (* arm_AESE Q0 Q21 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284aa1;       (* arm_AESE Q1 Q21 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284ab8;       (* arm_AESE Q24 Q21 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284ac0;       (* arm_AESE Q0 Q22 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284ac1;       (* arm_AESE Q1 Q22 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284ad8;       (* arm_AESE Q24 Q22 *)
  0x4e286b18;       (* arm_AESMC Q24 Q24 *)
  0x4e284ae0;       (* arm_AESE Q0 Q23 *)
  0x4e284ae1;       (* arm_AESE Q1 Q23 *)
  0x4e284af8;       (* arm_AESE Q24 Q23 *)
  0x6e271cc2;       (* arm_EOR_VEC Q2 Q6 Q7 0x80 *)
  0x6e221c00;       (* arm_EOR_VEC Q0 Q0 Q2 0x80 *)
  0x6e271d03;       (* arm_EOR_VEC Q3 Q8 Q7 0x80 *)
  0x6e231c21;       (* arm_EOR_VEC Q1 Q1 Q3 0x80 *)
  0x6e271d3b;       (* arm_EOR_VEC Q27 Q9 Q7 0x80 *)
  0x6e3b1f18;       (* arm_EOR_VEC Q24 Q24 Q27 0x80 *)
  0x4c9fa020;       (* arm_STP Q0 Q1 X1 (Postimmediate_Offset (word 0x20)) *)
  0x4c9f7038;       (* arm_STR Q24 X1 (Postimmediate_Offset (word 0x10)) *)
  0x9e660129;       (* arm_FMOV_FtoI X9 Q9 0x0 0x40 *)
  0x9eae012a;       (* arm_FMOV_FtoI X10 Q9 0x1 0x40 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670126;       (* arm_FMOV_ItoF Q6 X9 0x0 *)
  0x9eaf0146;       (* arm_FMOV_ItoF Q6 X10 0x1 *)
  0x14000072;       (* arm_B (word 0x1c8) *)
  0x4cdfa000;       (* arm_LDP Q0 Q1 X0 (Postimmediate_Offset (word 0x20)) *)
  0x6e301cc2;       (* arm_EOR_VEC Q2 Q6 Q16 0x80 *)
  0x6e301d03;       (* arm_EOR_VEC Q3 Q8 Q16 0x80 *)
  0x4e284840;       (* arm_AESE Q0 Q2 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284861;       (* arm_AESE Q1 Q3 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a20;       (* arm_AESE Q0 Q17 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a21;       (* arm_AESE Q1 Q17 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284980;       (* arm_AESE Q0 Q12 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284981;       (* arm_AESE Q1 Q12 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849a0;       (* arm_AESE Q0 Q13 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849a1;       (* arm_AESE Q1 Q13 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849c0;       (* arm_AESE Q0 Q14 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849c1;       (* arm_AESE Q1 Q14 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2849e0;       (* arm_AESE Q0 Q15 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849e1;       (* arm_AESE Q1 Q15 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284880;       (* arm_AESE Q0 Q4 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284881;       (* arm_AESE Q1 Q4 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e2848a0;       (* arm_AESE Q0 Q5 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2848a1;       (* arm_AESE Q1 Q5 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a40;       (* arm_AESE Q0 Q18 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a41;       (* arm_AESE Q1 Q18 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a60;       (* arm_AESE Q0 Q19 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a61;       (* arm_AESE Q1 Q19 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284a80;       (* arm_AESE Q0 Q20 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a81;       (* arm_AESE Q1 Q20 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284aa0;       (* arm_AESE Q0 Q21 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284aa1;       (* arm_AESE Q1 Q21 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284ac0;       (* arm_AESE Q0 Q22 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284ac1;       (* arm_AESE Q1 Q22 *)
  0x4e286821;       (* arm_AESMC Q1 Q1 *)
  0x4e284ae0;       (* arm_AESE Q0 Q23 *)
  0x4e284ae1;       (* arm_AESE Q1 Q23 *)
  0x6e271cc2;       (* arm_EOR_VEC Q2 Q6 Q7 0x80 *)
  0x6e221c00;       (* arm_EOR_VEC Q0 Q0 Q2 0x80 *)
  0x6e271d03;       (* arm_EOR_VEC Q3 Q8 Q7 0x80 *)
  0x6e231c21;       (* arm_EOR_VEC Q1 Q1 Q3 0x80 *)
  0x4c9fa020;       (* arm_STP Q0 Q1 X1 (Postimmediate_Offset (word 0x20)) *)
  0x9e660109;       (* arm_FMOV_FtoI X9 Q8 0x0 0x40 *)
  0x9eae010a;       (* arm_FMOV_FtoI X10 Q8 0x1 0x40 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670126;       (* arm_FMOV_ItoF Q6 X9 0x0 *)
  0x9eaf0146;       (* arm_FMOV_ItoF Q6 X10 0x1 *)
  0x1400002b;       (* arm_B (word 0xac) *)

  (* Lxts_enc_tail1x: *)
  (* pc + 0x938 *)
  0x4cdf7000;       (* arm_LDR Q0 X0 (Postimmediate_Offset (word 0x10)) *)
  0x6e301cc2;       (* arm_EOR_VEC Q2 Q6 Q16 0x80 *)
  0x4e284840;       (* arm_AESE Q0 Q2 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a20;       (* arm_AESE Q0 Q17 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284980;       (* arm_AESE Q0 Q12 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849a0;       (* arm_AESE Q0 Q13 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849c0;       (* arm_AESE Q0 Q14 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2849e0;       (* arm_AESE Q0 Q15 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284880;       (* arm_AESE Q0 Q4 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e2848a0;       (* arm_AESE Q0 Q5 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a40;       (* arm_AESE Q0 Q18 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a60;       (* arm_AESE Q0 Q19 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284a80;       (* arm_AESE Q0 Q20 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284aa0;       (* arm_AESE Q0 Q21 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284ac0;       (* arm_AESE Q0 Q22 *)
  0x4e286800;       (* arm_AESMC Q0 Q0 *)
  0x4e284ae0;       (* arm_AESE Q0 Q23 *)
  0x6e271cc2;       (* arm_EOR_VEC Q2 Q6 Q7 0x80 *)
  0x6e221c00;       (* arm_EOR_VEC Q0 Q0 Q2 0x80 *)
  0x4c9f7020;       (* arm_STR Q0 X1 (Postimmediate_Offset (word 0x10)) *)
  0x9e6600c9;       (* arm_FMOV_FtoI X9 Q6 0x0 0x40 *)
  0x9eae00ca;       (* arm_FMOV_FtoI X10 Q6 0x1 0x40 *)
  0x93ca8156;       (* arm_ROR X22 X10 0x20 *)
  0x93c9fd4a;       (* arm_EXTR X10 X10 X9 0x3f *)
  0x0a967e6b;       (* arm_AND W11 W19 (Shiftedreg W22 ASR 0x1f) *)
  0xca090569;       (* arm_EOR X9 X11 (Shiftedreg X9 LSL 0x1) *)
  0x9e670126;       (* arm_FMOV_ItoF Q6 X9 0x0 *)
  0x9eaf0146;       (* arm_FMOV_ItoF Q6 X10 0x1 *)
  0x14000002;       (* arm_B (word 0x8) *)
  0xd503201f;       (* arm_NOP *)

  (* Lxts_enc_done: *)
  (* pc + 0x9e0 *)
  0xf2400ebf;       (* arm_TST X21 (rvalue (word 0xf)) *)
  0x54000540;       (* arm_BEQ (word 0xa8) *)
  0xaa0003f4;       (* arm_MOV X20 X0 *)
  0xaa0103ed;       (* arm_MOV X13 X1 *)
  0xd1004021;       (* arm_SUB X1 X1 (rvalue (word 0x10)) *)
  0xf10006b5;       (* arm_SUBS X21 X21 (rvalue (word 0x1)) *)
  0x3875682f;       (* arm_LDRB W15 X1 (Register_Offset X21) *)
  0x38756a8e;       (* arm_LDRB W14 X20 (Register_Offset X21) *)
  0x383569af;       (* arm_STRB W15 X13 (Register_Offset X21) *)
  0x3835682e;       (* arm_STRB W14 X1 (Register_Offset X21) *)
  0x54ffff6c;       (* arm_BGT (word 0x1fffec) *)
  0x4c40703a;       (* arm_LDR Q26 X1 No_Offset *)
  0x6e301cc2;       (* arm_EOR_VEC Q2 Q6 Q16 0x80 *)

  0x4e28485a;       (* arm_AESE Q26 Q2 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284a3a;       (* arm_AESE Q26 Q17 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e28499a;       (* arm_AESE Q26 Q12 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e2849ba;       (* arm_AESE Q26 Q13 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e2849da;       (* arm_AESE Q26 Q14 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e2849fa;       (* arm_AESE Q26 Q15 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e28489a;       (* arm_AESE Q26 Q4 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e2848ba;       (* arm_AESE Q26 Q5 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284a5a;       (* arm_AESE Q26 Q18 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284a7a;       (* arm_AESE Q26 Q19 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284a9a;       (* arm_AESE Q26 Q20 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284aba;       (* arm_AESE Q26 Q21 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284ada;       (* arm_AESE Q26 Q22 *)
  0x4e286b5a;       (* arm_AESMC Q26 Q26 *)
  0x4e284afa;       (* arm_AESE Q26 Q23 *)
  0x6e271cc2;       (* arm_EOR_VEC Q2 Q6 Q7 0x80 *)

  0x6e221f5a;       (* arm_EOR_VEC Q26 Q26 Q2 0x80 *)
  0x4c00703a;       (* arm_STR Q26 X1 No_Offset *)
  0xa94053f3;       (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&0x0))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&0x10))) *)
  0x6d4227e8;       (* arm_LDP D8 D9 SP (Immediate_Offset (iword (&0x20))) *)
  0x6d432fea;       (* arm_LDP D10 D11 SP (Immediate_Offset (iword (&0x30))) *)
  0x6d4437ec;       (* arm_LDP D12 D13 SP (Immediate_Offset (iword (&0x40))) *)
  0x6d453fee;       (* arm_LDP D14 D15 SP (Immediate_Offset (iword (&0x50))) *)
  0x910183ff;       (* arm_ADD SP SP (rvalue (word 0x60)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let AES256_XTS_ENCRYPT_EXEC = ARM_MK_EXEC_RULE aes256_xts_encrypt_mc;;

(* ------------------------------------------------------------------------- *)
(* Encrypt-specific lemmas.                                                  *)
(* ------------------------------------------------------------------------- *)

let LENGTH_OF_AES256_XTS_ENCRYPT_REC = prove(
  `!(i:num) (m:num) (P:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
    LENGTH(aes256_xts_encrypt_rec i m P iv key1 key2) = (if m < i then 0 else (m - i + 1) * 0x10)`,
    REPEAT GEN_TAC THEN
    (* Wellfounded induction with measure (m + 1) - i
       Note that the parentheses are essential because of the precedence of + and - *)
    WF_INDUCT_TAC `(m + 1) - i` THEN
    ONCE_REWRITE_TAC[aes256_xts_encrypt_rec] THEN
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

let LENGTH_OF_FST_OF_ENC_CIPHER_STEALING = prove(
  `!(block:byte list) (tail:byte list) (tail_len:num)
    (iv:int128) (i:num) (key1:int128 list) (key2:int128 list).
  LENGTH (FST (cipher_stealing_encrypt block tail tail_len iv i key1 key2)) = 16`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cipher_stealing_encrypt] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[LENGTH_OF_INT128_TO_BYTES]
);;

let LENGTH_OF_SND_OF_ENC_CIPHER_STEALING = prove(
  `!(block:byte list) (tail:byte list) (tail_len:num)
    (iv:int128) (i:num) (key1:int128 list) (key2:int128 list).
  LENGTH (SND (cipher_stealing_encrypt block tail tail_len iv i key1 key2)) = MIN tail_len 16`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cipher_stealing_encrypt] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[LENGTH_SUB_LIST] THEN
  REWRITE_TAC[LENGTH_OF_INT128_TO_BYTES] THEN
  REWRITE_TAC[MIN] THEN
  CONV_TAC NUM_REDUCE_CONV
);;

let LENGTH_OF_AES256_XTS_ENCRYPT_TAIL = prove(
  `! (i:num) (tail_len:num) (P:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
  LENGTH(aes256_xts_encrypt_tail i tail_len P iv key1 key2) = 0x10 + MIN tail_len 16`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[aes256_xts_encrypt_tail] THEN
  COND_CASES_TAC THENL [
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[LENGTH_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[ADD_CLAUSES; MIN] THEN
    CONV_TAC NUM_REDUCE_CONV;

    REWRITE_TAC[LET_DEF; LET_END_DEF; LENGTH_APPEND] THEN
    REWRITE_TAC[LENGTH_OF_FST_OF_ENC_CIPHER_STEALING] THEN
    REWRITE_TAC[LENGTH_OF_SND_OF_ENC_CIPHER_STEALING]]
);;

let LENGTH_OF_AES256_XTS_ENCRYPT_REC_TRIVIAL = prove(
  `!(pt:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
   LENGTH (aes256_xts_encrypt_rec 0x0 0x0 pt iv key1 key2) = 16`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LENGTH_OF_AES256_XTS_ENCRYPT_REC] THEN
  CONV_TAC NUM_REDUCE_CONV
);;

let LENGTH_OF_AES256_XTS_ENCRYPT_TAIL_TRIVIAL = prove(
  `!(pt:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
  LENGTH(aes256_xts_encrypt_tail 0 0 pt iv key1 key2) = 16`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LENGTH_OF_AES256_XTS_ENCRYPT_TAIL] THEN
  CONV_TAC NUM_REDUCE_CONV
);;

let AES256_XTS_ENCRYPT_REC_EQ_TAIL_TRIVIAL = prove(
  `!(pt:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
   aes256_xts_encrypt_rec 0x0 0x0 ct iv key1 key2 =
   aes256_xts_encrypt_tail 0x0 0x0 ct iv key1 key2`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[aes256_xts_encrypt_rec] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ONCE_REWRITE_TAC[aes256_xts_encrypt_rec] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[APPEND_NIL] THEN

  REWRITE_TAC[aes256_xts_encrypt_tail] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV
);;

let LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS = prove(
  `! (i:num) (pt:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
  LENGTH(aes256_xts_encrypt pt (0x10 * i) iv key1 key2) = 0x10 * i`,
  REPEAT STRIP_TAC THEN
  SPEC_TAC (`i:num`, `i:num`) THEN
  INDUCT_TAC THENL
  [
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[aes256_xts_encrypt] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LENGTH_EQ_NIL];
    ALL_TAC] THEN

  REWRITE_TAC[ADD1; LEFT_ADD_DISTRIB] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[aes256_xts_encrypt] THEN

  ASM_CASES_TAC `i = 0` THENL
  [ ASM_SIMP_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    IMP_REWRITE_TAC[LET_DEF;LET_END_DEF;SUB_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LENGTH_OF_AES256_XTS_ENCRYPT_TAIL_TRIVIAL]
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
  REWRITE_TAC[LENGTH_OF_AES256_XTS_ENCRYPT_REC] THEN
  REWRITE_TAC[LENGTH_OF_AES256_XTS_ENCRYPT_TAIL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_ARITH_TAC
);;

let AES256_XTS_ENCRYPT_TAIL_WHEN_1BLOCK = prove(
  `!(n:num) (pt:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
   bytes_to_int128
     (aes256_xts_encrypt_tail n 0x0 pt iv key1 key2) =
   aes256_xts_encrypt_round
     (bytes_to_int128 (SUB_LIST (n * 0x10,0x10) pt))
     (calculate_tweak n iv key2) key1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[aes256_xts_encrypt_tail] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[BYTES_TO_INT128_OF_INT128_TO_BYTES]
);;

let AES256_XTS_ENCRYPT_REC_EQ_TAIL = prove(
  `!(i:num) (k:num) (pt:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
  k >= i ==>
  aes256_xts_encrypt_rec i (k + 1) pt iv key1 key2 =
  APPEND (aes256_xts_encrypt_rec i k pt iv key1 key2)
         (aes256_xts_encrypt_tail (k + 1) 0x0 pt iv key1 key2)`,
  REPEAT GEN_TAC THEN
  WF_INDUCT_TAC `(k + 1) - i` THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o ONCE_DEPTH_CONV) [aes256_xts_encrypt_rec] THEN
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
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [aes256_xts_encrypt_rec] THEN
    SUBGOAL_THEN `~(k < i)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF]; ALL_TAC
  ] THEN
  SUBGOAL_THEN `k:num = i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[aes256_xts_encrypt_rec] THEN
  REWRITE_TAC[LT_REFL; LET_DEF; LET_END_DEF] THEN
  ONCE_REWRITE_TAC[aes256_xts_encrypt_rec] THEN
  REWRITE_TAC[ARITH_RULE `i < i + 1`; APPEND_NIL] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[aes256_xts_encrypt_tail; LET_DEF; LET_END_DEF]
);;

let SUB_LIST_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS = prove(
  `!(i:num) (pt:byte list) (iv:int128) (key1:int128 list) (key2:int128 list).
    (SUB_LIST (0,16 * i)
      (aes256_xts_encrypt pt (16 * i + 16) iv key1 key2))
    = aes256_xts_encrypt pt (16 * i) iv key1 key2`,
  REPEAT STRIP_TAC THEN

  (* when i = 0, trivial *)
  ASM_CASES_TAC `i = 0` THENL
  [
    ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[CONJUNCT1 SUB_LIST; aes256_xts_encrypt] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC
  ] THEN

  (* when i = 1, using aes256_xts_encrypt_tail *)
  ASM_CASES_TAC `i = 1` THENL
  [
    ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[aes256_xts_encrypt] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC (SPECL [`pt:byte list`; `iv:int128`; `key1: int128 list`; `key2: int128 list`]
      LENGTH_OF_AES256_XTS_ENCRYPT_REC_TRIVIAL) THEN
    DISCH_TAC THEN
    IMP_REWRITE_TAC[SUB_LIST_APPEND_LEFT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    IMP_REWRITE_TAC[SUB_LIST_LENGTH_IMPLIES] THEN
    REWRITE_TAC[AES256_XTS_ENCRYPT_REC_EQ_TAIL_TRIVIAL];
    ALL_TAC
  ] THEN

  (* when i >= 2, using aes256_xts_encrypt_rec *)
  REWRITE_TAC[aes256_xts_encrypt] THEN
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
  SUBGOAL_THEN `LENGTH (aes256_xts_encrypt_rec 0x0 (i - 0x1) pt iv key1 key2) = 16 * i` ASSUME_TAC THENL
  [ REWRITE_TAC[LENGTH_OF_AES256_XTS_ENCRYPT_REC] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  IMP_REWRITE_TAC[SUB_LIST_APPEND_LEFT; SUB_LIST_LENGTH_IMPLIES] THEN
  CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  SUBGOAL_THEN `i - 1 = i - 2 + 1` ASSUME_TAC THENL
  [ ASM_ARITH_TAC; ALL_TAC ] THEN
  ASM_REWRITE_TAC[] THEN
  IMP_REWRITE_TAC[AES256_XTS_ENCRYPT_REC_EQ_TAIL] THEN
  ASM_ARITH_TAC
);;

(* The encryption of 16 * k + 16 + t bytes, t < 16, is that of the first
   16 * k bytes followed by the last full block and the tail. *)
let AES256_XTS_ENCRYPT_SPLIT_TAIL = prove
 (`!k t pt iv key1 key2.
     t < 16
     ==> aes256_xts_encrypt pt (16 * k + 16 + t) iv key1 key2 =
         APPEND (aes256_xts_encrypt pt (16 * k) iv key1 key2)
                (aes256_xts_encrypt_tail k t pt iv key1 key2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(16 * k + 16 + t) MOD 16 = t` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `16 * k + 16 + t = (k + 1) * 16 + t`] THEN
    ASM_SIMP_TAC[MOD_MULT_ADD; MOD_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[aes256_xts_encrypt; ARITH_RULE `~(16 * k + 16 + t < 16)`; MOD_MULT] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ARITH_RULE `((16 * k + 16 + t) - t) DIV 16 = k + 1`; SUB_0] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
  ASM_CASES_TAC `k < 2` THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o
      MATCH_MP (ARITH_RULE `k < 2 ==> k = 0 \/ k = 1`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[APPEND; AES256_XTS_ENCRYPT_REC_EQ_TAIL_TRIVIAL];
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST1_TAC o REWRITE_RULE[NOT_LT; LE_EXISTS]) THEN
    REWRITE_TAC[ARITH_RULE `~((2 + d) + 1 < 2) /\ ~(16 * (2 + d) < 16) /\ ~(2 + d < 2) /\
      ((2 + d) + 1) - 2 = d + 1 /\ ((2 + d) + 1) - 1 = 2 + d /\
      (2 + d) - 2 = d /\ (2 + d) - 1 = d + 1`] THEN
    SIMP_TAC[AES256_XTS_ENCRYPT_REC_EQ_TAIL; GE; LE_0]]);;

let READ_BYTES_EQ_READ_BYTE128_1BLOCK_ENC = prove(
  `!(ptr:int64) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list) s.
    (read (memory :> bytes128 pt_ptr) s =
      aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (0x0,0x10) ct))
      (calculate_tweak 0x0 iv key2)
      key1) ==>
    read (memory :> bytes (pt_ptr,0x10)) s =
      num_of_bytelist (SUB_LIST (0x0,0x10) (aes256_xts_encrypt ct 0x10 iv key1 key2))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_MEMORY_BYTES_BYTES128] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[aes256_xts_encrypt] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[aes256_xts_encrypt_tail] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[SUB_LIST_OF_INT128_TO_BYTES] THEN
  REWRITE_TAC[NUM_OF_BYTELIST_OF_INT128_TO_BYTES]
);;

let READ_BYTES_EQ_READ_BYTE128_2BLOCKS_ENC = prove(
  `!(ptr:int64) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list) s.
    (read (memory :> bytes128 pt_ptr) s =
      aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (0x0,0x10) ct))
      (calculate_tweak 0x0 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x10))) s =
      aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (0x10,0x10) ct))
      (calculate_tweak 0x1 iv key2)
      key1) ==>
    read (memory :> bytes (pt_ptr,0x20)) s =
      num_of_bytelist (SUB_LIST (0x0,0x20) (aes256_xts_encrypt ct 0x20 iv key1 key2))`,
  REPEAT STRIP_TAC THEN
  IMP_REWRITE_TAC[ARITH_RULE `0x20 = 0x10 + 0x10`; READ_BYTES_AND_BYTE128_SPLIT] THEN
  EXISTS_TAC `aes256_xts_encrypt ct 0x20 iv key1 key2` THEN
  REPEAT CONJ_TAC THENL
  [
    CONV_TAC NUM_REDUCE_CONV;

    MP_TAC (SPECL [`2:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
    ARITH_TAC;

    REWRITE_TAC[aes256_xts_encrypt] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC (SPECL [`ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_ENCRYPT_REC_TRIVIAL) THEN
    IMP_REWRITE_TAC[SUB_LIST_APPEND_RIGHT_LEMMA] THEN DISCH_TAC THEN
    REWRITE_TAC[aes256_xts_encrypt_tail] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[SUB_LIST_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[NUM_OF_BYTELIST_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[BYTES_TO_INT128_OF_INT128_TO_BYTES] THEN
    CONV_TAC NUM_REDUCE_CONV;

    MP_TAC (SPECL [`1:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      SUB_LIST_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SIMP_TAC[] THEN DISCH_TAC THEN
    IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_1BLOCK_ENC] THEN
    MP_TAC (SPECL [`1:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
    IMP_REWRITE_TAC[SUB_LIST_LENGTH_IMPLIES]
  ]
);;

let READ_BYTES_EQ_READ_BYTE128_3BLOCKS_ENC = prove(
  `!(ptr:int64) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list) s.
    (read (memory :> bytes128 pt_ptr) s =
      aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (0x0,0x10) ct))
      (calculate_tweak 0x0 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x10))) s =
      aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (0x10,0x10) ct))
      (calculate_tweak 0x1 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x20))) s =
      aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (0x20,0x10) ct))
      (calculate_tweak 0x2 iv key2)
      key1) ==>
    read (memory :> bytes (pt_ptr,0x30)) s =
      num_of_bytelist (SUB_LIST (0x0,0x30) (aes256_xts_encrypt ct 0x30 iv key1 key2))`,
  REPEAT STRIP_TAC THEN
  IMP_REWRITE_TAC[ARITH_RULE `0x30 = 0x20 + 0x10`; READ_BYTES_AND_BYTE128_SPLIT] THEN
  EXISTS_TAC `aes256_xts_encrypt ct 0x30 iv key1 key2` THEN
  REPEAT CONJ_TAC THENL
  [
    CONV_TAC NUM_REDUCE_CONV;

    MP_TAC (SPECL [`3:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
    ARITH_TAC;

    REWRITE_TAC[aes256_xts_encrypt] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC (SPECL [`0:num`; `1:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_ENCRYPT_REC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    IMP_REWRITE_TAC[SUB_LIST_APPEND_RIGHT_LEMMA] THEN DISCH_TAC THEN
    REWRITE_TAC[aes256_xts_encrypt_tail] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[SUB_LIST_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[NUM_OF_BYTELIST_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[BYTES_TO_INT128_OF_INT128_TO_BYTES] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  MP_TAC (SPECL [`2:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
    SUB_LIST_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[] THEN DISCH_TAC THEN
  IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_2BLOCKS_ENC] THEN
  MP_TAC (SPECL [`2:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
    LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  IMP_REWRITE_TAC[SUB_LIST_LENGTH_IMPLIES]
);;

let READ_BYTES_EQ_READ_BYTE128_4BLOCKS_ENC = prove(
  `!(ptr:int64) (ct:byte list) (iv:int128) (key1:int128 list) (key2:int128 list) s.
    (read (memory :> bytes128 pt_ptr) s =
      aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (0x0,0x10) ct))
      (calculate_tweak 0x0 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x10))) s =
      aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (0x10,0x10) ct))
      (calculate_tweak 0x1 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x20))) s =
      aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (0x20,0x10) ct))
      (calculate_tweak 0x2 iv key2)
      key1) ==>
    (read (memory :> bytes128 (word_add pt_ptr (word 0x30))) s =
      aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (0x30,0x10) ct))
      (calculate_tweak 0x3 iv key2)
      key1) ==>
    read (memory :> bytes (pt_ptr,0x40)) s =
      num_of_bytelist (SUB_LIST (0x0,0x40) (aes256_xts_encrypt ct 0x40 iv key1 key2))`,
  REPEAT STRIP_TAC THEN
  IMP_REWRITE_TAC[ARITH_RULE `0x40 = 0x30 + 0x10`; READ_BYTES_AND_BYTE128_SPLIT] THEN
  EXISTS_TAC `aes256_xts_encrypt ct 0x40 iv key1 key2` THEN
  REPEAT CONJ_TAC THENL
  [
    CONV_TAC NUM_REDUCE_CONV;

    MP_TAC (SPECL [`4:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
    ARITH_TAC;

    REWRITE_TAC[aes256_xts_encrypt] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC (SPECL [`0:num`; `2:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
      LENGTH_OF_AES256_XTS_ENCRYPT_REC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    IMP_REWRITE_TAC[SUB_LIST_APPEND_RIGHT_LEMMA] THEN DISCH_TAC THEN
    REWRITE_TAC[aes256_xts_encrypt_tail] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[SUB_LIST_OF_INT128_TO_BYTES] THEN
    REWRITE_TAC[BYTES_TO_INT128_OF_INT128_TO_BYTES] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  MP_TAC (SPECL [`3:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
    SUB_LIST_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[] THEN DISCH_TAC THEN
  IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_3BLOCKS_ENC] THEN
  MP_TAC (SPECL [`3:num`; `ct:byte list`; `iv:int128`; `key1:int128 list`; `key2:int128 list`]
    LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  IMP_REWRITE_TAC[SUB_LIST_LENGTH_IMPLIES]
);;

(* A block in memory as its sixteen bytes, at the offsets k + j from p. *)
let READ_BYTES128_EQ_BYTES8 = prove
 (`!(p:int64) k (s:armstate) (v:int128).
     read (memory :> bytes128 (word_add p (word k))) s = v <=>
     !j. j < 16
         ==> read (memory :> bytes8 (word_add p (word (k + j)))) s =
             EL j (int128_to_bytes v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; BREAK_ONE_BLOCK_INTO_BYTES] THEN
  CONV_TAC(RAND_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The bytes of the block [Pm | CP] that cipher stealing encrypts last:
   the t bytes of l from p, then the last 16 - t bytes of c. *)
let EL_CIPHER_STEALING_BLOCK = prove
 (`!(l:byte list) p t (c:int128).
     t < 16 /\ p + t <= LENGTH l
     ==> !j. j < 16
             ==> EL j (int128_to_bytes (bytes_to_int128
                   (APPEND (SUB_LIST (p,t) l)
                           (SUB_LIST (t,16 - t) (int128_to_bytes c))))) =
                 if j < t then EL (p + j) l else EL j (int128_to_bytes c)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[INT128_TO_BYTES_OF_BYTES_TO_INT128; LENGTH_APPEND; LENGTH_SUB_LIST;
               LENGTH_OF_INT128_TO_BYTES; EL_APPEND;
               ARITH_RULE `p + t <= n ==> MIN t (n - p) = t`;
               ARITH_RULE `t < 16 ==> t + MIN (16 - t) (16 - t) = 16`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC(REWRITE_RULE[ADD_SUB2]
      (ISPECL [`p:num`; `l:byte list`; `p + j:num`] EL_SUB_LIST_GENERAL));
    MATCH_MP_TAC EL_SUB_LIST_GENERAL] THEN
  REWRITE_TAC[LENGTH_OF_INT128_TO_BYTES] THEN ASM_ARITH_TAC);;

(* Splitting the last element off a range of byte offsets, and the first. *)
let FORALL_RANGE_LAST = prove
 (`(!P n. (!j. j < n + 1 ==> P j) <=> (!j. j < n ==> P j) /\ P n) /\
   (!P m n. (!j. m <= j /\ j < m + n + 1 ==> P j) <=>
            (!j. m <= j /\ j < m + n ==> P j) /\ P (m + n))`,
  REWRITE_TAC[ARITH_RULE `j < n + 1 <=> j < n \/ j = n`;
              ARITH_RULE `m <= j /\ j < m + n + 1 <=>
                          m <= j /\ j < m + n \/ j = m + n`] THEN
  MESON_TAC[]);;

let FORALL_RANGE_FIRST = prove
 (`!P m n. (!j. m <= j /\ j < n ==> P j) <=>
           (m < n ==> P m) /\ (!j. m + 1 <= j /\ j < n ==> P j)`,
  MESON_TAC[ARITH_RULE `m <= j /\ j < n <=> j = m /\ m < n \/ m + 1 <= j /\ j < n`]);;


(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                  *)
(* ------------------------------------------------------------------------- *)

let AESENC_TAC =
  REWRITE_TAC [aes256_encrypt] THEN
  REWRITE_TAC EL_15_128_CLAUSES THEN
  REWRITE_TAC [aes256_encrypt_round; aese; aesmc] THEN
  CONV_TAC (TOP_DEPTH_CONV let_CONV) THEN
  BITBLAST_TAC;;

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

(* differs from the Decrypt definition in using key2_lst instead of key2
   TODO: it seems that value of indm1 doesn't matter to the tactic, can it be removed? *)
let TWEAK_TAC reg ind indm1 =
  let lower_term = subst [ind,`ind:num`] `(word_zx:int128->int64) (calculate_tweak ind iv key2_lst)` in
  let upper_term = subst [ind,`ind:num`] `(word_subword:int128->num#num->int64) (calculate_tweak ind iv key2_lst) (64,64)` in
  let full_term = subst [ind,`ind:num`] `calculate_tweak ind iv key2_lst` in
  let full_lemma = subst [reg,`reg:(armstate,int128)component`] `read (reg:(armstate,int128)component) (s:armstate) = a ==> !a'. a = a' ==> read reg s = a'` in
  let abbrev_term = subst [indm1,`indm1:num`] `tweak_pre:int128 = (calculate_tweak indm1 iv key2_lst)` in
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

let XTSENC_TAC reg ind ind_tweak =
  let tm = subst [ind, `ind:num`; ind_tweak, `ind_tweak:num`]
            `aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (ind,0x10) (pt_in:byte list)))
              (calculate_tweak (ind_tweak) iv key2_lst) key1_lst` in
  let lemma = subst [reg, `reg:(armstate,int128)component`]
            `read (reg:(armstate,int128)component) (s:armstate) = a ==> !a'. a = a' ==> read reg s = a'` in
  FIRST_X_ASSUM(MP_TAC o SPEC tm o  MATCH_MP (MESON[] lemma)) THEN
      ANTS_TAC THENL
      [ CONV_TAC (LAND_CONV (REWRITE_CONV [AESE_XOR_KEY; WORD_XOR_XOR_KEY])) THEN
        EXPAND_TAC "key1_lst" THEN
        CONV_TAC (RAND_CONV (
          REWRITE_CONV [AES256_XTS_ENCRYPT_ROUND_AES256_ENCRYPT] THENC
          DEPTH_CONV let_CONV)) THEN
        GEN_REWRITE_TAC LAND_CONV [WORD_XOR_SYM] THEN
        REPEAT (AP_THM_TAC THEN AP_TERM_TAC) THEN
        GEN_REWRITE_TAC ONCE_DEPTH_CONV [WORD_XOR_SYM] THEN
        AESENC_TAC; DISCH_TAC ];;


(* ------------------------------------------------------------------------- *)
(* Proofs.                                                                   *)
(* ------------------------------------------------------------------------- *)


(* Proof: Cipher stealing *)
let CIPHER_STEALING_ENC_CORRECT = time prove(
  `!ptxt_p ctxt_p len key1_p
    pt_in iv tail_len len_full_blocks num_5blocks
    k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14
    pc.
    xts_compatible_buffers ptxt_p ctxt_p (val len) /\ PAIRWISE nonoverlapping
    [(word pc, LENGTH aes256_xts_encrypt_mc);

    (ctxt_p, val len);
    (key1_p, 244)] /\
    val len >= 16 /\ val len <= 2 EXP 24 /\
    LENGTH pt_in = val len /\
    word_and len (word 0xfffffffffffffff0) = len_full_blocks /\
    word_and len (word 0xf) = tail_len /\
    word (val len_full_blocks DIV 0x50) = num_5blocks /\
    word_add tail_len len_full_blocks = len /\
    [k1_0; k1_1; k1_2; k1_3; k1_4; k1_5; k1_6; k1_7; k1_8; k1_9; k1_10;
       k1_11; k1_12; k1_13; k1_14] = key1_lst
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes256_xts_encrypt_mc /\
         read PC s = word (pc + 0x9e0) /\
         read X0 s = word_add ptxt_p (word (acc_len num_5blocks len_full_blocks)) /\
         read X1 s = word_add ctxt_p (word (acc_len num_5blocks len_full_blocks)) /\
         read X3 s = key1_p /\
         read X21 s = tail_len /\
         read Q6 s = calculate_tweak (acc_blocks num_5blocks len_full_blocks true) iv key2_lst /\
         read X19 s = word 0x87 /\
         read Q16 s = k1_0 /\ read Q17 s = k1_1 /\ read Q12 s = k1_2 /\ read Q13 s = k1_3 /\
         read Q14 s = k1_4 /\ read Q15 s = k1_5 /\ read Q4 s = k1_6 /\ read Q5 s = k1_7 /\
         read Q18 s = k1_8 /\ read Q19 s = k1_9 /\ read Q20 s = k1_10 /\ read Q21 s = k1_11 /\
         read Q22 s = k1_12 /\ read Q23 s = k1_13 /\ read Q7 s = k1_14 /\
         xts_unread pt_in ptxt_p (acc_len num_5blocks len_full_blocks) (val (len:int64)) s /\
         byte_list_at (aes256_xts_encrypt pt_in (acc_len num_5blocks len_full_blocks) iv key1_lst key2_lst)
         ctxt_p (word (acc_len num_5blocks len_full_blocks)) s)
    (\s.
        read PC s = word (pc + 0xa8c) /\ //LENGTH aes256_xts_encrypt_mc - 8*4 = 0xaac - 0x8 * 0x4
        byte_list_at (aes256_xts_encrypt pt_in (val len) iv key1_lst key2_lst) ctxt_p len s )
    ( MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
      MAYCHANGE [X19; X20; X21; X22] ,,
      MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
      MAYCHANGE [memory :> bytes (ctxt_p,val len)])
    `,
  REWRITE_TAC[(REWRITE_CONV [aes256_xts_encrypt_mc] THENC LENGTH_CONV) `LENGTH aes256_xts_encrypt_mc`;
              byte_list_at; PAIRWISE; ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  (* The lengths: len = len_full_blocks + tail_len, tail_len < 16 and
     16 <= len_full_blocks <= 2 EXP 24; num_5blocks is len_full_blocks DIV 0x50,
     and acc_len and acc_blocks are the length and the number of the full
     blocks. *)
  SUBGOAL_THEN `~(val (len_full_blocks:int64) < 16) /\ val len_full_blocks <= 2 EXP 24 /\
                val len_full_blocks <= val (len:int64) /\ val (tail_len:int64) < 16`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NUM_BLOCKS_LO_BOUND_1BLOCK_THM; NUM_BLOCKS_HI_BOUND_THM;
                  NUM_BLOCKS_LT_LEN_THM; TAIL_LEN_BOUND_THM; GE; NOT_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `16 * acc_blocks num_5blocks len_full_blocks T =
                acc_len num_5blocks len_full_blocks /\
                val (len_full_blocks:int64) = acc_len num_5blocks len_full_blocks /\
                val (tail_len:int64) + val len_full_blocks = val (len:int64)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[acc_len; acc_blocks] THEN ARITH_TAC;
      MATCH_MP_TAC(GSYM(REWRITE_RULE[IMP_IMP] VALUE_OF_ACC_LEN)) THEN
      MAP_EVERY EXPAND_TAC ["num_5blocks"; "len_full_blocks"] THEN
      REWRITE_TAC[NUM_BLOCKS_TO_VAL] THEN
      IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT; DIVIDES_RMUL; DIVIDES_REFL] THEN
      ASM_ARITH_TAC;
      EXPAND_TAC "len" THEN
      ASM_SIMP_TAC[VAL_WORD_ADD; DIMINDEX_64; MOD_LT;
                   ARITH_RULE `t < 16 /\ f <= 2 EXP 24 ==> t + f < 2 EXP 64`]];
    ALL_TAC] THEN

  (* If there is no tail, the routine has written all of the output: the
     tst/b.eq exits. *)
  ASM_CASES_TAC `val (tail_len:int64) = 0` THENL
   [SUBGOAL_THEN `tail_len:int64 = word 0 /\
                  acc_len num_5blocks len_full_blocks = val (len:int64)`
      (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_VAL; xts_unread] THEN
    ARM_SIM_TAC AES256_XTS_ENCRYPT_EXEC (1--2);
    ALL_TAC] THEN

  (* The cipher stealing branch; tail != 0 *)
  (* In the following "l1" means "less 1 block". This is to differentiate it from the decrypt case
     where at the entry of cipher-stealing, we have one full block left to process and a tail, while
     in encrypt that full block was already processed and that's why we need to go back "less 1"
     to match the decrypt invariant. *)
  ABBREV_TAC `l1_curr_len = ((acc_len (num_5blocks:int64) (len_full_blocks:int64)) - 0x10):num` THEN
  ABBREV_TAC `l1_curr_blocks = ((acc_blocks (num_5blocks:int64) (len_full_blocks:int64) T) - 1):num` THEN
  SUBGOAL_THEN `acc_len num_5blocks len_full_blocks = l1_curr_len + 16 /\
                acc_blocks num_5blocks len_full_blocks T = l1_curr_blocks + 1 /\
                16 * l1_curr_blocks = l1_curr_len /\
                l1_curr_blocks * 16 = l1_curr_len /\
                (l1_curr_blocks + 1) * 16 = l1_curr_len + 16 /\
                l1_curr_len + 16 + val (tail_len:int64) = val (len:int64) /\
                (l1_curr_len + 16) + val tail_len = val len /\
                l1_curr_len + 16 <= val len /\
                ~(val (word_and tail_len (word 0xf)) = 0) /\
                val (word l1_curr_len:int64) = l1_curr_len /\
                val (word (l1_curr_len + 16):int64) = l1_curr_len + 16`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC VAL_WORD_EQ) THEN
    TRY(MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] WORD_AND_MASK16_EQ_0)) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN

  ABBREV_TAC `CC = aes256_xts_encrypt_round
    (bytes_to_int128 (SUB_LIST (l1_curr_len,0x10) (pt_in:byte list)))
    (calculate_tweak (l1_curr_blocks) (iv:int128) (key2_lst:int128 list))
    (key1_lst:int128 list)` THEN
  (* PP = [Pm | CP] is the block encrypted last: the tail Pm of the input,
     then the last 16 - tail_len bytes CP of CC. *)
  ABBREV_TAC `PP = bytes_to_int128
    (APPEND (SUB_LIST (l1_curr_len + 16,val (tail_len:int64)) (pt_in:byte list))
            (SUB_LIST (val tail_len,16 - val tail_len) (int128_to_bytes CC)))` THEN
  (* The bytes of PP; and the output, that of l1_curr_len bytes followed by
     CC before the loop, and by the cipher stealing of the tail after it. *)
  MP_TAC(end_itlist CONJ
   [ISPECL [`pt_in:byte list`; `l1_curr_len + 16`; `val (tail_len:int64)`; `CC:int128`]
      EL_CIPHER_STEALING_BLOCK;
    SPECL [`l1_curr_blocks:num`; `pt_in:byte list`; `iv:int128`;
           `key1_lst:int128 list`; `key2_lst:int128 list`]
      LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS;
    SPECL [`l1_curr_blocks:num`; `0`; `pt_in:byte list`; `iv:int128`;
           `key1_lst:int128 list`; `key2_lst:int128 list`] AES256_XTS_ENCRYPT_SPLIT_TAIL;
    SPECL [`l1_curr_blocks:num`; `val (tail_len:int64)`; `pt_in:byte list`; `iv:int128`;
           `key1_lst:int128 list`; `key2_lst:int128 list`] AES256_XTS_ENCRYPT_SPLIT_TAIL]) THEN
  ASM_REWRITE_TAC[LE_REFL; ADD_CLAUSES; ARITH; aes256_xts_encrypt_tail; cipher_stealing_encrypt;
                  LET_DEF; LET_END_DEF; CALCULATE_TWEAK_EXPAND] THEN
  STRIP_TAC THEN
  (* The stores of the loop and the exit are in bytes (ctxt_p,len) by arithmetic
     on the abbreviated length. *)
  ABBREV_TAC `vallen = val (len:int64)` THEN

  (* Invariant proof for .composite_enc_loop *)
  (* Invariant:
    X0 points to tail of pt_in; Pm in specs
    X1 points to starting of last full block of ct_out; CC
    X13 points to tail of ct_out; will become Cm at the end of the loop
    X20 = X0, points to tail of pt_in; Pm
    X21 holds decreasing tail_len
    Q6 holds last tweak
    Q16 ... Q7 holds the key schedule for encryption

    Memory: ptxt_p points to the input
    Memory: Up to the last block, the output pointed to by ctxt_p matches the specification
    Memory: X13 points to tail location in the output, to which Cm is copyied byte by byte from where X1 points
    Memory: X1 (= X13 - 0x10) points to CC = [Cm | CP] will become PP = [Pm | CP] by copying Pm one byte at a time to override Cm
    Loop: bytes are copied in decreasing addresses, i.e. X21 is an offset to both X1 and X13
          decreasing from "tail" down to 0. The iterator i is the value of X21.
    Memory: For the block pointed to by X1, for each byte
      [0,i) -- still that of CC, in Cm
      [i,16) -- already that of PP = [Pm | CP]: Pm copied in, or CP left
    Memory: For the tail pointed to by X13, for each byte
      [i,tail_len) -- copied over from Cm
    Each of these is a bounded quantifier over the byte offset. The stepper
    carries such a fact across a store outside its range, so an iteration
    only splits byte i off the ranges it changes.

              +----------------+                +----------------+
              |     P_m-1      |                |  P_m |  CP     |
              +----------------+                +----------------+
                      |                                ^  |
                      |                            <-- |  |
      l1_curr_len     | Enc    curr_len               x21 |  Enc
              |       |        |                       |  |
              v       v        v             +---------+  v
              +----------------+             |  +----------------+
              |  C_m |    CP   |             |  |     C_m-1      |
              +----------------+             |  +--------+-------+
              ^      ^                       |           |
              |  <-- |                       |           |
              x1    x21 (decreasing offset)  |           |
                    ||                       |           |
                    +------------------------+           |
                     |            (2)                    |
                     +------------------------------+    |
                                       (1)          |    |
              +----------------+                +---v--+ |
              |     C_m-1      |                | C_m  | |
              +----------------+                +------+ |
              ^       ^                         ^        |
              |       |                         |        |
              x1      |             (3)         x13      |
                      +----------------------------------+

  1, 2 and 3 are order of moving bytes because they're written to the same place.
  - 1 and 2 are in a loop iterating over the bytes at offset x21
  - 3 is after the loop and last block encryption (decryption) writing the block at the output at x1

  *)

  ENSURES_WHILE_PADOWN_TAC
    `val (tail_len:int64)` (* counter begin number *)
    `0` (* counter end number *)
    `pc + 0x9f4` (* loop body start PC *)
    `pc + 0xa08` (* loop backedge branch PC *)
    `\i s.
        // loop invariant at the end of the loop iteration
        ( read X0 s = word_add ptxt_p (word (l1_curr_len + 0x10)) /\
          read X1 s = word_add ctxt_p (word l1_curr_len)  /\
          read X13 s = word_add ctxt_p (word (l1_curr_len + 0x10)) /\
          read X20 s = word_add ptxt_p (word (l1_curr_len + 0x10)) /\
          read X21 s = (word i):int64 /\
          read Q6 s = calculate_tweak (acc_blocks num_5blocks len_full_blocks true) iv key2_lst /\
          read Q16 s = k1_0 /\ read Q17 s = k1_1 /\ read Q12 s = k1_2 /\ read Q13 s = k1_3 /\
          read Q14 s = k1_4 /\ read Q15 s = k1_5 /\ read Q4 s = k1_6 /\ read Q5 s = k1_7 /\
          read Q18 s = k1_8 /\ read Q19 s = k1_9 /\ read Q20 s = k1_10 /\ read Q21 s = k1_11 /\
          read Q22 s = k1_12 /\ read Q23 s = k1_13 /\ read Q7 s = k1_14 /\
          xts_unread pt_in ptxt_p (l1_curr_len+16) ((l1_curr_len+16)+i) s /\
          // Encryption is correct up until l1_curr_len
          byte_list_at (aes256_xts_encrypt pt_in l1_curr_len iv key1_lst key2_lst)
                          ctxt_p (word l1_curr_len) s /\
          // The block: bytes [0,i) still those of CC, bytes [i,16) those of PP
          (!j. j < i
               ==> read (memory :> bytes8 (word_add ctxt_p (word (l1_curr_len + j)))) s =
                   EL j (int128_to_bytes CC)) /\
          (!j. i <= j /\ j < 16
               ==> read (memory :> bytes8 (word_add ctxt_p (word (l1_curr_len + j)))) s =
                   EL j (int128_to_bytes PP)) /\
          // The tail: bytes [i,tail_len) of Cm, copied from CC before Pm overwrote them
          (!j. i <= j /\ j < val (tail_len:int64)
               ==> read (memory :> bytes8
                     (word_add ctxt_p (word ((l1_curr_len + 16) + j)))) s =
                   EL j (int128_to_bytes CC))) /\
        // loop backedge condition
        (read ZF s <=> i = 0) /\
        (read NF s <=> ival ((word i):int64) < &0) /\
        (read VF s <=> ~(ival ((word (i + 1)):int64) - &1 = ival ((word i):int64)))` THEN
  (* The body's pre splits off its last unread byte and block byte, and the
     exit's block of PP is read back as one 128-bit word. *)
  ASM_REWRITE_TAC[byte_list_at; xts_unread; FORALL_RANGE_LAST; LE_0;
                  GSYM READ_BYTES128_EQ_BYTES8] THEN
  REPEAT CONJ_TAC THENL
  [
    (* Subgoal1: 0 < val tail_len *)
    ASM_ARITH_TAC; (* 5 goals *)

    (* Subgoal2: invariant holds before entering loop; the tst/b.eq falls
       through to the cipher stealing, the tail being nonzero. The block
       before the tail is CC, whose bytes from tail_len on are those of PP. *)
    ARM_SIM_TAC AES256_XTS_ENCRYPT_EXEC (1--5) THEN
    ASM_SIMP_TAC[WORD_VAL; EL_APPEND; LT_ADD_LCANCEL; ADD_SUB2;
                 WORD_RULE `word_sub (word_add p (word (l + 16))) (word 16):int64 =
                            word_add p (word l)`;
                 ARITH_RULE `i < l ==> i < l + 16`; ARITH_RULE `~(l + j < l)`;
                 ARITH_RULE `val (tail_len:int64) < 16 /\ j < val tail_len ==> j < 16`;
                 ARITH_RULE `t <= j ==> ~(j < t)`; ARITH_RULE `~(t <= j /\ j < t)`];

    (* Subgoal 3: the iteration from i + 1 to i moves byte i of CC to the tail
       and byte i of Pm into the block. The stepper carries every other fact,
       the pre having split byte i off its ranges; the post splits it off
       again, from the ranges that gained it. *)
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `word_sub (word (i + 1)) (word 1):int64 = word i /\
                  val (word i:int64) = i /\
                  (l1_curr_len + 16) + i < vallen` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN TRY(MATCH_MP_TAC VAL_WORD_EQ) THEN
      REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    XTS_BUFFER_CASES_TAC THEN ARM_SIM_TAC AES256_XTS_ENCRYPT_EXEC (1--5) THEN
    ONCE_REWRITE_TAC[FORALL_RANGE_FIRST] THEN
    ASM_SIMP_TAC[WORD_ZX_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];

    (* Subgoal 4: Prove backedge is taken when i > 0: the b.gt sees i > 0
       and no signed overflow, i and i + 1 being small. *)
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IVAL_WORD_LT; GSYM INT_OF_NUM_ADD; INT_OF_NUM_LT; LT;
                 INT_ARITH `!x:int. (x + &1) - &1 = x`;
                 ARITH_RULE `i < val (tail_len:int64) /\ val tail_len < 16 ==> i < 2 EXP 63`;
                 ARITH_RULE `i < val (tail_len:int64) /\ val tail_len < 16 ==> i + 1 < 2 EXP 63`] THEN
    ARM_SIM_TAC AES256_XTS_ENCRYPT_EXEC [1];

    (* Subgoal 5: after the loop, at i = 0, the block at ctxt_p + l1_curr_len
       is PP. Its encryption is stored there, and with the tail stored by the
       loop the output is the cipher stealing of aes256_xts_encrypt_tail. *)
    ARM_SIM_TAC AES256_XTS_ENCRYPT_EXEC (1--33) THEN
    UNDISCH_THEN `l1_curr_len + 16 + val (tail_len:int64) = vallen` (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC BREAK_DATA_INTO_PARTS_ENCRYPT THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[LENGTH_APPEND; LENGTH_OF_INT128_TO_BYTES; LENGTH_SUB_LIST; SUB_0; LE_REFL;
                   ARITH_RULE `t < 16 ==> MIN t 16 = t`];
      ASM_SIMP_TAC[EL_APPEND];
      (* The block stored is the AES-XTS encryption of PP. *)
      ASM_SIMP_TAC[SUB_LIST_APPEND_RIGHT_LEMMA; SUB_LIST_APPEND_LEFT;
                   LENGTH_OF_INT128_TO_BYTES; LE_REFL; SUB_LIST_OF_INT128_TO_BYTES;
                   GSYM READ_BYTES128_EQ_BYTES8] THEN
      (* Unfold the tweak from round 0 and the last XOR, as XTSENC_TAC does. *)
      REWRITE_TAC[AESE_XOR_KEY; WORD_XOR_XOR_KEY] THEN
      EXPAND_TAC "key1_lst" THEN
      REWRITE_TAC(AES256_XTS_ENCRYPT_ROUND_AES256_ENCRYPT :: aes256_encrypt ::
                  aes256_encrypt_round :: aese :: aesmc :: EL_15_128_CLAUSES) THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[WORD_XOR_SYM];
      ASM_SIMP_TAC[APPEND_ASSOC; SUB_LIST_APPEND_RIGHT_LEMMA; LENGTH_APPEND;
                   LENGTH_OF_INT128_TO_BYTES; SUB_LIST_IDEMPOTENT; EL_SUB_LIST; LT_IMP_LE]]
  ] (* end of loop invariant proof. *)
);;


(* Proof: Less than 2 blocks *)
let AES_XTS_ENCRYPT_LT_2BLOCK_CORRECT = time prove(
  `!ptxt_p ctxt_p len key1_p key2_p iv_p
    pt_in iv
    k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14
    k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14
    pc.
    xts_compatible_buffers ptxt_p ctxt_p (val len) /\ PAIRWISE nonoverlapping
    [(word pc, LENGTH aes256_xts_encrypt_mc);
    (ctxt_p, val len);
    (key1_p, 244);
    (key2_p, 244)] /\
    val len >= 16 /\ val len < 0x20 /\ LENGTH pt_in = val len /\
    [k1_0; k1_1; k1_2; k1_3; k1_4; k1_5; k1_6; k1_7; k1_8; k1_9; k1_10;
       k1_11; k1_12; k1_13; k1_14] = key1_lst /\
    [k2_0; k2_1; k2_2; k2_3; k2_4; k2_5; k2_6; k2_7; k2_8; k2_9; k2_10;
       k2_11; k2_12; k2_13; k2_14] = key2_lst
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes256_xts_encrypt_mc /\
         read PC s = word (pc + 0x1c) /\
         C_ARGUMENTS [ptxt_p; ctxt_p; len; key1_p; key2_p; iv_p] s /\
         byte_list_at pt_in ptxt_p len s /\
           read(memory :> bytes128 iv_p) s = iv /\
           set_key_schedule s key1_p k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14 /\
           set_key_schedule s key2_p k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14)
      (\s. read PC s = word (pc + 0xa8c) /\ //LENGTH aes256_xts_encrypt_mc - 8*4 = 0xaac - 0x8 * 0x4
           byte_list_at (aes256_xts_encrypt pt_in (val len) iv key1_lst key2_lst) ctxt_p len s
      )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(ctxt_p, val len)])
    `,
  REWRITE_TAC [(REWRITE_CONV [aes256_xts_encrypt_mc] THENC LENGTH_CONV) `LENGTH aes256_xts_encrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; byte_list_at; C_ARGUMENTS; SOME_FLAGS; PAIRWISE; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  SUBGOAL_THEN `word_add (word_and len (word 0xf))
    (word_and len (word 0xfffffffffffffff0)) = len:int64` ASSUME_TAC THENL
  [REWRITE_TAC[word_split_lemma]; ALL_TAC] THEN
  ABBREV_TAC `len_full_blocks:int64 = word_and len (word 0xfffffffffffffff0)` THEN
  ABBREV_TAC `tail_len:int64 = word_and len (word 0xf)` THEN
  ABBREV_TAC `num_5blocks = (word (val (len_full_blocks:int64) DIV 0x50)):int64` THEN

  SUBGOAL_THEN `val (len_full_blocks:int64) = 16` ASSUME_TAC THENL
  [ EXPAND_TAC "len_full_blocks" THEN
    REWRITE_TAC[NUM_BLOCKS_TO_VAL] THEN
    IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val (len:int64) DIV 16 = 1` SUBST1_TAC THENL
    [ MATCH_MP_TAC(MESON[LE_ANTISYM] `m <= n /\ n <= m ==> m = n`) THEN
      CONJ_TAC THENL [ ASM_ARITH_TAC; ASM_ARITH_TAC];
      ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN

  (* Prove property until start of cipher stealing. *)
  ENSURES_SEQUENCE_TAC `pc + 0x9e0`
  `\s.
    read X0 s = word_add ptxt_p (word (acc_len num_5blocks len_full_blocks)) /\
    read X1 s = word_add ctxt_p (word (acc_len num_5blocks len_full_blocks)) /\
    read X3 s = key1_p /\
    read X21 s = tail_len /\
    read Q6 s = calculate_tweak (acc_blocks num_5blocks len_full_blocks T) iv key2_lst /\
    read X19 s = word 0x87 /\
    read Q16 s = k1_0 /\ read Q17 s = k1_1 /\ read Q12 s = k1_2 /\ read Q13 s = k1_3 /\
    read Q14 s = k1_4 /\ read Q15 s = k1_5 /\ read Q4 s = k1_6 /\ read Q5 s = k1_7 /\
    read Q18 s = k1_8 /\ read Q19 s = k1_9 /\ read Q20 s = k1_10 /\ read Q21 s = k1_11 /\
    read Q22 s = k1_12 /\ read Q23 s = k1_13 /\ read Q7 s = k1_14 /\
    xts_unread pt_in ptxt_p (acc_len num_5blocks len_full_blocks) (val (len:int64)) s /\
    byte_list_at (aes256_xts_encrypt pt_in (acc_len num_5blocks len_full_blocks) iv key1_lst key2_lst)
                ctxt_p (word (acc_len num_5blocks len_full_blocks)) s` THEN
  CONJ_TAC THENL
  [
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X19; X20; X21; X22],,
      MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
      MAYCHANGE [memory :> bytes128 ctxt_p]` THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONJ_TAC THENL [
    REPEAT (GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM SEQ_ASSOC] THEN
            MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
    ABBREV_TAC `vallen = val (len:int64)` THEN
    SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN

    REWRITE_TAC[byte_list_at] THEN
    ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `pt_in:byte list` (fun src initial ->
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (1--2) THEN

    (* Discharge if condition *)
    SUBGOAL_THEN
      `ival (word_sub (len:int64) (word 0x10)) < &0x0
      <=> ~(ival (len:int64) - &0x10 = ival (word_sub (len:int64) (word 0x10)))` MP_TAC THENL
    [ MP_TAC (BITBLAST_RULE
        `val (len:int64) >= 0x10 ==> val len < 0x20 ==>
        ival (word_sub len (word 0x10)) >= &0x0`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC (BITBLAST_RULE
        `val (len:int64) >= 0x10 ==> val len < 0x20 ==>
         ival (len:int64) - &0x10 = ival (word_sub len (word 0x10))`) THEN
      ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN

    MP_TAC (SPECL [`ptxt_p:int64`; `len:int64`; `pt_in:byte list`; `s2:armstate`] READ_LT_2BLOCK) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN

    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (3--65) THEN
    (* Prove Q6 stores initial tweak *)
    FIRST_X_ASSUM(MP_TAC o SPEC `(calculate_tweak 0 iv key2_lst)`
      o  MATCH_MP (MESON[] `read Q6 s = a ==> !a'. a = a' ==> read Q6 s = a'`)) THEN
    ANTS_TAC THENL
    [ REWRITE_TAC[CONJUNCT1 calculate_tweak] THEN
      EXPAND_TAC "key2_lst" THEN
      REWRITE_TAC[XTS_INIT_TWEAK_AES256_ENCRYPT] THEN AESENC_TAC; DISCH_TAC] THEN

    (* Simulating until branching into tail1x *)
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (66--77) THEN
    (* Simulate AES-XTS encryption of block in Q0 *)
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (78--108) THEN
    XTSENC_TAC `Q0:(armstate,int128)component` `0` `0` THEN

    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (109--118) THEN (* until b .Lxts_enc_done = arm_B (word 0x8) *)
    TWEAK_TAC `Q6:(armstate,int128)component` `1:num` `0:num` THEN

    SUBGOAL_THEN `val (num_5blocks:int64) = 0` ASSUME_TAC THENL
    [ EXPAND_TAC "num_5blocks" THEN
      UNDISCH_TAC `val (len_full_blocks:int64) = 0x10` THEN
      SIMP_TAC[] THEN DISCH_TAC THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[VAL_WORD_0]; ALL_TAC ] THEN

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
      MP_TAC (SPECL [`0x10`; `ctxt_p:int64`; `(aes256_xts_encrypt pt_in 0x10 iv key1_lst key2_lst):byte list`;
                `s118:armstate`] BYTE_LIST_TO_NUM_THM) THEN
      ANTS_TAC THENL [
        MP_TAC (SPECL [`1`; `pt_in:byte list`; `iv:int128`; `key1_lst:int128 list`; `key2_lst:int128 list`]
                      LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
        ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
      IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_1BLOCK_ENC]
    ]
  ); ALL_TAC] THEN

  (* Reuse the cipher stealing proof *)
  MP_TAC CIPHER_STEALING_ENC_CORRECT THEN
  REWRITE_TAC [(REWRITE_CONV [aes256_xts_encrypt_mc] THENC LENGTH_CONV) `LENGTH aes256_xts_encrypt_mc`] THEN
  REWRITE_TAC[byte_list_at; PAIRWISE; ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN
  ASM_ARITH_TAC
);;

(* Proof: Less than 3 blocks *)
let AES_XTS_ENCRYPT_LT_3BLOCK_CORRECT = time prove(
  `!ptxt_p ctxt_p len key1_p key2_p iv_p
    pt_in iv
    k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14
    k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14
    pc.
    xts_compatible_buffers ptxt_p ctxt_p (val len) /\ PAIRWISE nonoverlapping
    [(word pc, LENGTH aes256_xts_encrypt_mc);
    (ctxt_p, val len);
    (key1_p, 244);
    (key2_p, 244)] /\
    ~(val len < 0x20) /\ val len < 0x30 /\ LENGTH pt_in = val len /\
    [k1_0; k1_1; k1_2; k1_3; k1_4; k1_5; k1_6; k1_7; k1_8; k1_9; k1_10;
       k1_11; k1_12; k1_13; k1_14] = key1_lst /\
    [k2_0; k2_1; k2_2; k2_3; k2_4; k2_5; k2_6; k2_7; k2_8; k2_9; k2_10;
       k2_11; k2_12; k2_13; k2_14] = key2_lst
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes256_xts_encrypt_mc /\
         read PC s = word (pc + 0x1c) /\
         C_ARGUMENTS [ptxt_p; ctxt_p; len; key1_p; key2_p; iv_p] s /\
         byte_list_at pt_in ptxt_p len s /\
           read(memory :> bytes128 iv_p) s = iv /\
           set_key_schedule s key1_p k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14 /\
           set_key_schedule s key2_p k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14)
      (\s. read PC s = word (pc + 0xa8c) /\ //LENGTH aes256_xts_encrypt_mc - 8*4 = 0xaac - 0x8 * 0x4
           byte_list_at (aes256_xts_encrypt pt_in (val len) iv key1_lst key2_lst) ctxt_p len s
      )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(ctxt_p, val len)])
    `,
  REWRITE_TAC [(REWRITE_CONV [aes256_xts_encrypt_mc] THENC LENGTH_CONV) `LENGTH aes256_xts_encrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; byte_list_at; C_ARGUMENTS; SOME_FLAGS; PAIRWISE; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  SUBGOAL_THEN `word_add (word_and len (word 0xf))
    (word_and len (word 0xfffffffffffffff0)) = len:int64` ASSUME_TAC THENL
  [REWRITE_TAC[word_split_lemma]; ALL_TAC] THEN
  ABBREV_TAC `len_full_blocks:int64 = word_and len (word 0xfffffffffffffff0)` THEN
  ABBREV_TAC `tail_len:int64 = word_and len (word 0xf)` THEN
  ABBREV_TAC `num_5blocks = (word (val (len_full_blocks:int64) DIV 0x50)):int64` THEN

  SUBGOAL_THEN `val (len_full_blocks:int64) = 0x20` ASSUME_TAC THENL
  [ EXPAND_TAC "len_full_blocks" THEN
    REWRITE_TAC[NUM_BLOCKS_TO_VAL] THEN
    IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val (len:int64) DIV 16 = 2` SUBST1_TAC THENL
    [ MATCH_MP_TAC(MESON[LE_ANTISYM] `m <= n /\ n <= m ==> m = n`) THEN
      CONJ_TAC THENL [ ASM_ARITH_TAC; ASM_ARITH_TAC];
      ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN

  SUBGOAL_THEN `val (num_5blocks:int64) = 0` ASSUME_TAC THENL
  [ EXPAND_TAC "num_5blocks" THEN
    UNDISCH_TAC `val (len_full_blocks:int64) = 0x20` THEN
    SIMP_TAC[] THEN DISCH_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[VAL_WORD_0]; ALL_TAC ] THEN

  (* Prove property until start of cipher stealing. *)
  ENSURES_SEQUENCE_TAC `pc + 0x9e0`
  `\s.
    read X0 s = word_add ptxt_p (word (acc_len num_5blocks len_full_blocks)) /\
    read X1 s = word_add ctxt_p (word (acc_len num_5blocks len_full_blocks)) /\
    read X3 s = key1_p /\
    read X21 s = tail_len /\
    read Q6 s = calculate_tweak (acc_blocks num_5blocks len_full_blocks T) iv key2_lst /\
    read X19 s = word 0x87 /\
    read Q16 s = k1_0 /\ read Q17 s = k1_1 /\ read Q12 s = k1_2 /\ read Q13 s = k1_3 /\
    read Q14 s = k1_4 /\ read Q15 s = k1_5 /\ read Q4 s = k1_6 /\ read Q5 s = k1_7 /\
    read Q18 s = k1_8 /\ read Q19 s = k1_9 /\ read Q20 s = k1_10 /\ read Q21 s = k1_11 /\
    read Q22 s = k1_12 /\ read Q23 s = k1_13 /\ read Q7 s = k1_14 /\
    xts_unread pt_in ptxt_p (acc_len num_5blocks len_full_blocks) (val (len:int64)) s /\
    byte_list_at (aes256_xts_encrypt pt_in (acc_len num_5blocks len_full_blocks) iv key1_lst key2_lst)
                ctxt_p (word (acc_len num_5blocks len_full_blocks)) s` THEN
  CONJ_TAC THENL
  [
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X19; X20; X21; X22],,
      MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
      MAYCHANGE [memory :> bytes128 ctxt_p;
                 memory :> bytes128 (word_add ctxt_p (word 0x10))]` THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONJ_TAC THENL [
    REPEAT (GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM SEQ_ASSOC] THEN
            MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
    ABBREV_TAC `vallen = val (len:int64)` THEN
    SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN

    REWRITE_TAC[byte_list_at] THEN
    ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `pt_in:byte list` (fun src initial ->
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (1--2) THEN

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

    MP_TAC (SPECL [`ptxt_p:int64`; `len:int64`; `pt_in:byte list`; `s2:armstate`] READ_LT_3BLOCK) THEN
    ASM_SIMP_TAC[] THEN  REPEAT STRIP_TAC THEN

    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (3--65) THEN
    (* Prove Q6 stores initial tweak *)
    FIRST_X_ASSUM(MP_TAC o SPEC `(calculate_tweak 0 iv key2_lst)`
      o  MATCH_MP (MESON[] `read Q6 s = a ==> !a'. a = a' ==> read Q6 s = a'`)) THEN
    ANTS_TAC THENL
    [ REWRITE_TAC[CONJUNCT1 calculate_tweak] THEN
      EXPAND_TAC "key2_lst" THEN
      REWRITE_TAC[XTS_INIT_TWEAK_AES256_ENCRYPT] THEN AESENC_TAC; DISCH_TAC] THEN

    (* Simulating until branching into tail2x *)
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (66--87) THEN
    TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
    (* Simulate AES-XTS encryption of blocks in Q0, Q1 *)
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (88--148) THEN
    XTSENC_TAC `Q0:(armstate,int128)component`    `0` `0` THEN
    XTSENC_TAC `Q1:(armstate,int128)component` `0x10` `1` THEN
    (* until b .Lxts_enc_done = arm_B (word 0xac) *)
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (149--158) THEN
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
      MP_TAC (SPECL [`0x20`; `ctxt_p:int64`; `(aes256_xts_encrypt pt_in 0x20 iv key1_lst key2_lst):byte list`;
                `s158:armstate`] BYTE_LIST_TO_NUM_THM) THEN
      ANTS_TAC THENL [
        MP_TAC (SPECL [`2`; `pt_in:byte list`; `iv:int128`; `key1_lst:int128 list`; `key2_lst:int128 list`]
                      LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
        ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
      IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_2BLOCKS_ENC]
    ]
  ); ALL_TAC] THEN

  (* Reuse the cipher stealing proof *)
  MP_TAC CIPHER_STEALING_ENC_CORRECT THEN
  REWRITE_TAC [(REWRITE_CONV [aes256_xts_encrypt_mc] THENC LENGTH_CONV) `LENGTH aes256_xts_encrypt_mc`] THEN
  REWRITE_TAC[byte_list_at; PAIRWISE; ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN
  ASM_ARITH_TAC
);;

(* Proof: Less than 4 blocks *)
let AES_XTS_ENCRYPT_LT_4BLOCK_CORRECT = time prove(
  `!ptxt_p ctxt_p len key1_p key2_p iv_p
    pt_in iv
    k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14
    k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14
    pc.
    xts_compatible_buffers ptxt_p ctxt_p (val len) /\ PAIRWISE nonoverlapping
    [(word pc, LENGTH aes256_xts_encrypt_mc);
    (ctxt_p, val len);
    (key1_p, 244);
    (key2_p, 244)] /\
    ~(val len < 0x30) /\ val len < 0x40 /\ LENGTH pt_in = val len /\
    [k1_0; k1_1; k1_2; k1_3; k1_4; k1_5; k1_6; k1_7; k1_8; k1_9; k1_10;
       k1_11; k1_12; k1_13; k1_14] = key1_lst /\
    [k2_0; k2_1; k2_2; k2_3; k2_4; k2_5; k2_6; k2_7; k2_8; k2_9; k2_10;
       k2_11; k2_12; k2_13; k2_14] = key2_lst
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes256_xts_encrypt_mc /\
         read PC s = word (pc + 0x1c) /\
         C_ARGUMENTS [ptxt_p; ctxt_p; len; key1_p; key2_p; iv_p] s /\
         byte_list_at pt_in ptxt_p len s /\
           read(memory :> bytes128 iv_p) s = iv /\
           set_key_schedule s key1_p k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14 /\
           set_key_schedule s key2_p k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14)
      (\s. read PC s = word (pc + 0xa8c) /\ //LENGTH aes256_xts_encrypt_mc - 8*4 = 0xaac - 0x8 * 0x4
           byte_list_at (aes256_xts_encrypt pt_in (val len) iv key1_lst key2_lst) ctxt_p len s
      )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(ctxt_p, val len)])
    `,
  REWRITE_TAC [(REWRITE_CONV [aes256_xts_encrypt_mc] THENC LENGTH_CONV) `LENGTH aes256_xts_encrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; byte_list_at; C_ARGUMENTS; SOME_FLAGS; PAIRWISE; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  SUBGOAL_THEN `word_add (word_and len (word 0xf))
    (word_and len (word 0xfffffffffffffff0)) = len:int64` ASSUME_TAC THENL
  [REWRITE_TAC[word_split_lemma]; ALL_TAC] THEN
  ABBREV_TAC `len_full_blocks:int64 = word_and len (word 0xfffffffffffffff0)` THEN
  ABBREV_TAC `tail_len:int64 = word_and len (word 0xf)` THEN
  ABBREV_TAC `num_5blocks = (word (val (len_full_blocks:int64) DIV 0x50)):int64` THEN

  SUBGOAL_THEN `val (len_full_blocks:int64) = 0x30` ASSUME_TAC THENL
  [ EXPAND_TAC "len_full_blocks" THEN
    REWRITE_TAC[NUM_BLOCKS_TO_VAL] THEN
    IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val (len:int64) DIV 16 = 3` SUBST1_TAC THENL
    [ MATCH_MP_TAC(MESON[LE_ANTISYM] `m <= n /\ n <= m ==> m = n`) THEN
      CONJ_TAC THENL [ ASM_ARITH_TAC; ASM_ARITH_TAC];
      ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN

  SUBGOAL_THEN `val (num_5blocks:int64) = 0` ASSUME_TAC THENL
  [ EXPAND_TAC "num_5blocks" THEN
    UNDISCH_TAC `val (len_full_blocks:int64) = 0x30` THEN
    SIMP_TAC[] THEN DISCH_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[VAL_WORD_0]; ALL_TAC ] THEN

  (* Prove property until start of cipher stealing. *)
  ENSURES_SEQUENCE_TAC `pc + 0x9e0`
  `\s.
    read X0 s = word_add ptxt_p (word (acc_len num_5blocks len_full_blocks)) /\
    read X1 s = word_add ctxt_p (word (acc_len num_5blocks len_full_blocks)) /\
    read X3 s = key1_p /\
    read X21 s = tail_len /\
    read Q6 s = calculate_tweak (acc_blocks num_5blocks len_full_blocks T) iv key2_lst /\
    read X19 s = word 0x87 /\
    read Q16 s = k1_0 /\ read Q17 s = k1_1 /\ read Q12 s = k1_2 /\ read Q13 s = k1_3 /\
    read Q14 s = k1_4 /\ read Q15 s = k1_5 /\ read Q4 s = k1_6 /\ read Q5 s = k1_7 /\
    read Q18 s = k1_8 /\ read Q19 s = k1_9 /\ read Q20 s = k1_10 /\ read Q21 s = k1_11 /\
    read Q22 s = k1_12 /\ read Q23 s = k1_13 /\ read Q7 s = k1_14 /\
    xts_unread pt_in ptxt_p (acc_len num_5blocks len_full_blocks) (val (len:int64)) s /\
    byte_list_at (aes256_xts_encrypt pt_in (acc_len num_5blocks len_full_blocks) iv key1_lst key2_lst)
                ctxt_p (word (acc_len num_5blocks len_full_blocks)) s` THEN
  CONJ_TAC THENL
  [
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X19; X20; X21; X22],,
      MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
      MAYCHANGE [memory :> bytes128 ctxt_p;
                 memory :> bytes128 (word_add ctxt_p (word 0x10));
                 memory :> bytes128 (word_add ctxt_p (word 0x20))]` THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONJ_TAC THENL [
    REPEAT (GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM SEQ_ASSOC] THEN
            MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
    ABBREV_TAC `vallen = val (len:int64)` THEN
    SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN

    REWRITE_TAC[byte_list_at] THEN
    ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `pt_in:byte list` (fun src initial ->
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (1--2) THEN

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

    MP_TAC (SPECL [`ptxt_p:int64`; `len:int64`; `pt_in:byte list`; `s2:armstate`] READ_LT_4BLOCK) THEN
    ASM_SIMP_TAC[] THEN  REPEAT STRIP_TAC THEN

    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (3--65) THEN
    (* Prove Q6 stores initial tweak *)
    FIRST_X_ASSUM(MP_TAC o SPEC `(calculate_tweak 0 iv key2_lst)`
      o  MATCH_MP (MESON[] `read Q6 s = a ==> !a'. a = a' ==> read Q6 s = a'`)) THEN
    ANTS_TAC THENL
    [ REWRITE_TAC[CONJUNCT1 calculate_tweak] THEN
      EXPAND_TAC "key2_lst" THEN
      REWRITE_TAC[XTS_INIT_TWEAK_AES256_ENCRYPT] THEN AESENC_TAC; DISCH_TAC] THEN

    (* Simulating until branching into tail3x *)
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (66--87) THEN
    TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (88--95) THEN
    TWEAK_TAC `Q9:(armstate,int128)component` `2:num` `1:num` THEN
    (* Simulate AES-XTS encryption of block in Q0, Q1, Q24 *)
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (96--187) THEN
    XTSENC_TAC  `Q0:(armstate,int128)component`    `0` `0` THEN
    XTSENC_TAC  `Q1:(armstate,int128)component` `0x10` `1` THEN
    XTSENC_TAC `Q24:(armstate,int128)component` `0x20` `2` THEN
    (* until b .Lxts_enc_done = arm_B (word 0x1c8) *)
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (188--198) THEN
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
      MP_TAC (SPECL [`0x30`; `ctxt_p:int64`; `(aes256_xts_encrypt pt_in 0x30 iv key1_lst key2_lst):byte list`;
                `s198:armstate`] BYTE_LIST_TO_NUM_THM) THEN
      ANTS_TAC THENL [
        MP_TAC (SPECL [`3`; `pt_in:byte list`; `iv:int128`; `key1_lst:int128 list`; `key2_lst:int128 list`]
                      LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
        ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
      IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_3BLOCKS_ENC]
    ]
  ); ALL_TAC] THEN

  (* Reuse the cipher stealing proof *)
  MP_TAC CIPHER_STEALING_ENC_CORRECT THEN
  REWRITE_TAC [(REWRITE_CONV [aes256_xts_encrypt_mc] THENC LENGTH_CONV) `LENGTH aes256_xts_encrypt_mc`] THEN
  REWRITE_TAC[byte_list_at; PAIRWISE; ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN
  ASM_ARITH_TAC
);;

(* Proof: Less than 5 blocks *)
let AES_XTS_ENCRYPT_LT_5BLOCK_CORRECT = time prove(
  `!ptxt_p ctxt_p len key1_p key2_p iv_p
    pt_in iv
    k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14
    k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14
    pc.
    xts_compatible_buffers ptxt_p ctxt_p (val len) /\ PAIRWISE nonoverlapping
    [(word pc, LENGTH aes256_xts_encrypt_mc);
    (ctxt_p, val len);
    (key1_p, 244);
    (key2_p, 244)] /\
    ~(val len < 0x40) /\ val len < 0x50 /\ LENGTH pt_in = val len /\
    [k1_0; k1_1; k1_2; k1_3; k1_4; k1_5; k1_6; k1_7; k1_8; k1_9; k1_10;
       k1_11; k1_12; k1_13; k1_14] = key1_lst /\
    [k2_0; k2_1; k2_2; k2_3; k2_4; k2_5; k2_6; k2_7; k2_8; k2_9; k2_10;
       k2_11; k2_12; k2_13; k2_14] = key2_lst
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aes256_xts_encrypt_mc /\
         read PC s = word (pc + 0x1c) /\
         C_ARGUMENTS [ptxt_p; ctxt_p; len; key1_p; key2_p; iv_p] s /\
         byte_list_at pt_in ptxt_p len s /\
           read(memory :> bytes128 iv_p) s = iv /\
           set_key_schedule s key1_p k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14 /\
           set_key_schedule s key2_p k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14)
      (\s. read PC s = word (pc + 0xa8c) /\ //LENGTH aes256_xts_encrypt_mc - 8*4 = 0xaac - 0x8 * 0x4
           byte_list_at (aes256_xts_encrypt pt_in (val len) iv key1_lst key2_lst) ctxt_p len s
      )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(ctxt_p, val len)])
    `,
  REWRITE_TAC [(REWRITE_CONV [aes256_xts_encrypt_mc] THENC LENGTH_CONV) `LENGTH aes256_xts_encrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; byte_list_at; C_ARGUMENTS; SOME_FLAGS; PAIRWISE; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  SUBGOAL_THEN `word_add (word_and len (word 0xf))
    (word_and len (word 0xfffffffffffffff0)) = len:int64` ASSUME_TAC THENL
  [REWRITE_TAC[word_split_lemma]; ALL_TAC] THEN
  ABBREV_TAC `len_full_blocks:int64 = word_and len (word 0xfffffffffffffff0)` THEN
  ABBREV_TAC `tail_len:int64 = word_and len (word 0xf)` THEN
  ABBREV_TAC `num_5blocks = (word (val (len_full_blocks:int64) DIV 0x50)):int64` THEN

  SUBGOAL_THEN `val (len_full_blocks:int64) = 0x40` ASSUME_TAC THENL
  [ EXPAND_TAC "len_full_blocks" THEN
    REWRITE_TAC[NUM_BLOCKS_TO_VAL] THEN
    IMP_REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val (len:int64) DIV 16 = 4` SUBST1_TAC THENL
    [ MATCH_MP_TAC(MESON[LE_ANTISYM] `m <= n /\ n <= m ==> m = n`) THEN
      CONJ_TAC THENL [ ASM_ARITH_TAC; ASM_ARITH_TAC];
      ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN

  SUBGOAL_THEN `val (num_5blocks:int64) = 0` ASSUME_TAC THENL
  [ EXPAND_TAC "num_5blocks" THEN
    UNDISCH_TAC `val (len_full_blocks:int64) = 0x40` THEN
    SIMP_TAC[] THEN DISCH_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[VAL_WORD_0]; ALL_TAC ] THEN

  (* Prove property until start of cipher stealing. *)
  ENSURES_SEQUENCE_TAC `pc + 0x9e0`
  `\s.
    read X0 s = word_add ptxt_p (word (acc_len num_5blocks len_full_blocks)) /\
    read X1 s = word_add ctxt_p (word (acc_len num_5blocks len_full_blocks)) /\
    read X3 s = key1_p /\
    read X21 s = tail_len /\
    read Q6 s = calculate_tweak (acc_blocks num_5blocks len_full_blocks T) iv key2_lst /\
    read X19 s = word 0x87 /\
    read Q16 s = k1_0 /\ read Q17 s = k1_1 /\ read Q12 s = k1_2 /\ read Q13 s = k1_3 /\
    read Q14 s = k1_4 /\ read Q15 s = k1_5 /\ read Q4 s = k1_6 /\ read Q5 s = k1_7 /\
    read Q18 s = k1_8 /\ read Q19 s = k1_9 /\ read Q20 s = k1_10 /\ read Q21 s = k1_11 /\
    read Q22 s = k1_12 /\ read Q23 s = k1_13 /\ read Q7 s = k1_14 /\
    xts_unread pt_in ptxt_p (acc_len num_5blocks len_full_blocks) (val (len:int64)) s /\
    byte_list_at (aes256_xts_encrypt pt_in (acc_len num_5blocks len_full_blocks) iv key1_lst key2_lst)
                ctxt_p (word (acc_len num_5blocks len_full_blocks)) s` THEN
  CONJ_TAC THENL
  [
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X19; X20; X21; X22],,
      MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
      MAYCHANGE [memory :> bytes128 ctxt_p;
                 memory :> bytes128 (word_add ctxt_p (word 0x10));
                 memory :> bytes128 (word_add ctxt_p (word 0x20));
                 memory :> bytes128 (word_add ctxt_p (word 0x30))]` THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONJ_TAC THENL [
    REPEAT (GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM SEQ_ASSOC] THEN
            MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
    ABBREV_TAC `vallen = val (len:int64)` THEN
    SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN

    REWRITE_TAC[byte_list_at] THEN
    ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `pt_in:byte list` (fun src initial ->
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (1--2) THEN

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

    MP_TAC (SPECL [`ptxt_p:int64`; `len:int64`; `pt_in:byte list`; `s2:armstate`] READ_LT_5BLOCK) THEN
    ASM_SIMP_TAC[] THEN  REPEAT STRIP_TAC THEN

    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (3--65) THEN
    (* Prove Q6 stores initial tweak *)
    FIRST_X_ASSUM(MP_TAC o SPEC `(calculate_tweak 0 iv key2_lst)`
      o  MATCH_MP (MESON[] `read Q6 s = a ==> !a'. a = a' ==> read Q6 s = a'`)) THEN
    ANTS_TAC THENL
    [ REWRITE_TAC[CONJUNCT1 calculate_tweak] THEN
      EXPAND_TAC "key2_lst" THEN
      REWRITE_TAC[XTS_INIT_TWEAK_AES256_ENCRYPT] THEN AESENC_TAC; DISCH_TAC] THEN

    (* Simulating until branching into tail4x *)
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (66--87) THEN
    TWEAK_TAC  `Q8:(armstate,int128)component` `1:num` `0:num` THEN
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (88--95) THEN
    TWEAK_TAC  `Q9:(armstate,int128)component` `2:num` `1:num` THEN
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (96--103) THEN
    TWEAK_TAC `Q10:(armstate,int128)component` `3:num` `2:num` THEN
    (* Simulate AES-XTS encryption of block in Q0, Q1, Q24, Q25 *)
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (104--227) THEN
    XTSENC_TAC  `Q0:(armstate,int128)component`    `0` `0` THEN
    XTSENC_TAC  `Q1:(armstate,int128)component` `0x10` `1` THEN
    XTSENC_TAC `Q24:(armstate,int128)component` `0x20` `2` THEN
    XTSENC_TAC `Q25:(armstate,int128)component` `0x30` `3` THEN
    (* until b .Lxts_enc_done = arm_B (word 0x368) *)
    ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (228--238) THEN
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
      MP_TAC (SPECL [`0x40`; `ctxt_p:int64`; `(aes256_xts_encrypt pt_in 0x40 iv key1_lst key2_lst):byte list`;
                `s238:armstate`] BYTE_LIST_TO_NUM_THM) THEN
      ANTS_TAC THENL [
        MP_TAC (SPECL [`4`; `pt_in:byte list`; `iv:int128`; `key1_lst:int128 list`; `key2_lst:int128 list`]
                      LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS) THEN
        ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
      IMP_REWRITE_TAC[READ_BYTES_EQ_READ_BYTE128_4BLOCKS_ENC]
    ]
  ); ALL_TAC] THEN

  (* Reuse the cipher stealing proof *)
  MP_TAC CIPHER_STEALING_ENC_CORRECT THEN
  REWRITE_TAC [(REWRITE_CONV [aes256_xts_encrypt_mc] THENC LENGTH_CONV) `LENGTH aes256_xts_encrypt_mc`] THEN
  REWRITE_TAC[byte_list_at; PAIRWISE; ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN
  ASM_ARITH_TAC
);;

(* Storing the encryption of block k at offset 16 * k extends a correct
   output prefix of 16 * k bytes to one of 16 * k + 16 bytes. The equations
   on m, a and b let the caller keep the offsets in the forms the symbolic
   simulation produced. *)
let AES256_XTS_ENCRYPT_PREFIX_STEP = prove
 (`!ct_ptr pt iv key1 key2 s m a b k.
     read (memory :> bytes128 (word_add ct_ptr (word a))) s =
     aes256_xts_encrypt_round (bytes_to_int128 (SUB_LIST (b,16) pt))
       (calculate_tweak k iv key2) key1
     ==> (m = a + 16 /\ a = 16 * k /\ b = a) /\
         (!j. j < a
              ==> read (memory :> bytes8 (word_add ct_ptr (word j))) s =
                  EL j (aes256_xts_encrypt pt a iv key1 key2))
     ==> (!j. j < m
              ==> read (memory :> bytes8 (word_add ct_ptr (word j))) s =
                  EL j (aes256_xts_encrypt pt m iv key1 key2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY UNDISCH_TAC [`b:num = a`; `a = 16 * k`; `m = a + 16`] THEN
  REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`16 * k + 16`; `ct_ptr:int64`;
    `aes256_xts_encrypt pt (16 * k + 16) iv key1 key2`; `s:armstate`]
    BYTE_LIST_TO_NUM_THM) THEN
  MP_TAC(ISPECL [`16 * k`; `ct_ptr:int64`;
    `aes256_xts_encrypt pt (16 * k) iv key1 key2`; `s:armstate`]
    BYTE_LIST_TO_NUM_THM) THEN
  REWRITE_TAC[ARITH_RULE `16 * k + 16 = 16 * (k + 1)`;
              LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS; LE_REFL] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `16 * (k + 1) = 16 * k + 16`] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] READ_BYTES_AND_BYTE128_SPLIT) THEN
  ASM_REWRITE_TAC[SUB_LIST_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS;
    ARITH_RULE `16 * k + 16 = 16 * (k + 1)`;
    LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS; LE_REFL] THEN
  SIMP_TAC[SUB_LIST_LENGTH_IMPLIES; LENGTH_OF_AES256_XTS_ENCRYPT_FULL_BLOCKS] THEN
  REWRITE_TAC[aes256_xts_encrypt; ARITH_RULE `~(16 * (k + 1) < 16)`] THEN
  SIMP_TAC[MOD_MULT; DIV_MULT; ARITH_EQ; SUB_0] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SIMP_TAC[MOD_MULT; DIV_MULT; ARITH_EQ; SUB_0; ADD_SUB] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `k = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[SUB_LIST_LENGTH_IMPLIES; LENGTH_OF_AES256_XTS_ENCRYPT_TAIL;
             ARITH_RULE `16 * 0 = 0 /\ 16 + MIN 0 16 = 16`] THEN
    REWRITE_TAC[AES256_XTS_ENCRYPT_TAIL_WHEN_1BLOCK; MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH (aes256_xts_encrypt_rec 0 ((k + 1) - 2) pt iv key1 key2) = 16 * k`
  ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_OF_AES256_XTS_ENCRYPT_REC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUB_LIST_APPEND_RIGHT_LEMMA; SUB_LIST_LENGTH_IMPLIES;
               LENGTH_OF_AES256_XTS_ENCRYPT_TAIL; ARITH_RULE `16 + MIN 0 16 = 16`] THEN
  REWRITE_TAC[AES256_XTS_ENCRYPT_TAIL_WHEN_1BLOCK; MULT_SYM]);;

(* Extend the output prefix in the goal by one of the stored blocks. *)
let ENCRYPT_PREFIX_STEP_TAC =
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP AES256_XTS_ENCRYPT_PREFIX_STEP th) THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC]);;

(* Split on the tail-dispatch comparison just simulated, in that form. *)
let TAIL_DISPATCH_TAC =
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[MATCH_MP TAIL_DISPATCH_CONDITIONS (ASSUME
    `val (num_5blocks:int64) * 0x50 <= val (len_full_blocks:int64)`)]) THEN
  COND_CASES_TAC THEN DISCH_TAC;;

(* Close the goal with th, the correctness theorem of one part of the
   routine: an input length range below 0x50 (AES_XTS_ENCRYPT_LT_<n>BLOCK_CORRECT)
   or the cipher stealing after the five-block loop. The goal is an instance of
   th once the code length, the key schedules and the frame are expanded. *)
let ENCRYPT_PART_TAC th =
  MP_TAC th THEN
  REWRITE_TAC [(REWRITE_CONV [aes256_xts_encrypt_mc] THENC LENGTH_CONV)
               `LENGTH aes256_xts_encrypt_mc`] THEN
  REWRITE_TAC[set_key_schedule; byte_list_at; C_ARGUMENTS; SOME_FLAGS; PAIRWISE; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];;

let AES256_XTS_ENCRYPT_CORRECT = prove(
  `!ptxt_p ctxt_p len key1_p key2_p iv_p
    pt_in iv
    k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14
    k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14
    pc.
    (ptxt_p = ctxt_p \/ nonoverlapping (ptxt_p,val len) (ctxt_p,val len)) /\ PAIRWISE nonoverlapping
    [(word pc, LENGTH aes256_xts_encrypt_mc);
    (ctxt_p, val len);
    (key1_p, 244);
    (key2_p, 244)] /\
    val len >= 16 /\ val len <= 2 EXP 24 /\ LENGTH pt_in = val len
  ==> ensures arm
      // precondition
      (\s. aligned_bytes_loaded s (word pc) aes256_xts_encrypt_mc /\
           read PC s = word (pc + 28) /\
           C_ARGUMENTS [ptxt_p; ctxt_p; len; key1_p; key2_p; iv_p] s /\
           byte_list_at pt_in ptxt_p len s /\
           read(memory :> bytes128 iv_p) s = iv /\
           set_key_schedule s key1_p k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14 /\
           set_key_schedule s key2_p k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14
      )
      // postcondition
      (\s. read PC s = word (pc + 0xa8c) /\ //LENGTH aes256_xts_encrypt_mc - 8*4 = 0xaac - 0x8 * 0x4
           byte_list_at (aes256_xts_encrypt pt_in (val len) iv
                [k1_0; k1_1; k1_2; k1_3; k1_4; k1_5; k1_6; k1_7; k1_8; k1_9; k1_10; k1_11; k1_12; k1_13; k1_14]
                [k2_0; k2_1; k2_2; k2_3; k2_4; k2_5; k2_6; k2_7; k2_8; k2_9; k2_10; k2_11; k2_12; k2_13; k2_14])
                ctxt_p len s
      )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [X19; X20; X21; X22],,
     MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15],,
     MAYCHANGE [memory :> bytes(ctxt_p, val len)])`,

  REWRITE_TAC[GSYM xts_compatible_buffers] THEN
  REWRITE_TAC[(REWRITE_CONV [aes256_xts_encrypt_mc] THENC LENGTH_CONV) `LENGTH aes256_xts_encrypt_mc`;
              set_key_schedule; byte_list_at; C_ARGUMENTS; SOME_FLAGS; PAIRWISE; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN

  (* Break len into full blocks and tail *)
  ASSUME_TAC(ISPEC `len:int64` word_split_lemma) THEN
  MAP_EVERY ABBREV_TAC
   [`len_full_blocks:int64 = word_and len (word 0xfffffffffffffff0)`;
    `num_5blocks = (word (val (len_full_blocks:int64) DIV 0x50)):int64`;
    `tail_len:int64 = word_and len (word 0xf)`;
    `key1_lst:int128 list = [k1_0; k1_1; k1_2; k1_3; k1_4; k1_5; k1_6; k1_7; k1_8; k1_9; k1_10; k1_11; k1_12; k1_13; k1_14]`;
    `key2_lst:int128 list = [k2_0; k2_1; k2_2; k2_3; k2_4; k2_5; k2_6; k2_7; k2_8; k2_9; k2_10; k2_11; k2_12; k2_13; k2_14]`] THEN

  (* Case splits on length:
    len < 16 -- error case
    len < 32 -- one block, or one block and a tail
    len < 48 -- two blocks, or two blocks and a tail
    len < 64 -- three blocks, or three blocks and a tail
    len < 80 -- four blocks, or four blocks and a tail
    len >= 80 -- five blocks and up => at least one big loop iteration

    Note: for encrypt, in cipherstealing, the tail is directly processed since the last
          tweak is available from prior calculations. The order of the tweaks is not flipped,
          as in the case of decrypt, between the last block and the tail.
    *)
  MAP_EVERY (fun (bound,th) ->
      ASM_CASES_TAC bound THENL [ENCRYPT_PART_TAC th; ALL_TAC])
   [`val (len:int64) < 0x20`, AES_XTS_ENCRYPT_LT_2BLOCK_CORRECT;
    `val (len:int64) < 0x30`, AES_XTS_ENCRYPT_LT_3BLOCK_CORRECT;
    `val (len:int64) < 0x40`, AES_XTS_ENCRYPT_LT_4BLOCK_CORRECT;
    `val (len:int64) < 0x50`, AES_XTS_ENCRYPT_LT_5BLOCK_CORRECT] THEN

  (* Prove once and for all the bounds for len_full_blocks and num_5blocks *)
  SUBGOAL_THEN `~(val (len_full_blocks:int64) < 0x50) /\
                val len_full_blocks <= 2 EXP 24 /\
                val len_full_blocks <= val (len:int64)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LEN_FULL_BLOCKS_LO_BOUND_THM; NUM_BLOCKS_HI_BOUND_THM;
                  NUM_BLOCKS_LT_LEN_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < val (num_5blocks:int64) /\
                val num_5blocks * 0x50 <= val (len_full_blocks:int64)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`len_full_blocks:int64`; `num_5blocks:int64`]
      NUM_5BLOCKS_LO_BOUND_THM) THEN
    EXPAND_TAC "num_5blocks" THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN

  (* Verify properties of the program until the beginning of the loop.
     This saves work in the second subgoal of the loop invariant and brings it here.
     Up to the loop:
     - First 5 tweaks are calculated from the iv
     - X2 contains len_full_blocks
     - X8 contains num_5blocks
     - key1 schedule is loaded in Q registers
     - X9 and X10 are not needed to be spelled out for the proof itself, but to be
       kept in the assumption list after the proof *)
  ENSURES_SEQUENCE_TAC
  `pc + 0x140`
  `\s.
      read X0 s = ptxt_p /\
      read X1 s = ctxt_p /\
      read X2 s = len_full_blocks /\
      read X3 s = key1_p /\
      read X21 s = tail_len /\
      read X8 s = num_5blocks /\
      read X9  s = word_zx (calculate_tweak 4 iv key2_lst) /\
      read X10 s = word_subword (calculate_tweak 4 iv key2_lst) (64,64) /\
      read Q6 s = calculate_tweak 0 iv key2_lst /\
      read Q8 s = calculate_tweak 1 iv key2_lst  /\
      read Q9 s = calculate_tweak 2 iv key2_lst  /\
      read Q10 s = calculate_tweak 3 iv key2_lst  /\
      read Q11 s = calculate_tweak 4 iv key2_lst  /\
      read X19 s = word 0x87 /\
      read Q16 s = k1_0 /\ read Q17 s = k1_1 /\ read Q12 s = k1_2 /\ read Q13 s = k1_3 /\
      read Q14 s = k1_4 /\ read Q15 s = k1_5 /\ read Q4 s = k1_6 /\ read Q5 s = k1_7 /\
      read Q18 s = k1_8 /\ read Q19 s = k1_9 /\ read Q20 s = k1_10 /\ read Q21 s = k1_11 /\
      read Q22 s = k1_12 /\ read Q23 s = k1_13 /\ read Q7 s = k1_14 /\
      byte_list_at pt_in ptxt_p len s /\
      byte_list_at (aes256_xts_encrypt pt_in 0 iv key1_lst key2_lst)
                   ctxt_p (word 0) s
  ` THEN
    CONJ_TAC THENL
    [
      (* None of the length checks before the five-block loop is taken: not
         the signed check of len against 16, since 16 <= val len <= 2 EXP 24,
         nor those of len_full_blocks against 0x20, 0x30, 0x40 and 0x50. The
         simulation resolves each of these branches from the facts below and,
         for 0x50, from the bounds above. *)
      SUBGOAL_THEN `~(val (len_full_blocks:int64) < 0x20) /\
                    ~(val len_full_blocks < 0x30) /\ ~(val len_full_blocks < 0x40)`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(BITBLAST_RULE
       `val (len:int64) >= 16 ==> val len <= 2 EXP 24
        ==> (ival (word_sub len (word 0x10)) < &0x0 <=>
             ~(ival len - &0x10 = ival (word_sub len (word 0x10))))`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

      (* ===> Symbolic Simulation: Symbolic execution for initialization of tweak *)
      ENSURES_INIT_TAC "s0" THEN
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (1--65) THEN
      (* Prove Q6 stores initial tweak *)
      FIRST_X_ASSUM(MP_TAC o SPEC `(calculate_tweak 0 iv key2_lst)`
          o  MATCH_MP (MESON[] `read Q6 s = a ==> !a'. a = a' ==> read Q6 s = a'`)) THEN
        ANTS_TAC THENL
        [EXPAND_TAC "key2_lst" THEN
          REWRITE_TAC[CONJUNCT1 calculate_tweak; XTS_INIT_TWEAK_AES256_ENCRYPT] THEN
          AESENC_TAC; DISCH_TAC] THEN

      (* ===> Symbolic Simulation: Symbolic simulating until the next tweak:
                - iv for second block
                - load key schedule
                - x9, x10 store lower and upper halves of tweak 1, and Q8 the
                  full tweak 1 *)
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (66--87) THEN
      TWEAK_TAC `Q8:(armstate,int128)component` `1:num` `0:num` THEN
      (* Q9, Q10 and Q11 store the tweaks of blocks 2, 3 and 4 *)
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (88--95) THEN
      TWEAK_TAC `Q9:(armstate,int128)component` `2:num` `0:num` THEN
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (96--103) THEN
      TWEAK_TAC `Q10:(armstate,int128)component` `3:num` `0:num` THEN
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (105--110) THEN
      TWEAK_TAC `Q11:(armstate,int128)component` `4:num` `0:num` THEN

      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (111--114) THEN

      (* The input is unchanged and the output prefix of length 0 is empty; X8
         is num_5blocks, the quotient by 0x50 as computed by the optimized
         udiv (UDIV_OPT_THM). *)
      ENSURES_FINAL_STATE_TAC THEN
      ASM_SIMP_TAC[byte_list_at; VAL_WORD_0; LT; word_ushr; UDIV_OPT_THM; VAL_BOUND_64]
      ; ALL_TAC
  ] THEN

  (* Prove property until right before cipher stealing *)
  ENSURES_SEQUENCE_TAC `pc + 0x9e0`
  `\s.
      read X0 s = word_add ptxt_p (word (acc_len num_5blocks len_full_blocks)) /\
      read X1 s = word_add ctxt_p (word (acc_len num_5blocks len_full_blocks)) /\
      read X3 s = key1_p /\
      read X21 s = tail_len /\
      read Q6 s = calculate_tweak (acc_blocks num_5blocks len_full_blocks T) iv key2_lst /\
      read X19 s = word 0x87 /\
      read Q16 s = k1_0 /\ read Q17 s = k1_1 /\ read Q12 s = k1_2 /\ read Q13 s = k1_3 /\
      read Q14 s = k1_4 /\ read Q15 s = k1_5 /\ read Q4 s = k1_6 /\ read Q5 s = k1_7 /\
      read Q18 s = k1_8 /\ read Q19 s = k1_9 /\ read Q20 s = k1_10 /\ read Q21 s = k1_11 /\
      read Q22 s = k1_12 /\ read Q23 s = k1_13 /\ read Q7 s = k1_14 /\
      xts_unread pt_in ptxt_p (acc_len num_5blocks len_full_blocks) (val (len:int64)) s /\
      byte_list_at (aes256_xts_encrypt pt_in (acc_len num_5blocks len_full_blocks) iv key1_lst key2_lst)
                  ctxt_p (word (acc_len num_5blocks len_full_blocks)) s` THEN
  CONJ_TAC THENL
  [
    (* Loop invariant of main loop *)
    ENSURES_WHILE_PAUP_TAC
    `0` (* counter begin number *)
    `val (num_5blocks:int64)` (* counter end number *)
    `pc + 0x140` (* loop body start PC *)
    `pc + 0x430` (* loop backedge branch PC *)
    `\i s.
          // loop invariant at the end of the loop iteration
         (read X0  s = word_add ptxt_p (word (0x50 * i)) /\
          read X1  s = word_add ctxt_p (word (0x50 * i)) /\
          read X21 s = tail_len /\
          read X3 s = key1_p /\
          read X2  s = word_sub len_full_blocks (word_mul (word 0x50) (word i)) /\
          read X8  s = word_sub num_5blocks (word i) /\
          read X19 s = word 0x87 /\
          read X9  s = word_zx (calculate_tweak (i * 5 + 4) iv key2_lst) /\
          read X10 s = word_subword (calculate_tweak (i * 5 + 4) iv key2_lst) (64,64) /\
          read Q6  s = calculate_tweak (i * 5) iv key2_lst /\
          read Q8  s = calculate_tweak (i * 5 + 1) iv key2_lst /\
          read Q9  s = calculate_tweak (i * 5 + 2) iv key2_lst /\
          read Q10 s = calculate_tweak (i * 5 + 3) iv key2_lst /\
          read Q11 s = calculate_tweak (i * 5 + 4) iv key2_lst /\
          read Q16 s = k1_0 /\ read Q17 s = k1_1 /\ read Q12 s = k1_2 /\ read Q13 s = k1_3 /\
          read Q14 s = k1_4 /\ read Q15 s = k1_5 /\ read Q4 s = k1_6 /\ read Q5 s = k1_7 /\
          read Q18 s = k1_8 /\ read Q19 s = k1_9 /\ read Q20 s = k1_10 /\ read Q21 s = k1_11 /\
          read Q22 s = k1_12 /\ read Q23 s = k1_13 /\ read Q7 s = k1_14 /\
          xts_unread pt_in ptxt_p (i*80) (val (len:int64)) s /\
          byte_list_at (aes256_xts_encrypt pt_in (0x50 * i) iv key1_lst key2_lst)
                          ctxt_p (word (0x50 * i)) s) /\
          // loop backedge condition
          (read ZF s <=> i = val (num_5blocks:int64))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    [
      (* Subgoal 1.
        0 < `val (num_5blocks:int64)`
        automatically discharged by asm *)

      (* Subgoal 2. Invariant holds before entering the loop: at i = 0 it is
         the precondition, with an empty output prefix. *)
      REWRITE_TAC[byte_list_at; xts_unread; MULT_CLAUSES; ADD_CLAUSES; LE_0;
                  WORD_MUL_0; WORD_ADD_0; WORD_SUB_0; VAL_WORD_0; LT] THEN
      ARM_SIM_TAC AES256_XTS_ENCRYPT_EXEC [];

      (* Subgoal 3: inductive step in the loop body *)
      REPEAT STRIP_TAC THEN

      (* The five blocks of the body are inside the buffers, and the bounds of
         the output prefix and the new loop count as numbers: the quantified
         prefix assumption survives the stores of the body only in that form. See:
         https://hol-light.zulipchat.com/#narrow/channel/474190-s2n-bignum/topic/.E2.9C.94.20Symbolic.20simulation.20removed.20assumption/with/541554894 *)
      SUBGOAL_THEN `i * 0x50 + 0x50 <= val (len:int64) /\
                    val (word (0x50 * i):int64) = 0x50 * i /\
                    val (word (0x50 * (i + 1)):int64) = 0x50 * (i + 1) /\
                    val (word (i + 1):int64) = i + 1`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC VAL_WORD_EQ) THEN
        REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN

      (* ===> Symbolic Simulation: Start symbolic simulation*)
      ASM_REWRITE_TAC[byte_list_at] THEN
      CONV_TAC (RATOR_CONV (RATOR_CONV (RAND_CONV (DEPTH_CONV (REWR_CONV xts_unread))))) THEN
      ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `pt_in:byte list` (fun src initial ->

      (* The five input blocks at ptxt_p + 0x50 * i + [0 .. 0x40], each address
         as one offset word (0x50 * i + k), the form the loads compute. *)
      MP_TAC (SPECL [`ptxt_p:int64`; `i:num`; `len:int64`; `pt_in:byte list`; `s0:armstate`] READ_BL_LEMMA) THEN
      ASM_REWRITE_TAC[WORD_RULE `word_mul (word 0x50) (word i):int64 = word(0x50 * i)`;
                      WORD_ADD_ASSOC_CONSTS] THEN
      REPEAT STRIP_TAC THEN
      (* Prove Q0, Q1, Q24, Q25, Q26 stores correct plaintext *)
      (* and prove Q6, Q8, Q9, Q10, Q11 stores correct tweak: *)
      (* Run simulation until after every ciphertext block and new tweak are calculated
         and prove they're correct in their registers *)
      (* Steps 1-23: loads, T ^ k0 for round 0, round 0, T ^ k14. Then each of
         rounds 1 to 5 is followed by the update of one tweak register (Q6, Q8,
         Q9, Q10, Q11 in turn, 6 steps each), whose old value no step reads
         after the T ^ k14 XORs; steps 104-183 are rounds 6 to 13 and the final
         XORs, after which the five blocks are in their registers. *)
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (1--39) THEN
      TWEAK_TAC `Q6:(armstate,int128)component` `i * 5 + 5` `i * 5 + 4` THEN
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (40--55) THEN
      TWEAK_TAC `Q8:(armstate,int128)component` `i * 5 + 6` `i * 5 + 5` THEN
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (56--71) THEN
      TWEAK_TAC `Q9:(armstate,int128)component` `i * 5 + 7` `i * 5 + 6` THEN
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (72--87) THEN
      TWEAK_TAC `Q10:(armstate,int128)component` `i * 5 + 8` `i * 5 + 7` THEN
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (88--103) THEN
      TWEAK_TAC `Q11:(armstate,int128)component` `i * 5 + 9` `i * 5 + 8` THEN
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (104--183) THEN
      XTSENC_TAC `Q0:(armstate,int128)component` `i * 0x50` `i * 0x5` THEN
      XTSENC_TAC `Q1:(armstate,int128)component` `i * 0x50 + 0x10` `i * 0x5 + 0x1` THEN
      XTSENC_TAC `Q24:(armstate,int128)component` `i * 0x50 + 0x20` `i * 0x5 + 0x2` THEN
      XTSENC_TAC `Q25:(armstate,int128)component` `i * 0x50 + 0x30` `i * 0x5 + 0x3` THEN
      XTSENC_TAC `Q26:(armstate,int128)component` `i * 0x50 + 0x40` `i * 0x5 + 0x4` THEN

      (* Simulate until end of loop *)
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (184--188) THEN
      XTS_FINAL_UNREAD_TAC src initial THEN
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
      REPEAT ENCRYPT_PREFIX_STEP_TAC THEN ASM_REWRITE_TAC[] THEN
      (* What is left is the frame: the five stores are inside the output
         buffer. SUBSUMED_MAYCHANGE_TAC proves the bounds with SIMPLE_ARITH_TAC,
         which ignores assumptions about val terms, so the length is named
         first. See https://hol-light.zulipchat.com/#narrow/channel/474190-s2n-bignum/topic/.E2.9C.94.20SUBSUMED_MAYCHANGE.20proof/near/541307474 *)
      ABBREV_TAC `vallen = val (len:int64)` THEN MONOTONE_MAYCHANGE_TAC);


      (** Subgoal 4 of main loop invariant:
         prove backedge is taken if i != val num_5blocks: the cbnz tests
         X8 = num_5blocks - i, and the simulation resolves it from the fact
         that this is not zero. **)
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[byte_list_at; xts_unread] THEN
      SUBGOAL_THEN `~(val (word_sub (num_5blocks:int64) (word i)) = 0x0)` ASSUME_TAC THENL
       [UNDISCH_TAC `i < val (num_5blocks:int64)` THEN WORD_ARITH_TAC;
        ARM_SIM_TAC AES256_XTS_ENCRYPT_EXEC [1]];

      (** Subgoal 5: Prove the invariant implies post-condition
                    Backedge instruction is executed here **)
      (* The bounds of the output prefix before and after the tail, as
         numbers: the quantified prefix assumption survives the stores of the
         tail only in that form, and the stored blocks then extend it with
         ENCRYPT_PREFIX_STEP_TAC. See:
         https://hol-light.zulipchat.com/#narrow/channel/474190-s2n-bignum/topic/.E2.9C.94.20Symbolic.20simulation.20removed.20assumption/with/541554894 *)
      SUBGOAL_THEN `val (word (0x50 * val (num_5blocks:int64)):int64) =
                    0x50 * val num_5blocks /\
                    val (word (acc_len num_5blocks len_full_blocks):int64) =
                    acc_len num_5blocks len_full_blocks`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN
        REWRITE_TAC[DIMINDEX_64; acc_len] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[byte_list_at; WORD_VAL] THEN

      CONV_TAC (RATOR_CONV (RATOR_CONV (RAND_CONV (DEPTH_CONV (REWR_CONV xts_unread))))) THEN
      ENSURES_INIT_TAC "s0" THEN XTS_CAPTURE_INPUT_TAC `pt_in:byte list` (fun src initial ->
      (* The tail dispatch compares the length left with 0x40, 0x30, 0x20 and
         0x10 in turn. Each TAIL_DISPATCH_TAC below takes the case where the
         comparison holds first and continues with the next comparison; all
         five cases then end with the same steps, after the dispatch. *)
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (1--3) THEN
      TAIL_DISPATCH_TAC THENL
      [ (* Case: len % 0x50 = 0x40. Here and below, rewriting with the dispatch
           condition turns the bound of the READ_TAIL lemma into
           val len_full_blocks <= val len, and the addresses of the blocks
           take the form of the loads, as in the loop body. *)
        MP_TAC (SPECL [`ptxt_p:int64`; `num_5blocks:int64`; `len:int64`; `pt_in:byte list`; `s3:armstate`] READ_TAIL4_LEMMA) THEN
        ASM_REWRITE_TAC[WORD_RULE `word_mul (word 0x50) num_5blocks:int64 = word(0x50 * val num_5blocks)`;
                        WORD_ADD_ASSOC_CONSTS] THEN
        REPEAT STRIP_TAC THEN

        ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (4--127) THEN
        XTSENC_TAC `Q0:(armstate,int128)component`
          `val (num_5blocks:int64) * 0x50` `val (num_5blocks:int64) * 0x5` THEN
        XTSENC_TAC `Q1:(armstate,int128)component`
          `val (num_5blocks:int64) * 0x50 + 0x10` `val (num_5blocks:int64) * 0x5 + 0x1` THEN
        XTSENC_TAC `Q24:(armstate,int128)component`
          `val (num_5blocks:int64) * 0x50 + 0x20` `val (num_5blocks:int64) * 0x5 + 0x2` THEN
        XTSENC_TAC `Q25:(armstate,int128)component`
          `val (num_5blocks:int64) * 0x50 + 0x30` `val (num_5blocks:int64) * 0x5 + 0x3` THEN

        ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (128--128) THEN (* Store 2 blocks in ctxt_p *)
        (* Need to simplify the expression for X1 after the first store instruction *)
        RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_ASSOC_CONSTS]) THEN

        ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (129--138) THEN (* Store 2 blocks and calculate tweak *)
        TWEAK_TAC `Q6:(armstate,int128)component` `val (num_5blocks:int64) * 0x5 + 0x4` `val (num_5blocks:int64) * 0x5 + 0x3`;

      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (4--5) THEN
      TAIL_DISPATCH_TAC THENL
      [ (* Case: len % 0x50 = 0x30 *)
        MP_TAC (SPECL [`ptxt_p:int64`; `num_5blocks:int64`; `len:int64`; `pt_in:byte list`; `s5:armstate`]
                      READ_TAIL3_LEMMA) THEN
        ASM_REWRITE_TAC[WORD_RULE `word_mul (word 0x50) num_5blocks:int64 = word(0x50 * val num_5blocks)`;
                        WORD_ADD_ASSOC_CONSTS] THEN
        REPEAT STRIP_TAC THEN

        ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (6--97) THEN
        XTSENC_TAC `Q0:(armstate,int128)component`
          `val (num_5blocks:int64) * 0x50` `val (num_5blocks:int64) * 0x5` THEN
        XTSENC_TAC `Q1:(armstate,int128)component`
          `val (num_5blocks:int64) * 0x50 + 0x10` `val (num_5blocks:int64) * 0x5 + 0x1` THEN
        XTSENC_TAC `Q24:(armstate,int128)component`
          `val (num_5blocks:int64) * 0x50 + 0x20` `val (num_5blocks:int64) * 0x5 + 0x2` THEN

        ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (98--108) THEN
        TWEAK_TAC `Q6:(armstate,int128)component` `val (num_5blocks:int64) * 0x5 + 0x3` `val (num_5blocks:int64) * 0x5 + 0x2`;

      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (6--7) THEN
      TAIL_DISPATCH_TAC THENL
      [ (* Case: len % 0x50 = 0x20 *)
        MP_TAC (SPECL [`ptxt_p:int64`; `num_5blocks:int64`; `len:int64`; `pt_in:byte list`; `s7:armstate`]
                      READ_TAIL2_LEMMA) THEN
        ASM_REWRITE_TAC[WORD_RULE `word_mul (word 0x50) num_5blocks:int64 = word(0x50 * val num_5blocks)`;
                        WORD_ADD_ASSOC_CONSTS] THEN
        REPEAT STRIP_TAC THEN

        ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (8--68) THEN
        XTSENC_TAC `Q0:(armstate,int128)component`
          `val (num_5blocks:int64) * 0x50` `val (num_5blocks:int64) * 0x5` THEN
        XTSENC_TAC `Q1:(armstate,int128)component`
          `val (num_5blocks:int64) * 0x50 + 0x10` `val (num_5blocks:int64) * 0x5 + 0x1` THEN

        ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (69--78) THEN
        TWEAK_TAC `Q6:(armstate,int128)component` `val (num_5blocks:int64) * 0x5 + 0x2` `val (num_5blocks:int64) * 0x5 + 0x1`;

      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (8--9) THEN
      TAIL_DISPATCH_TAC THENL
      [ (* Case: len % 0x50 = 0x10 *)
        MP_TAC (SPECL [`ptxt_p:int64`; `num_5blocks:int64`; `len:int64`; `pt_in:byte list`; `s9:armstate`]
                      READ_TAIL1_LEMMA) THEN
        ASM_REWRITE_TAC[WORD_RULE `word_mul (word 0x50) num_5blocks:int64 = word(0x50 * val num_5blocks)`;
                        WORD_ADD_ASSOC_CONSTS] THEN
        REPEAT STRIP_TAC THEN

        ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (10--40) THEN
        XTSENC_TAC `Q0:(armstate,int128)component`
          `val (num_5blocks:int64) * 0x50` `val (num_5blocks:int64) * 0x5` THEN

        ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (41--50) THEN
        TWEAK_TAC `Q6:(armstate,int128)component` `val (num_5blocks:int64) * 0x5 + 0x1` `val (num_5blocks:int64) * 0x5`;

      (* Case: len % 0x50 = 0 *)
      ARM_ACCSTEPS_TAC AES256_XTS_ENCRYPT_EXEC [] (10--10)]]]] THEN
      XTS_FINAL_UNREAD_TAC src initial THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[acc_len; acc_blocks] THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC WORD_RULE) THEN
      (* The blocks stored in each case extend the correct output prefix. *)
      REPEAT ENCRYPT_PREFIX_STEP_TAC THEN ASM_REWRITE_TAC[] THEN
      (* What is left is the frame of the cases that store blocks: the stores
         end at acc_len, inside the output buffer. SUBSUMED_MAYCHANGE_TAC
         proves the bounds with SIMPLE_ARITH_TAC, which ignores assumptions
         about val terms, so the lengths are named first. *)
      MAP_EVERY ABBREV_TAC [`val5blocks = val (num_5blocks:int64)`;
                            `valfull = val (len_full_blocks:int64)`;
                            `vallen = val (len:int64)`] THEN
      MONOTONE_MAYCHANGE_TAC
    ) ] (* End of loop invariant proof *)
    ; ALL_TAC
  ] THEN

  (* Reuse the cipher stealing proof *)
  ENCRYPT_PART_TAC CIPHER_STEALING_ENC_CORRECT
);;

let AES_XTS_ENCRYPT_SUBROUTINE_ROUNDKEYS_CORRECT = prove(
  `!ptxt_p ctxt_p len key1_p key2_p iv_p
    pt_in iv
    k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14
    k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14
    pc stackpointer returnaddress.
    aligned 16 stackpointer /\
    PAIRWISE nonoverlapping
    [(word_sub stackpointer (word 96), 96);
     (word pc, LENGTH aes256_xts_encrypt_mc);
     (ctxt_p, val len);
     (iv_p, 16);
     (key1_p, 244);
     (key2_p, 244)] /\
    ALL (nonoverlapping (ptxt_p,val len))
        [(word_sub stackpointer (word 96),96); (word pc,LENGTH aes256_xts_encrypt_mc);
         (iv_p,16); (key1_p,244); (key2_p,244)] /\
    (ptxt_p = ctxt_p \/ nonoverlapping (ptxt_p,val len) (ctxt_p,val len)) /\
    val len >= 16 /\ val len <= 2 EXP 24 /\ LENGTH pt_in = val len
  ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aes256_xts_encrypt_mc /\
           read PC s = word pc /\
           read SP s = stackpointer /\
           read X30 s = returnaddress /\
           C_ARGUMENTS [ptxt_p; ctxt_p; len; key1_p; key2_p; iv_p] s /\
           byte_list_at pt_in ptxt_p len s /\
           read(memory :> bytes128 iv_p) s = iv /\
           set_key_schedule s key1_p k1_0 k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_7 k1_8 k1_9 k1_10 k1_11 k1_12 k1_13 k1_14 /\
           set_key_schedule s key2_p k2_0 k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_7 k2_8 k2_9 k2_10 k2_11 k2_12 k2_13 k2_14 )
      (\s. read PC s = returnaddress /\
           byte_list_at (aes256_xts_encrypt pt_in (val len) iv
                [k1_0; k1_1; k1_2; k1_3; k1_4; k1_5; k1_6; k1_7; k1_8; k1_9; k1_10; k1_11; k1_12; k1_13; k1_14]
                [k2_0; k2_1; k2_2; k2_3; k2_4; k2_5; k2_6; k2_7; k2_8; k2_9; k2_10; k2_11; k2_12; k2_13; k2_14])
                ctxt_p len s )
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
     MAYCHANGE [memory :> bytes(ctxt_p, val len);
                memory :> bytes(word_sub stackpointer (word 96), 96)])`,
  REWRITE_TAC[byte_list_at; set_key_schedule;
    fst AES256_XTS_ENCRYPT_EXEC] THEN
  (* ~pre_post_nsteps:(7,7): 7 instructions before and after program body
      for handling stack.
    96: the byte size occupied on stack for storing preserved registers *)
  ARM_ADD_RETURN_STACK_TAC
    ~pre_post_nsteps:(7,7) AES256_XTS_ENCRYPT_EXEC
    (REWRITE_RULE[byte_list_at; set_key_schedule;
      fst AES256_XTS_ENCRYPT_EXEC] AES256_XTS_ENCRYPT_CORRECT)
   `[X19; X20; X21; X22; D8; D9; D10; D11; D12; D13; D14; D15]` 96
  );;

(* The same over the two key schedules as lists of round keys. *)
let AES_XTS_ENCRYPT_SUBROUTINE_CORRECT = prove
 (`!ptxt_p ctxt_p len key1_p key2_p iv_p pt_in iv key1 key2
    pc stackpointer returnaddress.
    aligned 16 stackpointer /\
    PAIRWISE nonoverlapping
    [(word_sub stackpointer (word 96), 96);
     (word pc, LENGTH aes256_xts_encrypt_mc);
     (ctxt_p, val len);
     (iv_p, 16);
     (key1_p, 244);
     (key2_p, 244)] /\
    ALL (nonoverlapping (ptxt_p, val len))
        [(word_sub stackpointer (word 96), 96);
         (word pc, LENGTH aes256_xts_encrypt_mc);
         (iv_p, 16);
         (key1_p, 244);
         (key2_p, 244)] /\
    (ptxt_p = ctxt_p \/ nonoverlapping (ptxt_p, val len) (ctxt_p, val len)) /\
    val len >= 16 /\ val len <= 2 EXP 24 /\ LENGTH pt_in = val len
  ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aes256_xts_encrypt_mc /\
           read PC s = word pc /\
           read SP s = stackpointer /\
           read X30 s = returnaddress /\
           C_ARGUMENTS [ptxt_p; ctxt_p; len; key1_p; key2_p; iv_p] s /\
           byte_list_at pt_in ptxt_p len s /\
           read(memory :> bytes128 iv_p) s = iv /\
           wordlist_from_memory(key1_p, 15) s = key1 /\
           read(memory :> bytes32(word_add key1_p (word 240))) s = word 14 /\
           wordlist_from_memory(key2_p, 15) s = key2 /\
           read(memory :> bytes32(word_add key2_p (word 240))) s = word 14)
      (\s. read PC s = returnaddress /\
           byte_list_at (aes256_xts_encrypt pt_in (val len) iv key1 key2)
                        ctxt_p len s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI,,
       MAYCHANGE [memory :> bytes(ctxt_p, val len);
                  memory :> bytes(word_sub stackpointer (word 96), 96)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN XTS_KEY_LISTS_TAC THEN
  MP_TAC(SPECL
    [`ptxt_p:int64`; `ctxt_p:int64`; `len:int64`; `key1_p:int64`;
     `key2_p:int64`; `iv_p:int64`; `pt_in:byte list`; `iv:int128`;
     `k1_0:int128`; `k1_1:int128`; `k1_2:int128`; `k1_3:int128`; `k1_4:int128`;
       `k1_5:int128`; `k1_6:int128`; `k1_7:int128`; `k1_8:int128`; `k1_9:int128`;
       `k1_10:int128`; `k1_11:int128`; `k1_12:int128`; `k1_13:int128`; `k1_14:int128`;
     `k2_0:int128`; `k2_1:int128`; `k2_2:int128`; `k2_3:int128`; `k2_4:int128`;
       `k2_5:int128`; `k2_6:int128`; `k2_7:int128`; `k2_8:int128`; `k2_9:int128`;
       `k2_10:int128`; `k2_11:int128`; `k2_12:int128`; `k2_13:int128`; `k2_14:int128`;
     `pc:num`; `stackpointer:int64`; `returnaddress:int64`]
    AES_XTS_ENCRYPT_SUBROUTINE_ROUNDKEYS_CORRECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; XTS_KEY_PRECONDITION_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(*                                                                           *)
(* The number of rounds in the key2 schedule (the int at offset 240 of the   *)
(* key structure) controls the loop that encrypts the IV, so it is fixed to  *)
(* its AES-256 value 14 in the precondition; without that, the event trace   *)
(* would depend on memory contents and the key2 reads could leave the        *)
(* structure. Everything else depends only on the length: the dispatch on    *)
(* the number of blocks, the 5-block main loop, the 1-4 block tails and the  *)
(* byte loop of cipher stealing. Unlike the functional correctness theorem,  *)
(* which needs 16 <= len <= 2^24, the safety theorem has no length           *)
(* hypothesis. The only early exit is the signed test len < 16 at entry,     *)
(* which lengths below 16 and lengths of 2^63 or more take. Every other      *)
(* length, those above 2^24 included, runs the cipher, and the theorem       *)
(* covers it too.                                                            *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

needs "arm/proofs/utils/aes_xts_safety.ml";;

let AES_XTS_SUB16_LEMMA = prove
 (`!(p:int64) n.
        16 <= n ==> word_sub (word_add p (word n)) (word 16) =
                    word_add p (word (n - 16))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n = (n - 16) + 16` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[ADD_SUB] THEN CONV_TAC WORD_RULE]);;

(* Encryption of one to four blocks, falling straight to cipher stealing.    *)

let AES_XTS_ENC_SHORT_TAC k n =
  let dth = mk_eq(`val (len:int64) DIV 16`, mk_small_numeral k) in
  SUBGOAL_THEN dth ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC (mk_binary "-" (`val (len:int64)`, mk_small_numeral (16 * k))) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME dth]) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  AES_XTS_NARROW_FRAME_TAC
    (subst [mk_small_numeral (16 * k), `n:num`]
       `MAYCHANGE [memory :> bytes (ctxt_p:int64,n)]`) THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC AES256_XTS_ENCRYPT_EXEC (1--2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[AES_XTS_BLT_LEMMA;
    ASSUME `~(ival (len:int64) < &16)`]) THEN
  ARM_STEPS_TAC AES256_XTS_ENCRYPT_EXEC (3--n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  AES_XTS_DISCHARGE_TAC;;

(* The 0 to 4 blocks left after the main loop.                               *)

let AES_XTS_ENC_AFTER_TAC k n =
  REWRITE_TAC[ASSUME
   `16 * val (len:int64) DIV 16 - 80 * val len DIV 80 =
    16 * (val len DIV 16) MOD 5`] THEN
  REWRITE_TAC[ASSUME
   `16 * val (len:int64) DIV 16 =
    80 * val len DIV 80 + 16 * (val len DIV 16) MOD 5`] THEN
  ASM_REWRITE_TAC[SUB_REFL; ADD_CLAUSES; ARITH_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  (if k = 0 then ALL_TAC else
   SUBGOAL_THEN
    (subst [mk_small_numeral (16 * k), `n:num`]
       `80 * val (len:int64) DIV 80 + n <= val len`)
   ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   AES_XTS_NARROW_FRAME_TAC
    (subst [mk_small_numeral (16 * k), `n:num`]
       `MAYCHANGE [memory :> bytes (word_add ctxt_p
                    (word (80 * val (len:int64) DIV 80)),n)]`)) THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC AES256_XTS_ENCRYPT_EXEC (1--n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  AES_XTS_PEEL_TAC THEN AES_XTS_DISCHARGE_TAC;;

let AES256_XTS_ENCRYPT_SAFE = time prove
 (`exists f_events.
       forall e ptxt_p ctxt_p len key1_p key2_p iv_p pc.
           PAIRWISE nonoverlapping
           [(word pc,LENGTH aes256_xts_encrypt_mc);
            (ctxt_p,val len); (key1_p,244); (key2_p,244)]
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) aes256_xts_encrypt_mc /\
                    read PC s = word (pc + 28) /\
                    C_ARGUMENTS [ptxt_p; ctxt_p; len; key1_p; key2_p; iv_p] s /\
                    read(memory :> bytes32(word_add key2_p (word 240))) s =
                    word 14 /\
                    read events s = e)
               (\s. read PC s = word (pc + 2700) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events ptxt_p key1_p key2_p iv_p ctxt_p len pc /\
                         memaccess_inbounds e2
                         [ptxt_p,val len; key1_p,244; key2_p,244;
                          iv_p,16; ctxt_p,val len]
                         [ctxt_p,val len]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X19; X20; X21; X22] ,,
                MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
                MAYCHANGE [memory :> bytes (ctxt_p,val len)])`,
  CONCRETIZE_F_EVENTS_TAC
   `\(ptxt_p:int64) (key1_p:int64) (key2_p:int64) (iv_p:int64)
     (ctxt_p:int64) (len:int64) (pc:num).
      if ival len < &16 then f_ev_abort ptxt_p key1_p key2_p iv_p ctxt_p len pc
      else
      APPEND
       (if val len MOD 16 = 0
        then f_ev_cs0 ptxt_p key1_p key2_p iv_p ctxt_p len pc
        else
        APPEND (f_ev_cspost ptxt_p key1_p key2_p iv_p ctxt_p len pc)
         (APPEND
           (ENUMERATEL (val len MOD 16)
              (f_ev_csloop ptxt_p key1_p key2_p iv_p ctxt_p len pc))
           (f_ev_cspre ptxt_p key1_p key2_p iv_p ctxt_p len pc)))
       (if val len < 32 then f_ev_t1 ptxt_p key1_p key2_p iv_p ctxt_p len pc
        else if val len < 48
        then f_ev_t2 ptxt_p key1_p key2_p iv_p ctxt_p len pc
        else if val len < 64
        then f_ev_t3 ptxt_p key1_p key2_p iv_p ctxt_p len pc
        else if val len < 80
        then f_ev_t4 ptxt_p key1_p key2_p iv_p ctxt_p len pc
        else
        APPEND
         (if (val len DIV 16) MOD 5 = 4
          then f_ev_a4 ptxt_p key1_p key2_p iv_p ctxt_p len pc
          else if (val len DIV 16) MOD 5 = 3
          then f_ev_a3 ptxt_p key1_p key2_p iv_p ctxt_p len pc
          else if (val len DIV 16) MOD 5 = 2
          then f_ev_a2 ptxt_p key1_p key2_p iv_p ctxt_p len pc
          else if (val len DIV 16) MOD 5 = 1
          then f_ev_a1 ptxt_p key1_p key2_p iv_p ctxt_p len pc
          else f_ev_a0 ptxt_p key1_p key2_p iv_p ctxt_p len pc)
         (APPEND
           (ENUMERATEL (val len DIV 80)
              (f_ev_loop ptxt_p key1_p key2_p iv_p ctxt_p len pc))
           (f_ev_pre ptxt_p key1_p key2_p iv_p ctxt_p len pc)))
      :(uarch_event) list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`ptxt_p:int64`; `ctxt_p:int64`; `len:int64`; `key1_p:int64`;
    `key2_p:int64`; `iv_p:int64`; `pc:num`] THEN
  REWRITE_TAC[fst AES256_XTS_ENCRYPT_EXEC] THEN
  REWRITE_TAC[PAIRWISE; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN

  (*** Length below one block (as a signed number): straight to the exit ***)

  ASM_CASES_TAC `ival (len:int64) < &16` THENL
   [ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC AES256_XTS_ENCRYPT_EXEC (1--2) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[AES_XTS_BLT_LEMMA]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `ival (len:int64) < &16`]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP AES_XTS_LEN_BOUND_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `len:int64` NUM_BLOCKS_TO_VAL) THEN DISCH_TAC THEN
  MP_TAC(SPEC `len:int64` AES_XTS_TAIL_LEMMA) THEN DISCH_TAC THEN

  (*** Split at the start of cipher stealing ***)

  ENSURES_EVENTS_SEQUENCE_TAC `pc + 0x9e0`
   `\s. read X0 s = word_add ptxt_p (word (16 * (val (len:int64) DIV 16))) /\
        read X1 s = word_add ctxt_p (word (16 * (val len DIV 16))) /\
        read X21 s = (word (val len MOD 16):int64)` THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `val (len:int64) < 80` THENL
     [(*** One to four blocks: straight-line through one of the tails ***)
      ASM_CASES_TAC `val (len:int64) < 32` THENL
       [AES_XTS_ENC_SHORT_TAC 1 118; ALL_TAC] THEN
      ASM_CASES_TAC `val (len:int64) < 48` THENL
       [AES_XTS_ENC_SHORT_TAC 2 158; ALL_TAC] THEN
      ASM_CASES_TAC `val (len:int64) < 64` THENL
       [AES_XTS_ENC_SHORT_TAC 3 198; AES_XTS_ENC_SHORT_TAC 4 238];
      ALL_TAC] THEN

    (*** At least five blocks: the main loop and then a tail ***)

    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
     `~(n < 80) ==> ~(n < 32) /\ ~(n < 48) /\ ~(n < 64)`)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `16 * val (len:int64) DIV 16 <= val len /\ 80 <= 16 * val len DIV 16`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPECL [`val (len:int64)`; `16`] (CONJUNCT2 DIVISION_SIMP)) THEN
        ARITH_TAC;
        MP_TAC(SPECL [`80`; `val (len:int64)`; `16`] DIV_MONO) THEN
        ASM_REWRITE_TAC[ARITH_RULE `80 <= n <=> ~(n < 80)`] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `val (word (16 * val (len:int64) DIV 16):int64) = 16 * val len DIV 16`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(16 * val (len:int64) DIV 16) DIV 80 = val len DIV 80`
    ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `80 = 16 * 5`; GSYM DIV_DIV] THEN
      SIMP_TAC[DIV_MULT; ARITH_EQ];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
     `80 <= n ==> ~(n < 32) /\ ~(n < 48) /\ ~(n < 64) /\ ~(n < 80)`)) THEN
    ENSURES_EVENTS_WHILE_UP2_TAC `val (len:int64) DIV 80` `pc + 0x140` `pc + 0x434`
     `\i s. read X0 s = word_add ptxt_p (word (80 * i)) /\
            read X1 s = word_add ctxt_p (word (80 * i)) /\
            read X2 s = (word (16 * (val (len:int64) DIV 16) - 80 * i):int64) /\
            read X8 s = (word (val len DIV 80 - i):int64) /\
            read X19 s = (word 0x87:int64) /\
            read X21 s = (word (val len MOD 16):int64)` THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[DIV_EQ_0; ARITH_EQ] THEN ASM_ARITH_TAC;

      (*** Loop pre-leg: IV encryption, key schedule, first five tweaks ***)

      REWRITE_TAC[MULT_CLAUSES; SUB_0; ENUMERATEL_APPEND_ZERO; WORD_ADD_0] THEN
      SUBGOAL_THEN
       `word_ushr (word (((16 * val (len:int64) DIV 16) *
                          14757395258967641293) DIV 2 EXP 64):int64) 6 =
        word (val len DIV 80)`
      ASSUME_TAC THENL
       [REWRITE_TAC[word_ushr] THEN
        MP_TAC(SPEC `16 * val (len:int64) DIV 16` UDIV_OPT_THM) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ANTS_TAC THENL
         [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      ARM_STEPS_TAC AES256_XTS_ENCRYPT_EXEC (1--2) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[AES_XTS_BLT_LEMMA;
        ASSUME `~(ival (len:int64) < &16)`]) THEN
      ARM_STEPS_TAC AES256_XTS_ENCRYPT_EXEC (3--113) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      AES_XTS_DISCHARGE_TAC;

      (*** Loop body: five blocks ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `i + 1 <= val (len:int64) DIV 80` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `80 * (i + 1) <= 16 * val (len:int64) DIV 16 /\ 80 * (i + 1) <= val len`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(SPECL [`16 * val (len:int64) DIV 16`; `80`]
          (CONJUNCT2 DIVISION_SIMP)) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      AES_XTS_NARROW_FRAME_TAC
       `MAYCHANGE [memory :> bytes128 (word_add ctxt_p (word (80 * i)));
                   memory :> bytes128 (word_add ctxt_p (word (80 * i + 16)));
                   memory :> bytes128 (word_add ctxt_p (word (80 * i + 32)));
                   memory :> bytes128 (word_add ctxt_p (word (80 * i + 48)));
                   memory :> bytes128 (word_add ctxt_p (word (80 * i + 64)))]` THEN
      SUBGOAL_THEN
       `word_sub (word (val (len:int64) DIV 80 - i)) (word 1):int64 =
        word (val len DIV 80 - (i + 1))`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `val (len:int64) DIV 80 - i = (val len DIV 80 - (i + 1)) + 1`
        SUBST1_TAC THENL [ASM_ARITH_TAC; CONV_TAC WORD_RULE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `word_sub (word (16 * val (len:int64) DIV 16 - 80 * i)) (word 80):int64 =
        word (16 * val len DIV 16 - 80 * (i + 1))`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `16 * val (len:int64) DIV 16 - 80 * i =
          (16 * val len DIV 16 - 80 * (i + 1)) + 80`
        SUBST1_TAC THENL [ASM_ARITH_TAC; CONV_TAC WORD_RULE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(~(val (word (val (len:int64) DIV 80 - (i + 1)):int64) = 0) <=>
         i + 1 < val len DIV 80)`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `val (word (val (len:int64) DIV 80 - (i + 1)):int64) =
          val len DIV 80 - (i + 1)`
        SUBST1_TAC THENL
         [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
          MP_TAC(SPEC `len:int64` VAL_BOUND_64) THEN ARITH_TAC;
          ASM_ARITH_TAC];
        ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
      ARM_STEPS_TAC AES256_XTS_ENCRYPT_EXEC (1--189) THEN
      SAFETY_REWRITE_READS_TAC ["X0"; "X1"]
       [WORD_RULE `word_add (word_add (p:int64) (word (80 * i))) (word 80) =
                   word_add p (word (80 * (i + 1)))`] THEN
      SAFETY_REWRITE_READS_TAC ["PC"] [SAFETY_COND_WORD_LIFT] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      AES_XTS_DISCHARGE_TAC;

      (*** Loop post-leg: dispatch on the number of remaining blocks ***)

      SUBGOAL_THEN
       `16 * val (len:int64) DIV 16 =
        80 * val len DIV 80 + 16 * (val len DIV 16) MOD 5`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `val (len:int64) DIV 80 = (val len DIV 16) DIV 5`
        SUBST1_TAC THENL
         [REWRITE_TAC[DIV_DIV] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
        MP_TAC(SPECL [`val (len:int64) DIV 16`; `5`] (CONJUNCT2 DIVISION_SIMP)) THEN
        ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `16 * val (len:int64) DIV 16 - 80 * val len DIV 80 =
        16 * (val len DIV 16) MOD 5`
      ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(val (len:int64) DIV 16) MOD 5 = 4 \/ (val len DIV 16) MOD 5 = 3 \/
        (val len DIV 16) MOD 5 = 2 \/ (val len DIV 16) MOD 5 = 1 \/
        (val len DIV 16) MOD 5 = 0`
      MP_TAC THENL
       [MP_TAC(SPECL [`val (len:int64) DIV 16`; `5`] MOD_LT_EQ) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
        ALL_TAC] THEN
      STRIP_TAC THENL
       [AES_XTS_ENC_AFTER_TAC 4 137; AES_XTS_ENC_AFTER_TAC 3 107;
        AES_XTS_ENC_AFTER_TAC 2 77; AES_XTS_ENC_AFTER_TAC 1 49;
        AES_XTS_ENC_AFTER_TAC 0 9]];

    (*** Cipher stealing ***)

    ASM_CASES_TAC `val (len:int64) MOD 16 = 0` THENL
     [ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
      ARM_STEPS_TAC AES256_XTS_ENCRYPT_EXEC (1--2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      AES_XTS_DISCHARGE_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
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
    MP_TAC(SPECL [`ctxt_p:int64`; `16 * val (len:int64) DIV 16`]
      AES_XTS_SUB16_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ENSURES_EVENTS_WHILE_UP2_TAC `val (len:int64) MOD 16` `pc + 0x9f4` `pc + 0xa0c`
     `\i s. read X1 s = word_add ctxt_p (word (16 * val (len:int64) DIV 16 - 16)) /\
            read X20 s = word_add ptxt_p (word (16 * val len DIV 16)) /\
            read X13 s = word_add ctxt_p (word (16 * val len DIV 16)) /\
            read X21 s = (word (val len MOD 16 - i):int64)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];

      REWRITE_TAC[SUB_0; ENUMERATEL_APPEND_ZERO] THEN
      ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
      ARM_STEPS_TAC AES256_XTS_ENCRYPT_EXEC (1--5) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      AES_XTS_DISCHARGE_TAC;

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      AES_XTS_CS_BODY_TAC AES256_XTS_ENCRYPT_EXEC `ctxt_p:int64`
        `16 * val (len:int64) DIV 16 - 16`;

      AES_XTS_NARROW_FRAME_TAC
       `MAYCHANGE [memory :> bytes128
         (word_add ctxt_p (word (16 * val (len:int64) DIV 16 - 16)))]` THEN
      ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
      ARM_STEPS_TAC AES256_XTS_ENCRYPT_EXEC (1--32) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      AES_XTS_DISCHARGE_TAC]]);;

let AES_XTS_ENCRYPT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e ptxt_p ctxt_p len key1_p key2_p iv_p pc stackpointer
              returnaddress.
           aligned 16 stackpointer /\
           PAIRWISE nonoverlapping
           [(word_sub stackpointer (word 96),96);
            (word pc,LENGTH aes256_xts_encrypt_mc); (ctxt_p,val len);
            (iv_p,16); (key1_p,244); (key2_p,244)] /\
           ALL (nonoverlapping (ptxt_p,val len))
               [(word_sub stackpointer (word 96),96);
                (word pc,LENGTH aes256_xts_encrypt_mc); (iv_p,16);
                (key1_p,244); (key2_p,244)] /\
           (ptxt_p = ctxt_p \/
            nonoverlapping (ptxt_p,val len) (ctxt_p,val len))
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) aes256_xts_encrypt_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [ptxt_p; ctxt_p; len; key1_p; key2_p; iv_p] s /\
                    read(memory :> bytes32(word_add key2_p (word 240))) s =
                    word 14 /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events ptxt_p key1_p key2_p iv_p ctxt_p len pc
                              (word_sub stackpointer (word 96))
                              returnaddress /\
                         memaccess_inbounds e2
                         [ptxt_p,val len; key1_p,244; key2_p,244; iv_p,16;
                          ctxt_p,val len; word_sub stackpointer (word 96),96]
                         [ctxt_p,val len; word_sub stackpointer (word 96),96]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(ctxt_p,val len);
                           memory :> bytes(word_sub stackpointer (word 96),96)])`,
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(7,7) AES256_XTS_ENCRYPT_EXEC
    AES256_XTS_ENCRYPT_SAFE
    `[X19; X20; X21; X22; D8; D9; D10; D11; D12; D13; D14; D15]` 96 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
