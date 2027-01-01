(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* ChaCha20 encryption of eight blocks, computed side by side in AVX2.       *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/chacha20.ml";;

(**** print_literal_from_elf "x86/chacha/chacha20_8block_xor.o";;
 ****)

let chacha20_8block_xor_mc = define_assert_from_elf
  "chacha20_8block_xor_mc" "x86/chacha/chacha20_8block_xor.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x48; 0x81; 0xec; 0xc0; 0x02; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 704)) *)
  0xb8; 0x65; 0x78; 0x70; 0x61;
                           (* MOV (% eax) (Imm32 (word 1634760805)) *)
  0x89; 0x04; 0x24;        (* MOV (Memop Doubleword (%% (rsp,0))) (% eax) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x04; 0x24;
                           (* VPBROADCASTD (%_% ymm0) (Memop Doubleword (%% (rsp,0))) *)
  0xb8; 0x6e; 0x64; 0x20; 0x33;
                           (* MOV (% eax) (Imm32 (word 857760878)) *)
  0x89; 0x44; 0x24; 0x20;  (* MOV (Memop Doubleword (%% (rsp,32))) (% eax) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x4c; 0x24; 0x20;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsp,32))) *)
  0xb8; 0x32; 0x2d; 0x62; 0x79;
                           (* MOV (% eax) (Imm32 (word 2036477234)) *)
  0x89; 0x44; 0x24; 0x40;  (* MOV (Memop Doubleword (%% (rsp,64))) (% eax) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x54; 0x24; 0x40;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsp,64))) *)
  0xb8; 0x74; 0x65; 0x20; 0x6b;
                           (* MOV (% eax) (Imm32 (word 1797285236)) *)
  0x89; 0x44; 0x24; 0x60;  (* MOV (Memop Doubleword (%% (rsp,96))) (% eax) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x5c; 0x24; 0x60;
                           (* VPBROADCASTD (%_% ymm3) (Memop Doubleword (%% (rsp,96))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x22;
                           (* VPBROADCASTD (%_% ymm4) (Memop Doubleword (%% (rdx,0))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x6a; 0x04;
                           (* VPBROADCASTD (%_% ymm5) (Memop Doubleword (%% (rdx,4))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x72; 0x08;
                           (* VPBROADCASTD (%_% ymm6) (Memop Doubleword (%% (rdx,8))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x7a; 0x0c;
                           (* VPBROADCASTD (%_% ymm7) (Memop Doubleword (%% (rdx,12))) *)
  0xc4; 0x62; 0x7d; 0x58; 0x42; 0x10;
                           (* VPBROADCASTD (%_% ymm8) (Memop Doubleword (%% (rdx,16))) *)
  0xc4; 0x62; 0x7d; 0x58; 0x4a; 0x14;
                           (* VPBROADCASTD (%_% ymm9) (Memop Doubleword (%% (rdx,20))) *)
  0xc4; 0x62; 0x7d; 0x58; 0x52; 0x18;
                           (* VPBROADCASTD (%_% ymm10) (Memop Doubleword (%% (rdx,24))) *)
  0xc4; 0x62; 0x7d; 0x58; 0x5a; 0x1c;
                           (* VPBROADCASTD (%_% ymm11) (Memop Doubleword (%% (rdx,28))) *)
  0xc4; 0x62; 0x7d; 0x58; 0x21;
                           (* VPBROADCASTD (%_% ymm12) (Memop Doubleword (%% (rcx,0))) *)
  0xc4; 0x62; 0x7d; 0x58; 0x69; 0x04;
                           (* VPBROADCASTD (%_% ymm13) (Memop Doubleword (%% (rcx,4))) *)
  0xc4; 0x62; 0x7d; 0x58; 0x71; 0x08;
                           (* VPBROADCASTD (%_% ymm14) (Memop Doubleword (%% (rcx,8))) *)
  0xc4; 0x62; 0x7d; 0x58; 0x79; 0x0c;
                           (* VPBROADCASTD (%_% ymm15) (Memop Doubleword (%% (rcx,12))) *)
  0xc5; 0xfe; 0x7f; 0x04; 0x24;
                           (* VMOVDQU (Memop Word256 (%% (rsp,0))) (%_% ymm0) *)
  0xc5; 0xfe; 0x7f; 0x4c; 0x24; 0x20;
                           (* VMOVDQU (Memop Word256 (%% (rsp,32))) (%_% ymm1) *)
  0xc5; 0xfe; 0x7f; 0x54; 0x24; 0x40;
                           (* VMOVDQU (Memop Word256 (%% (rsp,64))) (%_% ymm2) *)
  0xc5; 0xfe; 0x7f; 0x5c; 0x24; 0x60;
                           (* VMOVDQU (Memop Word256 (%% (rsp,96))) (%_% ymm3) *)
  0xc5; 0xfe; 0x7f; 0xa4; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,128))) (%_% ymm4) *)
  0xc5; 0xfe; 0x7f; 0xac; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,160))) (%_% ymm5) *)
  0xc5; 0xfe; 0x7f; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,192))) (%_% ymm6) *)
  0xc5; 0xfe; 0x7f; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,224))) (%_% ymm7) *)
  0xc5; 0x7e; 0x7f; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,256))) (%_% ymm8) *)
  0xc5; 0x7e; 0x7f; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,288))) (%_% ymm9) *)
  0xc5; 0x7e; 0x7f; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,320))) (%_% ymm10) *)
  0xc5; 0x7e; 0x7f; 0x9c; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,352))) (%_% ymm11) *)
  0xc5; 0x7e; 0x7f; 0xac; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,416))) (%_% ymm13) *)
  0xc5; 0x7e; 0x7f; 0xb4; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,448))) (%_% ymm14) *)
  0xc5; 0x7e; 0x7f; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,480))) (%_% ymm15) *)
  0xc5; 0x7e; 0x7f; 0x94; 0x24; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,640))) (%_% ymm10) *)
  0xc5; 0x7e; 0x7f; 0x9c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,672))) (%_% ymm11) *)
  0x48; 0xb8; 0x00; 0x01; 0x02; 0x03; 0x04; 0x05; 0x06; 0x07;
                           (* MOV (% rax) (Imm64 (word 506097522914230528)) *)
  0x48; 0x89; 0x84; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,384))) (% rax) *)
  0xc4; 0x62; 0x7d; 0x31; 0x94; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* VPMOVZXBD (%_% ymm10) (Memop Quadword (%% (rsp,384))) *)
  0xc4; 0x41; 0x1d; 0xfe; 0xe2;
                           (* VPADDD (%_% ymm12) (%_% ymm12) (%_% ymm10) *)
  0xc5; 0x7e; 0x7f; 0xa4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,384))) (%_% ymm12) *)
  0x48; 0xb8; 0x03; 0x00; 0x01; 0x02; 0x07; 0x04; 0x05; 0x06;
                           (* MOV (% rax) (Imm64 (word 433757367256023043)) *)
  0x48; 0x89; 0x84; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,544))) (% rax) *)
  0x48; 0xb8; 0x0b; 0x08; 0x09; 0x0a; 0x0f; 0x0c; 0x0d; 0x0e;
                           (* MOV (% rax) (Imm64 (word 1012478749960636427)) *)
  0x48; 0x89; 0x84; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,552))) (% rax) *)
  0xc4; 0x62; 0x7d; 0x59; 0x94; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* VPBROADCASTQ (%_% ymm10) (Memop Quadword (%% (rsp,544))) *)
  0xc4; 0x62; 0x7d; 0x59; 0x9c; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* VPBROADCASTQ (%_% ymm11) (Memop Quadword (%% (rsp,552))) *)
  0xc4; 0x43; 0x2d; 0x02; 0xd3; 0xcc;
                           (* VPBLENDD (%_% ymm10) (%_% ymm10) (%_% ymm11) (Imm8 (word 204)) *)
  0xc5; 0x7e; 0x7f; 0x94; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,544))) (%_% ymm10) *)
  0x48; 0xb8; 0x02; 0x03; 0x00; 0x01; 0x06; 0x07; 0x04; 0x05;
                           (* MOV (% rax) (Imm64 (word 361421592464458498)) *)
  0x48; 0x89; 0x84; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,512))) (% rax) *)
  0x48; 0xb8; 0x0a; 0x0b; 0x08; 0x09; 0x0e; 0x0f; 0x0c; 0x0d;
                           (* MOV (% rax) (Imm64 (word 940142975169071882)) *)
  0x48; 0x89; 0x84; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,520))) (% rax) *)
  0xc4; 0x62; 0x7d; 0x59; 0x9c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* VPBROADCASTQ (%_% ymm11) (Memop Quadword (%% (rsp,512))) *)
  0xc4; 0x62; 0x7d; 0x59; 0x94; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* VPBROADCASTQ (%_% ymm10) (Memop Quadword (%% (rsp,520))) *)
  0xc4; 0x43; 0x25; 0x02; 0xda; 0xcc;
                           (* VPBLENDD (%_% ymm11) (%_% ymm11) (%_% ymm10) (Imm8 (word 204)) *)
  0xc5; 0x7e; 0x7f; 0x9c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,512))) (%_% ymm11) *)
  0xb8; 0x0a; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 10)) *)
  0xc5; 0xfd; 0xfe; 0xc4;  (* VPADDD (%_% ymm0) (%_% ymm0) (%_% ymm4) *)
  0xc5; 0x1d; 0xef; 0xe0;  (* VPXOR (%_% ymm12) (%_% ymm12) (%_% ymm0) *)
  0xc4; 0x42; 0x1d; 0x00; 0xe3;
                           (* VPSHUFB (%_% ymm12) (%_% ymm12) (%_% ymm11) *)
  0xc5; 0xf5; 0xfe; 0xcd;  (* VPADDD (%_% ymm1) (%_% ymm1) (%_% ymm5) *)
  0xc5; 0x15; 0xef; 0xe9;  (* VPXOR (%_% ymm13) (%_% ymm13) (%_% ymm1) *)
  0xc4; 0x42; 0x15; 0x00; 0xeb;
                           (* VPSHUFB (%_% ymm13) (%_% ymm13) (%_% ymm11) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc4;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm12) *)
  0xc4; 0xc1; 0x5d; 0xef; 0xe0;
                           (* VPXOR (%_% ymm4) (%_% ymm4) (%_% ymm8) *)
  0xc5; 0xad; 0x72; 0xf4; 0x0c;
                           (* VPSLLD (%_% ymm10) (%_% ymm4) (Imm8 (word 12)) *)
  0xc5; 0xdd; 0x72; 0xd4; 0x14;
                           (* VPSRLD (%_% ymm4) (%_% ymm4) (Imm8 (word 20)) *)
  0xc4; 0xc1; 0x5d; 0xeb; 0xe2;
                           (* VPOR (%_% ymm4) (%_% ymm4) (%_% ymm10) *)
  0xc5; 0x7e; 0x6f; 0x94; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm10) (Memop Word256 (%% (rsp,544))) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcd;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm13) *)
  0xc4; 0xc1; 0x55; 0xef; 0xe9;
                           (* VPXOR (%_% ymm5) (%_% ymm5) (%_% ymm9) *)
  0xc5; 0xa5; 0x72; 0xf5; 0x0c;
                           (* VPSLLD (%_% ymm11) (%_% ymm5) (Imm8 (word 12)) *)
  0xc5; 0xd5; 0x72; 0xd5; 0x14;
                           (* VPSRLD (%_% ymm5) (%_% ymm5) (Imm8 (word 20)) *)
  0xc4; 0xc1; 0x55; 0xeb; 0xeb;
                           (* VPOR (%_% ymm5) (%_% ymm5) (%_% ymm11) *)
  0xc5; 0xfd; 0xfe; 0xc4;  (* VPADDD (%_% ymm0) (%_% ymm0) (%_% ymm4) *)
  0xc5; 0x1d; 0xef; 0xe0;  (* VPXOR (%_% ymm12) (%_% ymm12) (%_% ymm0) *)
  0xc4; 0x42; 0x1d; 0x00; 0xe2;
                           (* VPSHUFB (%_% ymm12) (%_% ymm12) (%_% ymm10) *)
  0xc5; 0xf5; 0xfe; 0xcd;  (* VPADDD (%_% ymm1) (%_% ymm1) (%_% ymm5) *)
  0xc5; 0x15; 0xef; 0xe9;  (* VPXOR (%_% ymm13) (%_% ymm13) (%_% ymm1) *)
  0xc4; 0x42; 0x15; 0x00; 0xea;
                           (* VPSHUFB (%_% ymm13) (%_% ymm13) (%_% ymm10) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc4;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm12) *)
  0xc4; 0xc1; 0x5d; 0xef; 0xe0;
                           (* VPXOR (%_% ymm4) (%_% ymm4) (%_% ymm8) *)
  0xc5; 0xa5; 0x72; 0xf4; 0x07;
                           (* VPSLLD (%_% ymm11) (%_% ymm4) (Imm8 (word 7)) *)
  0xc5; 0xdd; 0x72; 0xd4; 0x19;
                           (* VPSRLD (%_% ymm4) (%_% ymm4) (Imm8 (word 25)) *)
  0xc4; 0xc1; 0x5d; 0xeb; 0xe3;
                           (* VPOR (%_% ymm4) (%_% ymm4) (%_% ymm11) *)
  0xc5; 0x7e; 0x6f; 0x9c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm11) (Memop Word256 (%% (rsp,512))) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcd;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm13) *)
  0xc4; 0xc1; 0x55; 0xef; 0xe9;
                           (* VPXOR (%_% ymm5) (%_% ymm5) (%_% ymm9) *)
  0xc5; 0xad; 0x72; 0xf5; 0x07;
                           (* VPSLLD (%_% ymm10) (%_% ymm5) (Imm8 (word 7)) *)
  0xc5; 0xd5; 0x72; 0xd5; 0x19;
                           (* VPSRLD (%_% ymm5) (%_% ymm5) (Imm8 (word 25)) *)
  0xc4; 0xc1; 0x55; 0xeb; 0xea;
                           (* VPOR (%_% ymm5) (%_% ymm5) (%_% ymm10) *)
  0xc5; 0x7e; 0x7f; 0x84; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,576))) (%_% ymm8) *)
  0xc5; 0x7e; 0x7f; 0x8c; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,608))) (%_% ymm9) *)
  0xc5; 0x7e; 0x6f; 0x84; 0x24; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm8) (Memop Word256 (%% (rsp,640))) *)
  0xc5; 0x7e; 0x6f; 0x8c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm9) (Memop Word256 (%% (rsp,672))) *)
  0xc5; 0xed; 0xfe; 0xd6;  (* VPADDD (%_% ymm2) (%_% ymm2) (%_% ymm6) *)
  0xc5; 0x0d; 0xef; 0xf2;  (* VPXOR (%_% ymm14) (%_% ymm14) (%_% ymm2) *)
  0xc4; 0x42; 0x0d; 0x00; 0xf3;
                           (* VPSHUFB (%_% ymm14) (%_% ymm14) (%_% ymm11) *)
  0xc5; 0xe5; 0xfe; 0xdf;  (* VPADDD (%_% ymm3) (%_% ymm3) (%_% ymm7) *)
  0xc5; 0x05; 0xef; 0xfb;  (* VPXOR (%_% ymm15) (%_% ymm15) (%_% ymm3) *)
  0xc4; 0x42; 0x05; 0x00; 0xfb;
                           (* VPSHUFB (%_% ymm15) (%_% ymm15) (%_% ymm11) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc6;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0xc1; 0x4d; 0xef; 0xf0;
                           (* VPXOR (%_% ymm6) (%_% ymm6) (%_% ymm8) *)
  0xc5; 0xad; 0x72; 0xf6; 0x0c;
                           (* VPSLLD (%_% ymm10) (%_% ymm6) (Imm8 (word 12)) *)
  0xc5; 0xcd; 0x72; 0xd6; 0x14;
                           (* VPSRLD (%_% ymm6) (%_% ymm6) (Imm8 (word 20)) *)
  0xc4; 0xc1; 0x4d; 0xeb; 0xf2;
                           (* VPOR (%_% ymm6) (%_% ymm6) (%_% ymm10) *)
  0xc5; 0x7e; 0x6f; 0x94; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm10) (Memop Word256 (%% (rsp,544))) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcf;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm15) *)
  0xc4; 0xc1; 0x45; 0xef; 0xf9;
                           (* VPXOR (%_% ymm7) (%_% ymm7) (%_% ymm9) *)
  0xc5; 0xa5; 0x72; 0xf7; 0x0c;
                           (* VPSLLD (%_% ymm11) (%_% ymm7) (Imm8 (word 12)) *)
  0xc5; 0xc5; 0x72; 0xd7; 0x14;
                           (* VPSRLD (%_% ymm7) (%_% ymm7) (Imm8 (word 20)) *)
  0xc4; 0xc1; 0x45; 0xeb; 0xfb;
                           (* VPOR (%_% ymm7) (%_% ymm7) (%_% ymm11) *)
  0xc5; 0xed; 0xfe; 0xd6;  (* VPADDD (%_% ymm2) (%_% ymm2) (%_% ymm6) *)
  0xc5; 0x0d; 0xef; 0xf2;  (* VPXOR (%_% ymm14) (%_% ymm14) (%_% ymm2) *)
  0xc4; 0x42; 0x0d; 0x00; 0xf2;
                           (* VPSHUFB (%_% ymm14) (%_% ymm14) (%_% ymm10) *)
  0xc5; 0xe5; 0xfe; 0xdf;  (* VPADDD (%_% ymm3) (%_% ymm3) (%_% ymm7) *)
  0xc5; 0x05; 0xef; 0xfb;  (* VPXOR (%_% ymm15) (%_% ymm15) (%_% ymm3) *)
  0xc4; 0x42; 0x05; 0x00; 0xfa;
                           (* VPSHUFB (%_% ymm15) (%_% ymm15) (%_% ymm10) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc6;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0xc1; 0x4d; 0xef; 0xf0;
                           (* VPXOR (%_% ymm6) (%_% ymm6) (%_% ymm8) *)
  0xc5; 0xa5; 0x72; 0xf6; 0x07;
                           (* VPSLLD (%_% ymm11) (%_% ymm6) (Imm8 (word 7)) *)
  0xc5; 0xcd; 0x72; 0xd6; 0x19;
                           (* VPSRLD (%_% ymm6) (%_% ymm6) (Imm8 (word 25)) *)
  0xc4; 0xc1; 0x4d; 0xeb; 0xf3;
                           (* VPOR (%_% ymm6) (%_% ymm6) (%_% ymm11) *)
  0xc5; 0x7e; 0x6f; 0x9c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm11) (Memop Word256 (%% (rsp,512))) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcf;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm15) *)
  0xc4; 0xc1; 0x45; 0xef; 0xf9;
                           (* VPXOR (%_% ymm7) (%_% ymm7) (%_% ymm9) *)
  0xc5; 0xad; 0x72; 0xf7; 0x07;
                           (* VPSLLD (%_% ymm10) (%_% ymm7) (Imm8 (word 7)) *)
  0xc5; 0xc5; 0x72; 0xd7; 0x19;
                           (* VPSRLD (%_% ymm7) (%_% ymm7) (Imm8 (word 25)) *)
  0xc4; 0xc1; 0x45; 0xeb; 0xfa;
                           (* VPOR (%_% ymm7) (%_% ymm7) (%_% ymm10) *)
  0xc5; 0xfd; 0xfe; 0xc5;  (* VPADDD (%_% ymm0) (%_% ymm0) (%_% ymm5) *)
  0xc5; 0x05; 0xef; 0xf8;  (* VPXOR (%_% ymm15) (%_% ymm15) (%_% ymm0) *)
  0xc4; 0x42; 0x05; 0x00; 0xfb;
                           (* VPSHUFB (%_% ymm15) (%_% ymm15) (%_% ymm11) *)
  0xc5; 0xf5; 0xfe; 0xce;  (* VPADDD (%_% ymm1) (%_% ymm1) (%_% ymm6) *)
  0xc5; 0x1d; 0xef; 0xe1;  (* VPXOR (%_% ymm12) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x42; 0x1d; 0x00; 0xe3;
                           (* VPSHUFB (%_% ymm12) (%_% ymm12) (%_% ymm11) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc7;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm15) *)
  0xc4; 0xc1; 0x55; 0xef; 0xe8;
                           (* VPXOR (%_% ymm5) (%_% ymm5) (%_% ymm8) *)
  0xc5; 0xad; 0x72; 0xf5; 0x0c;
                           (* VPSLLD (%_% ymm10) (%_% ymm5) (Imm8 (word 12)) *)
  0xc5; 0xd5; 0x72; 0xd5; 0x14;
                           (* VPSRLD (%_% ymm5) (%_% ymm5) (Imm8 (word 20)) *)
  0xc4; 0xc1; 0x55; 0xeb; 0xea;
                           (* VPOR (%_% ymm5) (%_% ymm5) (%_% ymm10) *)
  0xc5; 0x7e; 0x6f; 0x94; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm10) (Memop Word256 (%% (rsp,544))) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcc;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm12) *)
  0xc4; 0xc1; 0x4d; 0xef; 0xf1;
                           (* VPXOR (%_% ymm6) (%_% ymm6) (%_% ymm9) *)
  0xc5; 0xa5; 0x72; 0xf6; 0x0c;
                           (* VPSLLD (%_% ymm11) (%_% ymm6) (Imm8 (word 12)) *)
  0xc5; 0xcd; 0x72; 0xd6; 0x14;
                           (* VPSRLD (%_% ymm6) (%_% ymm6) (Imm8 (word 20)) *)
  0xc4; 0xc1; 0x4d; 0xeb; 0xf3;
                           (* VPOR (%_% ymm6) (%_% ymm6) (%_% ymm11) *)
  0xc5; 0xfd; 0xfe; 0xc5;  (* VPADDD (%_% ymm0) (%_% ymm0) (%_% ymm5) *)
  0xc5; 0x05; 0xef; 0xf8;  (* VPXOR (%_% ymm15) (%_% ymm15) (%_% ymm0) *)
  0xc4; 0x42; 0x05; 0x00; 0xfa;
                           (* VPSHUFB (%_% ymm15) (%_% ymm15) (%_% ymm10) *)
  0xc5; 0xf5; 0xfe; 0xce;  (* VPADDD (%_% ymm1) (%_% ymm1) (%_% ymm6) *)
  0xc5; 0x1d; 0xef; 0xe1;  (* VPXOR (%_% ymm12) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x42; 0x1d; 0x00; 0xe2;
                           (* VPSHUFB (%_% ymm12) (%_% ymm12) (%_% ymm10) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc7;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm15) *)
  0xc4; 0xc1; 0x55; 0xef; 0xe8;
                           (* VPXOR (%_% ymm5) (%_% ymm5) (%_% ymm8) *)
  0xc5; 0xa5; 0x72; 0xf5; 0x07;
                           (* VPSLLD (%_% ymm11) (%_% ymm5) (Imm8 (word 7)) *)
  0xc5; 0xd5; 0x72; 0xd5; 0x19;
                           (* VPSRLD (%_% ymm5) (%_% ymm5) (Imm8 (word 25)) *)
  0xc4; 0xc1; 0x55; 0xeb; 0xeb;
                           (* VPOR (%_% ymm5) (%_% ymm5) (%_% ymm11) *)
  0xc5; 0x7e; 0x6f; 0x9c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm11) (Memop Word256 (%% (rsp,512))) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcc;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm12) *)
  0xc4; 0xc1; 0x4d; 0xef; 0xf1;
                           (* VPXOR (%_% ymm6) (%_% ymm6) (%_% ymm9) *)
  0xc5; 0xad; 0x72; 0xf6; 0x07;
                           (* VPSLLD (%_% ymm10) (%_% ymm6) (Imm8 (word 7)) *)
  0xc5; 0xcd; 0x72; 0xd6; 0x19;
                           (* VPSRLD (%_% ymm6) (%_% ymm6) (Imm8 (word 25)) *)
  0xc4; 0xc1; 0x4d; 0xeb; 0xf2;
                           (* VPOR (%_% ymm6) (%_% ymm6) (%_% ymm10) *)
  0xc5; 0x7e; 0x7f; 0x84; 0x24; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,640))) (%_% ymm8) *)
  0xc5; 0x7e; 0x7f; 0x8c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (Memop Word256 (%% (rsp,672))) (%_% ymm9) *)
  0xc5; 0x7e; 0x6f; 0x84; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm8) (Memop Word256 (%% (rsp,576))) *)
  0xc5; 0x7e; 0x6f; 0x8c; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm9) (Memop Word256 (%% (rsp,608))) *)
  0xc5; 0xed; 0xfe; 0xd7;  (* VPADDD (%_% ymm2) (%_% ymm2) (%_% ymm7) *)
  0xc5; 0x15; 0xef; 0xea;  (* VPXOR (%_% ymm13) (%_% ymm13) (%_% ymm2) *)
  0xc4; 0x42; 0x15; 0x00; 0xeb;
                           (* VPSHUFB (%_% ymm13) (%_% ymm13) (%_% ymm11) *)
  0xc5; 0xe5; 0xfe; 0xdc;  (* VPADDD (%_% ymm3) (%_% ymm3) (%_% ymm4) *)
  0xc5; 0x0d; 0xef; 0xf3;  (* VPXOR (%_% ymm14) (%_% ymm14) (%_% ymm3) *)
  0xc4; 0x42; 0x0d; 0x00; 0xf3;
                           (* VPSHUFB (%_% ymm14) (%_% ymm14) (%_% ymm11) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc5;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm13) *)
  0xc4; 0xc1; 0x45; 0xef; 0xf8;
                           (* VPXOR (%_% ymm7) (%_% ymm7) (%_% ymm8) *)
  0xc5; 0xad; 0x72; 0xf7; 0x0c;
                           (* VPSLLD (%_% ymm10) (%_% ymm7) (Imm8 (word 12)) *)
  0xc5; 0xc5; 0x72; 0xd7; 0x14;
                           (* VPSRLD (%_% ymm7) (%_% ymm7) (Imm8 (word 20)) *)
  0xc4; 0xc1; 0x45; 0xeb; 0xfa;
                           (* VPOR (%_% ymm7) (%_% ymm7) (%_% ymm10) *)
  0xc5; 0x7e; 0x6f; 0x94; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm10) (Memop Word256 (%% (rsp,544))) *)
  0xc4; 0x41; 0x35; 0xfe; 0xce;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm14) *)
  0xc4; 0xc1; 0x5d; 0xef; 0xe1;
                           (* VPXOR (%_% ymm4) (%_% ymm4) (%_% ymm9) *)
  0xc5; 0xa5; 0x72; 0xf4; 0x0c;
                           (* VPSLLD (%_% ymm11) (%_% ymm4) (Imm8 (word 12)) *)
  0xc5; 0xdd; 0x72; 0xd4; 0x14;
                           (* VPSRLD (%_% ymm4) (%_% ymm4) (Imm8 (word 20)) *)
  0xc4; 0xc1; 0x5d; 0xeb; 0xe3;
                           (* VPOR (%_% ymm4) (%_% ymm4) (%_% ymm11) *)
  0xc5; 0xed; 0xfe; 0xd7;  (* VPADDD (%_% ymm2) (%_% ymm2) (%_% ymm7) *)
  0xc5; 0x15; 0xef; 0xea;  (* VPXOR (%_% ymm13) (%_% ymm13) (%_% ymm2) *)
  0xc4; 0x42; 0x15; 0x00; 0xea;
                           (* VPSHUFB (%_% ymm13) (%_% ymm13) (%_% ymm10) *)
  0xc5; 0xe5; 0xfe; 0xdc;  (* VPADDD (%_% ymm3) (%_% ymm3) (%_% ymm4) *)
  0xc5; 0x0d; 0xef; 0xf3;  (* VPXOR (%_% ymm14) (%_% ymm14) (%_% ymm3) *)
  0xc4; 0x42; 0x0d; 0x00; 0xf2;
                           (* VPSHUFB (%_% ymm14) (%_% ymm14) (%_% ymm10) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc5;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm13) *)
  0xc4; 0xc1; 0x45; 0xef; 0xf8;
                           (* VPXOR (%_% ymm7) (%_% ymm7) (%_% ymm8) *)
  0xc5; 0xa5; 0x72; 0xf7; 0x07;
                           (* VPSLLD (%_% ymm11) (%_% ymm7) (Imm8 (word 7)) *)
  0xc5; 0xc5; 0x72; 0xd7; 0x19;
                           (* VPSRLD (%_% ymm7) (%_% ymm7) (Imm8 (word 25)) *)
  0xc4; 0xc1; 0x45; 0xeb; 0xfb;
                           (* VPOR (%_% ymm7) (%_% ymm7) (%_% ymm11) *)
  0xc5; 0x7e; 0x6f; 0x9c; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm11) (Memop Word256 (%% (rsp,512))) *)
  0xc4; 0x41; 0x35; 0xfe; 0xce;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm14) *)
  0xc4; 0xc1; 0x5d; 0xef; 0xe1;
                           (* VPXOR (%_% ymm4) (%_% ymm4) (%_% ymm9) *)
  0xc5; 0xad; 0x72; 0xf4; 0x07;
                           (* VPSLLD (%_% ymm10) (%_% ymm4) (Imm8 (word 7)) *)
  0xc5; 0xdd; 0x72; 0xd4; 0x19;
                           (* VPSRLD (%_% ymm4) (%_% ymm4) (Imm8 (word 25)) *)
  0xc4; 0xc1; 0x5d; 0xeb; 0xe2;
                           (* VPOR (%_% ymm4) (%_% ymm4) (%_% ymm10) *)
  0x83; 0xe8; 0x01;        (* SUB (% eax) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x07; 0xfd; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966535)) *)
  0xc5; 0xfd; 0xfe; 0x04; 0x24;
                           (* VPADDD (%_% ymm0) (%_% ymm0) (Memop Word256 (%% (rsp,0))) *)
  0xc5; 0xf5; 0xfe; 0x4c; 0x24; 0x20;
                           (* VPADDD (%_% ymm1) (%_% ymm1) (Memop Word256 (%% (rsp,32))) *)
  0xc5; 0xed; 0xfe; 0x54; 0x24; 0x40;
                           (* VPADDD (%_% ymm2) (%_% ymm2) (Memop Word256 (%% (rsp,64))) *)
  0xc5; 0xe5; 0xfe; 0x5c; 0x24; 0x60;
                           (* VPADDD (%_% ymm3) (%_% ymm3) (Memop Word256 (%% (rsp,96))) *)
  0xc5; 0xdd; 0xfe; 0xa4; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* VPADDD (%_% ymm4) (%_% ymm4) (Memop Word256 (%% (rsp,128))) *)
  0xc5; 0xd5; 0xfe; 0xac; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* VPADDD (%_% ymm5) (%_% ymm5) (Memop Word256 (%% (rsp,160))) *)
  0xc5; 0xcd; 0xfe; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* VPADDD (%_% ymm6) (%_% ymm6) (Memop Word256 (%% (rsp,192))) *)
  0xc5; 0xc5; 0xfe; 0xbc; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* VPADDD (%_% ymm7) (%_% ymm7) (Memop Word256 (%% (rsp,224))) *)
  0xc5; 0x7d; 0x70; 0xd1; 0xb1;
                           (* VPSHUFD (%_% ymm10) (%_% ymm1) (Imm8 (word 177)) *)
  0xc4; 0x43; 0x7d; 0x02; 0xd2; 0xaa;
                           (* VPBLENDD (%_% ymm10) (%_% ymm0) (%_% ymm10) (Imm8 (word 170)) *)
  0xc5; 0x7d; 0x70; 0xd8; 0xb1;
                           (* VPSHUFD (%_% ymm11) (%_% ymm0) (Imm8 (word 177)) *)
  0xc4; 0x63; 0x25; 0x02; 0xd9; 0xaa;
                           (* VPBLENDD (%_% ymm11) (%_% ymm11) (%_% ymm1) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xc3; 0xb1;
                           (* VPSHUFD (%_% ymm0) (%_% ymm3) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x6d; 0x02; 0xc0; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm2) (%_% ymm0) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xca; 0xb1;
                           (* VPSHUFD (%_% ymm1) (%_% ymm2) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x75; 0x02; 0xcb; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm1) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xad; 0x6c; 0xd0;  (* VPUNPCKLQDQ (%_% ymm2) (%_% ymm10) (%_% ymm0) *)
  0xc5; 0xad; 0x6d; 0xd8;  (* VPUNPCKHQDQ (%_% ymm3) (%_% ymm10) (%_% ymm0) *)
  0xc5; 0x25; 0x6c; 0xd1;  (* VPUNPCKLQDQ (%_% ymm10) (%_% ymm11) (%_% ymm1) *)
  0xc5; 0xa5; 0x6d; 0xc1;  (* VPUNPCKHQDQ (%_% ymm0) (%_% ymm11) (%_% ymm1) *)
  0xc5; 0x7d; 0x70; 0xdd; 0xb1;
                           (* VPSHUFD (%_% ymm11) (%_% ymm5) (Imm8 (word 177)) *)
  0xc4; 0x43; 0x5d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm11) (%_% ymm4) (%_% ymm11) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xcc; 0xb1;
                           (* VPSHUFD (%_% ymm1) (%_% ymm4) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x75; 0x02; 0xcd; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm1) (%_% ymm5) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xe7; 0xb1;
                           (* VPSHUFD (%_% ymm4) (%_% ymm7) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x4d; 0x02; 0xe4; 0xaa;
                           (* VPBLENDD (%_% ymm4) (%_% ymm6) (%_% ymm4) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x70; 0xee; 0xb1;
                           (* VPSHUFD (%_% ymm5) (%_% ymm6) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x55; 0x02; 0xef; 0xaa;
                           (* VPBLENDD (%_% ymm5) (%_% ymm5) (%_% ymm7) (Imm8 (word 170)) *)
  0xc5; 0xa5; 0x6c; 0xf4;  (* VPUNPCKLQDQ (%_% ymm6) (%_% ymm11) (%_% ymm4) *)
  0xc5; 0xa5; 0x6d; 0xfc;  (* VPUNPCKHQDQ (%_% ymm7) (%_% ymm11) (%_% ymm4) *)
  0xc5; 0x75; 0x6c; 0xdd;  (* VPUNPCKLQDQ (%_% ymm11) (%_% ymm1) (%_% ymm5) *)
  0xc5; 0xf5; 0x6d; 0xe5;  (* VPUNPCKHQDQ (%_% ymm4) (%_% ymm1) (%_% ymm5) *)
  0xc5; 0xfa; 0x6f; 0x0e;  (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,0))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0x00; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,256)))
(Imm8 (word 1)) *)
  0xc5; 0xf5; 0xef; 0xca;  (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm2) *)
  0xc5; 0xfa; 0x7f; 0x0f;  (* VMOVDQU (Memop Word128 (%% (rdi,0))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x00; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,256))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x6e; 0x10;
                           (* VMOVDQU (%_% xmm5) (Memop Word128 (%% (rsi,16))) *)
  0xc4; 0xe3; 0x55; 0x38; 0xae; 0x10; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm5) (%_% ymm5) (Memop Word128 (%% (rsi,272)))
(Imm8 (word 1)) *)
  0xc5; 0xd5; 0xef; 0xee;  (* VPXOR (%_% ymm5) (%_% ymm5) (%_% ymm6) *)
  0xc5; 0xfa; 0x7f; 0x6f; 0x10;
                           (* VMOVDQU (Memop Word128 (%% (rdi,16))) (%_% xmm5) *)
  0xc4; 0xe3; 0x7d; 0x39; 0xaf; 0x10; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,272))) (%_% ymm5) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x4e; 0x40;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,64))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0x40; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,320)))
(Imm8 (word 1)) *)
  0xc4; 0xc1; 0x75; 0xef; 0xca;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm10) *)
  0xc5; 0xfa; 0x7f; 0x4f; 0x40;
                           (* VMOVDQU (Memop Word128 (%% (rdi,64))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x40; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,320))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x6e; 0x50;
                           (* VMOVDQU (%_% xmm5) (Memop Word128 (%% (rsi,80))) *)
  0xc4; 0xe3; 0x55; 0x38; 0xae; 0x50; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm5) (%_% ymm5) (Memop Word128 (%% (rsi,336)))
(Imm8 (word 1)) *)
  0xc4; 0xc1; 0x55; 0xef; 0xeb;
                           (* VPXOR (%_% ymm5) (%_% ymm5) (%_% ymm11) *)
  0xc5; 0xfa; 0x7f; 0x6f; 0x50;
                           (* VMOVDQU (Memop Word128 (%% (rdi,80))) (%_% xmm5) *)
  0xc4; 0xe3; 0x7d; 0x39; 0xaf; 0x50; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,336))) (%_% ymm5) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,128))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0x80; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,384)))
(Imm8 (word 1)) *)
  0xc5; 0xf5; 0xef; 0xcb;  (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm3) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,128))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0x80; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,384))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0xae; 0x90; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm5) (Memop Word128 (%% (rsi,144))) *)
  0xc4; 0xe3; 0x55; 0x38; 0xae; 0x90; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm5) (%_% ymm5) (Memop Word128 (%% (rsi,400)))
(Imm8 (word 1)) *)
  0xc5; 0xd5; 0xef; 0xef;  (* VPXOR (%_% ymm5) (%_% ymm5) (%_% ymm7) *)
  0xc5; 0xfa; 0x7f; 0xaf; 0x90; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,144))) (%_% xmm5) *)
  0xc4; 0xe3; 0x7d; 0x39; 0xaf; 0x90; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,400))) (%_% ymm5) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x8e; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm1) (Memop Word128 (%% (rsi,192))) *)
  0xc4; 0xe3; 0x75; 0x38; 0x8e; 0xc0; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm1) (%_% ymm1) (Memop Word128 (%% (rsi,448)))
(Imm8 (word 1)) *)
  0xc5; 0xf5; 0xef; 0xc8;  (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm0) *)
  0xc5; 0xfa; 0x7f; 0x8f; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,192))) (%_% xmm1) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x8f; 0xc0; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,448))) (%_% ymm1) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0xae; 0xd0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm5) (Memop Word128 (%% (rsi,208))) *)
  0xc4; 0xe3; 0x55; 0x38; 0xae; 0xd0; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm5) (%_% ymm5) (Memop Word128 (%% (rsi,464)))
(Imm8 (word 1)) *)
  0xc5; 0xd5; 0xef; 0xec;  (* VPXOR (%_% ymm5) (%_% ymm5) (%_% ymm4) *)
  0xc5; 0xfa; 0x7f; 0xaf; 0xd0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,208))) (%_% xmm5) *)
  0xc4; 0xe3; 0x7d; 0x39; 0xaf; 0xd0; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,464))) (%_% ymm5) (Imm8 (word 1)) *)
  0xc5; 0x7e; 0x6f; 0x94; 0x24; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm10) (Memop Word256 (%% (rsp,640))) *)
  0xc5; 0x7e; 0x6f; 0x9c; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQU (%_% ymm11) (Memop Word256 (%% (rsp,672))) *)
  0xc5; 0x3d; 0xfe; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (Memop Word256 (%% (rsp,256))) *)
  0xc5; 0x35; 0xfe; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (Memop Word256 (%% (rsp,288))) *)
  0xc5; 0x2d; 0xfe; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* VPADDD (%_% ymm10) (%_% ymm10) (Memop Word256 (%% (rsp,320))) *)
  0xc5; 0x25; 0xfe; 0x9c; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* VPADDD (%_% ymm11) (%_% ymm11) (Memop Word256 (%% (rsp,352))) *)
  0xc5; 0x1d; 0xfe; 0xa4; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* VPADDD (%_% ymm12) (%_% ymm12) (Memop Word256 (%% (rsp,384))) *)
  0xc5; 0x15; 0xfe; 0xac; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* VPADDD (%_% ymm13) (%_% ymm13) (Memop Word256 (%% (rsp,416))) *)
  0xc5; 0x0d; 0xfe; 0xb4; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* VPADDD (%_% ymm14) (%_% ymm14) (Memop Word256 (%% (rsp,448))) *)
  0xc5; 0x05; 0xfe; 0xbc; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* VPADDD (%_% ymm15) (%_% ymm15) (Memop Word256 (%% (rsp,480))) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xc1; 0xb1;
                           (* VPSHUFD (%_% ymm0) (%_% ymm9) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x3d; 0x02; 0xc0; 0xaa;
                           (* VPBLENDD (%_% ymm0) (%_% ymm8) (%_% ymm0) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xc8; 0xb1;
                           (* VPSHUFD (%_% ymm1) (%_% ymm8) (Imm8 (word 177)) *)
  0xc4; 0xc3; 0x75; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm1) (%_% ymm9) (Imm8 (word 170)) *)
  0xc4; 0x41; 0x7d; 0x70; 0xc3; 0xb1;
                           (* VPSHUFD (%_% ymm8) (%_% ymm11) (Imm8 (word 177)) *)
  0xc4; 0x43; 0x2d; 0x02; 0xc0; 0xaa;
                           (* VPBLENDD (%_% ymm8) (%_% ymm10) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0x41; 0x7d; 0x70; 0xca; 0xb1;
                           (* VPSHUFD (%_% ymm9) (%_% ymm10) (Imm8 (word 177)) *)
  0xc4; 0x43; 0x35; 0x02; 0xcb; 0xaa;
                           (* VPBLENDD (%_% ymm9) (%_% ymm9) (%_% ymm11) (Imm8 (word 170)) *)
  0xc4; 0x41; 0x7d; 0x6c; 0xd0;
                           (* VPUNPCKLQDQ (%_% ymm10) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0x41; 0x7d; 0x6d; 0xd8;
                           (* VPUNPCKHQDQ (%_% ymm11) (%_% ymm0) (%_% ymm8) *)
  0xc4; 0xc1; 0x75; 0x6c; 0xc1;
                           (* VPUNPCKLQDQ (%_% ymm0) (%_% ymm1) (%_% ymm9) *)
  0xc4; 0x41; 0x75; 0x6d; 0xc1;
                           (* VPUNPCKHQDQ (%_% ymm8) (%_% ymm1) (%_% ymm9) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xcd; 0xb1;
                           (* VPSHUFD (%_% ymm1) (%_% ymm13) (Imm8 (word 177)) *)
  0xc4; 0xe3; 0x1d; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm1) (%_% ymm12) (%_% ymm1) (Imm8 (word 170)) *)
  0xc4; 0x41; 0x7d; 0x70; 0xcc; 0xb1;
                           (* VPSHUFD (%_% ymm9) (%_% ymm12) (Imm8 (word 177)) *)
  0xc4; 0x43; 0x35; 0x02; 0xcd; 0xaa;
                           (* VPBLENDD (%_% ymm9) (%_% ymm9) (%_% ymm13) (Imm8 (word 170)) *)
  0xc4; 0x41; 0x7d; 0x70; 0xe7; 0xb1;
                           (* VPSHUFD (%_% ymm12) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x43; 0x0d; 0x02; 0xe4; 0xaa;
                           (* VPBLENDD (%_% ymm12) (%_% ymm14) (%_% ymm12) (Imm8 (word 170)) *)
  0xc4; 0x41; 0x7d; 0x70; 0xee; 0xb1;
                           (* VPSHUFD (%_% ymm13) (%_% ymm14) (Imm8 (word 177)) *)
  0xc4; 0x43; 0x15; 0x02; 0xef; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm15) (Imm8 (word 170)) *)
  0xc4; 0x41; 0x75; 0x6c; 0xf4;
                           (* VPUNPCKLQDQ (%_% ymm14) (%_% ymm1) (%_% ymm12) *)
  0xc4; 0x41; 0x75; 0x6d; 0xfc;
                           (* VPUNPCKHQDQ (%_% ymm15) (%_% ymm1) (%_% ymm12) *)
  0xc4; 0xc1; 0x35; 0x6c; 0xcd;
                           (* VPUNPCKLQDQ (%_% ymm1) (%_% ymm9) (%_% ymm13) *)
  0xc4; 0x41; 0x35; 0x6d; 0xe5;
                           (* VPUNPCKHQDQ (%_% ymm12) (%_% ymm9) (%_% ymm13) *)
  0xc5; 0xfa; 0x6f; 0x56; 0x20;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,32))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0x20; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,288)))
(Imm8 (word 1)) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd2;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm10) *)
  0xc5; 0xfa; 0x7f; 0x57; 0x20;
                           (* VMOVDQU (Memop Word128 (%% (rdi,32))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x20; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,288))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x5e; 0x30;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,48))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0x30; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,304)))
(Imm8 (word 1)) *)
  0xc4; 0xc1; 0x65; 0xef; 0xde;
                           (* VPXOR (%_% ymm3) (%_% ymm3) (%_% ymm14) *)
  0xc5; 0xfa; 0x7f; 0x5f; 0x30;
                           (* VMOVDQU (Memop Word128 (%% (rdi,48))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0x30; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,304))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x56; 0x60;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,96))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0x60; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,352)))
(Imm8 (word 1)) *)
  0xc5; 0xed; 0xef; 0xd0;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm0) *)
  0xc5; 0xfa; 0x7f; 0x57; 0x60;
                           (* VMOVDQU (Memop Word128 (%% (rdi,96))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0x60; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,352))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x5e; 0x70;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,112))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0x70; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,368)))
(Imm8 (word 1)) *)
  0xc5; 0xe5; 0xef; 0xd9;  (* VPXOR (%_% ymm3) (%_% ymm3) (%_% ymm1) *)
  0xc5; 0xfa; 0x7f; 0x5f; 0x70;
                           (* VMOVDQU (Memop Word128 (%% (rdi,112))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0x70; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,368))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x96; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,160))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0xa0; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,416)))
(Imm8 (word 1)) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,160))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0xa0; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,416))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x9e; 0xb0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,176))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0xb0; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,432)))
(Imm8 (word 1)) *)
  0xc4; 0xc1; 0x65; 0xef; 0xdf;
                           (* VPXOR (%_% ymm3) (%_% ymm3) (%_% ymm15) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xb0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,176))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0xb0; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,432))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x96; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm2) (Memop Word128 (%% (rsi,224))) *)
  0xc4; 0xe3; 0x6d; 0x38; 0x96; 0xe0; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm2) (%_% ymm2) (Memop Word128 (%% (rsi,480)))
(Imm8 (word 1)) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd0;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm8) *)
  0xc5; 0xfa; 0x7f; 0x97; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,224))) (%_% xmm2) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x97; 0xe0; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,480))) (%_% ymm2) (Imm8 (word 1)) *)
  0xc5; 0xfa; 0x6f; 0x9e; 0xf0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (%_% xmm3) (Memop Word128 (%% (rsi,240))) *)
  0xc4; 0xe3; 0x65; 0x38; 0x9e; 0xf0; 0x01; 0x00; 0x00; 0x01;
                           (* VINSERTI128 (%_% ymm3) (%_% ymm3) (Memop Word128 (%% (rsi,496)))
(Imm8 (word 1)) *)
  0xc4; 0xc1; 0x65; 0xef; 0xdc;
                           (* VPXOR (%_% ymm3) (%_% ymm3) (%_% ymm12) *)
  0xc5; 0xfa; 0x7f; 0x9f; 0xf0; 0x00; 0x00; 0x00;
                           (* VMOVDQU (Memop Word128 (%% (rdi,240))) (%_% xmm3) *)
  0xc4; 0xe3; 0x7d; 0x39; 0x9f; 0xf0; 0x01; 0x00; 0x00; 0x01;
                           (* VEXTRACTI128 (Memop Word128 (%% (rdi,496))) (%_% ymm3) (Imm8 (word 1)) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x48; 0x81; 0xc4; 0xc0; 0x02; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 704)) *)
  0xc3                     (* RET *)
];;

let chacha20_8block_xor_tmc = define_trimmed
  "chacha20_8block_xor_tmc" chacha20_8block_xor_mc;;
let CHACHA20_8BLOCK_XOR_EXEC = X86_MK_CORE_EXEC_RULE chacha20_8block_xor_tmc;;

(* ------------------------------------------------------------------------- *)
(* Each state vector holds one word of all eight blocks, block j in lane j.  *)
(* The simulation keeps every vector in the form of a join of its eight      *)
(* lanes and turns the lane-wise shift and shuffle idioms back into          *)
(* rotations, so that the lanes come out syntactically as the spec terms.    *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_WORD_XOR_JOIN_256 = prove
 (`!(a:int128) (b:int128) (c:int128) (d:int128).
     word_xor (word_join a b:int256) (word_join c d) =
     word_join (word_xor a c) (word_xor b d)`,
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_XOR; BIT_WORD_JOIN;
              DIMINDEX_128; DIMINDEX_256] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 256 ==> i - 128 < 128`]);;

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

let CHACHA20_WORD_OR_JOIN_256 = prove
 (`!(a:int128) (b:int128) (c:int128) (d:int128).
     word_or (word_join a b:int256) (word_join c d) =
     word_join (word_or a c) (word_or b d)`,
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OR; BIT_WORD_JOIN;
              DIMINDEX_128; DIMINDEX_256] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 256 ==> i - 128 < 128`]);;

let CHACHA20_WORD_OR_JOIN_128 = prove
 (`!(a:int64) (b:int64) (c:int64) (d:int64).
     word_or (word_join a b:int128) (word_join c d) =
     word_join (word_or a c) (word_or b d)`,
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OR; BIT_WORD_JOIN;
              DIMINDEX_64; DIMINDEX_128] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 128 ==> i - 64 < 64`]);;

let CHACHA20_WORD_OR_JOIN_64 = prove
 (`!(a:int32) (b:int32) (c:int32) (d:int32).
     word_or (word_join a b:int64) (word_join c d) =
     word_join (word_or a c) (word_or b d)`,
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OR; BIT_WORD_JOIN;
              DIMINDEX_32; DIMINDEX_64] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 64 ==> i - 32 < 32`]);;

let CHACHA20_JOIN_BITWISE =
  [CHACHA20_WORD_XOR_JOIN_256; CHACHA20_WORD_XOR_JOIN_128;
   CHACHA20_WORD_XOR_JOIN_64; CHACHA20_WORD_OR_JOIN_256;
   CHACHA20_WORD_OR_JOIN_128; CHACHA20_WORD_OR_JOIN_64];;

let CHACHA20_ROL16 = prove
 (`!x:int32.
     word_join
      (word_join (word_subword x (8,8):byte) (word_subword x (0,8):byte):int16)
      (word_join (word_subword x (24,8):byte)
                 (word_subword x (16,8):byte):int16) =
     word_rol x 16`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_ROL12 = prove
 (`!x:int32. word_or (word_ushr x 20) (word_shl x 12) = word_rol x 12`,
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
 (`!x:int32. word_or (word_ushr x 25) (word_shl x 7) = word_rol x 7`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_WORD_DUPLICATE = prove
 (`!x:int32. word_duplicate x:int256 =
             word_join
              (word_join (word_join x x:int64) (word_join x x:int64):int128)
              (word_join (word_join x x:int64) (word_join x x:int64):int128)`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_WORD_INSERT_HIGH = prove
 (`!a:int128 b:int128.
     word_insert (word_zx a:int256) (128,128) b:int256 = word_join b a`,
  CONV_TAC WORD_BLAST);;

let CHACHA20_SIMD_CONV =
  REWRITE_CONV[CHACHA20_WORD_DUPLICATE; CHACHA20_WORD_INSERT_HIGH] THENC
  TOP_DEPTH_CONV
   (FIRST_CONV (map REWR_CONV CHACHA20_JOIN_BITWISE) ORELSEC
    WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV THENC
  REWRITE_CONV[CHACHA20_ROL16; CHACHA20_ROL12; CHACHA20_ROL8; CHACHA20_ROL7];;

let CHACHA20_SIMD_TAC =
  let simdable = can (term_match [] `read X (s:x86state):int256 = whatever`) in
  TRY(FIRST_X_ASSUM
   (ASSUME_TAC o CONV_RULE(RAND_CONV CHACHA20_SIMD_CONV) o
    check (simdable o concl)));;

let CHACHA20_STEPS_TAC execth ns =
  MAP_EVERY (fun n -> X86_STEPS_TAC execth [n] THEN CHACHA20_SIMD_TAC) ns;;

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

(*** The eight lanes of state word w after i double rounds ***)

let chacha20_8lanes = new_definition
 `chacha20_8lanes key counter nonce i w : int256 =
    word_join
     (word_join
       (word_join (EL w (chacha20_doublerounds i
          (chacha20_init key (word_add counter (word 7)) nonce)))
                  (EL w (chacha20_doublerounds i
          (chacha20_init key (word_add counter (word 6)) nonce))):int64)
       (word_join (EL w (chacha20_doublerounds i
          (chacha20_init key (word_add counter (word 5)) nonce)))
                  (EL w (chacha20_doublerounds i
          (chacha20_init key (word_add counter (word 4)) nonce))):int64):int128)
     (word_join
       (word_join (EL w (chacha20_doublerounds i
          (chacha20_init key (word_add counter (word 3)) nonce)))
                  (EL w (chacha20_doublerounds i
          (chacha20_init key (word_add counter (word 2)) nonce))):int64)
       (word_join (EL w (chacha20_doublerounds i
          (chacha20_init key (word_add counter (word 1)) nonce)))
                  (EL w (chacha20_doublerounds i
          (chacha20_init key (word_add counter (word 0))
            nonce))):int64):int128)`;;

(* ------------------------------------------------------------------------- *)
(* Correctness proof.                                                        *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_8LANES_CONV n =
  let pat = mk_comb(`chacha20_8lanes k counter nonce`,n) in
  let th = GEN `w:num` (SPECL [`w:num`; n; `k:int32 list`; `counter:int32`;
                                `nonce:int32 list`] chacha20_8lanes) in
  fun tm -> if is_comb tm && rator tm = pat then REWR_CONV th tm
            else failwith "CHACHA20_8LANES_CONV";;

let CHACHA20_EXPAND_INPUT_TAC =
  SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_128
   (ASSUME `LENGTH(m:int32 list) = 128`)) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[CONS_11];;

let CHACHA20_FINALE_TAC =
  ENSURES_INIT_TAC "s0" THEN MEMORY_128_FROM_32_TAC "inp" 0 32 THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  CHACHA20_STEPS_TAC CHACHA20_8BLOCK_XOR_EXEC (1--148) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(GEN_REWRITE_RULE (TRY_CONV o REDEPTH_CONV)
   [el 0 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);
    el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);
    el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)]) THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
  ASM_REWRITE_TAC[WORD_XOR_SYM];;

let CHACHA20_8BLOCK_XOR_CORRECT = prove
 (`!out inp key ctr m k counter nonce pc stackpointer.
    ALL (nonoverlapping (stackpointer,0x2c0))
        [(word pc,0x8c3); (inp,512); (key,32); (ctr,16); (out,512)] /\
    nonoverlapping (word pc,0x8c3) (out,512) /\
    (out = inp \/ nonoverlapping (out,512) (inp,512))
    ==> ensures x86
         (\s. bytes_loaded s (word pc) (BUTLAST chacha20_8block_xor_tmc) /\
              read RIP s = word(pc + 0x7) /\
              read RSP s = stackpointer /\
              C_ARGUMENTS [out; inp; key; ctr] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce)
         (\s. read RIP s = word(pc + 0x8bb) /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8))
         (MAYCHANGE [RIP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                     ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
          MAYCHANGE [memory :> bytes(out,512);
                     memory :> bytes(stackpointer,0x2c0)])`,
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `inp:int64`; `key:int64`; `ctr:int64`; `m:int32 list`;
    `k:int32 list`; `counter:int32`; `nonce:int32 list`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; ALL; NONOVERLAPPING_CLAUSES; SOME_FLAGS;
              fst CHACHA20_8BLOCK_XOR_EXEC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** The list lengths follow from the memory reads ***)

  ASM_CASES_TAC
   `LENGTH(m:int32 list) = 128 /\ LENGTH(k:int32 list) = 8 /\
    LENGTH(nonce:int32 list) = 3`
  THENL
   [FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);
    ENSURES_INIT_TAC "s0" THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:int32 list->num`)) THEN
    CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN
    REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC] THEN

  (*** The double-round loop, with i double rounds done ***)

  ENSURES_WHILE_PUP_TAC `10` `pc + 0x1d4` `pc + 0x4c7`
  `\i s.
        (read RDI s = out /\ read RSI s = inp /\ read RSP s = stackpointer /\
         read RAX s = word(10 - i) /\
         read (memory :> bytes256 (word_add stackpointer (word 0x200))) s =
      word 0x0d0c0f0e09080b0a05040706010003020d0c0f0e09080b0a0504070601000302 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x220))) s =
      word 0x0e0d0c0f0a09080b06050407020100030e0d0c0f0a09080b0605040702010003 /\
         wordlist_from_memory(inp,128) s = (m:int32 list) /\
         read (memory :> bytes256 stackpointer) s =
         chacha20_8lanes k counter nonce 0 0 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x20))) s =
         chacha20_8lanes k counter nonce 0 1 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x40))) s =
         chacha20_8lanes k counter nonce 0 2 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x60))) s =
         chacha20_8lanes k counter nonce 0 3 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x80))) s =
         chacha20_8lanes k counter nonce 0 4 /\
         read (memory :> bytes256 (word_add stackpointer (word 0xa0))) s =
         chacha20_8lanes k counter nonce 0 5 /\
         read (memory :> bytes256 (word_add stackpointer (word 0xc0))) s =
         chacha20_8lanes k counter nonce 0 6 /\
         read (memory :> bytes256 (word_add stackpointer (word 0xe0))) s =
         chacha20_8lanes k counter nonce 0 7 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x100))) s =
         chacha20_8lanes k counter nonce 0 8 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x120))) s =
         chacha20_8lanes k counter nonce 0 9 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x140))) s =
         chacha20_8lanes k counter nonce 0 10 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x160))) s =
         chacha20_8lanes k counter nonce 0 11 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x180))) s =
         chacha20_8lanes k counter nonce 0 12 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x1a0))) s =
         chacha20_8lanes k counter nonce 0 13 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x1c0))) s =
         chacha20_8lanes k counter nonce 0 14 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x1e0))) s =
         chacha20_8lanes k counter nonce 0 15 /\
         read YMM0 s = chacha20_8lanes k counter nonce i 0 /\
         read YMM1 s = chacha20_8lanes k counter nonce i 1 /\
         read YMM2 s = chacha20_8lanes k counter nonce i 2 /\
         read YMM3 s = chacha20_8lanes k counter nonce i 3 /\
         read YMM4 s = chacha20_8lanes k counter nonce i 4 /\
         read YMM5 s = chacha20_8lanes k counter nonce i 5 /\
         read YMM6 s = chacha20_8lanes k counter nonce i 6 /\
         read YMM7 s = chacha20_8lanes k counter nonce i 7 /\
         read YMM8 s = chacha20_8lanes k counter nonce i 8 /\
         read YMM9 s = chacha20_8lanes k counter nonce i 9 /\
         read YMM11 s =
      word 0x0d0c0f0e09080b0a05040706010003020d0c0f0e09080b0a0504070601000302 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x280))) s =
         chacha20_8lanes k counter nonce i 10 /\
         read (memory :> bytes256 (word_add stackpointer (word 0x2a0))) s =
         chacha20_8lanes k counter nonce i 11 /\
         read YMM12 s = chacha20_8lanes k counter nonce i 12 /\
         read YMM13 s = chacha20_8lanes k counter nonce i 13 /\
         read YMM14 s = chacha20_8lanes k counter nonce i 14 /\
         read YMM15 s = chacha20_8lanes k counter nonce i 15) /\
        (read ZF s <=> i = 10)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Setting up the initial state ***)

    REWRITE_TAC[chacha20_8lanes; chacha20_doublerounds] THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_8
     (ASSUME `LENGTH(k:int32 list) = 8`)) THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_3
     (ASSUME `LENGTH(nonce:int32 list) = 3`)) THEN
    REWRITE_TAC[chacha20_init; chacha20_constants; APPEND] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    CHACHA20_EXPAND_INPUT_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    CHACHA20_STEPS_TAC CHACHA20_8BLOCK_XOR_EXEC (1--63) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
    CONV_TAC NUM_REDUCE_CONV;

    (*** One double round on all eight blocks; only the lanes at i and   ***)
    (*** i + 1 are expanded, the saved initial state stays folded.       ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM ADD1] THEN
    CONV_TAC(ONCE_DEPTH_CONV(CHACHA20_8LANES_CONV `i:num` ORELSEC
                             CHACHA20_8LANES_CONV `SUC i`)) THEN
    REWRITE_TAC[CONJUNCT2 chacha20_doublerounds] THEN
    MAP_EVERY (fun b ->
      ABBREV_TAC(subst [mk_var("y"^string_of_int b,`:int32 list`),
                        `y:int32 list`;
                        mk_small_numeral b,`b:num`]
       `y = chacha20_doublerounds i
              (chacha20_init k (word_add counter (word b)) nonce)`))
     (0--7) THEN
    REWRITE_TAC[CHACHA20_DOUBLEROUND_EXPLICIT] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    CHACHA20_EXPAND_INPUT_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    CHACHA20_STEPS_TAC CHACHA20_8BLOCK_XOR_EXEC (1--145) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i < 10` THEN SPEC_TAC(`i:num`,`i:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
    REWRITE_TAC[ARITH_EQ];

    (*** The loop-back branch ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    CHACHA20_EXPAND_INPUT_TAC THEN
    X86_SIM_TAC CHACHA20_8BLOCK_XOR_EXEC [1];

    (*** Adding the input state, transposing and XORing with the input ***)

    REWRITE_TAC[chacha20_8lanes; CHACHA20_KEYSTREAM_8; chacha20_block] THEN
    REWRITE_TAC[CONJUNCT1 chacha20_doublerounds] THEN
    MAP_EVERY (fun b ->
      ABBREV_TAC(subst [mk_var("z"^string_of_int b,`:int32 list`),
                        `z:int32 list`;
                        mk_small_numeral b,`b:num`]
       `z = chacha20_doublerounds 10
              (chacha20_init k (word_add counter (word b)) nonce)`))
     (0--7) THEN
    SUBGOAL_THEN
     `LENGTH(z0:int32 list) = 16 /\ LENGTH(z1:int32 list) = 16 /\
      LENGTH(z2:int32 list) = 16 /\ LENGTH(z3:int32 list) = 16 /\
      LENGTH(z4:int32 list) = 16 /\ LENGTH(z5:int32 list) = 16 /\
      LENGTH(z6:int32 list) = 16 /\ LENGTH(z7:int32 list) = 16`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC (map (fun b -> "z"^string_of_int b) (0--7)) THEN
      ASM_SIMP_TAC[LENGTH_CHACHA20_DOUBLEROUNDS; LENGTH_CHACHA20_INIT];
      ALL_TAC] THEN
    MAP_EVERY (fun b ->
      SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_16
       (ASSUME(subst [mk_var("z"^string_of_int b,`:int32 list`),
                      `z:int32 list`]
                `LENGTH(z:int32 list) = 16`))))
     (0--7) THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_8
     (ASSUME `LENGTH(k:int32 list) = 8`)) THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_3
     (ASSUME `LENGTH(nonce:int32 list) = 3`)) THEN
    REWRITE_TAC[chacha20_init; chacha20_constants; APPEND; MAP2] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_128
     (ASSUME `LENGTH(m:int32 list) = 128`)) THEN
    REWRITE_TAC[MAP2] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    REWRITE_TAC[CONS_11] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o
                  check (is_disj o concl)) THEN
    CHACHA20_FINALE_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, with the stack frame and return.           *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_TWEAK_CONV =
  REWRITE_CONV[WORDLIST_FROM_MEMORY] THENC
  ONCE_DEPTH_CONV DIMINDEX_CONV THENC ONCE_DEPTH_CONV NUM_MULT_CONV;;

let CHACHA20_8BLOCK_XOR_NOIBT_SUBROUTINE_CORRECT = prove
 (`!out inp key ctr m k counter nonce pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 0x2c0),0x2c0))
        [(word pc,LENGTH chacha20_8block_xor_tmc);
         (inp,512); (key,32); (ctr,16)] /\
    ALL (nonoverlapping (out,512))
        [(word pc,LENGTH chacha20_8block_xor_tmc);
         (word_sub stackpointer (word 0x2c0),0x2c8)] /\
    (out = inp \/ nonoverlapping (out,512) (inp,512))
    ==> ensures x86
         (\s. bytes_loaded s (word pc) chacha20_8block_xor_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [out; inp; key; ctr] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,512);
                     memory :> bytes(word_sub stackpointer (word 0x2c0),
                                     0x2c0)])`,
  CONV_TAC CHACHA20_TWEAK_CONV THEN
  X86_PROMOTE_RETURN_STACK_TAC chacha20_8block_xor_tmc
    (CONV_RULE CHACHA20_TWEAK_CONV CHACHA20_8BLOCK_XOR_CORRECT) `[]` 0x2c0);;

let CHACHA20_8BLOCK_XOR_SUBROUTINE_CORRECT = prove
 (`!out inp key ctr m k counter nonce pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 0x2c0),0x2c0))
        [(word pc,LENGTH chacha20_8block_xor_mc);
         (inp,512); (key,32); (ctr,16)] /\
    ALL (nonoverlapping (out,512))
        [(word pc,LENGTH chacha20_8block_xor_mc);
         (word_sub stackpointer (word 0x2c0),0x2c8)] /\
    (out = inp \/ nonoverlapping (out,512) (inp,512))
    ==> ensures x86
         (\s. bytes_loaded s (word pc) chacha20_8block_xor_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [out; inp; key; ctr] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,512);
                     memory :> bytes(word_sub stackpointer (word 0x2c0),
                                     0x2c0)])`,
  CONV_TAC CHACHA20_TWEAK_CONV THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
   (CONV_RULE CHACHA20_TWEAK_CONV
     CHACHA20_8BLOCK_XOR_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Correctness of the Windows ABI version, which also saves xmm6-xmm15.      *)
(* ------------------------------------------------------------------------- *)

let chacha20_8block_xor_windows_mc = define_from_elf
  "chacha20_8block_xor_windows_mc" "x86/chacha/chacha20_8block_xor.obj";;

let chacha20_8block_xor_windows_tmc = define_trimmed
  "chacha20_8block_xor_windows_tmc" chacha20_8block_xor_windows_mc;;

let CHACHA20_8BLOCK_XOR_WINDOWS_EXEC =
  X86_MK_EXEC_RULE chacha20_8block_xor_windows_tmc;;

let CHACHA20_8BLOCK_XOR_NOIBT_WINDOWS_SUBROUTINE_CORRECT = prove
 (`!out inp key ctr m k counter nonce pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 0x370),0x370))
        [(word pc,LENGTH chacha20_8block_xor_windows_tmc);
         (inp,512); (key,32); (ctr,16)] /\
    ALL (nonoverlapping (out,512))
        [(word pc,LENGTH chacha20_8block_xor_windows_tmc);
         (word_sub stackpointer (word 0x370),0x378)] /\
    (out = inp \/ nonoverlapping (out,512) (inp,512))
    ==> ensures x86
         (\s. bytes_loaded s (word pc) chacha20_8block_xor_windows_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [out; inp; key; ctr] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,512);
                     memory :> bytes(word_sub stackpointer (word 0x370),
                                     0x370)])`,
  REPLICATE_TAC 9 GEN_TAC THEN
  WORD_FORALL_OFFSET_TAC 0x370 THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[fst CHACHA20_8BLOCK_XOR_WINDOWS_EXEC] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[WINDOWS_C_ARGUMENTS] THEN
  REWRITE_TAC[WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN

  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "init_xmm6" `ZMM6 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm7" `ZMM7 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm8" `ZMM8 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm9" `ZMM9 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm10" `ZMM10 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm11" `ZMM11 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm12" `ZMM12 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm13" `ZMM13 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm14" `ZMM14 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm15" `ZMM15 :> bottomhalf :> bottomhalf` THEN

  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM
    [YMM6;YMM7;YMM8;YMM9;YMM10;YMM11;YMM12;YMM13;YMM14;YMM15]) THEN

  GHOST_INTRO_TAC `init_ymm6:int256` `read YMM6` THEN
  GHOST_INTRO_TAC `init_ymm7:int256` `read YMM7` THEN
  GHOST_INTRO_TAC `init_ymm8:int256` `read YMM8` THEN
  GHOST_INTRO_TAC `init_ymm9:int256` `read YMM9` THEN
  GHOST_INTRO_TAC `init_ymm10:int256` `read YMM10` THEN
  GHOST_INTRO_TAC `init_ymm11:int256` `read YMM11` THEN
  GHOST_INTRO_TAC `init_ymm12:int256` `read YMM12` THEN
  GHOST_INTRO_TAC `init_ymm13:int256` `read YMM13` THEN
  GHOST_INTRO_TAC `init_ymm14:int256` `read YMM14` THEN
  GHOST_INTRO_TAC `init_ymm15:int256` `read YMM15` THEN

  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN

  CONV_TAC CHACHA20_TWEAK_CONV THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC CHACHA20_8BLOCK_XOR_WINDOWS_EXEC (1--18) THEN

  MP_TAC(SPECL
   [`out:int64`; `inp:int64`; `key:int64`; `ctr:int64`; `m:int32 list`;
    `k:int32 list`; `counter:int32`; `nonce:int32 list`; `pc + 98`;
    `stackpointer:int64`]
   CHACHA20_8BLOCK_XOR_CORRECT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  CONV_TAC CHACHA20_TWEAK_CONV THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN

  X86_BIGSTEP_TAC CHACHA20_8BLOCK_XOR_WINDOWS_EXEC "s19" THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
     (BYTES_LOADED_SUBPROGRAM_RULE chacha20_8block_xor_windows_tmc
     (REWRITE_RULE[BUTLAST_CLAUSES]
      (AP_TERM `BUTLAST:byte list->byte list` chacha20_8block_xor_tmc))
     98));
    AP_TERM_TAC THEN ARITH_TAC;
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV))] THEN

  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s19`;
    `ymm7_epilog = read YMM7 s19`;
    `ymm8_epilog = read YMM8 s19`;
    `ymm9_epilog = read YMM9 s19`;
    `ymm10_epilog = read YMM10 s19`;
    `ymm11_epilog = read YMM11 s19`;
    `ymm12_epilog = read YMM12 s19`;
    `ymm13_epilog = read YMM13 s19`;
    `ymm14_epilog = read YMM14 s19`;
    `ymm15_epilog = read YMM15 s19`] THEN

  X86_STEPS_TAC CHACHA20_8BLOCK_XOR_WINDOWS_EXEC (20--34) THEN

  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let CHACHA20_8BLOCK_XOR_WINDOWS_SUBROUTINE_CORRECT = prove
 (`!out inp key ctr m k counter nonce pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 0x370),0x370))
        [(word pc,LENGTH chacha20_8block_xor_windows_mc);
         (inp,512); (key,32); (ctr,16)] /\
    ALL (nonoverlapping (out,512))
        [(word pc,LENGTH chacha20_8block_xor_windows_mc);
         (word_sub stackpointer (word 0x370),0x378)] /\
    (out = inp \/ nonoverlapping (out,512) (inp,512))
    ==> ensures x86
         (\s. bytes_loaded s (word pc) chacha20_8block_xor_windows_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [out; inp; key; ctr] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,512);
                     memory :> bytes(word_sub stackpointer (word 0x370),
                                     0x370)])`,
  CONV_TAC CHACHA20_TWEAK_CONV THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
   (CONV_RULE CHACHA20_TWEAK_CONV
     CHACHA20_8BLOCK_XOR_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "chacha20_8block_xor" subroutine_signatures)
    CHACHA20_8BLOCK_XOR_CORRECT
    CHACHA20_8BLOCK_XOR_EXEC;;

let CHACHA20_8BLOCK_XOR_SAFE = time prove
 (`exists f_events.
       forall e out inp key ctr pc stackpointer.
           ALL (nonoverlapping (stackpointer,0x2c0))
               [(word pc,0x8c3); (inp,512); (key,32); (ctr,16); (out,512)] /\
           nonoverlapping (word pc,0x8c3) (out,512) /\
           (out = inp \/ nonoverlapping (out,512) (inp,512))
           ==> ensures x86
               (\s. bytes_loaded s (word pc)
                      (BUTLAST chacha20_8block_xor_tmc) /\
                    read RIP s = word (pc + 0x7) /\
                    read RSP s = stackpointer /\
                    C_ARGUMENTS [out; inp; key; ctr] s /\
                    read events s = e)
               (\s. read RIP s = word (pc + 0x8bb) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events inp key ctr out pc stackpointer /\
                         memaccess_inbounds e2
                          [inp,512; key,32; ctr,16; out,512;
                           stackpointer,0x2c0]
                          [out,512; stackpointer,0x2c0]))
               (MAYCHANGE [RIP; RAX] ,, MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                           ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14;
                           ZMM15] ,,
                MAYCHANGE [memory :> bytes(out,512);
                           memory :> bytes(stackpointer,0x2c0)])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars CHACHA20_8BLOCK_XOR_EXEC);;

let CHACHA20_8BLOCK_XOR_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e out inp key ctr pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 0x2c0),0x2c0))
               [(word pc,LENGTH chacha20_8block_xor_tmc);
                (inp,512); (key,32); (ctr,16)] /\
           ALL (nonoverlapping (out,512))
               [(word pc,LENGTH chacha20_8block_xor_tmc);
                (word_sub stackpointer (word 0x2c0),0x2c8)] /\
           (out = inp \/ nonoverlapping (out,512) (inp,512))
           ==> ensures x86
               (\s. bytes_loaded s (word pc) chacha20_8block_xor_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [out; inp; key; ctr] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events inp key ctr out pc
                                (word_sub stackpointer (word 0x2c0))
                                  returnaddress /\
                         memaccess_inbounds e2
                          [inp,512; key,32; ctr,16; out,512;
                           word_sub stackpointer (word 0x2c0),0x2c8]
                          [out,512; word_sub stackpointer (word 0x2c0),0x2c0]))
               (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(out,512);
                           memory :> bytes(word_sub stackpointer (word 0x2c0),
                                           0x2c0)])`,
  (*** As X86_PROMOTE_RETURN_STACK_TAC, except that the frame setup emits ***)
  (*** no memory events, so the spilled event list is empty.             ***)
  let coreth = X86_CORE_PROMOTE CHACHA20_8BLOCK_XOR_SAFE
  and execth = X86_MK_EXEC_RULE chacha20_8block_xor_tmc in
  ASSUME_CALLEE_SAFETY_TAC coreth "" THEN META_EXISTS_TAC THEN
  check_forallvars_tac THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(ONCE_REWRITE_RULE[append_lemma] th)) THEN
  REPEAT(CONV_TAC(LAND_CONV(ONCE_REWRITE_CONV[swap_forall])) THEN
         MATCH_MP_TAC mono3lemma THEN GEN_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_REWRITE_CONV[swap_forall])) THEN
  REWRITE_TAC[fst execth; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th -> WORD_FORALL_OFFSET_TAC 0x2c0 THEN MP_TAC th) THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALL; C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(fun th ->
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM LEFT_EXISTS_IMP_THM] THEN META_EXISTS_TAC THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC execth [1] THEN MP_TAC th) THEN
  X86_BIGSTEP_TAC execth "s2" THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM(CONJUNCT1 APPEND)] THEN
    BINOP_TAC THENL [UNIFY_REFL_TAC; REFL_TAC];
    ALL_TAC] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  X86_STEPS_TAC execth (3--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let CHACHA20_8BLOCK_XOR_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e out inp key ctr pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 0x2c0),0x2c0))
               [(word pc,LENGTH chacha20_8block_xor_mc);
                (inp,512); (key,32); (ctr,16)] /\
           ALL (nonoverlapping (out,512))
               [(word pc,LENGTH chacha20_8block_xor_mc);
                (word_sub stackpointer (word 0x2c0),0x2c8)] /\
           (out = inp \/ nonoverlapping (out,512) (inp,512))
           ==> ensures x86
               (\s. bytes_loaded s (word pc) chacha20_8block_xor_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [out; inp; key; ctr] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events inp key ctr out pc
                                (word_sub stackpointer (word 0x2c0))
                                  returnaddress /\
                         memaccess_inbounds e2
                          [inp,512; key,32; ctr,16; out,512;
                           word_sub stackpointer (word 0x2c0),0x2c8]
                          [out,512; word_sub stackpointer (word 0x2c0),0x2c0]))
               (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(out,512);
                           memory :> bytes(word_sub stackpointer (word 0x2c0),
                                           0x2c0)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE CHACHA20_8BLOCK_XOR_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of the Windows ABI version.         *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_8BLOCK_XOR_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e out inp key ctr pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 0x370),0x370))
               [(word pc,LENGTH chacha20_8block_xor_windows_tmc);
                (inp,512); (key,32); (ctr,16)] /\
           ALL (nonoverlapping (out,512))
               [(word pc,LENGTH chacha20_8block_xor_windows_tmc);
                (word_sub stackpointer (word 0x370),0x378)] /\
           (out = inp \/ nonoverlapping (out,512) (inp,512))
           ==> ensures x86
               (\s. bytes_loaded s (word pc) chacha20_8block_xor_windows_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [out; inp; key; ctr] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events inp key ctr out pc
                                (word_sub stackpointer (word 0x370))
                                  returnaddress /\
                         memaccess_inbounds e2
                          [inp,512; key,32; ctr,16; out,512;
                           word_sub stackpointer (word 0x370),0x378]
                          [out,512; word_sub stackpointer (word 0x370),0x370]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(out,512);
                           memory :> bytes(word_sub stackpointer (word 0x370),
                                           0x370)])`,
  ASSUME_CALLEE_SAFETY_TAC CHACHA20_8BLOCK_XOR_SAFE "H_subth" THEN
  META_EXISTS_TAC THEN
  REPLICATE_TAC 6 GEN_TAC THEN
  WORD_FORALL_OFFSET_TAC 0x370 THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[fst CHACHA20_8BLOCK_XOR_WINDOWS_EXEC] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[WINDOWS_C_ARGUMENTS] THEN
  REWRITE_TAC[WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN

  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "init_xmm6" `ZMM6 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm7" `ZMM7 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm8" `ZMM8 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm9" `ZMM9 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm10" `ZMM10 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm11" `ZMM11 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm12" `ZMM12 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm13" `ZMM13 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm14" `ZMM14 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm15" `ZMM15 :> bottomhalf :> bottomhalf` THEN

  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM
    [YMM6;YMM7;YMM8;YMM9;YMM10;YMM11;YMM12;YMM13;YMM14;YMM15]) THEN

  GHOST_INTRO_TAC `init_ymm6:int256` `read YMM6` THEN
  GHOST_INTRO_TAC `init_ymm7:int256` `read YMM7` THEN
  GHOST_INTRO_TAC `init_ymm8:int256` `read YMM8` THEN
  GHOST_INTRO_TAC `init_ymm9:int256` `read YMM9` THEN
  GHOST_INTRO_TAC `init_ymm10:int256` `read YMM10` THEN
  GHOST_INTRO_TAC `init_ymm11:int256` `read YMM11` THEN
  GHOST_INTRO_TAC `init_ymm12:int256` `read YMM12` THEN
  GHOST_INTRO_TAC `init_ymm13:int256` `read YMM13` THEN
  GHOST_INTRO_TAC `init_ymm14:int256` `read YMM14` THEN
  GHOST_INTRO_TAC `init_ymm15:int256` `read YMM15` THEN

  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN

  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC CHACHA20_8BLOCK_XOR_WINDOWS_EXEC (1--18) THEN

  W(fun (asl,w) ->
    let current_events = filter_map (fun (_,ath) -> let t = concl ath in
      if is_eq t && is_read_events (lhs t) then Some (rhs t)
      else None) asl in
    if length current_events <> 1
    then failwith "More than 'read events .. = ..?'"
    else
      REMOVE_THEN "H_subth"
        (MP_TAC o SPECL [hd current_events; `out:int64`; `inp:int64`;
                         `key:int64`; `ctr:int64`; `pc + 98`;
                         `stackpointer:int64`])) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN

  X86_BIGSTEP_TAC CHACHA20_8BLOCK_XOR_WINDOWS_EXEC "s19" THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
     (BYTES_LOADED_SUBPROGRAM_RULE chacha20_8block_xor_windows_tmc
     (REWRITE_RULE[BUTLAST_CLAUSES]
      (AP_TERM `BUTLAST:byte list->byte list` chacha20_8block_xor_tmc))
     98));
    AP_TERM_TAC THEN ARITH_TAC;
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV))] THEN

  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s19`;
    `ymm7_epilog = read YMM7 s19`;
    `ymm8_epilog = read YMM8 s19`;
    `ymm9_epilog = read YMM9 s19`;
    `ymm10_epilog = read YMM10 s19`;
    `ymm11_epilog = read YMM11 s19`;
    `ymm12_epilog = read YMM12 s19`;
    `ymm13_epilog = read YMM13 s19`;
    `ymm14_epilog = read YMM14 s19`;
    `ymm15_epilog = read YMM15 s19`] THEN

  X86_STEPS_TAC CHACHA20_8BLOCK_XOR_WINDOWS_EXEC (20--34) THEN

  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [DISCHARGE_SAFETY_PROPERTY_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let CHACHA20_8BLOCK_XOR_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e out inp key ctr pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 0x370),0x370))
               [(word pc,LENGTH chacha20_8block_xor_windows_mc);
                (inp,512); (key,32); (ctr,16)] /\
           ALL (nonoverlapping (out,512))
               [(word pc,LENGTH chacha20_8block_xor_windows_mc);
                (word_sub stackpointer (word 0x370),0x378)] /\
           (out = inp \/ nonoverlapping (out,512) (inp,512))
           ==> ensures x86
               (\s. bytes_loaded s (word pc) chacha20_8block_xor_windows_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [out; inp; key; ctr] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events inp key ctr out pc
                                (word_sub stackpointer (word 0x370))
                                  returnaddress /\
                         memaccess_inbounds e2
                          [inp,512; key,32; ctr,16; out,512;
                           word_sub stackpointer (word 0x370),0x378]
                          [out,512; word_sub stackpointer (word 0x370),0x370]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(out,512);
                           memory :> bytes(word_sub stackpointer (word 0x370),
                                           0x370)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    CHACHA20_8BLOCK_XOR_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
