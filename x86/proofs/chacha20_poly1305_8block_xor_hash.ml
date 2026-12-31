(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* ChaCha20 on eight blocks stitched with Poly1305 over 32 blocks.           *)
(* ========================================================================= *)

needs "x86/proofs/chacha20_8block_xor.ml";;
needs "x86/proofs/poly1305_blocks.ml";;

(**** print_literal_from_elf "x86/chacha/chacha20_poly1305_8block_xor_hash.o";;
 ****)

let chacha20_poly1305_8block_xor_hash_mc = define_assert_from_elf
  "chacha20_poly1305_8block_xor_hash_mc"
  "x86/chacha/chacha20_poly1305_8block_xor_hash.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0xc8; 0x02; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 712)) *)
  0x4c; 0x89; 0x84; 0x24; 0xc0; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,704))) (% r8) *)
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
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x89; 0xc9;        (* MOV (% rcx) (% r9) *)
  0x4c; 0x8b; 0x00;        (* MOV (% r8) (Memop Quadword (%% (rax,0))) *)
  0x4c; 0x8b; 0x48; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rax,8))) *)
  0x4c; 0x8b; 0x50; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rax,16))) *)
  0x4c; 0x8b; 0x58; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rax,24))) *)
  0x4c; 0x8b; 0x60; 0x20;  (* MOV (% r12) (Memop Quadword (%% (rax,32))) *)
  0x4d; 0x89; 0xe5;        (* MOV (% r13) (% r12) *)
  0x49; 0xc1; 0xed; 0x02;  (* SHR (% r13) (Imm8 (word 2)) *)
  0x4d; 0x01; 0xe5;        (* ADD (% r13) (% r12) *)
  0x4c; 0x03; 0x01;        (* ADD (% r8) (Memop Quadword (%% (rcx,0))) *)
  0x4c; 0x13; 0x49; 0x08;  (* ADC (% r9) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x83; 0xd2; 0x01;  (* ADC (% r10) (Imm8 (word 1)) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc6;        (* MOV (% r14) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd0;        (* MOV (% rax) (% r10) *)
  0x49; 0x0f; 0xaf; 0xc5;  (* IMUL (% rax) (% r13) *)
  0x4d; 0x0f; 0xaf; 0xd3;  (* IMUL (% r10) (% r11) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x49; 0x89; 0xe9;        (* MOV (% r9) (% rbp) *)
  0x4d; 0x01; 0xf1;        (* ADD (% r9) (% r14) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xda;        (* MOV (% r10) (% rbx) *)
  0x49; 0x83; 0xe2; 0x03;  (* AND (% r10) (Imm8 (word 3)) *)
  0x48; 0xc1; 0xeb; 0x02;  (* SHR (% rbx) (Imm8 (word 2)) *)
  0x48; 0x8d; 0x04; 0x9b;  (* LEA (% rax) (%%% (rbx,2,rbx)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x83; 0xc1; 0x10;  (* ADD (% rcx) (Imm8 (word 16)) *)
  0x4c; 0x03; 0x01;        (* ADD (% r8) (Memop Quadword (%% (rcx,0))) *)
  0x4c; 0x13; 0x49; 0x08;  (* ADC (% r9) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x83; 0xd2; 0x01;  (* ADC (% r10) (Imm8 (word 1)) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc6;        (* MOV (% r14) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd0;        (* MOV (% rax) (% r10) *)
  0x49; 0x0f; 0xaf; 0xc5;  (* IMUL (% rax) (% r13) *)
  0x4d; 0x0f; 0xaf; 0xd3;  (* IMUL (% r10) (% r11) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x49; 0x89; 0xe9;        (* MOV (% r9) (% rbp) *)
  0x4d; 0x01; 0xf1;        (* ADD (% r9) (% r14) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xda;        (* MOV (% r10) (% rbx) *)
  0x49; 0x83; 0xe2; 0x03;  (* AND (% r10) (Imm8 (word 3)) *)
  0x48; 0xc1; 0xeb; 0x02;  (* SHR (% rbx) (Imm8 (word 2)) *)
  0x48; 0x8d; 0x04; 0x9b;  (* LEA (% rax) (%%% (rbx,2,rbx)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x83; 0xc1; 0x10;  (* ADD (% rcx) (Imm8 (word 16)) *)
  0x41; 0xbf; 0x0a; 0x00; 0x00; 0x00;
                           (* MOV (% r15d) (Imm32 (word 10)) *)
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
  0x4c; 0x03; 0x01;        (* ADD (% r8) (Memop Quadword (%% (rcx,0))) *)
  0x4c; 0x13; 0x49; 0x08;  (* ADC (% r9) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x83; 0xd2; 0x01;  (* ADC (% r10) (Imm8 (word 1)) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc6;        (* MOV (% r14) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd0;        (* MOV (% rax) (% r10) *)
  0x49; 0x0f; 0xaf; 0xc5;  (* IMUL (% rax) (% r13) *)
  0x4d; 0x0f; 0xaf; 0xd3;  (* IMUL (% r10) (% r11) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x49; 0x89; 0xe9;        (* MOV (% r9) (% rbp) *)
  0x4d; 0x01; 0xf1;        (* ADD (% r9) (% r14) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xda;        (* MOV (% r10) (% rbx) *)
  0x49; 0x83; 0xe2; 0x03;  (* AND (% r10) (Imm8 (word 3)) *)
  0x48; 0xc1; 0xeb; 0x02;  (* SHR (% rbx) (Imm8 (word 2)) *)
  0x48; 0x8d; 0x04; 0x9b;  (* LEA (% rax) (%%% (rbx,2,rbx)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x83; 0xc1; 0x10;  (* ADD (% rcx) (Imm8 (word 16)) *)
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
  0x4c; 0x03; 0x01;        (* ADD (% r8) (Memop Quadword (%% (rcx,0))) *)
  0x4c; 0x13; 0x49; 0x08;  (* ADC (% r9) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x83; 0xd2; 0x01;  (* ADC (% r10) (Imm8 (word 1)) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc6;        (* MOV (% r14) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd0;        (* MOV (% rax) (% r10) *)
  0x49; 0x0f; 0xaf; 0xc5;  (* IMUL (% rax) (% r13) *)
  0x4d; 0x0f; 0xaf; 0xd3;  (* IMUL (% r10) (% r11) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x49; 0x89; 0xe9;        (* MOV (% r9) (% rbp) *)
  0x4d; 0x01; 0xf1;        (* ADD (% r9) (% r14) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xda;        (* MOV (% r10) (% rbx) *)
  0x49; 0x83; 0xe2; 0x03;  (* AND (% r10) (Imm8 (word 3)) *)
  0x48; 0xc1; 0xeb; 0x02;  (* SHR (% rbx) (Imm8 (word 2)) *)
  0x48; 0x8d; 0x04; 0x9b;  (* LEA (% rax) (%%% (rbx,2,rbx)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x83; 0xc1; 0x10;  (* ADD (% rcx) (Imm8 (word 16)) *)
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
  0x4c; 0x03; 0x01;        (* ADD (% r8) (Memop Quadword (%% (rcx,0))) *)
  0x4c; 0x13; 0x49; 0x08;  (* ADC (% r9) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x83; 0xd2; 0x01;  (* ADC (% r10) (Imm8 (word 1)) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc6;        (* MOV (% r14) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x89; 0xd5;        (* MOV (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x49; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% r9) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x4c; 0x89; 0xd0;        (* MOV (% rax) (% r10) *)
  0x49; 0x0f; 0xaf; 0xc5;  (* IMUL (% rax) (% r13) *)
  0x4d; 0x0f; 0xaf; 0xd3;  (* IMUL (% r10) (% r11) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x49; 0x89; 0xe9;        (* MOV (% r9) (% rbp) *)
  0x4d; 0x01; 0xf1;        (* ADD (% r9) (% r14) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x49; 0x89; 0xda;        (* MOV (% r10) (% rbx) *)
  0x49; 0x83; 0xe2; 0x03;  (* AND (% r10) (Imm8 (word 3)) *)
  0x48; 0xc1; 0xeb; 0x02;  (* SHR (% rbx) (Imm8 (word 2)) *)
  0x48; 0x8d; 0x04; 0x9b;  (* LEA (% rax) (%%% (rbx,2,rbx)) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x83; 0xc1; 0x10;  (* ADD (% rcx) (Imm8 (word 16)) *)
  0x41; 0x83; 0xef; 0x01;  (* SUB (% r15d) (Imm8 (word 1)) *)
  0x0f; 0x85; 0xaa; 0xfb; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294966186)) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x02; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,704))) *)
  0x4c; 0x89; 0x00;        (* MOV (Memop Quadword (%% (rax,0))) (% r8) *)
  0x4c; 0x89; 0x48; 0x08;  (* MOV (Memop Quadword (%% (rax,8))) (% r9) *)
  0x4c; 0x89; 0x50; 0x10;  (* MOV (Memop Quadword (%% (rax,16))) (% r10) *)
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
  0x48; 0x81; 0xc4; 0xc8; 0x02; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 712)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
];;

let chacha20_poly1305_8block_xor_hash_tmc = define_trimmed
  "chacha20_poly1305_8block_xor_hash_tmc"
  chacha20_poly1305_8block_xor_hash_mc;;

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC =
  X86_MK_CORE_EXEC_RULE chacha20_poly1305_8block_xor_hash_tmc;;

(* ------------------------------------------------------------------------- *)
(* Poly1305 block lemmas and the simulation of one 35-instruction block.     *)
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

(* ARITH_TAC using only the assumptions about numbers, words and bits    *)

let POLY1305_ARITH_TAC =
  let ok ty = mem ty [`:num`; `:int64`; `:int128`; `:bool`] in
  W(fun (asl,w) ->
    MAP_EVERY (fun (_,th) ->
      if forall (ok o type_of) (frees(concl th)) && not(is_eq(concl th) &&
         type_of(lhs(concl th)) = `:real`)
      then MP_TAC th else ALL_TAC) asl) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;;

let POLY1305_X86_BLOCK_ACCS =
  [1;2;3;5;9;13;14;15;17;18;19;23;24;26;27;32;33;34];;

(* Simulate the 35 instructions of a Poly1305 block from step b, where    *)
(* word_join mhi mlo = blk is the block read, and conclude                *)
(*   val o2 < 8 /\                                                        *)
(*   ((g + val blk + 2^128) * r) MOD p =                                  *)
(*   (val o0 + 2^64 * val o1 + 2^128 * val o2) MOD p                      *)
(* with g the accumulator in R8-R10 before the block and o0-o2 after it.  *)
(* Needs val g2 < 8, val r0 < 2^60, 4 * kr = val r1, kr < 2^58 and        *)
(* 5 * kr = val sr1 in the assumptions, the bounds as plain numerals and  *)
(* the equations that way round so the simulation does not use them.     *)

let POLY1305_X86_BLOCK_STEPS execth b blk mlo mhi =
  let n k = string_of_int(b - 1 + k) in
  let sm k = "(sum_s" ^ n k ^ ":int64)"
  and cr k = "(carry_s" ^ n k ^ ":bool)" in
  let pt s = parse_term s in
  let prev = mk_var("s" ^ string_of_int(b - 1),`:x86state`) in
  let regval r (asl,w) =
    rhs(concl(snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c &&
      lhs c = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                           [r; prev]))
     asl))) in
  fun (asl,w as gl) ->
  let i0 = regval `R8` gl and i1 = regval `R9` gl and i2 = regval `R10` gl in
  let ps t = "(" ^ string_of_term t ^ ")" in
  let g = "(val(" ^ ps i0 ^ ":int64) + 2 EXP 64 * val(" ^ ps i1 ^
          ":int64) + 2 EXP 128 * val(" ^ ps i2 ^ ":int64))" in
  let bl = "(" ^ ps blk ^ ":int128)" in
  let lo = "(" ^ ps mlo ^ ":int64)" and hi = "(" ^ ps mhi ^ ":int64)" in
  let rr = "(val(r0:int64) + 2 EXP 64 * val(r1:int64))" in
  let accs = map (fun k -> b - 1 + k) POLY1305_X86_BLOCK_ACCS in
  let e2 = sm 27 and c3 = cr 3 and c2 = cr 2 in
  let ssum = "(val" ^ sm 1 ^ " + 2 EXP 64 * val" ^ sm 2 ^
             " + 2 EXP 128 * val" ^ sm 3 ^ ")"
  and osum = "(val" ^ sm 32 ^ " + 2 EXP 64 * val" ^ sm 33 ^
             " + 2 EXP 128 * val" ^ sm 34 ^ ")"
  and kk = "(kr * (val" ^ sm 2 ^ " + 2 EXP 64 * val" ^ sm 3 ^ ") + val" ^
           e2 ^ " DIV 4)" in
  [X86_ACCSTEPS_TAC execth accs (b--(b+34));
   SUBGOAL_THEN (pt("~" ^ c3 ^ " /\\ val" ^ sm 3 ^ " <= 9"))
     STRIP_ASSUME_TAC THENL
    [FIRST_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
       free_in (pt c3) (lhs(concl th)))) THEN
     REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
     BOOL_CASES_TAC (pt c3) THEN BOOL_CASES_TAC (pt c2) THEN
     REWRITE_TAC[BITVAL_CLAUSES] THEN POLY1305_ARITH_TAC;
     ALL_TAC];
   SUBGOAL_THEN
    (pt("val(word_mul " ^ sm 3 ^ " sr1:int64) = val " ^ sm 3 ^
        " * val(sr1:int64) /\\ val(word_mul " ^ sm 3 ^ " r0:int64) = val " ^
        sm 3 ^ " * val(r0:int64)"))
    (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
    [REWRITE_TAC[VAL_WORD_MUL; DIMINDEX_64] THEN CONJ_TAC THEN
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
        "&(val(r0:int64)) <= &(2 EXP 60 - 1) /\\ &(val" ^ sm 3 ^ ") <= &9"))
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
        "val(word_add (word_ushr " ^ e2 ^ " 2) (word (4 * val (word_ushr " ^
        e2 ^ " 2))):int64) = 5 * val " ^ e2 ^ " DIV 4"))
   (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
    [CONJ_TAC THENL
      [REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 2 - 1`)] THEN
       REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN CONV_TAC NUM_REDUCE_CONV;
       REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_USHR; VAL_WORD; DIMINDEX_64] THEN
       CONV_TAC NUM_REDUCE_CONV THEN
       SUBGOAL_THEN
        (pt("(4 * val" ^ e2 ^ " DIV 4) MOD 18446744073709551616 = 4 * val " ^
            e2 ^ " DIV 4"))
       SUBST1_TAC THENL
        [MATCH_MP_TAC MOD_LT THEN POLY1305_ARITH_TAC; ALL_TAC] THEN
       MATCH_MP_TAC(MESON[MOD_LT] `x < n /\ y = x ==> y MOD n = x`) THEN
       POLY1305_ARITH_TAC];
     ALL_TAC];
   SUBGOAL_THEN (pt("val" ^ sm 34 ^ " < 8")) ASSUME_TAC THENL
    [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      pt("&(val" ^ sm 34 ^ ") = &(val " ^ e2 ^ " MOD 4) + &(bitval " ^
         cr 33 ^ ")"))) THEN
     REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
     MP_TAC(ISPEC (pt(cr 33)) BITVAL_BOUND) THEN POLY1305_ARITH_TAC;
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

let POLY1305_X86_BLOCK_TAC execth b blk mlo mhi gl =
  EVERY (POLY1305_X86_BLOCK_STEPS execth b blk mlo mhi gl) gl;;

(* ------------------------------------------------------------------------- *)
(* Reading the message blocks hashed in the stitched loop.                   *)
(* ------------------------------------------------------------------------- *)

(* Put the reads of message blocks js (numerals) in state s in the goal.   *)

let POLY1305_READ_BLOCKS_TAC s js =
  FIRST_ASSUM(fun th -> if is_forall(concl th) then
    let hmth = ASSUME(subst [s,`s:x86state`]
      `read (memory :> bytes (hm,512)) s = num_of_wordlist (ms:int128 list)`) in
    let f j = MP (SPECL [j; s] th)
      (CONJ hmth (EQT_ELIM(NUM_REDUCE_CONV
        (mk_binop `(<):num->num->bool` j `32`)))) in
    MAP_EVERY (MP_TAC o CONV_RULE(TRY_CONV NUM_REDUCE_CONV) o f) js
    else NO_TAC);;

let POLY1305_CLOSE_TAC =
  FIRST_ASSUM(fun th -> let th' = CONV_RULE(TRY_CONV NUM_REDUCE_CONV) th in
     ACCEPT_TAC th' ORELSE ACCEPT_TAC(SYM th'));;

let POLY1305_HM_ADD_LEMMA = prove
 (`!hm:int64 i d.
     word_add hm (word(16 * (3 * i + 2 + d))) =
     word_add (word_add hm (word(16 * (3 * i + 2)))) (word(16 * d))`,
  REWRITE_TAC[LEFT_ADD_DISTRIB; GSYM ADD_ASSOC; WORD_ADD; WORD_ADD_ASSOC]);;

(* In iteration i of the loop, read block jt = 3 * i + 2 + d at mp + 16d,  *)
(* where mp abbreviates hm + 16 * (3 * i + 2), and abbreviate the block  *)
(* and its two halves. The read is done just before the block is hashed  *)
(* since facts about mp do not survive the stack stores in between.      *)

let POLY1305_READ_BLOCKS_I_TAC s js =
  FIRST_ASSUM(fun th -> if is_forall(concl th) then
    let hmth = ASSUME(subst [s,`s:x86state`]
      `read (memory :> bytes (hm,512)) s = num_of_wordlist (ms:int128 list)`) in
    let f j = MP (SPECL [j; s] th)
      (CONJ hmth (UNDISCH(ARITH_RULE(mk_imp(`i < 10`,
         mk_binop `(<):num->num->bool` j `32`))))) in
    MAP_EVERY (MP_TAC o f) js
    else NO_TAC);;

let POLY1305_BLOCK_READ_TAC s jt blk mlo mhi =
  POLY1305_READ_BLOCKS_I_TAC s [jt] THEN
  REWRITE_TAC[POLY1305_HM_ADD_LEMMA] THEN
  REWRITE_TAC[ASSUME `word_add (hm:int64) (word(16 * (3 * i + 2))) = mp`] THEN
  CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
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

let POLY1305_STORE_BOUND_TAC =
  MP_TAC(ISPEC `g0:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `g1:int64` VAL_BOUND_64) THEN
  UNDISCH_TAC `val(g2:int64) < 8` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* Correctness of the core.                                                  *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_CORRECT = time prove
 (`!out inp key ctr st hm m k counter nonce h r ms pc stackpointer.
    ALL (nonoverlapping (stackpointer,0x2c8))
        [(word pc,0xb5a); (inp,512); (key,32); (ctr,16); (out,512);
         (st,40); (hm,512)] /\
    ALL (nonoverlapping (st,24)) [(word pc,0xb5a); (inp,512); (out,512)] /\
    nonoverlapping (word pc,0xb5a) (out,512) /\
    (out = inp \/ nonoverlapping (out,512) (inp,512)) /\
    h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
    LENGTH ms = 32
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (BUTLAST chacha20_poly1305_8block_xor_hash_tmc) /\
              read RIP s = word(pc + 0x11) /\
              read RSP s = stackpointer /\
              C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce /\
              bignum_from_memory(st,3) s = h /\
              bignum_from_memory(word_add st (word 24),2) s = r /\
              read (memory :> bytes(hm,512)) s = num_of_wordlist ms)
         (\s. read RIP s = word(pc + 0xb49) /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8) /\
              bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
              bignum_from_memory(st,3) s MOD poly1305_p =
              poly1305_blocks r h ms MOD poly1305_p)
         (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; R8; R9; R10; R11; R12;
                     R13; R14; R15] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                     ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
          MAYCHANGE [memory :> bytes(out,512); memory :> bytes(st,24);
                     memory :> bytes(stackpointer,0x2c8)])`,
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `inp:int64`; `key:int64`; `ctr:int64`; `st:int64`;
    `hm:int64`; `m:int32 list`; `k:int32 list`; `counter:int32`;
    `nonce:int32 list`; `h:num`; `r:num`; `ms:int128 list`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; ALL; NONOVERLAPPING_CLAUSES; SOME_FLAGS;
              fst CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC] THEN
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

  (*** Split the Poly1305 state into limbs and set up the key facts ***)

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
  ABBREV_TAC `sr1:int64 = word_add (word_ushr r1 2) r1` THEN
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
  MP_TAC(CONV_RULE NUM_REDUCE_CONV
   (SPECL [`hm:int64`; `32`; `ms:int128 list`] POLY1305_READ_BLOCK)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

  (*** The loop runs the ten double rounds; each iteration also hashes  ***)
  (*** three message blocks, after two hashed before the loop.          ***)

  ENSURES_WHILE_PUP_TAC `10` `pc + 0x2f2` `pc + 0x742`
   `\i s.
      (read RDI s = out /\ read RSI s = inp /\ read RSP s = stackpointer /\
       read R15 s = word(10 - i) /\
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
       read YMM15 s = chacha20_8lanes k counter nonce i 15 /\
       read (memory :> bytes64 (word_add stackpointer (word 0x2c0))) s =
       st /\
       read RCX s = word_add hm (word(16 * (3 * i + 2))) /\
       read R11 s = r0 /\ read R12 s = r1 /\ read R13 s = sr1 /\
       read (memory :> bytes(hm,512)) s = num_of_wordlist ms /\
       val(read R10 s) < 8 /\
       (val(read R8 s) + 18446744073709551616 * val(read R9 s) +
        340282366920938463463374607431768211456 * val(read R10 s)) MOD
       poly1305_p =
       poly1305_blocks (val(r0:int64) + 18446744073709551616 * val(r1:int64))
        (val(h0:int64) + 18446744073709551616 * val(h1:int64) +
         340282366920938463463374607431768211456 * val(h2:int64))
        (list_of_seq (\j. EL j (ms:int128 list)) (3 * i + 2)) MOD
       poly1305_p) /\
      (read ZF s <=> i = 10)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization: ChaCha setup and the first two Poly1305 blocks ***)

    REWRITE_TAC[chacha20_8lanes; chacha20_doublerounds] THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_8
     (ASSUME `LENGTH(k:int32 list) = 8`)) THEN
    SUBST1_TAC(MATCH_MP CHACHA20_LIST_EXPAND_3
     (ASSUME `LENGTH(nonce:int32 list) = 3`)) THEN
    REWRITE_TAC[chacha20_init; chacha20_constants; APPEND] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    CHACHA20_EXPAND_INPUT_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    POLY1305_READ_BLOCKS_TAC `s0:x86state` [`1`; `0`] THEN
    REWRITE_TAC[WORD_ADD_0; el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
    REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN
    CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN
    ABBREV_TAC `blk0:int128 = EL 0 ms` THEN
    ABBREV_TAC `blk1:int128 = EL 1 ms` THEN
    ABBREV_TAC `mlo0 = read (memory :> bytes64 hm) s0` THEN
    ABBREV_TAC `mhi0 = read (memory :> bytes64 (word_add hm (word 8))) s0` THEN
    ABBREV_TAC `mlo1 = read (memory :> bytes64 (word_add hm (word 16))) s0` THEN
    ABBREV_TAC `mhi1 = read (memory :> bytes64 (word_add hm (word 24))) s0` THEN
    REPEAT DISCH_TAC THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC (1--73) THEN
    POLY1305_X86_BLOCK_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC 74
     `blk0:int128` `mlo0:int64` `mhi0:int64` THEN
    POLY1305_X86_BLOCK_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC 109
     `blk1:int128` `mlo1:int64` `mhi1:int64` THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC [144] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
    CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[num_CONV `2`; num_CONV `1`; list_of_seq] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
    EXISTS_TAC `val(sum_s105:int64) + 2 EXP 64 * val(sum_s106:int64) +
                2 EXP 128 * val(sum_s107:int64)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
      EXISTS_TAC `val(h0:int64) + 2 EXP 64 * val(h1:int64) +
                  2 EXP 128 * val(h2:int64)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[poly1305_blocks] THEN CONV_TAC NUM_REDUCE_CONV;
        CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN POLY1305_CLOSE_TAC];
      REWRITE_TAC[GSYM ONE] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN POLY1305_CLOSE_TAC];

    (*** One double round on all eight blocks and three Poly1305 blocks ***)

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
    GHOST_INTRO_TAC `g0:int64` `read R8` THEN
    GHOST_INTRO_TAC `g1:int64` `read R9` THEN
    GHOST_INTRO_TAC `g2:int64` `read R10` THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(fun th -> let c = concl th in
      if is_eq c && is_var(rhs c) then th else
      REWRITE_RULE[ASSUME `read R8 s0 = g0`;
        ASSUME `read R9 s0 = g1`; ASSUME `read R10 s0 = g2`] th) THEN
    ABBREV_TAC `mp = word_add (hm:int64) (word(16 * (3 * i + 2)))` THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC (1--48) THEN
    POLY1305_BLOCK_READ_TAC `s48:x86state` `3 * i + 2`
     `blkA:int128` `mloA:int64` `mhiA:int64` THEN
    POLY1305_X86_BLOCK_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC 49
     `blkA:int128` `mloA:int64` `mhiA:int64` THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC (84--131) THEN
    POLY1305_BLOCK_READ_TAC `s131:x86state` `3 * i + 2 + 1`
     `blkB:int128` `mloB:int64` `mhiB:int64` THEN
    POLY1305_X86_BLOCK_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC 132
     `blkB:int128` `mloB:int64` `mhiB:int64` THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC (167--214) THEN
    POLY1305_BLOCK_READ_TAC `s214:x86state` `3 * i + 2 + 2`
     `blkC:int128` `mloC:int64` `mhiC:int64` THEN
    POLY1305_X86_BLOCK_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC 215
     `blkC:int128` `mloC:int64` `mhiC:int64` THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC [250] THEN
    SUBGOAL_THEN
     `word_add mp (word 48) = word_add (hm:int64) (word(16 * (3 * SUC i + 2)))`
    ASSUME_TAC THENL
     [EXPAND_TAC "mp" THEN
      REWRITE_TAC[ARITH_RULE `16 * (3 * SUC i + 2) = 16 * (3 * i + 2) + 48`;
                  WORD_ADD; WORD_ADD_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(val(sum_s246:int64) + 18446744073709551616 * val(sum_s247:int64) +
       340282366920938463463374607431768211456 * val(sum_s248:int64)) MOD
      poly1305_p =
      poly1305_blocks (val(r0:int64) + 18446744073709551616 * val(r1:int64))
       (val(h0:int64) + 18446744073709551616 * val(h1:int64) +
        340282366920938463463374607431768211456 * val(h2:int64))
       (list_of_seq (\j. EL j (ms:int128 list)) (3 * SUC i + 2)) MOD
      poly1305_p`
    ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `3 * SUC i + 2 = SUC(SUC(SUC(3 * i + 2)))`;
                  list_of_seq] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[ARITH_RULE `SUC(3 * i + 2) = 3 * i + 3 /\
                              SUC(SUC(3 * i + 2)) = 3 * i + 4`] THEN
      REWRITE_TAC[ASSUME `EL (3 * i + 2) (ms:int128 list) = blkA`;
                  ASSUME `EL (3 * i + 3) (ms:int128 list) = blkB`;
                  ASSUME `EL (3 * i + 4) (ms:int128 list) = blkC`] THEN
      MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
      EXISTS_TAC `val(sum_s163:int64) + 2 EXP 64 * val(sum_s164:int64) +
                  2 EXP 128 * val(sum_s165:int64)` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN POLY1305_CLOSE_TAC] THEN
      MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
      EXISTS_TAC `val(sum_s80:int64) + 2 EXP 64 * val(sum_s81:int64) +
                  2 EXP 128 * val(sum_s82:int64)` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN POLY1305_CLOSE_TAC] THEN
      MATCH_MP_TAC POLY1305_BLOCKS_STEP THEN
      EXISTS_TAC `val(g0:int64) + 2 EXP 64 * val(g1:int64) +
                  2 EXP 128 * val(g2:int64)` THEN
      CONJ_TAC THEN CONV_TAC(TRY_CONV NUM_REDUCE_CONV) THEN
      POLY1305_CLOSE_TAC;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i < 10` THEN SPEC_TAC(`i:num`,`i:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
    REWRITE_TAC[ARITH_EQ];

    (*** The loop-back branch ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    CHACHA20_EXPAND_INPUT_TAC THEN
    X86_SIM_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC [1];

    (*** The ChaCha finale and storing the Poly1305 accumulator ***)

    GHOST_INTRO_TAC `g0:int64` `read R8` THEN
    GHOST_INTRO_TAC `g1:int64` `read R9` THEN
    GHOST_INTRO_TAC `g2:int64` `read R10` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    RULE_ASSUM_TAC(fun th ->
      if can (find_term (can (term_match [] `list_of_seq f n`))) (concl th)
      then CONV_RULE(TRY_CONV NUM_REDUCE_CONV) th else th) THEN
    SUBGOAL_THEN `list_of_seq (\j. EL j (ms:int128 list)) 32 = ms`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM(ASSUME `LENGTH(ms:int128 list) = 32`)] THEN
      MATCH_ACCEPT_TAC LIST_OF_SEQ_EQ_SELF;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ASSUME `list_of_seq (\j. EL j (ms:int128 list)) 32 = ms`]) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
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
    ENSURES_INIT_TAC "s0" THEN MEMORY_128_FROM_32_TAC "inp" 0 32 THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
    CHACHA20_STEPS_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC (1--152) THEN
    CHACHA20_POLY1305_FINALE_TAC THEN POLY1305_STORE_BOUND_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, with the stack frame and return.           *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!out inp key ctr st hm m k counter nonce h r ms
     pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 0x2f8),0x2f8))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_tmc);
         (inp,512); (key,32); (ctr,16); (st,40); (hm,512)] /\
    ALL (nonoverlapping (out,512))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_tmc);
         (word_sub stackpointer (word 0x2f8),0x300)] /\
    ALL (nonoverlapping (st,24))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_tmc);
         (inp,512); (out,512); (word_sub stackpointer (word 0x2f8),0x300)] /\
    (out = inp \/ nonoverlapping (out,512) (inp,512)) /\
    h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
    LENGTH ms = 32
    ==> ensures x86
         (\s. bytes_loaded s (word pc) chacha20_poly1305_8block_xor_hash_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce /\
              bignum_from_memory(st,3) s = h /\
              bignum_from_memory(word_add st (word 24),2) s = r /\
              read (memory :> bytes(hm,512)) s = num_of_wordlist ms)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8) /\
              bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
              bignum_from_memory(st,3) s MOD poly1305_p =
              poly1305_blocks r h ms MOD poly1305_p)
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,512); memory :> bytes(st,24);
                     memory :> bytes(word_sub stackpointer (word 0x2f8),
                                     0x2f8)])`,
  CONV_TAC CHACHA20_TWEAK_CONV THEN
  X86_PROMOTE_RETURN_STACK_TAC chacha20_poly1305_8block_xor_hash_tmc
    (CONV_RULE CHACHA20_TWEAK_CONV CHACHA20_POLY1305_8BLOCK_XOR_HASH_CORRECT)
    `[RBX; RBP; R12; R13; R14; R15]` 0x2f8);;

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_SUBROUTINE_CORRECT = time prove
 (`!out inp key ctr st hm m k counter nonce h r ms
     pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 0x2f8),0x2f8))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_mc);
         (inp,512); (key,32); (ctr,16); (st,40); (hm,512)] /\
    ALL (nonoverlapping (out,512))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_mc);
         (word_sub stackpointer (word 0x2f8),0x300)] /\
    ALL (nonoverlapping (st,24))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_mc);
         (inp,512); (out,512); (word_sub stackpointer (word 0x2f8),0x300)] /\
    (out = inp \/ nonoverlapping (out,512) (inp,512)) /\
    h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
    LENGTH ms = 32
    ==> ensures x86
         (\s. bytes_loaded s (word pc) chacha20_poly1305_8block_xor_hash_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce /\
              bignum_from_memory(st,3) s = h /\
              bignum_from_memory(word_add st (word 24),2) s = r /\
              read (memory :> bytes(hm,512)) s = num_of_wordlist ms)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8) /\
              bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
              bignum_from_memory(st,3) s MOD poly1305_p =
              poly1305_blocks r h ms MOD poly1305_p)
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,512); memory :> bytes(st,24);
                     memory :> bytes(word_sub stackpointer (word 0x2f8),
                                     0x2f8)])`,
  CONV_TAC CHACHA20_TWEAK_CONV THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
   (CONV_RULE CHACHA20_TWEAK_CONV
     CHACHA20_POLY1305_8BLOCK_XOR_HASH_NOIBT_SUBROUTINE_CORRECT)));;


(* ------------------------------------------------------------------------- *)
(* Correctness of the Windows ABI version, which also saves xmm6-xmm15.      *)
(* ------------------------------------------------------------------------- *)

let chacha20_poly1305_8block_xor_hash_windows_mc = define_from_elf
  "chacha20_poly1305_8block_xor_hash_windows_mc"
  "x86/chacha/chacha20_poly1305_8block_xor_hash.obj";;

let chacha20_poly1305_8block_xor_hash_windows_tmc = define_trimmed
  "chacha20_poly1305_8block_xor_hash_windows_tmc"
  chacha20_poly1305_8block_xor_hash_windows_mc;;

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_WINDOWS_EXEC =
  X86_MK_EXEC_RULE chacha20_poly1305_8block_xor_hash_windows_tmc;;

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_NOIBT_WINDOWS_SUBROUTINE_CORRECT =
  time prove
 (`!out inp key ctr st hm m k counter nonce h r ms
     pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 0x3a8),0x3a8))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_tmc);
         (inp,512); (key,32); (ctr,16); (st,40); (hm,512)] /\
    ALL (nonoverlapping (out,512))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_tmc);
         (word_sub stackpointer (word 0x3a8),0x3b0)] /\
    ALL (nonoverlapping (st,24))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_tmc);
         (inp,512); (out,512); (word_sub stackpointer (word 0x3a8),0x3b0)] /\
    (out = inp \/ nonoverlapping (out,512) (inp,512)) /\
    h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
    LENGTH ms = 32
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                chacha20_poly1305_8block_xor_hash_windows_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce /\
              bignum_from_memory(st,3) s = h /\
              bignum_from_memory(word_add st (word 24),2) s = r /\
              read (memory :> bytes(hm,512)) s = num_of_wordlist ms)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8) /\
              bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
              bignum_from_memory(st,3) s MOD poly1305_p =
              poly1305_blocks r h ms MOD poly1305_p)
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,512); memory :> bytes(st,24);
                     memory :> bytes(word_sub stackpointer (word 0x3a8),
                                     0x3a8)])`,
  REPLICATE_TAC 14 GEN_TAC THEN
  WORD_FORALL_OFFSET_TAC 0x3a8 THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[fst CHACHA20_POLY1305_8BLOCK_XOR_HASH_WINDOWS_EXEC] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[WINDOWS_C_ARGUMENTS] THEN
  REWRITE_TAC[WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_PRESERVED_TAC "rbx_init" `RBX` THEN
  ENSURES_PRESERVED_TAC "rbp_init" `RBP` THEN
  ENSURES_PRESERVED_TAC "r12_init" `R12` THEN
  ENSURES_PRESERVED_TAC "r13_init" `R13` THEN
  ENSURES_PRESERVED_TAC "r14_init" `R14` THEN
  ENSURES_PRESERVED_TAC "r15_init" `R15` THEN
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
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> is_var(rhs(concl th)) &&
                     type_of(rhs(concl th)) <> `:num`))) THEN
  CONV_TAC CHACHA20_TWEAK_CONV THEN
  ENSURES_INIT_TAC "s0" THEN
RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && free_in `read RSP s0` (lhs c) && lhs c <> `read RSP s0`
    then CONV_RULE(TRY_CONV NUM_REDUCE_CONV)
          (REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;
            ASSUME `read RSP s0 = word_add stackpointer (word 936)`] th)
    else th) THEN
  X86_STEPS_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_WINDOWS_EXEC (1--26) THEN
MP_TAC(SPECL
   [`out:int64`; `inp:int64`; `key:int64`; `ctr:int64`; `st:int64`;
    `hm:int64`; `m:int32 list`; `k:int32 list`; `counter:int32`;
    `nonce:int32 list`; `h:num`; `r:num`; `ms:int128 list`; `pc + 0x72`;
    `stackpointer:int64`]
   CHACHA20_POLY1305_8BLOCK_XOR_HASH_CORRECT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  CONV_TAC CHACHA20_TWEAK_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
  REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  X86_BIGSTEP_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_WINDOWS_EXEC "s27" THEN
  REPEAT CONJ_TAC THENL
 [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
   (BYTES_LOADED_SUBPROGRAM_RULE chacha20_poly1305_8block_xor_hash_windows_tmc
   (REWRITE_RULE[BUTLAST_CLAUSES]
    (AP_TERM `BUTLAST:byte list->byte list`
      chacha20_poly1305_8block_xor_hash_tmc))
   114));
  AP_TERM_TAC THEN ARITH_TAC;
  ALL_TAC] THEN
RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV)) THEN
  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s27`;
    `ymm7_epilog = read YMM7 s27`;
    `ymm8_epilog = read YMM8 s27`;
    `ymm9_epilog = read YMM9 s27`;
    `ymm10_epilog = read YMM10 s27`;
    `ymm11_epilog = read YMM11 s27`;
    `ymm12_epilog = read YMM12 s27`;
    `ymm13_epilog = read YMM13 s27`;
    `ymm14_epilog = read YMM14 s27`;
    `ymm15_epilog = read YMM15 s27`;
    `g0 = read (memory :> bytes64 st) s27`;
    `g1 = read (memory :> bytes64 (word_add st (word 8))) s27`;
    `g2 = read (memory :> bytes64 (word_add st (word 16))) s27`] THEN
  X86_STEPS_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_WINDOWS_EXEC (28--48) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!out inp key ctr st hm m k counter nonce h r ms
     pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 0x3a8),0x3a8))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_mc);
         (inp,512); (key,32); (ctr,16); (st,40); (hm,512)] /\
    ALL (nonoverlapping (out,512))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_mc);
         (word_sub stackpointer (word 0x3a8),0x3b0)] /\
    ALL (nonoverlapping (st,24))
        [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_mc);
         (inp,512); (out,512); (word_sub stackpointer (word 0x3a8),0x3b0)] /\
    (out = inp \/ nonoverlapping (out,512) (inp,512)) /\
    h < 8 * 2 EXP 128 /\ val(poly1305_clamp(word r)) = r /\
    LENGTH ms = 32
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                chacha20_poly1305_8block_xor_hash_windows_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
              wordlist_from_memory(inp,128) s = m /\
              wordlist_from_memory(key,8) s = k /\
              wordlist_from_memory(ctr,4) s = CONS counter nonce /\
              bignum_from_memory(st,3) s = h /\
              bignum_from_memory(word_add st (word 24),2) s = r /\
              read (memory :> bytes(hm,512)) s = num_of_wordlist ms)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(out,128) s =
              MAP2 word_xor m (chacha20_keystream k counter nonce 8) /\
              bignum_from_memory(st,3) s < 8 * 2 EXP 128 /\
              bignum_from_memory(st,3) s MOD poly1305_p =
              poly1305_blocks r h ms MOD poly1305_p)
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(out,512); memory :> bytes(st,24);
                     memory :> bytes(word_sub stackpointer (word 0x3a8),
                                     0x3a8)])`,
  CONV_TAC CHACHA20_TWEAK_CONV THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
   (CONV_RULE CHACHA20_TWEAK_CONV
     CHACHA20_POLY1305_8BLOCK_XOR_HASH_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "chacha20_poly1305_8block_xor_hash" subroutine_signatures)
    CHACHA20_POLY1305_8BLOCK_XOR_HASH_CORRECT
    CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC;;

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_SAFE = time prove
 (`exists f_events.
       forall e out inp key ctr st hm pc stackpointer.
           ALL (nonoverlapping (stackpointer,0x2c8))
               [(word pc,0xb5a); (inp,512); (key,32); (ctr,16); (out,512);
                (st,40); (hm,512)] /\
           ALL (nonoverlapping (st,24))
               [(word pc,0xb5a); (inp,512); (out,512)] /\
           nonoverlapping (word pc,0xb5a) (out,512) /\
           (out = inp \/ nonoverlapping (out,512) (inp,512))
           ==> ensures x86
               (\s. bytes_loaded s (word pc)
                      (BUTLAST chacha20_poly1305_8block_xor_hash_tmc) /\
                    read RIP s = word (pc + 0x11) /\
                    read RSP s = stackpointer /\
                    C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
                    read events s = e)
               (\s. read RIP s = word (pc + 0xb49) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events inp key ctr hm out st pc stackpointer /\
                         memaccess_inbounds e2
                          [inp,512; key,32; ctr,16; st,40; hm,512; out,512;
                           st,24; stackpointer,0x2c8]
                          [out,512; st,24; stackpointer,0x2c8]))
               (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; R8; R9; R10; R11;
                           R12; R13; R14; R15] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                           ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14;
                           ZMM15] ,,
                MAYCHANGE [memory :> bytes(out,512); memory :> bytes(st,24);
                           memory :> bytes(stackpointer,0x2c8)])`,
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
    CHACHA20_POLY1305_8BLOCK_XOR_HASH_EXEC);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of the subroutine.                  *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e out inp key ctr st hm pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 0x2f8),0x2f8))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_tmc);
                (inp,512); (key,32); (ctr,16); (st,40); (hm,512)] /\
           ALL (nonoverlapping (out,512))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_tmc);
                (word_sub stackpointer (word 0x2f8),0x300)] /\
           ALL (nonoverlapping (st,24))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_tmc);
                (inp,512); (out,512);
                (word_sub stackpointer (word 0x2f8),0x300)] /\
           (out = inp \/ nonoverlapping (out,512) (inp,512))
           ==> ensures x86
               (\s. bytes_loaded s (word pc)
                      chacha20_poly1305_8block_xor_hash_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events inp key ctr hm out st pc
                                (word_sub stackpointer (word 0x2f8))
                                returnaddress /\
                         memaccess_inbounds e2
                          [inp,512; key,32; ctr,16; st,40; hm,512; out,512;
                           st,24; word_sub stackpointer (word 0x2f8),0x300]
                          [out,512; st,24;
                           word_sub stackpointer (word 0x2f8),0x2f8]))
               (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(out,512); memory :> bytes(st,24);
                           memory :> bytes(word_sub stackpointer (word 0x2f8),
                                           0x2f8)])`,
  X86_PROMOTE_RETURN_STACK_TAC chacha20_poly1305_8block_xor_hash_tmc
    CHACHA20_POLY1305_8BLOCK_XOR_HASH_SAFE
    `[RBX; RBP; R12; R13; R14; R15]` 0x2f8 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e out inp key ctr st hm pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 0x2f8),0x2f8))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_mc);
                (inp,512); (key,32); (ctr,16); (st,40); (hm,512)] /\
           ALL (nonoverlapping (out,512))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_mc);
                (word_sub stackpointer (word 0x2f8),0x300)] /\
           ALL (nonoverlapping (st,24))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_mc);
                (inp,512); (out,512);
                (word_sub stackpointer (word 0x2f8),0x300)] /\
           (out = inp \/ nonoverlapping (out,512) (inp,512))
           ==> ensures x86
               (\s. bytes_loaded s (word pc)
                      chacha20_poly1305_8block_xor_hash_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events inp key ctr hm out st pc
                                (word_sub stackpointer (word 0x2f8))
                                returnaddress /\
                         memaccess_inbounds e2
                          [inp,512; key,32; ctr,16; st,40; hm,512; out,512;
                           st,24; word_sub stackpointer (word 0x2f8),0x300]
                          [out,512; st,24;
                           word_sub stackpointer (word 0x2f8),0x2f8]))
               (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(out,512); memory :> bytes(st,24);
                           memory :> bytes(word_sub stackpointer (word 0x2f8),
                                           0x2f8)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    CHACHA20_POLY1305_8BLOCK_XOR_HASH_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of the Windows ABI version.         *)
(* ------------------------------------------------------------------------- *)

(* The Windows ABI passes st and hm on the stack, above the return address
   and the 32-byte shadow space, so the trace also reads those two slots. *)

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_NOIBT_WINDOWS_SUBROUTINE_SAFE =
  time prove
 (`exists f_events.
       forall e out inp key ctr st hm pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 0x3a8),0x3a8))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_tmc);
                (inp,512); (key,32); (ctr,16); (st,40); (hm,512)] /\
           ALL (nonoverlapping (out,512))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_tmc);
                (word_sub stackpointer (word 0x3a8),0x3b0)] /\
           ALL (nonoverlapping (st,24))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_tmc);
                (inp,512); (out,512);
                (word_sub stackpointer (word 0x3a8),0x3b0)] /\
           (out = inp \/ nonoverlapping (out,512) (inp,512))
           ==> ensures x86
               (\s. bytes_loaded s (word pc)
                      chacha20_poly1305_8block_xor_hash_windows_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events inp key ctr hm out st pc
                                (word_sub stackpointer (word 0x3a8))
                                returnaddress /\
                         memaccess_inbounds e2
                          [inp,512; key,32; ctr,16; st,40; hm,512; out,512;
                           st,24; word_sub stackpointer (word 0x3a8),0x3b0;
                           word_add stackpointer (word 40),16]
                          [out,512; st,24;
                           word_sub stackpointer (word 0x3a8),0x3a8]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(out,512); memory :> bytes(st,24);
                           memory :> bytes(word_sub stackpointer (word 0x3a8),
                                           0x3a8)])`,
  ASSUME_CALLEE_SAFETY_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_SAFE "H_subth" THEN
  META_EXISTS_TAC THEN
  REPLICATE_TAC 8 GEN_TAC THEN
  WORD_FORALL_OFFSET_TAC 0x3a8 THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[fst CHACHA20_POLY1305_8BLOCK_XOR_HASH_WINDOWS_EXEC] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[WINDOWS_C_ARGUMENTS] THEN
  REWRITE_TAC[WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN

  ENSURES_PRESERVED_TAC "rbx_init" `RBX` THEN
  ENSURES_PRESERVED_TAC "rbp_init" `RBP` THEN
  ENSURES_PRESERVED_TAC "r12_init" `R12` THEN
  ENSURES_PRESERVED_TAC "r13_init" `R13` THEN
  ENSURES_PRESERVED_TAC "r14_init" `R14` THEN
  ENSURES_PRESERVED_TAC "r15_init" `R15` THEN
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
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && free_in `read RSP s0` (lhs c) && lhs c <> `read RSP s0`
    then CONV_RULE(TRY_CONV NUM_REDUCE_CONV)
          (REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;
            ASSUME `read RSP s0 = word_add stackpointer (word 936)`] th)
    else th) THEN
  X86_STEPS_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_WINDOWS_EXEC (1--26) THEN

  W(fun (asl,w) ->
    let current_events = filter_map (fun (_,ath) -> let t = concl ath in
      if is_eq t && is_read_events (lhs t) then Some (rhs t)
      else None) asl in
    if length current_events <> 1
    then failwith "More than 'read events .. = ..?'"
    else
      REMOVE_THEN "H_subth"
        (MP_TAC o SPECL [hd current_events; `out:int64`; `inp:int64`;
                         `key:int64`; `ctr:int64`; `st:int64`; `hm:int64`;
                         `pc + 0x72`; `stackpointer:int64`])) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN

  X86_BIGSTEP_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_WINDOWS_EXEC "s27" THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
     (BYTES_LOADED_SUBPROGRAM_RULE
       chacha20_poly1305_8block_xor_hash_windows_tmc
       (REWRITE_RULE[BUTLAST_CLAUSES]
        (AP_TERM `BUTLAST:byte list->byte list`
          chacha20_poly1305_8block_xor_hash_tmc))
       114));
    AP_TERM_TAC THEN ARITH_TAC;
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV))] THEN

  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s27`;
    `ymm7_epilog = read YMM7 s27`;
    `ymm8_epilog = read YMM8 s27`;
    `ymm9_epilog = read YMM9 s27`;
    `ymm10_epilog = read YMM10 s27`;
    `ymm11_epilog = read YMM11 s27`;
    `ymm12_epilog = read YMM12 s27`;
    `ymm13_epilog = read YMM13 s27`;
    `ymm14_epilog = read YMM14 s27`;
    `ymm15_epilog = read YMM15 s27`] THEN

  X86_STEPS_TAC CHACHA20_POLY1305_8BLOCK_XOR_HASH_WINDOWS_EXEC (28--48) THEN

  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [DISCHARGE_SAFETY_PROPERTY_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let CHACHA20_POLY1305_8BLOCK_XOR_HASH_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e out inp key ctr st hm pc stackpointer returnaddress.
           ALL (nonoverlapping (word_sub stackpointer (word 0x3a8),0x3a8))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_mc);
                (inp,512); (key,32); (ctr,16); (st,40); (hm,512)] /\
           ALL (nonoverlapping (out,512))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_mc);
                (word_sub stackpointer (word 0x3a8),0x3b0)] /\
           ALL (nonoverlapping (st,24))
               [(word pc,LENGTH chacha20_poly1305_8block_xor_hash_windows_mc);
                (inp,512); (out,512);
                (word_sub stackpointer (word 0x3a8),0x3b0)] /\
           (out = inp \/ nonoverlapping (out,512) (inp,512))
           ==> ensures x86
               (\s. bytes_loaded s (word pc)
                      chacha20_poly1305_8block_xor_hash_windows_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [out; inp; key; ctr; st; hm] s /\
                    read events s = e)
               (\s. read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events inp key ctr hm out st pc
                                (word_sub stackpointer (word 0x3a8))
                                returnaddress /\
                         memaccess_inbounds e2
                          [inp,512; key,32; ctr,16; st,40; hm,512; out,512;
                           st,24; word_sub stackpointer (word 0x3a8),0x3b0;
                           word_add stackpointer (word 40),16]
                          [out,512; st,24;
                           word_sub stackpointer (word 0x3a8),0x3a8]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(out,512); memory :> bytes(st,24);
                           memory :> bytes(word_sub stackpointer (word 0x3a8),
                                           0x3a8)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    CHACHA20_POLY1305_8BLOCK_XOR_HASH_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
