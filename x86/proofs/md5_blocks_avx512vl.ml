(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* MD5 compression of n 64-byte blocks, using AVX-512VL.                     *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/md5.ml";;

(**** print_literal_from_elf "x86/md5/md5_blocks_avx512vl.o";;
 ****)

let md5_blocks_avx512vl_mc = define_assert_from_elf
  "md5_blocks_avx512vl_mc" "x86/md5/md5_blocks_avx512vl.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x48; 0x85; 0xd2;        (* TEST (% rdx) (% rdx) *)
  0x0f; 0x84; 0xd1; 0x0a; 0x00; 0x00;
                           (* JE (Imm32 (word 2769)) *)
  0xc5; 0xf9; 0x6e; 0x07;  (* VMOVD (%_% xmm0) (Memop Doubleword (%% (rdi,0))) *)
  0xc5; 0xf9; 0x6e; 0x4f; 0x04;
                           (* VMOVD (%_% xmm1) (Memop Doubleword (%% (rdi,4))) *)
  0xc5; 0xf9; 0x6e; 0x57; 0x08;
                           (* VMOVD (%_% xmm2) (Memop Doubleword (%% (rdi,8))) *)
  0xc5; 0xf9; 0x6e; 0x5f; 0x0c;
                           (* VMOVD (%_% xmm3) (Memop Doubleword (%% (rdi,12))) *)
  0xc5; 0xf9; 0x6f; 0xf0;  (* VMOVDQA (%_% xmm6) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xf9;  (* VMOVDQA (%_% xmm7) (%_% xmm1) *)
  0xc5; 0x79; 0x6f; 0xc2;  (* VMOVDQA (%_% xmm8) (%_% xmm2) *)
  0xc5; 0x79; 0x6f; 0xcb;  (* VMOVDQA (%_% xmm9) (%_% xmm3) *)
  0x8b; 0x06;              (* MOV (% eax) (Memop Doubleword (%% (rsi,0))) *)
  0x05; 0x78; 0xa4; 0x6a; 0xd7;
                           (* ADD (% eax) (Imm32 (word 3614090360)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x07;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 7)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x04;        (* MOV (% eax) (Memop Doubleword (%% (rsi,4))) *)
  0x05; 0x56; 0xb7; 0xc7; 0xe8;
                           (* ADD (% eax) (Imm32 (word 3905402710)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0c;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 12)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x08;        (* MOV (% eax) (Memop Doubleword (%% (rsi,8))) *)
  0x05; 0xdb; 0x70; 0x20; 0x24;
                           (* ADD (% eax) (Imm32 (word 606105819)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x11;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 17)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x0c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,12))) *)
  0x05; 0xee; 0xce; 0xbd; 0xc1;
                           (* ADD (% eax) (Imm32 (word 3250441966)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x16;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 22)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x10;        (* MOV (% eax) (Memop Doubleword (%% (rsi,16))) *)
  0x05; 0xaf; 0x0f; 0x7c; 0xf5;
                           (* ADD (% eax) (Imm32 (word 4118548399)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x07;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 7)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x14;        (* MOV (% eax) (Memop Doubleword (%% (rsi,20))) *)
  0x05; 0x2a; 0xc6; 0x87; 0x47;
                           (* ADD (% eax) (Imm32 (word 1200080426)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0c;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 12)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x18;        (* MOV (% eax) (Memop Doubleword (%% (rsi,24))) *)
  0x05; 0x13; 0x46; 0x30; 0xa8;
                           (* ADD (% eax) (Imm32 (word 2821735955)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x11;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 17)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x1c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,28))) *)
  0x05; 0x01; 0x95; 0x46; 0xfd;
                           (* ADD (% eax) (Imm32 (word 4249261313)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x16;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 22)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x20;        (* MOV (% eax) (Memop Doubleword (%% (rsi,32))) *)
  0x05; 0xd8; 0x98; 0x80; 0x69;
                           (* ADD (% eax) (Imm32 (word 1770035416)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x07;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 7)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x24;        (* MOV (% eax) (Memop Doubleword (%% (rsi,36))) *)
  0x05; 0xaf; 0xf7; 0x44; 0x8b;
                           (* ADD (% eax) (Imm32 (word 2336552879)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0c;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 12)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x28;        (* MOV (% eax) (Memop Doubleword (%% (rsi,40))) *)
  0x05; 0xb1; 0x5b; 0xff; 0xff;
                           (* ADD (% eax) (Imm32 (word 4294925233)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x11;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 17)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x2c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,44))) *)
  0x05; 0xbe; 0xd7; 0x5c; 0x89;
                           (* ADD (% eax) (Imm32 (word 2304563134)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x16;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 22)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x30;        (* MOV (% eax) (Memop Doubleword (%% (rsi,48))) *)
  0x05; 0x22; 0x11; 0x90; 0x6b;
                           (* ADD (% eax) (Imm32 (word 1804603682)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x07;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 7)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x34;        (* MOV (% eax) (Memop Doubleword (%% (rsi,52))) *)
  0x05; 0x93; 0x71; 0x98; 0xfd;
                           (* ADD (% eax) (Imm32 (word 4254626195)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0c;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 12)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x38;        (* MOV (% eax) (Memop Doubleword (%% (rsi,56))) *)
  0x05; 0x8e; 0x43; 0x79; 0xa6;
                           (* ADD (% eax) (Imm32 (word 2792965006)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x11;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 17)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x3c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,60))) *)
  0x05; 0x21; 0x08; 0xb4; 0x49;
                           (* ADD (% eax) (Imm32 (word 1236535329)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xca;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 202))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x16;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 22)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x04;        (* MOV (% eax) (Memop Doubleword (%% (rsi,4))) *)
  0x05; 0x62; 0x25; 0x1e; 0xf6;
                           (* ADD (% eax) (Imm32 (word 4129170786)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x05;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 5)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x18;        (* MOV (% eax) (Memop Doubleword (%% (rsi,24))) *)
  0x05; 0x40; 0xb3; 0x40; 0xc0;
                           (* ADD (% eax) (Imm32 (word 3225465664)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x09;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 9)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x2c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,44))) *)
  0x05; 0x51; 0x5a; 0x5e; 0x26;
                           (* ADD (% eax) (Imm32 (word 643717713)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0e;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 14)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x06;              (* MOV (% eax) (Memop Doubleword (%% (rsi,0))) *)
  0x05; 0xaa; 0xc7; 0xb6; 0xe9;
                           (* ADD (% eax) (Imm32 (word 3921069994)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x14;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 20)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x14;        (* MOV (% eax) (Memop Doubleword (%% (rsi,20))) *)
  0x05; 0x5d; 0x10; 0x2f; 0xd6;
                           (* ADD (% eax) (Imm32 (word 3593408605)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x05;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 5)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x28;        (* MOV (% eax) (Memop Doubleword (%% (rsi,40))) *)
  0x05; 0x53; 0x14; 0x44; 0x02;
                           (* ADD (% eax) (Imm32 (word 38016083)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x09;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 9)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x3c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,60))) *)
  0x05; 0x81; 0xe6; 0xa1; 0xd8;
                           (* ADD (% eax) (Imm32 (word 3634488961)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0e;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 14)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x10;        (* MOV (% eax) (Memop Doubleword (%% (rsi,16))) *)
  0x05; 0xc8; 0xfb; 0xd3; 0xe7;
                           (* ADD (% eax) (Imm32 (word 3889429448)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x14;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 20)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x24;        (* MOV (% eax) (Memop Doubleword (%% (rsi,36))) *)
  0x05; 0xe6; 0xcd; 0xe1; 0x21;
                           (* ADD (% eax) (Imm32 (word 568446438)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x05;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 5)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x38;        (* MOV (% eax) (Memop Doubleword (%% (rsi,56))) *)
  0x05; 0xd6; 0x07; 0x37; 0xc3;
                           (* ADD (% eax) (Imm32 (word 3275163606)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x09;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 9)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x0c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,12))) *)
  0x05; 0x87; 0x0d; 0xd5; 0xf4;
                           (* ADD (% eax) (Imm32 (word 4107603335)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0e;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 14)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x20;        (* MOV (% eax) (Memop Doubleword (%% (rsi,32))) *)
  0x05; 0xed; 0x14; 0x5a; 0x45;
                           (* ADD (% eax) (Imm32 (word 1163531501)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x14;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 20)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x34;        (* MOV (% eax) (Memop Doubleword (%% (rsi,52))) *)
  0x05; 0x05; 0xe9; 0xe3; 0xa9;
                           (* ADD (% eax) (Imm32 (word 2850285829)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x05;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 5)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x08;        (* MOV (% eax) (Memop Doubleword (%% (rsi,8))) *)
  0x05; 0xf8; 0xa3; 0xef; 0xfc;
                           (* ADD (% eax) (Imm32 (word 4243563512)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x09;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 9)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x1c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,28))) *)
  0x05; 0xd9; 0x02; 0x6f; 0x67;
                           (* ADD (% eax) (Imm32 (word 1735328473)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0e;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 14)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x30;        (* MOV (% eax) (Memop Doubleword (%% (rsi,48))) *)
  0x05; 0x8a; 0x4c; 0x2a; 0x8d;
                           (* ADD (% eax) (Imm32 (word 2368359562)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xe4;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 228))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x14;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 20)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x14;        (* MOV (% eax) (Memop Doubleword (%% (rsi,20))) *)
  0x05; 0x42; 0x39; 0xfa; 0xff;
                           (* ADD (% eax) (Imm32 (word 4294588738)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x04;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 4)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x20;        (* MOV (% eax) (Memop Doubleword (%% (rsi,32))) *)
  0x05; 0x81; 0xf6; 0x71; 0x87;
                           (* ADD (% eax) (Imm32 (word 2272392833)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0b;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 11)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x2c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,44))) *)
  0x05; 0x22; 0x61; 0x9d; 0x6d;
                           (* ADD (% eax) (Imm32 (word 1839030562)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x10;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 16)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x38;        (* MOV (% eax) (Memop Doubleword (%% (rsi,56))) *)
  0x05; 0x0c; 0x38; 0xe5; 0xfd;
                           (* ADD (% eax) (Imm32 (word 4259657740)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x17;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 23)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x04;        (* MOV (% eax) (Memop Doubleword (%% (rsi,4))) *)
  0x05; 0x44; 0xea; 0xbe; 0xa4;
                           (* ADD (% eax) (Imm32 (word 2763975236)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x04;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 4)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x10;        (* MOV (% eax) (Memop Doubleword (%% (rsi,16))) *)
  0x05; 0xa9; 0xcf; 0xde; 0x4b;
                           (* ADD (% eax) (Imm32 (word 1272893353)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0b;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 11)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x1c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,28))) *)
  0x05; 0x60; 0x4b; 0xbb; 0xf6;
                           (* ADD (% eax) (Imm32 (word 4139469664)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x10;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 16)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x28;        (* MOV (% eax) (Memop Doubleword (%% (rsi,40))) *)
  0x05; 0x70; 0xbc; 0xbf; 0xbe;
                           (* ADD (% eax) (Imm32 (word 3200236656)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x17;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 23)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x34;        (* MOV (% eax) (Memop Doubleword (%% (rsi,52))) *)
  0x05; 0xc6; 0x7e; 0x9b; 0x28;
                           (* ADD (% eax) (Imm32 (word 681279174)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x04;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 4)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x06;              (* MOV (% eax) (Memop Doubleword (%% (rsi,0))) *)
  0x05; 0xfa; 0x27; 0xa1; 0xea;
                           (* ADD (% eax) (Imm32 (word 3936430074)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0b;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 11)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x0c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,12))) *)
  0x05; 0x85; 0x30; 0xef; 0xd4;
                           (* ADD (% eax) (Imm32 (word 3572445317)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x10;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 16)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x18;        (* MOV (% eax) (Memop Doubleword (%% (rsi,24))) *)
  0x05; 0x05; 0x1d; 0x88; 0x04;
                           (* ADD (% eax) (Imm32 (word 76029189)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x17;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 23)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x24;        (* MOV (% eax) (Memop Doubleword (%% (rsi,36))) *)
  0x05; 0x39; 0xd0; 0xd4; 0xd9;
                           (* ADD (% eax) (Imm32 (word 3654602809)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x04;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 4)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x30;        (* MOV (% eax) (Memop Doubleword (%% (rsi,48))) *)
  0x05; 0xe5; 0x99; 0xdb; 0xe6;
                           (* ADD (% eax) (Imm32 (word 3873151461)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0b;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 11)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x3c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,60))) *)
  0x05; 0xf8; 0x7c; 0xa2; 0x1f;
                           (* ADD (% eax) (Imm32 (word 530742520)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x10;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 16)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x08;        (* MOV (% eax) (Memop Doubleword (%% (rsi,8))) *)
  0x05; 0x65; 0x56; 0xac; 0xc4;
                           (* ADD (% eax) (Imm32 (word 3299628645)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0x96;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 150))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xe5;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x17;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 23)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x06;              (* MOV (% eax) (Memop Doubleword (%% (rsi,0))) *)
  0x05; 0x43; 0x22; 0x29; 0xf4;
                           (* ADD (% eax) (Imm32 (word 4096336451)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x06;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 6)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x1c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,28))) *)
  0x05; 0x96; 0xff; 0x2a; 0x43;
                           (* ADD (% eax) (Imm32 (word 1126891414)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0a;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 10)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x38;        (* MOV (% eax) (Memop Doubleword (%% (rsi,56))) *)
  0x05; 0xa6; 0x23; 0x94; 0xab;
                           (* ADD (% eax) (Imm32 (word 2878612390)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0f;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 15)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x14;        (* MOV (% eax) (Memop Doubleword (%% (rsi,20))) *)
  0x05; 0x38; 0xa0; 0x93; 0xfc;
                           (* ADD (% eax) (Imm32 (word 4237533240)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x15;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 21)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x30;        (* MOV (% eax) (Memop Doubleword (%% (rsi,48))) *)
  0x05; 0xc2; 0x59; 0x5b; 0x65;
                           (* ADD (% eax) (Imm32 (word 1700485570)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x06;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 6)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x0c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,12))) *)
  0x05; 0x91; 0xcc; 0x0c; 0x8f;
                           (* ADD (% eax) (Imm32 (word 2399980689)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0a;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 10)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x28;        (* MOV (% eax) (Memop Doubleword (%% (rsi,40))) *)
  0x05; 0x7c; 0xf4; 0xef; 0xff;
                           (* ADD (% eax) (Imm32 (word 4293915772)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0f;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 15)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x04;        (* MOV (% eax) (Memop Doubleword (%% (rsi,4))) *)
  0x05; 0xd0; 0x5d; 0x84; 0x85;
                           (* ADD (% eax) (Imm32 (word 2240044496)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x15;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 21)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x20;        (* MOV (% eax) (Memop Doubleword (%% (rsi,32))) *)
  0x05; 0x4e; 0x7e; 0xa8; 0x6f;
                           (* ADD (% eax) (Imm32 (word 1873313358)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x06;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 6)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x3c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,60))) *)
  0x05; 0xdf; 0xe6; 0x2c; 0xfe;
                           (* ADD (% eax) (Imm32 (word 4264355551)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0a;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 10)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x18;        (* MOV (% eax) (Memop Doubleword (%% (rsi,24))) *)
  0x05; 0x13; 0x43; 0x01; 0xa3;
                           (* ADD (% eax) (Imm32 (word 2734768915)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0f;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 15)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x34;        (* MOV (% eax) (Memop Doubleword (%% (rsi,52))) *)
  0x05; 0xa0; 0x11; 0x08; 0x4e;
                           (* ADD (% eax) (Imm32 (word 1309151648)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x15;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 21)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0x8b; 0x46; 0x10;        (* MOV (% eax) (Memop Doubleword (%% (rsi,16))) *)
  0x05; 0x81; 0x7e; 0x53; 0xf7;
                           (* ADD (% eax) (Imm32 (word 4149444225)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe0;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm0) *)
  0xc5; 0xf9; 0x6f; 0xe9;  (* VMOVDQA (%_% xmm5) (%_% xmm1) *)
  0x62; 0xf3; 0x6d; 0x08; 0x25; 0xeb; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm2) (%_% xmm3) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x06;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 6)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xc1;  (* VPADDD (%_% xmm0) (%_% xmm4) (%_% xmm1) *)
  0x8b; 0x46; 0x2c;        (* MOV (% eax) (Memop Doubleword (%% (rsi,44))) *)
  0x05; 0x34; 0xf2; 0x3a; 0xbd;
                           (* ADD (% eax) (Imm32 (word 3174756916)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe3;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm3) *)
  0xc5; 0xf9; 0x6f; 0xe8;  (* VMOVDQA (%_% xmm5) (%_% xmm0) *)
  0x62; 0xf3; 0x75; 0x08; 0x25; 0xea; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm1) (%_% xmm2) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0a;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 10)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd8;  (* VPADDD (%_% xmm3) (%_% xmm4) (%_% xmm0) *)
  0x8b; 0x46; 0x08;        (* MOV (% eax) (Memop Doubleword (%% (rsi,8))) *)
  0x05; 0xba; 0xd2; 0xd7; 0x2a;
                           (* ADD (% eax) (Imm32 (word 718787258)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe2;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0x6f; 0xeb;  (* VMOVDQA (%_% xmm5) (%_% xmm3) *)
  0x62; 0xf3; 0x7d; 0x08; 0x25; 0xe9; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm0) (%_% xmm1) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x0f;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 15)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xd3;  (* VPADDD (%_% xmm2) (%_% xmm4) (%_% xmm3) *)
  0x8b; 0x46; 0x24;        (* MOV (% eax) (Memop Doubleword (%% (rsi,36))) *)
  0x05; 0x90; 0xd3; 0x86; 0xeb;
                           (* ADD (% eax) (Imm32 (word 3951481744)) *)
  0xc5; 0xf9; 0x6e; 0xe0;  (* VMOVD (%_% xmm4) (% eax) *)
  0xc5; 0xd9; 0xfe; 0xe1;  (* VPADDD (%_% xmm4) (%_% xmm4) (%_% xmm1) *)
  0xc5; 0xf9; 0x6f; 0xea;  (* VMOVDQA (%_% xmm5) (%_% xmm2) *)
  0x62; 0xf3; 0x65; 0x08; 0x25; 0xe8; 0xc6;
                           (* VPTERNLOGD (%_% xmm5) (%_% xmm3) (%_% xmm0) (Imm8 (word 198))
(Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfa; 0xe5;  (* VPSUBD (%_% xmm4) (%_% xmm4) (%_% xmm5) *)
  0x62; 0xf1; 0x5d; 0x08; 0x72; 0xcc; 0x15;
                           (* VPROLD (%_% xmm4) (%_% xmm4) (Imm8 (word 21)) (Evex_deco Unmasked No_brc) *)
  0xc5; 0xd9; 0xfe; 0xca;  (* VPADDD (%_% xmm1) (%_% xmm4) (%_% xmm2) *)
  0xc5; 0xf9; 0xfe; 0xc6;  (* VPADDD (%_% xmm0) (%_% xmm0) (%_% xmm6) *)
  0xc5; 0xf1; 0xfe; 0xcf;  (* VPADDD (%_% xmm1) (%_% xmm1) (%_% xmm7) *)
  0xc4; 0xc1; 0x69; 0xfe; 0xd0;
                           (* VPADDD (%_% xmm2) (%_% xmm2) (%_% xmm8) *)
  0xc4; 0xc1; 0x61; 0xfe; 0xd9;
                           (* VPADDD (%_% xmm3) (%_% xmm3) (%_% xmm9) *)
  0x48; 0x83; 0xc6; 0x40;  (* ADD (% rsi) (Imm8 (word 64)) *)
  0x48; 0xff; 0xca;        (* DEC (% rdx) *)
  0x0f; 0x85; 0x55; 0xf5; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294964565)) *)
  0xc5; 0xf9; 0x7e; 0x07;  (* VMOVD (Memop Doubleword (%% (rdi,0))) (%_% xmm0) *)
  0xc5; 0xf9; 0x7e; 0x4f; 0x04;
                           (* VMOVD (Memop Doubleword (%% (rdi,4))) (%_% xmm1) *)
  0xc5; 0xf9; 0x7e; 0x57; 0x08;
                           (* VMOVD (Memop Doubleword (%% (rdi,8))) (%_% xmm2) *)
  0xc5; 0xf9; 0x7e; 0x5f; 0x0c;
                           (* VMOVD (Memop Doubleword (%% (rdi,12))) (%_% xmm3) *)
  0xc3                     (* RET *)
];;

let md5_blocks_avx512vl_tmc = define_trimmed
  "md5_blocks_avx512vl_tmc" md5_blocks_avx512vl_mc;;
let MD5_BLOCKS_AVX512VL_EXEC = X86_MK_CORE_EXEC_RULE md5_blocks_avx512vl_tmc;;

(* ------------------------------------------------------------------------- *)
(* Simplifying the vector state. Each state word is in the low 32-bit lane   *)
(* of a register whose other lanes are zero, so after each instruction the   *)
(* register is rewritten to the form word_zx v with v a 32-bit expression.   *)
(* ------------------------------------------------------------------------- *)

let MD5_SUBWORD_NOT = end_itlist CONJ (map (fun k ->
  WORD_BLAST (subst [mk_small_numeral k,`k:num`]
   `!x:int128. word_subword (word_not x) (k,32):int32 =
               word_not(word_subword x (k,32))`)) [0;32;64;96]);;

let MD5_JOIN_ZERO = WORD_BLAST
 `(!a:int32. word_join (word 0:int32) a:int64 = word_zx a) /\
  (!a:int32. word_join (word 0:int64) (word_zx a:int64):int128 = word_zx a)`;;

let MD5_ZX_ZX = prove
 (`(!a:int32. word_zx(word_zx a:int128):int256 = word_zx a) /\
   (!a:int32. word_zx(word_zx a:int256):int128 = word_zx a) /\
   (!a:int32. word_zx(word_zx a:int64):int32 = a) /\
   (!a:int32. word_zx(word_zx a:int128):int32 = a) /\
   (!a:int32. word_zx(word_zx a:int256):int32 = a) /\
   (!a:int32. word_zx(word_zx(word_zx a:int256):int128):int32 = a) /\
   (!a:int32. word_zx a:int32 = a)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN CONV_TAC WORD_BLAST);;

let MD5_SIMD_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV WORD_SUBWORD_AND ORELSEC REWR_CONV WORD_SUBWORD_OR ORELSEC
    GEN_REWRITE_CONV I [MD5_SUBWORD_NOT] ORELSEC WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV THENC
  REWRITE_CONV[MD5_JOIN_ZERO; MD5_ZX_ZX; WORD_AND_0; WORD_OR_0; WORD_ADD_0];;

let MD5_SIMD_TAC =
  let simdable = can (term_match [] `read (Y:(x86state,int256)component) s = t`) in
  RULE_ASSUM_TAC(fun th ->
    if simdable(concl th) then CONV_RULE(RAND_CONV MD5_SIMD_CONV) th else th);;

(* ------------------------------------------------------------------------- *)
(* The vpternlogd forms of F, G, H and ~I for operands (B, C, D), as the     *)
(* simplification leaves them: the OR of the minterms selected by the        *)
(* immediate.                                                                *)
(* ------------------------------------------------------------------------- *)

let MD5_TERNLOG =
  let x = `x:int32` and y = `y:int32` and z = `z:int32` in
  let andw = `word_and:int32->int32->int32`
  and orw = `word_or:int32->int32->int32`
  and notw = `word_not:int32->int32` in
  let lit v b = if b then v else mk_comb(notw,v) in
  let minterm k =
    mk_binop andw (lit x (k land 4 <> 0))
     (mk_binop andw (lit y (k land 2 <> 0)) (lit z (k land 1 <> 0))) in
  let form imm =
    end_itlist (mk_binop orw)
     (map minterm (filter (fun k -> imm land (1 lsl k) <> 0) (0--7))) in
  let lemma (imm,rhs) =
    prove(list_mk_forall([x;y;z],mk_eq(form imm,rhs)),
          REWRITE_TAC[md5_F; md5_G; md5_H; md5_I] THEN CONV_TAC WORD_BLAST) in
  end_itlist CONJ (map lemma
   [0xca,`md5_F x y z`; 0xe4,`md5_G x y z`; 0x96,`md5_H x y z`;
    0xc6,`word_not(md5_I x y z)`]);;

(* ------------------------------------------------------------------------- *)
(* One step of the compression function, and its instance at step j with the *)
(* auxiliary function, message index, T[j] and shift evaluated.              *)
(* ------------------------------------------------------------------------- *)

let MD5_STEPS_SUC = prove
 (`!j x h.
     EL 0 (md5_steps (SUC j) x h) = EL 3 (md5_steps j x h) /\
     EL 1 (md5_steps (SUC j) x h) =
       word_add (EL 1 (md5_steps j x h))
        (word_rol
          (word_add
            (word_add
              (word_add (EL 0 (md5_steps j x h))
                 (md5_fun j (EL 1 (md5_steps j x h)) (EL 2 (md5_steps j x h))
                            (EL 3 (md5_steps j x h))))
              (md5_word x (md5_index j)))
            (EL j md5_T))
          (md5_shift j)) /\
     EL 2 (md5_steps (SUC j) x h) = EL 1 (md5_steps j x h) /\
     EL 3 (md5_steps (SUC j) x h) = EL 2 (md5_steps j x h)`,
  REWRITE_TAC[md5_steps; md5_step] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

let MD5_STEPS_SUC_CONV =
  REWRITE_CONV[md5_fun; md5_index; md5_shift; md5_T] THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV[] THENC DEPTH_CONV EL_CONV;;

let MD5_STEPS_INST j =
  CONV_RULE(ONCE_DEPTH_CONV NUM_SUC_CONV THENC MD5_STEPS_SUC_CONV)
   (SPECL [mk_small_numeral j; `x:512 word`; `g:int32 list`] MD5_STEPS_SUC);;

(* Before step 0: the state registers xmm0-xmm3 hold md5_steps 0 x g = g,  *)
(* restated so that each step rewrites only terms of the current state.    *)

let MD5_STEPS_START_TAC =
  let th = prove(`g = md5_steps 0 (x:512 word) g`, REWRITE_TAC[md5_steps])
  and regs = [`YMM0`; `YMM1`; `YMM2`; `YMM3`] in
  let state_reg tm =
    try let c = rand(rator(lhand tm)) in exists ((=) c) regs
    with Failure _ -> false in
  RULE_ASSUM_TAC(fun th' ->
    if state_reg(concl th') then ONCE_REWRITE_RULE[th] th' else th');;

(* ------------------------------------------------------------------------- *)
(* After the instructions of step j, whose result is in xmm((-j) mod 4):     *)
(* show it is word 1 of the state after j + 1 steps, then restate the other  *)
(* three state registers in terms of that state. The block is x and the      *)
(* state at its start is g.                                                  *)
(* ------------------------------------------------------------------------- *)

let MD5_STEP_CLOSE_TAC j =
  let inst = MD5_STEPS_INST j in
  let th0,ths = CONJ_PAIR inst in
  let th1,ths = CONJ_PAIR ths in
  let th2,th3 = CONJ_PAIR ths in
  let reg = mk_const("YMM"^string_of_int((4 - j mod 4) mod 4),[]) in
  let pat = mk_comb(mk_comb(`read:(x86state,int256)component->x86state->int256`,
                            reg),`s:x86state`) in
  FIRST_X_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    if can (term_match [] pat) l then
      let th' = CONV_RULE(RAND_CONV(RAND_CONV(REWRITE_CONV[MD5_TERNLOG]))) th in
      let e = rand(rand(concl th')) in
      let goal = mk_eq(e,lhs(concl th1)) in
      let eqth = prove(goal,
        CONV_TAC(RAND_CONV(REWR_CONV th1)) THEN
        CONV_TAC(RAND_CONV(REWR_CONV WORD_ADD_SYM)) THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC WORD_RULE) in
      ASSUME_TAC(REWRITE_RULE[eqth] th')
    else failwith "MD5_STEP_CLOSE_TAC") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM th0; GSYM th2; GSYM th3]);;

let MD5_READ_BLOCK = prove
 (`!m n (ms:(512 word) list) i s.
        read (memory :> bytes(m,64 * n)) s = num_of_wordlist ms /\
        LENGTH ms = n /\ i < n
        ==> read (memory :> bytes512(word_add m (word(64 * i)))) s =
            EL i ms`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:int64`; `n:num`; `64 * n`; `ms:(512 word) list`;
                 `s:x86state`] WORDLIST_FROM_MEMORY_EQ_ALT) THEN
  REWRITE_TAC[DIMINDEX_512] THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[EL_WORDLIST_FROM_MEMORY] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  REWRITE_TAC[BYTES512_WBYTES]);;

let LENGTH_MD5_STEPS = prove
 (`!n x h. LENGTH h = 4 ==> LENGTH(md5_steps n x h) = 4`,
  INDUCT_TAC THEN ASM_SIMP_TAC[md5_steps; LENGTH_MD5_STEP]);;

let LENGTH_MD5_BLOCKS = prove
 (`!l h. LENGTH h = 4 ==> LENGTH(md5_blocks h l) = 4`,
  LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[md5_blocks; md5_compress; LENGTH_MAP2; LENGTH_MD5_STEPS;
               MIN]);;

let MD5_LIST_4 = prove
 (`!l:A list. LENGTH l = 4 ==> [EL 0 l; EL 1 l; EL 2 l; EL 3 l] = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIST_EQ] THEN
  ASM_REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[]);;

let MD5_WORDS_OF_BLOCK =
  let th k = CONV_RULE(RAND_CONV NUM_REDUCE_CONV)
    (SPECL [`x:512 word`; mk_small_numeral k] md5_word) in
  end_itlist CONJ (map (GSYM o th) (0--15));;

let MD5_STATE_WORDS_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_list(lhand(concl th)) then
      let ths = map (fun k -> CONV_RULE(RAND_CONV EL_CONV)
                       (SYM(AP_TERM (mk_comb(`EL:num->int32 list->int32`,
                                             mk_small_numeral k)) th)))
                    (0--3) in
      MAP_EVERY (ASSUME_TAC o SYM) ths
    else failwith "MD5_STATE_WORDS_TAC");;

let MD5_BODY_STEP_TAC j =
  MAP_EVERY (fun k -> X86_STEPS_TAC MD5_BLOCKS_AVX512VL_EXEC [k] THEN
                      MD5_SIMD_TAC)
            ((5 + 9 * j) -- (13 + 9 * j)) THEN
  MD5_STEP_CLOSE_TAC j;;

(* ------------------------------------------------------------------------- *)
(* The core correctness theorem.                                             *)
(* ------------------------------------------------------------------------- *)

let MD5_BLOCKS_AVX512VL_CORRECT = prove
 (`!st data n h ms pc.
    nonoverlapping (word pc,0xadb) (st,16) /\ LENGTH ms = val n
    ==> ensures x86
         (\s. bytes_loaded s (word pc) (BUTLAST md5_blocks_avx512vl_tmc) /\
              read RIP s = word pc /\
              C_ARGUMENTS [st; data; n] s /\
              wordlist_from_memory(st,4) s = h /\
              read (memory :> bytes(data,64 * val n)) s = num_of_wordlist ms)
         (\s. read RIP s = word(pc + 0xada) /\
              wordlist_from_memory(st,4) s = md5_blocks h ms)
         (MAYCHANGE [RIP; RAX; RSI; RDX] ,, MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [events] ,,
          MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                     ZMM8; ZMM9] ,,
          MAYCHANGE [memory :> bytes(st,16)])`,
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `data:int64`; `n:int64`; `h:int32 list`;
    `ms:(512 word) list`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
              fst MD5_BLOCKS_AVX512VL_EXEC] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[WORDLIST_FROM_MEMORY_CONV
   `wordlist_from_memory(st,4) s:int32 list`] THEN

  (*** The state is four words, so h has length 4 ***)

  ASM_CASES_TAC `LENGTH(h:int32 list) = 4` THENL
   [ALL_TAC;
    ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:int32 list->num` o
                  check (is_list o lhand o concl)) THEN
    REWRITE_TAC[LENGTH] THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC] THEN

  (*** No blocks ***)

  ASM_CASES_TAC `val(n:int64) = 0` THENL
   [SUBGOAL_THEN `ms:(512 word) list = []` SUBST1_TAC THENL
     [ASM_MESON_TAC[LENGTH_EQ_NIL]; ALL_TAC] THEN
    REWRITE_TAC[md5_blocks] THEN
    SUBGOAL_THEN `n:int64 = word 0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
    X86_SIM_TAC MD5_BLOCKS_AVX512VL_EXEC (1--2);
    ALL_TAC] THEN

  (*** The loop over blocks; xmm0-xmm3 hold the state after i blocks ***)

  ENSURES_WHILE_PUP_TAC `val(n:int64)` `pc + 0x1c` `pc + 0xac1`
   `\i s. (read RDI s = st /\ read RSI s = word_add data (word(64 * i)) /\
           read RDX s = word(val(n:int64) - i) /\
           read (memory :> bytes(data,64 * val n)) s = num_of_wordlist ms /\
           read YMM0 s = word_zx(EL 0 (md5_blocks h (SUB_LIST(0,i) ms))) /\
           read YMM1 s = word_zx(EL 1 (md5_blocks h (SUB_LIST(0,i) ms))) /\
           read YMM2 s = word_zx(EL 2 (md5_blocks h (SUB_LIST(0,i) ms))) /\
           read YMM3 s = word_zx(EL 3 (md5_blocks h (SUB_LIST(0,i) ms)))) /\
          (read ZF s <=> i = val n)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;

    (*** Entry: load the state ***)

    REWRITE_TAC[SUB_LIST_CLAUSES; md5_blocks; MULT_CLAUSES; WORD_ADD_0;
                SUB_0] THEN
    ENSURES_INIT_TAC "s0" THEN MD5_STATE_WORDS_TAC THEN
    X86_STEPS_TAC MD5_BLOCKS_AVX512VL_EXEC (1--6) THEN MD5_SIMD_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_VAL];

    (*** One block: g is the state before it and x the block ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `md5_blocks h (SUB_LIST(0,i+1) ms) =
      md5_compress (md5_blocks h (SUB_LIST(0,i) ms)) (EL i ms)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[SUB_LIST_SPLIT; SUB_LIST_1; ADD_CLAUSES;
                      MD5_BLOCKS_APPEND; md5_blocks];
      ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(md5_blocks h (SUB_LIST(0,i) ms)) = 4` MP_TAC THENL
     [ASM_SIMP_TAC[LENGTH_MD5_BLOCKS]; ALL_TAC] THEN
    ABBREV_TAC `g = md5_blocks h (SUB_LIST(0,i) ms)` THEN
    ABBREV_TAC `x = EL i (ms:(512 word)list)` THEN DISCH_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(ISPECL [`data:int64`; `val(n:int64)`; `ms:(512 word)list`; `i:num`;
                   `s0:x86state`] MD5_READ_BLOCK) THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(LAND_CONV(READ_MEMORY_SPLIT_CONV 4)) THEN
    CONV_TAC(LAND_CONV(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV THENC
                       NUM_REDUCE_CONV)) THEN
    REWRITE_TAC[MD5_WORDS_OF_BLOCK] THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    STRIP_TAC THEN
    X86_STEPS_TAC MD5_BLOCKS_AVX512VL_EXEC (1--4) THEN MD5_SIMD_TAC THEN
    MD5_STEPS_START_TAC THEN
    MAP_EVERY MD5_BODY_STEP_TAC (0--63) THEN
    X86_STEPS_TAC MD5_BLOCKS_AVX512VL_EXEC (581--586) THEN MD5_SIMD_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[md5_compress; EL_MAP2; LENGTH_MD5_STEPS; ARITH] THEN
    REWRITE_TAC[ARITH_RULE `64 * (i + 1) = 64 * i + 64`; WORD_ADD;
                WORD_ADD_ASSOC] THEN
    SUBGOAL_THEN `word_sub (word (val(n:int64) - i)) (word 1):int64 =
                  word (val n - (i + 1))` SUBST1_TAC THENL
     [REWRITE_TAC[WORD_RULE
       `word_sub x (word 1):int64 = y <=> x = word_add y (word 1)`] THEN
      REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      MP_TAC(SPEC `n:int64` VAL_BOUND_64) THEN
      SIMP_TAC[MOD_LT; ARITH_RULE `n < 2 EXP 64 ==> n - (i + 1) < 2 EXP 64`] THEN
      ASM_ARITH_TAC];

    (*** The back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    X86_SIM_TAC MD5_BLOCKS_AVX512VL_EXEC [1];

    (*** Exit: store the state ***)

    X86_SIM_TAC MD5_BLOCKS_AVX512VL_EXEC (1--5) THEN
    REWRITE_TAC[MD5_ZX_ZX] THEN
    ASM_SIMP_TAC[MD5_LIST_4; LENGTH_MD5_BLOCKS] THEN
    UNDISCH_TAC `LENGTH(ms:(512 word)list) = val(n:int64)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUB_LIST_LENGTH]]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine.                                            *)
(* ------------------------------------------------------------------------- *)

let MD5_TWEAK_CONV =
  REWRITE_CONV[WORDLIST_FROM_MEMORY] THENC
  ONCE_DEPTH_CONV DIMINDEX_CONV THENC ONCE_DEPTH_CONV NUM_MULT_CONV;;

let MD5_BLOCKS_AVX512VL_NOIBT_SUBROUTINE_CORRECT = prove
 (`!st data n h ms pc stackpointer returnaddress.
    nonoverlapping (word pc,LENGTH md5_blocks_avx512vl_tmc) (st,16) /\
    nonoverlapping (stackpointer,8) (st,16) /\
    LENGTH ms = val n
    ==> ensures x86
         (\s. bytes_loaded s (word pc) md5_blocks_avx512vl_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [st; data; n] s /\
              wordlist_from_memory(st,4) s = h /\
              read (memory :> bytes(data,64 * val n)) s = num_of_wordlist ms)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(st,4) s = md5_blocks h ms)
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(st,16)])`,
  CONV_TAC MD5_TWEAK_CONV THEN
  X86_PROMOTE_RETURN_NOSTACK_TAC md5_blocks_avx512vl_tmc
    (CONV_RULE MD5_TWEAK_CONV MD5_BLOCKS_AVX512VL_CORRECT));;

let MD5_BLOCKS_AVX512VL_SUBROUTINE_CORRECT = prove
 (`!st data n h ms pc stackpointer returnaddress.
    nonoverlapping (word pc,LENGTH md5_blocks_avx512vl_mc) (st,16) /\
    nonoverlapping (stackpointer,8) (st,16) /\
    LENGTH ms = val n
    ==> ensures x86
         (\s. bytes_loaded s (word pc) md5_blocks_avx512vl_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [st; data; n] s /\
              wordlist_from_memory(st,4) s = h /\
              read (memory :> bytes(data,64 * val n)) s = num_of_wordlist ms)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(st,4) s = md5_blocks h ms)
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(st,16)])`,
  CONV_TAC MD5_TWEAK_CONV THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
   (CONV_RULE MD5_TWEAK_CONV MD5_BLOCKS_AVX512VL_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Correctness of the Windows ABI version, which also saves xmm6-xmm9.       *)
(* ------------------------------------------------------------------------- *)

let md5_blocks_avx512vl_windows_mc = define_from_elf
  "md5_blocks_avx512vl_windows_mc" "x86/md5/md5_blocks_avx512vl.obj";;

let md5_blocks_avx512vl_windows_tmc = define_trimmed
  "md5_blocks_avx512vl_windows_tmc" md5_blocks_avx512vl_windows_mc;;

let MD5_BLOCKS_AVX512VL_WINDOWS_EXEC =
  X86_MK_EXEC_RULE md5_blocks_avx512vl_windows_tmc;;

let MD5_BLOCKS_AVX512VL_NOIBT_WINDOWS_SUBROUTINE_CORRECT = prove
 (`!st data n h ms pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 80),80))
        [(word pc,LENGTH md5_blocks_avx512vl_windows_tmc);
         (data,64 * val n)] /\
    ALL (nonoverlapping (st,16))
        [(word pc,LENGTH md5_blocks_avx512vl_windows_tmc);
         (word_sub stackpointer (word 80),88)] /\
    LENGTH ms = val n
    ==> ensures x86
         (\s. bytes_loaded s (word pc) md5_blocks_avx512vl_windows_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [st; data; n] s /\
              wordlist_from_memory(st,4) s = h /\
              read (memory :> bytes(data,64 * val n)) s = num_of_wordlist ms)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(st,4) s = md5_blocks h ms)
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(st,16);
                     memory :> bytes(word_sub stackpointer (word 80),80)])`,
  REPLICATE_TAC 6 GEN_TAC THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[fst MD5_BLOCKS_AVX512VL_WINDOWS_EXEC] THEN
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

  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM [YMM6;YMM7;YMM8;YMM9]) THEN

  GHOST_INTRO_TAC `init_ymm6:int256` `read YMM6` THEN
  GHOST_INTRO_TAC `init_ymm7:int256` `read YMM7` THEN
  GHOST_INTRO_TAC `init_ymm8:int256` `read YMM8` THEN
  GHOST_INTRO_TAC `init_ymm9:int256` `read YMM9` THEN

  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN

  CONV_TAC MD5_TWEAK_CONV THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC MD5_BLOCKS_AVX512VL_WINDOWS_EXEC (1--10) THEN

  MP_TAC(SPECL
   [`st:int64`; `data:int64`; `n:int64`; `h:int32 list`;
    `ms:(512 word) list`; `pc + 44`]
   MD5_BLOCKS_AVX512VL_CORRECT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  CONV_TAC MD5_TWEAK_CONV THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN

  X86_BIGSTEP_TAC MD5_BLOCKS_AVX512VL_WINDOWS_EXEC "s11" THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
     (BYTES_LOADED_SUBPROGRAM_RULE md5_blocks_avx512vl_windows_tmc
     (REWRITE_RULE[BUTLAST_CLAUSES]
      (AP_TERM `BUTLAST:byte list->byte list` md5_blocks_avx512vl_tmc))
     44));
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV))] THEN

  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s11`;
    `ymm7_epilog = read YMM7 s11`;
    `ymm8_epilog = read YMM8 s11`;
    `ymm9_epilog = read YMM9 s11`] THEN

  X86_STEPS_TAC MD5_BLOCKS_AVX512VL_WINDOWS_EXEC (12--19) THEN

  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let MD5_BLOCKS_AVX512VL_WINDOWS_SUBROUTINE_CORRECT = prove
 (`!st data n h ms pc stackpointer returnaddress.
    ALL (nonoverlapping (word_sub stackpointer (word 80),80))
        [(word pc,LENGTH md5_blocks_avx512vl_windows_mc);
         (data,64 * val n)] /\
    ALL (nonoverlapping (st,16))
        [(word pc,LENGTH md5_blocks_avx512vl_windows_mc);
         (word_sub stackpointer (word 80),88)] /\
    LENGTH ms = val n
    ==> ensures x86
         (\s. bytes_loaded s (word pc) md5_blocks_avx512vl_windows_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [st; data; n] s /\
              wordlist_from_memory(st,4) s = h /\
              read (memory :> bytes(data,64 * val n)) s = num_of_wordlist ms)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              wordlist_from_memory(st,4) s = md5_blocks h ms)
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(st,16);
                     memory :> bytes(word_sub stackpointer (word 80),80)])`,
  CONV_TAC MD5_TWEAK_CONV THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
   (CONV_RULE MD5_TWEAK_CONV
     MD5_BLOCKS_AVX512VL_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "md5_blocks_avx512vl" subroutine_signatures)
    MD5_BLOCKS_AVX512VL_CORRECT
    MD5_BLOCKS_AVX512VL_EXEC;;

(* Only the addresses matter for safety, so drop the vector values to keep
   the symbolic state of the 587-instruction loop body small. *)

let MD5_DROP_SIMD_TAC =
  let tys = [`:int512`; `:int256`; `:int128`] in
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    let c = concl th in is_eq c && mem (type_of (lhs c)) tys);;

let MD5_BLOCKS_AVX512VL_SAFE = time prove
 (`exists f_events.
     forall e st data n (ms:(512 word) list) pc.
         nonoverlapping (word pc,2779) (st,16) /\ LENGTH ms = val n
         ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST md5_blocks_avx512vl_tmc) /\
                  read RIP s = word pc /\
                  C_ARGUMENTS [st; data; n] s /\
                  read events s = e)
             (\s. read RIP s = word (pc + 2778) /\
                  (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events data st n pc /\
                       memaccess_inbounds e2 [st,16; data,(64 * val n) * 1]
                       [st,16]))
             (MAYCHANGE [RIP; RAX; RSI; RDX] ,, MAYCHANGE SOME_FLAGS ,,
              MAYCHANGE [events] ,,
              MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                         ZMM8; ZMM9] ,,
              MAYCHANGE [memory :> bytes (st,16)])`,
  ASSERT_CONCL_TAC full_spec THEN
  CONCRETIZE_F_EVENTS_TAC
    `\(data:int64) (st:int64) (n:int64) (pc:num).
      if val n = 0 then f_ev_0 data st n pc
      else APPEND (f_ev_post data st n pc)
             (APPEND (ENUMERATEL (val n) (f_ev_loop data st n pc))
                     (f_ev_pre data st n pc)) :(uarch_event) list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `val(n:int64) = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    X86_SIM_TAC MD5_BLOCKS_AVX512VL_EXEC (1--2) THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;
    ASM_REWRITE_TAC[]] THEN

  ENSURES_EVENTS_WHILE_UP2_TAC `val(n:int64)` `pc + 0x1c` `pc + 0xac7`
   `\i s. read RDI s = st /\
          read RSI s = word_add data (word(64 * i)) /\
          read RDX s = word_sub n (word i)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X86_SIM_TAC MD5_BLOCKS_AVX512VL_EXEC (1--6) THEN
    REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; WORD_SUB_0] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;
    ALL_TAC;
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC MD5_BLOCKS_AVX512VL_EXEC (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC] THEN

  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  MAP_EVERY (fun k -> X86_STEPS_TAC MD5_BLOCKS_AVX512VL_EXEC [k] THEN
                      MD5_DROP_SIMD_TAC) (1--587) THEN
  SUBGOAL_THEN
   `word_sub (word_sub n (word i)) (word 1):int64 = word_sub n (word(i+1))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub n (word(i+1)):int64) = 0 <=> ~(i + 1 < val n)`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
    MP_TAC(ISPEC `n:int64` VAL_BOUND_64) THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < n /\ n < m ==> i + 1 < m`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN
  CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; ALL_TAC] THEN
  CONJ_TAC THENL [FULL_UNIFY_F_EVENTS_TAC; ALL_TAC] THEN
  REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[memaccess_inbounds; memaccess_inbounds_def;
                ALL; EX; FST; SND] THEN
    REPEAT CONJ_TAC THEN
    REPEAT ((DISJ1_TAC THEN CONTAINED_ASM_TAC) ORELSE DISJ2_TAC ORELSE
            CONTAINED_ASM_TAC) THEN NO_TAC;
    UNDISCH_TAC
     `memaccess_inbounds e2 [st:int64,16; data:int64,(64 * val(n:int64)) * 1]
                         [st,16]` THEN
    ASM_REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND]]);;

let MD5_BLOCKS_AVX512VL_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
     forall e st data n (ms:(512 word) list) pc stackpointer returnaddress.
         nonoverlapping (word pc,LENGTH md5_blocks_avx512vl_tmc) (st,16) /\
         nonoverlapping (stackpointer,8) (st,16) /\
         LENGTH ms = val n
         ==> ensures x86
             (\s. bytes_loaded s (word pc) md5_blocks_avx512vl_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [st; data; n] s /\
                  read events s = e)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events data st n pc stackpointer returnaddress /\
                       memaccess_inbounds e2
                         [st,16; data,(64 * val n) * 1; stackpointer,8]
                         [st,16]))
             (\s s'. true)`,
  X86_PROMOTE_RETURN_NOSTACK_TAC md5_blocks_avx512vl_tmc
    MD5_BLOCKS_AVX512VL_SAFE THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let MD5_BLOCKS_AVX512VL_SUBROUTINE_SAFE = time prove
 (`exists f_events.
     forall e st data n (ms:(512 word) list) pc stackpointer returnaddress.
         nonoverlapping (word pc,LENGTH md5_blocks_avx512vl_mc) (st,16) /\
         nonoverlapping (stackpointer,8) (st,16) /\
         LENGTH ms = val n
         ==> ensures x86
             (\s. bytes_loaded s (word pc) md5_blocks_avx512vl_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [st; data; n] s /\
                  read events s = e)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events data st n pc stackpointer returnaddress /\
                       memaccess_inbounds e2
                         [st,16; data,(64 * val n) * 1; stackpointer,8]
                         [st,16]))
             (\s s'. true)`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE MD5_BLOCKS_AVX512VL_NOIBT_SUBROUTINE_SAFE));;

let MD5_BLOCKS_AVX512VL_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
     forall e st data n (ms:(512 word) list) pc stackpointer returnaddress.
         ALL (nonoverlapping (word_sub stackpointer (word 80),80))
             [(word pc,LENGTH md5_blocks_avx512vl_windows_tmc);
              (data,64 * val n)] /\
         ALL (nonoverlapping (st,16))
             [(word pc,LENGTH md5_blocks_avx512vl_windows_tmc);
              (word_sub stackpointer (word 80),88)] /\
         LENGTH ms = val n
         ==> ensures x86
             (\s. bytes_loaded s (word pc) md5_blocks_avx512vl_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [st; data; n] s /\
                  read events s = e)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events data st n pc
                              (word_sub stackpointer (word 80)) returnaddress /\
                       memaccess_inbounds e2
                         [st,16; data,(64 * val n) * 1;
                          word_sub stackpointer (word 80),88]
                         [st,16; word_sub stackpointer (word 80),80]))
             (MAYCHANGE [RSP] ,,
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(st,16);
                         memory :> bytes(word_sub stackpointer (word 80),80)])`,
  ASSUME_CALLEE_SAFETY_TAC MD5_BLOCKS_AVX512VL_SAFE "H_subth" THEN
  META_EXISTS_TAC THEN
  REPLICATE_TAC 6 GEN_TAC THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[fst MD5_BLOCKS_AVX512VL_WINDOWS_EXEC] THEN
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

  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM [YMM6;YMM7;YMM8;YMM9]) THEN

  GHOST_INTRO_TAC `init_ymm6:int256` `read YMM6` THEN
  GHOST_INTRO_TAC `init_ymm7:int256` `read YMM7` THEN
  GHOST_INTRO_TAC `init_ymm8:int256` `read YMM8` THEN
  GHOST_INTRO_TAC `init_ymm9:int256` `read YMM9` THEN

  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN

  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC MD5_BLOCKS_AVX512VL_WINDOWS_EXEC (1--10) THEN

  W(fun (asl,w) ->
    let current_events = filter_map (fun (_,ath) -> let t = concl ath in
      if is_eq t && is_read_events (lhs t) then Some (rhs t)
      else None) asl in
    if length current_events <> 1
    then failwith "More than 'read events .. = ..?'"
    else
      REMOVE_THEN "H_subth"
        (MP_TAC o SPECL [hd current_events; `st:int64`; `data:int64`;
                         `n:int64`; `ms:(512 word) list`; `pc + 44`])) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN

  X86_BIGSTEP_TAC MD5_BLOCKS_AVX512VL_WINDOWS_EXEC "s11" THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
     (BYTES_LOADED_SUBPROGRAM_RULE md5_blocks_avx512vl_windows_tmc
     (REWRITE_RULE[BUTLAST_CLAUSES]
      (AP_TERM `BUTLAST:byte list->byte list` md5_blocks_avx512vl_tmc))
     44));
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV))] THEN

  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s11`;
    `ymm7_epilog = read YMM7 s11`;
    `ymm8_epilog = read YMM8 s11`;
    `ymm9_epilog = read YMM9 s11`] THEN

  X86_STEPS_TAC MD5_BLOCKS_AVX512VL_WINDOWS_EXEC (12--19) THEN

  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [DISCHARGE_SAFETY_PROPERTY_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let MD5_BLOCKS_AVX512VL_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
     forall e st data n (ms:(512 word) list) pc stackpointer returnaddress.
         ALL (nonoverlapping (word_sub stackpointer (word 80),80))
             [(word pc,LENGTH md5_blocks_avx512vl_windows_mc);
              (data,64 * val n)] /\
         ALL (nonoverlapping (st,16))
             [(word pc,LENGTH md5_blocks_avx512vl_windows_mc);
              (word_sub stackpointer (word 80),88)] /\
         LENGTH ms = val n
         ==> ensures x86
             (\s. bytes_loaded s (word pc) md5_blocks_avx512vl_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [st; data; n] s /\
                  read events s = e)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events data st n pc
                              (word_sub stackpointer (word 80)) returnaddress /\
                       memaccess_inbounds e2
                         [st,16; data,(64 * val n) * 1;
                          word_sub stackpointer (word 80),88]
                         [st,16; word_sub stackpointer (word 80),80]))
             (MAYCHANGE [RSP] ,,
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(st,16);
                         memory :> bytes(word_sub stackpointer (word 80),80)])`,
  MATCH_ACCEPT_TAC
   (ADD_IBT_RULE MD5_BLOCKS_AVX512VL_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
