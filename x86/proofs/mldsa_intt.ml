(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* ML-DSA Inverse number theoretic transform.                                *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/mlkem_mldsa.ml";;
needs "common/int_linear.ml";;

(*** print_literal_from_elf "x86/mldsa/mldsa_intt.o";;
 ***)

let mldsa_intt_mc = define_assert_from_elf "mldsa_intt_mc" "x86/mldsa/mldsa_intt.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0xc5; 0xfd; 0x6f; 0x06;  (* VMOVDQA (%_% ymm0) (Memop Word256 (%% (rsi,0))) *)
  0xc5; 0xfd; 0x6f; 0x27;  (* VMOVDQA (%_% ymm4) (Memop Word256 (%% (rdi,0))) *)
  0xc5; 0xfd; 0x6f; 0x6f; 0x20;
                           (* VMOVDQA (%_% ymm5) (Memop Word256 (%% (rdi,32))) *)
  0xc5; 0xfd; 0x6f; 0x77; 0x40;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rdi,64))) *)
  0xc5; 0xfd; 0x6f; 0x7f; 0x60;
                           (* VMOVDQA (%_% ymm7) (Memop Word256 (%% (rdi,96))) *)
  0xc5; 0x7d; 0x6f; 0x87; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rdi,128))) *)
  0xc5; 0x7d; 0x6f; 0x8f; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm9) (Memop Word256 (%% (rdi,160))) *)
  0xc5; 0x7d; 0x6f; 0x97; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdi,192))) *)
  0xc5; 0x7d; 0x6f; 0x9f; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm11) (Memop Word256 (%% (rdi,224))) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x00; 0x05; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,1280))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0xa0; 0x09; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2464))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x55; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe5;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x80; 0x04; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,1152))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x20; 0x09; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2336))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x45; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm6) *)
  0xc5; 0xcd; 0xfe; 0xf7;  (* VPADDD (%_% ymm6) (%_% ymm6) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x00; 0x04; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,1024))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0xa0; 0x08; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2208))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x35; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc1;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm9) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x80; 0x03; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,896))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x20; 0x08; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2080))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm10) *)
  0xc4; 0x41; 0x2d; 0xfe; 0xd3;
                           (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x00; 0x03; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,768))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0xa0; 0x07; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1952))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x4d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm6) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe6;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xf4;
                           (* VMOVSHDUP (%_% ymm6) (%_% ymm12) *)
  0xc4; 0x62; 0x4d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm6) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xf5;
                           (* VPSUBD (%_% ymm6) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm5) *)
  0xc5; 0xd5; 0xfe; 0xef;  (* VPADDD (%_% ymm5) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x80; 0x02; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,640))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x20; 0x07; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1824))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc2;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm10) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm9) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcb;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x00; 0x02; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,512))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0xa0; 0x06; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1696))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x3d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xbd; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x35; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xb5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x2d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm6) *)
  0xc5; 0xad; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm10) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe7;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm7) *)
  0xc5; 0xa5; 0xfe; 0xff;  (* VPADDD (%_% ymm7) (%_% ymm11) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0xfe; 0x12; 0xdd;  (* VMOVSLDUP (%_% ymm3) (%_% ymm5) *)
  0xc4; 0xe3; 0x5d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm4) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xdd; 0x73; 0xd4; 0x20;
                           (* VPSRLQ (%_% ymm4) (%_% ymm4) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x5d; 0x02; 0xed; 0xaa;
                           (* VPBLENDD (%_% ymm5) (%_% ymm4) (%_% ymm5) (Imm8 (word 170)) *)
  0xc5; 0xfe; 0x12; 0xe7;  (* VMOVSLDUP (%_% ymm4) (%_% ymm7) *)
  0xc4; 0xe3; 0x4d; 0x02; 0xe4; 0xaa;
                           (* VPBLENDD (%_% ymm4) (%_% ymm6) (%_% ymm4) (Imm8 (word 170)) *)
  0xc5; 0xcd; 0x73; 0xd6; 0x20;
                           (* VPSRLQ (%_% ymm6) (%_% ymm6) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x4d; 0x02; 0xff; 0xaa;
                           (* VPBLENDD (%_% ymm7) (%_% ymm6) (%_% ymm7) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x7e; 0x12; 0xf1;
                           (* VMOVSLDUP (%_% ymm6) (%_% ymm9) *)
  0xc4; 0xe3; 0x3d; 0x02; 0xf6; 0xaa;
                           (* VPBLENDD (%_% ymm6) (%_% ymm8) (%_% ymm6) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x3d; 0x73; 0xd0; 0x20;
                           (* VPSRLQ (%_% ymm8) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x3d; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm9) (%_% ymm8) (%_% ymm9) (Imm8 (word 170)) *)
  0xc4; 0x41; 0x7e; 0x12; 0xc3;
                           (* VMOVSLDUP (%_% ymm8) (%_% ymm11) *)
  0xc4; 0x43; 0x2d; 0x02; 0xc0; 0xaa;
                           (* VPBLENDD (%_% ymm8) (%_% ymm10) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x2d; 0x73; 0xd2; 0x20;
                           (* VPSRLQ (%_% ymm10) (%_% ymm10) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x2d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm11) (%_% ymm10) (%_% ymm11) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x8e; 0x80; 0x01; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm1) (Memop Word256 (%% (rsi,384))) (Imm8 (word 27)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x96; 0x20; 0x06; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm2) (Memop Word256 (%% (rsi,1568))) (Imm8 (word 27)) *)
  0xc5; 0x55; 0xfa; 0xe3;  (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm3) *)
  0xc5; 0xe5; 0xfe; 0xdd;  (* VPADDD (%_% ymm3) (%_% ymm3) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe7;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x35; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm6) *)
  0xc5; 0xb5; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm9) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc3;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x65; 0x6c; 0xd4;  (* VPUNPCKLQDQ (%_% ymm10) (%_% ymm3) (%_% ymm4) *)
  0xc5; 0xe5; 0x6d; 0xe4;  (* VPUNPCKHQDQ (%_% ymm4) (%_% ymm3) (%_% ymm4) *)
  0xc4; 0xc1; 0x4d; 0x6c; 0xd8;
                           (* VPUNPCKLQDQ (%_% ymm3) (%_% ymm6) (%_% ymm8) *)
  0xc4; 0x41; 0x4d; 0x6d; 0xc0;
                           (* VPUNPCKHQDQ (%_% ymm8) (%_% ymm6) (%_% ymm8) *)
  0xc5; 0xd5; 0x6c; 0xf7;  (* VPUNPCKLQDQ (%_% ymm6) (%_% ymm5) (%_% ymm7) *)
  0xc5; 0xd5; 0x6d; 0xff;  (* VPUNPCKHQDQ (%_% ymm7) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0xc1; 0x35; 0x6c; 0xeb;
                           (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x41; 0x35; 0x6d; 0xdb;
                           (* VPUNPCKHQDQ (%_% ymm11) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x8e; 0x00; 0x01; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm1) (Memop Word256 (%% (rsi,256))) (Imm8 (word 27)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x96; 0xa0; 0x05; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm2) (Memop Word256 (%% (rsi,1440))) (Imm8 (word 27)) *)
  0xc4; 0x41; 0x5d; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm4) (%_% ymm10) *)
  0xc5; 0x2d; 0xfe; 0xd4;  (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm4) (%_% ymm12) *)
  0xc4; 0x62; 0x5d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm4) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm4) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x3d; 0xfa; 0xe3;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm3) *)
  0xc5; 0xbd; 0xfe; 0xdb;  (* VPADDD (%_% ymm3) (%_% ymm8) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm6) *)
  0xc5; 0xcd; 0xfe; 0xf7;  (* VPADDD (%_% ymm6) (%_% ymm6) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm5) *)
  0xc5; 0xa5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm11) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x63; 0x2d; 0x46; 0xcb; 0x20;
                           (* VPERM2I128 (%_% ymm9) (%_% ymm10) (%_% ymm3) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x2d; 0x46; 0xdb; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm10) (%_% ymm3) (Imm8 (word 49)) *)
  0xc4; 0x63; 0x4d; 0x46; 0xd5; 0x20;
                           (* VPERM2I128 (%_% ymm10) (%_% ymm6) (%_% ymm5) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x4d; 0x46; 0xed; 0x31;
                           (* VPERM2I128 (%_% ymm5) (%_% ymm6) (%_% ymm5) (Imm8 (word 49)) *)
  0xc4; 0xc3; 0x5d; 0x46; 0xf0; 0x20;
                           (* VPERM2I128 (%_% ymm6) (%_% ymm4) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x5d; 0x46; 0xc0; 0x31;
                           (* VPERM2I128 (%_% ymm8) (%_% ymm4) (%_% ymm8) (Imm8 (word 49)) *)
  0xc4; 0xc3; 0x45; 0x46; 0xe3; 0x20;
                           (* VPERM2I128 (%_% ymm4) (%_% ymm7) (%_% ymm11) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x45; 0x46; 0xdb; 0x31;
                           (* VPERM2I128 (%_% ymm11) (%_% ymm7) (%_% ymm11) (Imm8 (word 49)) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x9c; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,156))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x3c; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1340))) *)
  0xc4; 0x41; 0x65; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm3) (%_% ymm9) *)
  0xc5; 0x35; 0xfe; 0xcb;  (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm3) (%_% ymm12) *)
  0xc4; 0x62; 0x65; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm3) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm3) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x55; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm10) *)
  0xc5; 0x2d; 0xfe; 0xd5;  (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x3d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm6) *)
  0xc5; 0xbd; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm8) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm4) *)
  0xc5; 0xa5; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm11) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x7d; 0x7f; 0x0f;  (* VMOVDQA (Memop Word256 (%% (rdi,0))) (%_% ymm9) *)
  0xc5; 0x7d; 0x7f; 0x57; 0x20;
                           (* VMOVDQA (Memop Word256 (%% (rdi,32))) (%_% ymm10) *)
  0xc5; 0xfd; 0x7f; 0x77; 0x40;
                           (* VMOVDQA (Memop Word256 (%% (rdi,64))) (%_% ymm6) *)
  0xc5; 0xfd; 0x7f; 0x67; 0x60;
                           (* VMOVDQA (Memop Word256 (%% (rdi,96))) (%_% ymm4) *)
  0xc5; 0xfd; 0x7f; 0x9f; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,128))) (%_% ymm3) *)
  0xc5; 0xfd; 0x7f; 0xaf; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,160))) (%_% ymm5) *)
  0xc5; 0x7d; 0x7f; 0x87; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,192))) (%_% ymm8) *)
  0xc5; 0x7d; 0x7f; 0x9f; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,224))) (%_% ymm11) *)
  0xc5; 0xfd; 0x6f; 0xa7; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm4) (Memop Word256 (%% (rdi,256))) *)
  0xc5; 0xfd; 0x6f; 0xaf; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm5) (Memop Word256 (%% (rdi,288))) *)
  0xc5; 0xfd; 0x6f; 0xb7; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rdi,320))) *)
  0xc5; 0xfd; 0x6f; 0xbf; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm7) (Memop Word256 (%% (rdi,352))) *)
  0xc5; 0x7d; 0x6f; 0x87; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rdi,384))) *)
  0xc5; 0x7d; 0x6f; 0x8f; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm9) (Memop Word256 (%% (rdi,416))) *)
  0xc5; 0x7d; 0x6f; 0x97; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdi,448))) *)
  0xc5; 0x7d; 0x6f; 0x9f; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm11) (Memop Word256 (%% (rdi,480))) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xe0; 0x04; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,1248))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x80; 0x09; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2432))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x55; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe5;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x60; 0x04; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,1120))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x00; 0x09; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2304))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x45; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm6) *)
  0xc5; 0xcd; 0xfe; 0xf7;  (* VPADDD (%_% ymm6) (%_% ymm6) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xe0; 0x03; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,992))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x80; 0x08; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2176))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x35; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc1;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm9) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x60; 0x03; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,864))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x00; 0x08; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2048))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm10) *)
  0xc4; 0x41; 0x2d; 0xfe; 0xd3;
                           (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xe0; 0x02; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,736))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x80; 0x07; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1920))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x4d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm6) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe6;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xf4;
                           (* VMOVSHDUP (%_% ymm6) (%_% ymm12) *)
  0xc4; 0x62; 0x4d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm6) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xf5;
                           (* VPSUBD (%_% ymm6) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm5) *)
  0xc5; 0xd5; 0xfe; 0xef;  (* VPADDD (%_% ymm5) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x60; 0x02; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,608))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x00; 0x07; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1792))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc2;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm10) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm9) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcb;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xe0; 0x01; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,480))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x80; 0x06; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1664))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x3d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xbd; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x35; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xb5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x2d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm6) *)
  0xc5; 0xad; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm10) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe7;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm7) *)
  0xc5; 0xa5; 0xfe; 0xff;  (* VPADDD (%_% ymm7) (%_% ymm11) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0xfe; 0x12; 0xdd;  (* VMOVSLDUP (%_% ymm3) (%_% ymm5) *)
  0xc4; 0xe3; 0x5d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm4) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xdd; 0x73; 0xd4; 0x20;
                           (* VPSRLQ (%_% ymm4) (%_% ymm4) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x5d; 0x02; 0xed; 0xaa;
                           (* VPBLENDD (%_% ymm5) (%_% ymm4) (%_% ymm5) (Imm8 (word 170)) *)
  0xc5; 0xfe; 0x12; 0xe7;  (* VMOVSLDUP (%_% ymm4) (%_% ymm7) *)
  0xc4; 0xe3; 0x4d; 0x02; 0xe4; 0xaa;
                           (* VPBLENDD (%_% ymm4) (%_% ymm6) (%_% ymm4) (Imm8 (word 170)) *)
  0xc5; 0xcd; 0x73; 0xd6; 0x20;
                           (* VPSRLQ (%_% ymm6) (%_% ymm6) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x4d; 0x02; 0xff; 0xaa;
                           (* VPBLENDD (%_% ymm7) (%_% ymm6) (%_% ymm7) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x7e; 0x12; 0xf1;
                           (* VMOVSLDUP (%_% ymm6) (%_% ymm9) *)
  0xc4; 0xe3; 0x3d; 0x02; 0xf6; 0xaa;
                           (* VPBLENDD (%_% ymm6) (%_% ymm8) (%_% ymm6) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x3d; 0x73; 0xd0; 0x20;
                           (* VPSRLQ (%_% ymm8) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x3d; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm9) (%_% ymm8) (%_% ymm9) (Imm8 (word 170)) *)
  0xc4; 0x41; 0x7e; 0x12; 0xc3;
                           (* VMOVSLDUP (%_% ymm8) (%_% ymm11) *)
  0xc4; 0x43; 0x2d; 0x02; 0xc0; 0xaa;
                           (* VPBLENDD (%_% ymm8) (%_% ymm10) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x2d; 0x73; 0xd2; 0x20;
                           (* VPSRLQ (%_% ymm10) (%_% ymm10) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x2d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm11) (%_% ymm10) (%_% ymm11) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x8e; 0x60; 0x01; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm1) (Memop Word256 (%% (rsi,352))) (Imm8 (word 27)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x96; 0x00; 0x06; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm2) (Memop Word256 (%% (rsi,1536))) (Imm8 (word 27)) *)
  0xc5; 0x55; 0xfa; 0xe3;  (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm3) *)
  0xc5; 0xe5; 0xfe; 0xdd;  (* VPADDD (%_% ymm3) (%_% ymm3) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe7;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x35; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm6) *)
  0xc5; 0xb5; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm9) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc3;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x65; 0x6c; 0xd4;  (* VPUNPCKLQDQ (%_% ymm10) (%_% ymm3) (%_% ymm4) *)
  0xc5; 0xe5; 0x6d; 0xe4;  (* VPUNPCKHQDQ (%_% ymm4) (%_% ymm3) (%_% ymm4) *)
  0xc4; 0xc1; 0x4d; 0x6c; 0xd8;
                           (* VPUNPCKLQDQ (%_% ymm3) (%_% ymm6) (%_% ymm8) *)
  0xc4; 0x41; 0x4d; 0x6d; 0xc0;
                           (* VPUNPCKHQDQ (%_% ymm8) (%_% ymm6) (%_% ymm8) *)
  0xc5; 0xd5; 0x6c; 0xf7;  (* VPUNPCKLQDQ (%_% ymm6) (%_% ymm5) (%_% ymm7) *)
  0xc5; 0xd5; 0x6d; 0xff;  (* VPUNPCKHQDQ (%_% ymm7) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0xc1; 0x35; 0x6c; 0xeb;
                           (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x41; 0x35; 0x6d; 0xdb;
                           (* VPUNPCKHQDQ (%_% ymm11) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x8e; 0xe0; 0x00; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm1) (Memop Word256 (%% (rsi,224))) (Imm8 (word 27)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x96; 0x80; 0x05; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm2) (Memop Word256 (%% (rsi,1408))) (Imm8 (word 27)) *)
  0xc4; 0x41; 0x5d; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm4) (%_% ymm10) *)
  0xc5; 0x2d; 0xfe; 0xd4;  (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm4) (%_% ymm12) *)
  0xc4; 0x62; 0x5d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm4) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm4) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x3d; 0xfa; 0xe3;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm3) *)
  0xc5; 0xbd; 0xfe; 0xdb;  (* VPADDD (%_% ymm3) (%_% ymm8) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm6) *)
  0xc5; 0xcd; 0xfe; 0xf7;  (* VPADDD (%_% ymm6) (%_% ymm6) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm5) *)
  0xc5; 0xa5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm11) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x63; 0x2d; 0x46; 0xcb; 0x20;
                           (* VPERM2I128 (%_% ymm9) (%_% ymm10) (%_% ymm3) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x2d; 0x46; 0xdb; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm10) (%_% ymm3) (Imm8 (word 49)) *)
  0xc4; 0x63; 0x4d; 0x46; 0xd5; 0x20;
                           (* VPERM2I128 (%_% ymm10) (%_% ymm6) (%_% ymm5) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x4d; 0x46; 0xed; 0x31;
                           (* VPERM2I128 (%_% ymm5) (%_% ymm6) (%_% ymm5) (Imm8 (word 49)) *)
  0xc4; 0xc3; 0x5d; 0x46; 0xf0; 0x20;
                           (* VPERM2I128 (%_% ymm6) (%_% ymm4) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x5d; 0x46; 0xc0; 0x31;
                           (* VPERM2I128 (%_% ymm8) (%_% ymm4) (%_% ymm8) (Imm8 (word 49)) *)
  0xc4; 0xc3; 0x45; 0x46; 0xe3; 0x20;
                           (* VPERM2I128 (%_% ymm4) (%_% ymm7) (%_% ymm11) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x45; 0x46; 0xdb; 0x31;
                           (* VPERM2I128 (%_% ymm11) (%_% ymm7) (%_% ymm11) (Imm8 (word 49)) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x98; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,152))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x38; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1336))) *)
  0xc4; 0x41; 0x65; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm3) (%_% ymm9) *)
  0xc5; 0x35; 0xfe; 0xcb;  (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm3) (%_% ymm12) *)
  0xc4; 0x62; 0x65; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm3) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm3) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x55; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm10) *)
  0xc5; 0x2d; 0xfe; 0xd5;  (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x3d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm6) *)
  0xc5; 0xbd; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm8) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm4) *)
  0xc5; 0xa5; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm11) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x7d; 0x7f; 0x8f; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,256))) (%_% ymm9) *)
  0xc5; 0x7d; 0x7f; 0x97; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,288))) (%_% ymm10) *)
  0xc5; 0xfd; 0x7f; 0xb7; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,320))) (%_% ymm6) *)
  0xc5; 0xfd; 0x7f; 0xa7; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,352))) (%_% ymm4) *)
  0xc5; 0xfd; 0x7f; 0x9f; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,384))) (%_% ymm3) *)
  0xc5; 0xfd; 0x7f; 0xaf; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,416))) (%_% ymm5) *)
  0xc5; 0x7d; 0x7f; 0x87; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,448))) (%_% ymm8) *)
  0xc5; 0x7d; 0x7f; 0x9f; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,480))) (%_% ymm11) *)
  0xc5; 0xfd; 0x6f; 0xa7; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm4) (Memop Word256 (%% (rdi,512))) *)
  0xc5; 0xfd; 0x6f; 0xaf; 0x20; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm5) (Memop Word256 (%% (rdi,544))) *)
  0xc5; 0xfd; 0x6f; 0xb7; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rdi,576))) *)
  0xc5; 0xfd; 0x6f; 0xbf; 0x60; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm7) (Memop Word256 (%% (rdi,608))) *)
  0xc5; 0x7d; 0x6f; 0x87; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rdi,640))) *)
  0xc5; 0x7d; 0x6f; 0x8f; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm9) (Memop Word256 (%% (rdi,672))) *)
  0xc5; 0x7d; 0x6f; 0x97; 0xc0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdi,704))) *)
  0xc5; 0x7d; 0x6f; 0x9f; 0xe0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm11) (Memop Word256 (%% (rdi,736))) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xc0; 0x04; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,1216))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x60; 0x09; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2400))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x55; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe5;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x40; 0x04; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,1088))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0xe0; 0x08; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2272))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x45; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm6) *)
  0xc5; 0xcd; 0xfe; 0xf7;  (* VPADDD (%_% ymm6) (%_% ymm6) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xc0; 0x03; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,960))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x60; 0x08; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2144))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x35; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc1;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm9) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x40; 0x03; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,832))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0xe0; 0x07; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2016))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm10) *)
  0xc4; 0x41; 0x2d; 0xfe; 0xd3;
                           (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xc0; 0x02; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,704))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x60; 0x07; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1888))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x4d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm6) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe6;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xf4;
                           (* VMOVSHDUP (%_% ymm6) (%_% ymm12) *)
  0xc4; 0x62; 0x4d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm6) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xf5;
                           (* VPSUBD (%_% ymm6) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm5) *)
  0xc5; 0xd5; 0xfe; 0xef;  (* VPADDD (%_% ymm5) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x40; 0x02; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,576))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0xe0; 0x06; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1760))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc2;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm10) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm9) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcb;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xc0; 0x01; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,448))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x60; 0x06; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1632))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x3d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xbd; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x35; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xb5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x2d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm6) *)
  0xc5; 0xad; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm10) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe7;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm7) *)
  0xc5; 0xa5; 0xfe; 0xff;  (* VPADDD (%_% ymm7) (%_% ymm11) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0xfe; 0x12; 0xdd;  (* VMOVSLDUP (%_% ymm3) (%_% ymm5) *)
  0xc4; 0xe3; 0x5d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm4) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xdd; 0x73; 0xd4; 0x20;
                           (* VPSRLQ (%_% ymm4) (%_% ymm4) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x5d; 0x02; 0xed; 0xaa;
                           (* VPBLENDD (%_% ymm5) (%_% ymm4) (%_% ymm5) (Imm8 (word 170)) *)
  0xc5; 0xfe; 0x12; 0xe7;  (* VMOVSLDUP (%_% ymm4) (%_% ymm7) *)
  0xc4; 0xe3; 0x4d; 0x02; 0xe4; 0xaa;
                           (* VPBLENDD (%_% ymm4) (%_% ymm6) (%_% ymm4) (Imm8 (word 170)) *)
  0xc5; 0xcd; 0x73; 0xd6; 0x20;
                           (* VPSRLQ (%_% ymm6) (%_% ymm6) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x4d; 0x02; 0xff; 0xaa;
                           (* VPBLENDD (%_% ymm7) (%_% ymm6) (%_% ymm7) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x7e; 0x12; 0xf1;
                           (* VMOVSLDUP (%_% ymm6) (%_% ymm9) *)
  0xc4; 0xe3; 0x3d; 0x02; 0xf6; 0xaa;
                           (* VPBLENDD (%_% ymm6) (%_% ymm8) (%_% ymm6) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x3d; 0x73; 0xd0; 0x20;
                           (* VPSRLQ (%_% ymm8) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x3d; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm9) (%_% ymm8) (%_% ymm9) (Imm8 (word 170)) *)
  0xc4; 0x41; 0x7e; 0x12; 0xc3;
                           (* VMOVSLDUP (%_% ymm8) (%_% ymm11) *)
  0xc4; 0x43; 0x2d; 0x02; 0xc0; 0xaa;
                           (* VPBLENDD (%_% ymm8) (%_% ymm10) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x2d; 0x73; 0xd2; 0x20;
                           (* VPSRLQ (%_% ymm10) (%_% ymm10) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x2d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm11) (%_% ymm10) (%_% ymm11) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x8e; 0x40; 0x01; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm1) (Memop Word256 (%% (rsi,320))) (Imm8 (word 27)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x96; 0xe0; 0x05; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm2) (Memop Word256 (%% (rsi,1504))) (Imm8 (word 27)) *)
  0xc5; 0x55; 0xfa; 0xe3;  (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm3) *)
  0xc5; 0xe5; 0xfe; 0xdd;  (* VPADDD (%_% ymm3) (%_% ymm3) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe7;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x35; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm6) *)
  0xc5; 0xb5; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm9) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc3;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x65; 0x6c; 0xd4;  (* VPUNPCKLQDQ (%_% ymm10) (%_% ymm3) (%_% ymm4) *)
  0xc5; 0xe5; 0x6d; 0xe4;  (* VPUNPCKHQDQ (%_% ymm4) (%_% ymm3) (%_% ymm4) *)
  0xc4; 0xc1; 0x4d; 0x6c; 0xd8;
                           (* VPUNPCKLQDQ (%_% ymm3) (%_% ymm6) (%_% ymm8) *)
  0xc4; 0x41; 0x4d; 0x6d; 0xc0;
                           (* VPUNPCKHQDQ (%_% ymm8) (%_% ymm6) (%_% ymm8) *)
  0xc5; 0xd5; 0x6c; 0xf7;  (* VPUNPCKLQDQ (%_% ymm6) (%_% ymm5) (%_% ymm7) *)
  0xc5; 0xd5; 0x6d; 0xff;  (* VPUNPCKHQDQ (%_% ymm7) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0xc1; 0x35; 0x6c; 0xeb;
                           (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x41; 0x35; 0x6d; 0xdb;
                           (* VPUNPCKHQDQ (%_% ymm11) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x8e; 0xc0; 0x00; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm1) (Memop Word256 (%% (rsi,192))) (Imm8 (word 27)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x96; 0x60; 0x05; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm2) (Memop Word256 (%% (rsi,1376))) (Imm8 (word 27)) *)
  0xc4; 0x41; 0x5d; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm4) (%_% ymm10) *)
  0xc5; 0x2d; 0xfe; 0xd4;  (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm4) (%_% ymm12) *)
  0xc4; 0x62; 0x5d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm4) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm4) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x3d; 0xfa; 0xe3;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm3) *)
  0xc5; 0xbd; 0xfe; 0xdb;  (* VPADDD (%_% ymm3) (%_% ymm8) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm6) *)
  0xc5; 0xcd; 0xfe; 0xf7;  (* VPADDD (%_% ymm6) (%_% ymm6) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm5) *)
  0xc5; 0xa5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm11) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x63; 0x2d; 0x46; 0xcb; 0x20;
                           (* VPERM2I128 (%_% ymm9) (%_% ymm10) (%_% ymm3) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x2d; 0x46; 0xdb; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm10) (%_% ymm3) (Imm8 (word 49)) *)
  0xc4; 0x63; 0x4d; 0x46; 0xd5; 0x20;
                           (* VPERM2I128 (%_% ymm10) (%_% ymm6) (%_% ymm5) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x4d; 0x46; 0xed; 0x31;
                           (* VPERM2I128 (%_% ymm5) (%_% ymm6) (%_% ymm5) (Imm8 (word 49)) *)
  0xc4; 0xc3; 0x5d; 0x46; 0xf0; 0x20;
                           (* VPERM2I128 (%_% ymm6) (%_% ymm4) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x5d; 0x46; 0xc0; 0x31;
                           (* VPERM2I128 (%_% ymm8) (%_% ymm4) (%_% ymm8) (Imm8 (word 49)) *)
  0xc4; 0xc3; 0x45; 0x46; 0xe3; 0x20;
                           (* VPERM2I128 (%_% ymm4) (%_% ymm7) (%_% ymm11) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x45; 0x46; 0xdb; 0x31;
                           (* VPERM2I128 (%_% ymm11) (%_% ymm7) (%_% ymm11) (Imm8 (word 49)) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x94; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,148))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x34; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1332))) *)
  0xc4; 0x41; 0x65; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm3) (%_% ymm9) *)
  0xc5; 0x35; 0xfe; 0xcb;  (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm3) (%_% ymm12) *)
  0xc4; 0x62; 0x65; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm3) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm3) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x55; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm10) *)
  0xc5; 0x2d; 0xfe; 0xd5;  (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x3d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm6) *)
  0xc5; 0xbd; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm8) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm4) *)
  0xc5; 0xa5; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm11) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x7d; 0x7f; 0x8f; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,512))) (%_% ymm9) *)
  0xc5; 0x7d; 0x7f; 0x97; 0x20; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,544))) (%_% ymm10) *)
  0xc5; 0xfd; 0x7f; 0xb7; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,576))) (%_% ymm6) *)
  0xc5; 0xfd; 0x7f; 0xa7; 0x60; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,608))) (%_% ymm4) *)
  0xc5; 0xfd; 0x7f; 0x9f; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,640))) (%_% ymm3) *)
  0xc5; 0xfd; 0x7f; 0xaf; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,672))) (%_% ymm5) *)
  0xc5; 0x7d; 0x7f; 0x87; 0xc0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,704))) (%_% ymm8) *)
  0xc5; 0x7d; 0x7f; 0x9f; 0xe0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,736))) (%_% ymm11) *)
  0xc5; 0xfd; 0x6f; 0xa7; 0x00; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm4) (Memop Word256 (%% (rdi,768))) *)
  0xc5; 0xfd; 0x6f; 0xaf; 0x20; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm5) (Memop Word256 (%% (rdi,800))) *)
  0xc5; 0xfd; 0x6f; 0xb7; 0x40; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rdi,832))) *)
  0xc5; 0xfd; 0x6f; 0xbf; 0x60; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm7) (Memop Word256 (%% (rdi,864))) *)
  0xc5; 0x7d; 0x6f; 0x87; 0x80; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rdi,896))) *)
  0xc5; 0x7d; 0x6f; 0x8f; 0xa0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm9) (Memop Word256 (%% (rdi,928))) *)
  0xc5; 0x7d; 0x6f; 0x97; 0xc0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdi,960))) *)
  0xc5; 0x7d; 0x6f; 0x9f; 0xe0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm11) (Memop Word256 (%% (rdi,992))) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xa0; 0x04; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,1184))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x40; 0x09; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2368))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x55; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe5;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x20; 0x04; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,1056))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0xc0; 0x08; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2240))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x45; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm6) *)
  0xc5; 0xcd; 0xfe; 0xf7;  (* VPADDD (%_% ymm6) (%_% ymm6) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xa0; 0x03; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,928))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x40; 0x08; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,2112))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x35; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc1;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm9) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x20; 0x03; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,800))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0xc0; 0x07; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1984))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm10) *)
  0xc4; 0x41; 0x2d; 0xfe; 0xd3;
                           (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xa0; 0x02; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,672))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x40; 0x07; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1856))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x4d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm6) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe6;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xf4;
                           (* VMOVSHDUP (%_% ymm6) (%_% ymm12) *)
  0xc4; 0x62; 0x4d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm6) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xf5;
                           (* VPSUBD (%_% ymm6) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm5) *)
  0xc5; 0xd5; 0xfe; 0xef;  (* VPADDD (%_% ymm5) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0x20; 0x02; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,544))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0xc0; 0x06; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1728))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc2;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm10) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm9) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcb;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x9e; 0xa0; 0x01; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm3) (Memop Word256 (%% (rsi,416))) (Imm8 (word 27)) *)
  0xc4; 0x63; 0xfd; 0x00; 0xbe; 0x40; 0x06; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm15) (Memop Word256 (%% (rsi,1600))) (Imm8 (word 27)) *)
  0xc5; 0xfe; 0x16; 0xcb;  (* VMOVSHDUP (%_% ymm1) (%_% ymm3) *)
  0xc4; 0xc1; 0x7d; 0x70; 0xd7; 0xb1;
                           (* VPSHUFD (%_% ymm2) (%_% ymm15) (Imm8 (word 177)) *)
  0xc5; 0x3d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xbd; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x35; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xb5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x2d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm6) *)
  0xc5; 0xad; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm10) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe7;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm7) *)
  0xc5; 0xa5; 0xfe; 0xff;  (* VPADDD (%_% ymm7) (%_% ymm11) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf3;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0xfe; 0x12; 0xdd;  (* VMOVSLDUP (%_% ymm3) (%_% ymm5) *)
  0xc4; 0xe3; 0x5d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm3) (%_% ymm4) (%_% ymm3) (Imm8 (word 170)) *)
  0xc5; 0xdd; 0x73; 0xd4; 0x20;
                           (* VPSRLQ (%_% ymm4) (%_% ymm4) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x5d; 0x02; 0xed; 0xaa;
                           (* VPBLENDD (%_% ymm5) (%_% ymm4) (%_% ymm5) (Imm8 (word 170)) *)
  0xc5; 0xfe; 0x12; 0xe7;  (* VMOVSLDUP (%_% ymm4) (%_% ymm7) *)
  0xc4; 0xe3; 0x4d; 0x02; 0xe4; 0xaa;
                           (* VPBLENDD (%_% ymm4) (%_% ymm6) (%_% ymm4) (Imm8 (word 170)) *)
  0xc5; 0xcd; 0x73; 0xd6; 0x20;
                           (* VPSRLQ (%_% ymm6) (%_% ymm6) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x4d; 0x02; 0xff; 0xaa;
                           (* VPBLENDD (%_% ymm7) (%_% ymm6) (%_% ymm7) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x7e; 0x12; 0xf1;
                           (* VMOVSLDUP (%_% ymm6) (%_% ymm9) *)
  0xc4; 0xe3; 0x3d; 0x02; 0xf6; 0xaa;
                           (* VPBLENDD (%_% ymm6) (%_% ymm8) (%_% ymm6) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x3d; 0x73; 0xd0; 0x20;
                           (* VPSRLQ (%_% ymm8) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x3d; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm9) (%_% ymm8) (%_% ymm9) (Imm8 (word 170)) *)
  0xc4; 0x41; 0x7e; 0x12; 0xc3;
                           (* VMOVSLDUP (%_% ymm8) (%_% ymm11) *)
  0xc4; 0x43; 0x2d; 0x02; 0xc0; 0xaa;
                           (* VPBLENDD (%_% ymm8) (%_% ymm10) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc1; 0x2d; 0x73; 0xd2; 0x20;
                           (* VPSRLQ (%_% ymm10) (%_% ymm10) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x2d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm11) (%_% ymm10) (%_% ymm11) (Imm8 (word 170)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x8e; 0x20; 0x01; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm1) (Memop Word256 (%% (rsi,288))) (Imm8 (word 27)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x96; 0xc0; 0x05; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm2) (Memop Word256 (%% (rsi,1472))) (Imm8 (word 27)) *)
  0xc5; 0x55; 0xfa; 0xe3;  (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm3) *)
  0xc5; 0xe5; 0xfe; 0xdd;  (* VPADDD (%_% ymm3) (%_% ymm3) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe7;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x35; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm6) *)
  0xc5; 0xb5; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm9) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xcd;
                           (* VPSUBD (%_% ymm9) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc3;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x65; 0x6c; 0xd4;  (* VPUNPCKLQDQ (%_% ymm10) (%_% ymm3) (%_% ymm4) *)
  0xc5; 0xe5; 0x6d; 0xe4;  (* VPUNPCKHQDQ (%_% ymm4) (%_% ymm3) (%_% ymm4) *)
  0xc4; 0xc1; 0x4d; 0x6c; 0xd8;
                           (* VPUNPCKLQDQ (%_% ymm3) (%_% ymm6) (%_% ymm8) *)
  0xc4; 0x41; 0x4d; 0x6d; 0xc0;
                           (* VPUNPCKHQDQ (%_% ymm8) (%_% ymm6) (%_% ymm8) *)
  0xc5; 0xd5; 0x6c; 0xf7;  (* VPUNPCKLQDQ (%_% ymm6) (%_% ymm5) (%_% ymm7) *)
  0xc5; 0xd5; 0x6d; 0xff;  (* VPUNPCKHQDQ (%_% ymm7) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0xc1; 0x35; 0x6c; 0xeb;
                           (* VPUNPCKLQDQ (%_% ymm5) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x41; 0x35; 0x6d; 0xdb;
                           (* VPUNPCKHQDQ (%_% ymm11) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x8e; 0xa0; 0x00; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm1) (Memop Word256 (%% (rsi,160))) (Imm8 (word 27)) *)
  0xc4; 0xe3; 0xfd; 0x00; 0x96; 0x40; 0x05; 0x00; 0x00; 0x1b;
                           (* VPERMQ (%_% ymm2) (Memop Word256 (%% (rsi,1344))) (Imm8 (word 27)) *)
  0xc4; 0x41; 0x5d; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm4) (%_% ymm10) *)
  0xc5; 0x2d; 0xfe; 0xd4;  (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm4) (%_% ymm12) *)
  0xc4; 0x62; 0x5d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm4) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm4) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x3d; 0xfa; 0xe3;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm3) *)
  0xc5; 0xbd; 0xfe; 0xdb;  (* VPADDD (%_% ymm3) (%_% ymm8) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm6) *)
  0xc5; 0xcd; 0xfe; 0xf7;  (* VPADDD (%_% ymm6) (%_% ymm6) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm5) *)
  0xc5; 0xa5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm11) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x63; 0x2d; 0x46; 0xcb; 0x20;
                           (* VPERM2I128 (%_% ymm9) (%_% ymm10) (%_% ymm3) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x2d; 0x46; 0xdb; 0x31;
                           (* VPERM2I128 (%_% ymm3) (%_% ymm10) (%_% ymm3) (Imm8 (word 49)) *)
  0xc4; 0x63; 0x4d; 0x46; 0xd5; 0x20;
                           (* VPERM2I128 (%_% ymm10) (%_% ymm6) (%_% ymm5) (Imm8 (word 32)) *)
  0xc4; 0xe3; 0x4d; 0x46; 0xed; 0x31;
                           (* VPERM2I128 (%_% ymm5) (%_% ymm6) (%_% ymm5) (Imm8 (word 49)) *)
  0xc4; 0xc3; 0x5d; 0x46; 0xf0; 0x20;
                           (* VPERM2I128 (%_% ymm6) (%_% ymm4) (%_% ymm8) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x5d; 0x46; 0xc0; 0x31;
                           (* VPERM2I128 (%_% ymm8) (%_% ymm4) (%_% ymm8) (Imm8 (word 49)) *)
  0xc4; 0xc3; 0x45; 0x46; 0xe3; 0x20;
                           (* VPERM2I128 (%_% ymm4) (%_% ymm7) (%_% ymm11) (Imm8 (word 32)) *)
  0xc4; 0x43; 0x45; 0x46; 0xdb; 0x31;
                           (* VPERM2I128 (%_% ymm11) (%_% ymm7) (%_% ymm11) (Imm8 (word 49)) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x90; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,144))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x30; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1328))) *)
  0xc4; 0x41; 0x65; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm3) (%_% ymm9) *)
  0xc5; 0x35; 0xfe; 0xcb;  (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm3) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm3) (%_% ymm12) *)
  0xc4; 0x62; 0x65; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm3) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm3) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x55; 0xfa; 0xe2;
                           (* VPSUBD (%_% ymm12) (%_% ymm5) (%_% ymm10) *)
  0xc5; 0x2d; 0xfe; 0xd5;  (* VPADDD (%_% ymm10) (%_% ymm10) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xec;
                           (* VMOVSHDUP (%_% ymm5) (%_% ymm12) *)
  0xc4; 0x62; 0x55; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm5) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x3d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm6) *)
  0xc5; 0xbd; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm8) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xc5;
                           (* VPSUBD (%_% ymm8) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x25; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm4) *)
  0xc5; 0xa5; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm11) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x7d; 0x7f; 0x8f; 0x00; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,768))) (%_% ymm9) *)
  0xc5; 0x7d; 0x7f; 0x97; 0x20; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,800))) (%_% ymm10) *)
  0xc5; 0xfd; 0x7f; 0xb7; 0x40; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,832))) (%_% ymm6) *)
  0xc5; 0xfd; 0x7f; 0xa7; 0x60; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,864))) (%_% ymm4) *)
  0xc5; 0xfd; 0x7f; 0x9f; 0x80; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,896))) (%_% ymm3) *)
  0xc5; 0xfd; 0x7f; 0xaf; 0xa0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,928))) (%_% ymm5) *)
  0xc5; 0x7d; 0x7f; 0x87; 0xc0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,960))) (%_% ymm8) *)
  0xc5; 0x7d; 0x7f; 0x9f; 0xe0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,992))) (%_% ymm11) *)
  0xc5; 0xfd; 0x6f; 0x27;  (* VMOVDQA (%_% ymm4) (Memop Word256 (%% (rdi,0))) *)
  0xc5; 0xfd; 0x6f; 0xaf; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm5) (Memop Word256 (%% (rdi,128))) *)
  0xc5; 0xfd; 0x6f; 0xb7; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rdi,256))) *)
  0xc5; 0xfd; 0x6f; 0xbf; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm7) (Memop Word256 (%% (rdi,384))) *)
  0xc5; 0x7d; 0x6f; 0x87; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rdi,512))) *)
  0xc5; 0x7d; 0x6f; 0x8f; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm9) (Memop Word256 (%% (rdi,640))) *)
  0xc5; 0x7d; 0x6f; 0x97; 0x00; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdi,768))) *)
  0xc5; 0x7d; 0x6f; 0x9f; 0x80; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm11) (Memop Word256 (%% (rdi,896))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x8c; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,140))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x2c; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1324))) *)
  0xc5; 0x4d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm6) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe6;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xf4;
                           (* VMOVSHDUP (%_% ymm6) (%_% ymm12) *)
  0xc4; 0x62; 0x4d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm6) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xf5;
                           (* VPSUBD (%_% ymm6) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm5) *)
  0xc5; 0xd5; 0xfe; 0xef;  (* VPADDD (%_% ymm5) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x88; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,136))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x28; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1320))) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc2;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm10) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm9) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcb;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x80; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,128))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x20; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1312))) *)
  0xc5; 0x3d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xbd; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xc0; 0xaa;
                           (* VPBLENDD (%_% ymm8) (%_% ymm12) (%_% ymm8) (Imm8 (word 170)) *)
  0xc5; 0x35; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xb5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x35; 0xfa; 0xce;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm9) (%_% ymm12) (%_% ymm9) (Imm8 (word 170)) *)
  0xc5; 0x2d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm6) *)
  0xc5; 0xad; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm10) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x2d; 0x28; 0xd2;
                           (* VPMULDQ (%_% ymm10) (%_% ymm10) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xd6;
                           (* VPSUBD (%_% ymm10) (%_% ymm10) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xd2; 0xaa;
                           (* VPBLENDD (%_% ymm10) (%_% ymm12) (%_% ymm10) (Imm8 (word 170)) *)
  0xc5; 0x25; 0xfa; 0xe7;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm7) *)
  0xc5; 0xa5; 0xfe; 0xff;  (* VPADDD (%_% ymm7) (%_% ymm11) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x25; 0x28; 0xda;
                           (* VPMULDQ (%_% ymm11) (%_% ymm11) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xde;
                           (* VPSUBD (%_% ymm11) (%_% ymm11) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm11) (%_% ymm12) (%_% ymm11) (Imm8 (word 170)) *)
  0xc5; 0x7d; 0x7f; 0x87; 0x00; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,512))) (%_% ymm8) *)
  0xc5; 0x7d; 0x7f; 0x8f; 0x80; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,640))) (%_% ymm9) *)
  0xc5; 0x7d; 0x7f; 0x97; 0x00; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,768))) (%_% ymm10) *)
  0xc5; 0x7d; 0x7f; 0x9f; 0x80; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,896))) (%_% ymm11) *)
  0xc5; 0xfd; 0x6f; 0x4e; 0x40;
                           (* VMOVDQA (%_% ymm1) (Memop Word256 (%% (rsi,64))) *)
  0xc5; 0xfd; 0x6f; 0x56; 0x60;
                           (* VMOVDQA (%_% ymm2) (Memop Word256 (%% (rsi,96))) *)
  0xc4; 0x62; 0x5d; 0x28; 0xe1;
                           (* VPMULDQ (%_% ymm12) (%_% ymm4) (%_% ymm1) *)
  0xc4; 0x62; 0x55; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm5) (%_% ymm1) *)
  0xc5; 0x7e; 0x16; 0xc4;  (* VMOVSHDUP (%_% ymm8) (%_% ymm4) *)
  0xc5; 0x7e; 0x16; 0xcd;  (* VMOVSHDUP (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x35; 0x28; 0xf9;
                           (* VPMULDQ (%_% ymm15) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0xe2; 0x5d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm4) (%_% ymm4) (%_% ymm2) *)
  0xc4; 0xe2; 0x55; 0x28; 0xea;
                           (* VPMULDQ (%_% ymm5) (%_% ymm5) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe0;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm0) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x62; 0x05; 0x28; 0xf8;
                           (* VPMULDQ (%_% ymm15) (%_% ymm15) (%_% ymm0) *)
  0xc4; 0xc1; 0x5d; 0xfa; 0xe4;
                           (* VPSUBD (%_% ymm4) (%_% ymm4) (%_% ymm12) *)
  0xc4; 0xc1; 0x55; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm5) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x35; 0xfa; 0xcf;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm15) *)
  0xc5; 0xfe; 0x16; 0xe4;  (* VMOVSHDUP (%_% ymm4) (%_% ymm4) *)
  0xc5; 0xfe; 0x16; 0xed;  (* VMOVSHDUP (%_% ymm5) (%_% ymm5) *)
  0xc4; 0xc3; 0x5d; 0x02; 0xe0; 0xaa;
                           (* VPBLENDD (%_% ymm4) (%_% ymm4) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc3; 0x55; 0x02; 0xe9; 0xaa;
                           (* VPBLENDD (%_% ymm5) (%_% ymm5) (%_% ymm9) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x4d; 0x28; 0xe1;
                           (* VPMULDQ (%_% ymm12) (%_% ymm6) (%_% ymm1) *)
  0xc4; 0x62; 0x45; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm7) (%_% ymm1) *)
  0xc5; 0x7e; 0x16; 0xc6;  (* VMOVSHDUP (%_% ymm8) (%_% ymm6) *)
  0xc5; 0x7e; 0x16; 0xcf;  (* VMOVSHDUP (%_% ymm9) (%_% ymm7) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x35; 0x28; 0xf9;
                           (* VPMULDQ (%_% ymm15) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0xe2; 0x4d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm6) (%_% ymm2) *)
  0xc4; 0xe2; 0x45; 0x28; 0xfa;
                           (* VPMULDQ (%_% ymm7) (%_% ymm7) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe0;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm0) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x62; 0x05; 0x28; 0xf8;
                           (* VPMULDQ (%_% ymm15) (%_% ymm15) (%_% ymm0) *)
  0xc4; 0xc1; 0x4d; 0xfa; 0xf4;
                           (* VPSUBD (%_% ymm6) (%_% ymm6) (%_% ymm12) *)
  0xc4; 0xc1; 0x45; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm7) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x35; 0xfa; 0xcf;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm15) *)
  0xc5; 0xfe; 0x16; 0xf6;  (* VMOVSHDUP (%_% ymm6) (%_% ymm6) *)
  0xc5; 0xfe; 0x16; 0xff;  (* VMOVSHDUP (%_% ymm7) (%_% ymm7) *)
  0xc4; 0xc3; 0x4d; 0x02; 0xf0; 0xaa;
                           (* VPBLENDD (%_% ymm6) (%_% ymm6) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc3; 0x45; 0x02; 0xf9; 0xaa;
                           (* VPBLENDD (%_% ymm7) (%_% ymm7) (%_% ymm9) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x7f; 0x27;  (* VMOVDQA (Memop Word256 (%% (rdi,0))) (%_% ymm4) *)
  0xc5; 0xfd; 0x7f; 0xaf; 0x80; 0x00; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,128))) (%_% ymm5) *)
  0xc5; 0xfd; 0x7f; 0xb7; 0x00; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,256))) (%_% ymm6) *)
  0xc5; 0xfd; 0x7f; 0xbf; 0x80; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,384))) (%_% ymm7) *)
  0xc5; 0xfd; 0x6f; 0x67; 0x20;
                           (* VMOVDQA (%_% ymm4) (Memop Word256 (%% (rdi,32))) *)
  0xc5; 0xfd; 0x6f; 0xaf; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm5) (Memop Word256 (%% (rdi,160))) *)
  0xc5; 0xfd; 0x6f; 0xb7; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rdi,288))) *)
  0xc5; 0xfd; 0x6f; 0xbf; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm7) (Memop Word256 (%% (rdi,416))) *)
  0xc5; 0x7d; 0x6f; 0x87; 0x20; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rdi,544))) *)
  0xc5; 0x7d; 0x6f; 0x8f; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm9) (Memop Word256 (%% (rdi,672))) *)
  0xc5; 0x7d; 0x6f; 0x97; 0x20; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdi,800))) *)
  0xc5; 0x7d; 0x6f; 0x9f; 0xa0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm11) (Memop Word256 (%% (rdi,928))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x8c; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,140))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x2c; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1324))) *)
  0xc5; 0x4d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm6) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe6;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xf4;
                           (* VMOVSHDUP (%_% ymm6) (%_% ymm12) *)
  0xc4; 0x62; 0x4d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm6) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xf5;
                           (* VPSUBD (%_% ymm6) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm5) *)
  0xc5; 0xd5; 0xfe; 0xef;  (* VPADDD (%_% ymm5) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x88; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,136))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x28; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1320))) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc2;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm10) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm9) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcb;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x80; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,128))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x20; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1312))) *)
  0xc5; 0x3d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xbd; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xc0; 0xaa;
                           (* VPBLENDD (%_% ymm8) (%_% ymm12) (%_% ymm8) (Imm8 (word 170)) *)
  0xc5; 0x35; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xb5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x35; 0xfa; 0xce;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm9) (%_% ymm12) (%_% ymm9) (Imm8 (word 170)) *)
  0xc5; 0x2d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm6) *)
  0xc5; 0xad; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm10) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x2d; 0x28; 0xd2;
                           (* VPMULDQ (%_% ymm10) (%_% ymm10) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xd6;
                           (* VPSUBD (%_% ymm10) (%_% ymm10) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xd2; 0xaa;
                           (* VPBLENDD (%_% ymm10) (%_% ymm12) (%_% ymm10) (Imm8 (word 170)) *)
  0xc5; 0x25; 0xfa; 0xe7;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm7) *)
  0xc5; 0xa5; 0xfe; 0xff;  (* VPADDD (%_% ymm7) (%_% ymm11) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x25; 0x28; 0xda;
                           (* VPMULDQ (%_% ymm11) (%_% ymm11) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xde;
                           (* VPSUBD (%_% ymm11) (%_% ymm11) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm11) (%_% ymm12) (%_% ymm11) (Imm8 (word 170)) *)
  0xc5; 0x7d; 0x7f; 0x87; 0x20; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,544))) (%_% ymm8) *)
  0xc5; 0x7d; 0x7f; 0x8f; 0xa0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,672))) (%_% ymm9) *)
  0xc5; 0x7d; 0x7f; 0x97; 0x20; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,800))) (%_% ymm10) *)
  0xc5; 0x7d; 0x7f; 0x9f; 0xa0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,928))) (%_% ymm11) *)
  0xc5; 0xfd; 0x6f; 0x4e; 0x40;
                           (* VMOVDQA (%_% ymm1) (Memop Word256 (%% (rsi,64))) *)
  0xc5; 0xfd; 0x6f; 0x56; 0x60;
                           (* VMOVDQA (%_% ymm2) (Memop Word256 (%% (rsi,96))) *)
  0xc4; 0x62; 0x5d; 0x28; 0xe1;
                           (* VPMULDQ (%_% ymm12) (%_% ymm4) (%_% ymm1) *)
  0xc4; 0x62; 0x55; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm5) (%_% ymm1) *)
  0xc5; 0x7e; 0x16; 0xc4;  (* VMOVSHDUP (%_% ymm8) (%_% ymm4) *)
  0xc5; 0x7e; 0x16; 0xcd;  (* VMOVSHDUP (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x35; 0x28; 0xf9;
                           (* VPMULDQ (%_% ymm15) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0xe2; 0x5d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm4) (%_% ymm4) (%_% ymm2) *)
  0xc4; 0xe2; 0x55; 0x28; 0xea;
                           (* VPMULDQ (%_% ymm5) (%_% ymm5) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe0;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm0) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x62; 0x05; 0x28; 0xf8;
                           (* VPMULDQ (%_% ymm15) (%_% ymm15) (%_% ymm0) *)
  0xc4; 0xc1; 0x5d; 0xfa; 0xe4;
                           (* VPSUBD (%_% ymm4) (%_% ymm4) (%_% ymm12) *)
  0xc4; 0xc1; 0x55; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm5) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x35; 0xfa; 0xcf;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm15) *)
  0xc5; 0xfe; 0x16; 0xe4;  (* VMOVSHDUP (%_% ymm4) (%_% ymm4) *)
  0xc5; 0xfe; 0x16; 0xed;  (* VMOVSHDUP (%_% ymm5) (%_% ymm5) *)
  0xc4; 0xc3; 0x5d; 0x02; 0xe0; 0xaa;
                           (* VPBLENDD (%_% ymm4) (%_% ymm4) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc3; 0x55; 0x02; 0xe9; 0xaa;
                           (* VPBLENDD (%_% ymm5) (%_% ymm5) (%_% ymm9) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x4d; 0x28; 0xe1;
                           (* VPMULDQ (%_% ymm12) (%_% ymm6) (%_% ymm1) *)
  0xc4; 0x62; 0x45; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm7) (%_% ymm1) *)
  0xc5; 0x7e; 0x16; 0xc6;  (* VMOVSHDUP (%_% ymm8) (%_% ymm6) *)
  0xc5; 0x7e; 0x16; 0xcf;  (* VMOVSHDUP (%_% ymm9) (%_% ymm7) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x35; 0x28; 0xf9;
                           (* VPMULDQ (%_% ymm15) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0xe2; 0x4d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm6) (%_% ymm2) *)
  0xc4; 0xe2; 0x45; 0x28; 0xfa;
                           (* VPMULDQ (%_% ymm7) (%_% ymm7) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe0;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm0) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x62; 0x05; 0x28; 0xf8;
                           (* VPMULDQ (%_% ymm15) (%_% ymm15) (%_% ymm0) *)
  0xc4; 0xc1; 0x4d; 0xfa; 0xf4;
                           (* VPSUBD (%_% ymm6) (%_% ymm6) (%_% ymm12) *)
  0xc4; 0xc1; 0x45; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm7) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x35; 0xfa; 0xcf;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm15) *)
  0xc5; 0xfe; 0x16; 0xf6;  (* VMOVSHDUP (%_% ymm6) (%_% ymm6) *)
  0xc5; 0xfe; 0x16; 0xff;  (* VMOVSHDUP (%_% ymm7) (%_% ymm7) *)
  0xc4; 0xc3; 0x4d; 0x02; 0xf0; 0xaa;
                           (* VPBLENDD (%_% ymm6) (%_% ymm6) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc3; 0x45; 0x02; 0xf9; 0xaa;
                           (* VPBLENDD (%_% ymm7) (%_% ymm7) (%_% ymm9) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x7f; 0x67; 0x20;
                           (* VMOVDQA (Memop Word256 (%% (rdi,32))) (%_% ymm4) *)
  0xc5; 0xfd; 0x7f; 0xaf; 0xa0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,160))) (%_% ymm5) *)
  0xc5; 0xfd; 0x7f; 0xb7; 0x20; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,288))) (%_% ymm6) *)
  0xc5; 0xfd; 0x7f; 0xbf; 0xa0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,416))) (%_% ymm7) *)
  0xc5; 0xfd; 0x6f; 0x67; 0x40;
                           (* VMOVDQA (%_% ymm4) (Memop Word256 (%% (rdi,64))) *)
  0xc5; 0xfd; 0x6f; 0xaf; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm5) (Memop Word256 (%% (rdi,192))) *)
  0xc5; 0xfd; 0x6f; 0xb7; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rdi,320))) *)
  0xc5; 0xfd; 0x6f; 0xbf; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm7) (Memop Word256 (%% (rdi,448))) *)
  0xc5; 0x7d; 0x6f; 0x87; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rdi,576))) *)
  0xc5; 0x7d; 0x6f; 0x8f; 0xc0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm9) (Memop Word256 (%% (rdi,704))) *)
  0xc5; 0x7d; 0x6f; 0x97; 0x40; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdi,832))) *)
  0xc5; 0x7d; 0x6f; 0x9f; 0xc0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm11) (Memop Word256 (%% (rdi,960))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x8c; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,140))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x2c; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1324))) *)
  0xc5; 0x4d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm6) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe6;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xf4;
                           (* VMOVSHDUP (%_% ymm6) (%_% ymm12) *)
  0xc4; 0x62; 0x4d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm6) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xf5;
                           (* VPSUBD (%_% ymm6) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm5) *)
  0xc5; 0xd5; 0xfe; 0xef;  (* VPADDD (%_% ymm5) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x88; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,136))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x28; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1320))) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc2;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm10) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm9) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcb;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x80; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,128))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x20; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1312))) *)
  0xc5; 0x3d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xbd; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xc0; 0xaa;
                           (* VPBLENDD (%_% ymm8) (%_% ymm12) (%_% ymm8) (Imm8 (word 170)) *)
  0xc5; 0x35; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xb5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x35; 0xfa; 0xce;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm9) (%_% ymm12) (%_% ymm9) (Imm8 (word 170)) *)
  0xc5; 0x2d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm6) *)
  0xc5; 0xad; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm10) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x2d; 0x28; 0xd2;
                           (* VPMULDQ (%_% ymm10) (%_% ymm10) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xd6;
                           (* VPSUBD (%_% ymm10) (%_% ymm10) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xd2; 0xaa;
                           (* VPBLENDD (%_% ymm10) (%_% ymm12) (%_% ymm10) (Imm8 (word 170)) *)
  0xc5; 0x25; 0xfa; 0xe7;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm7) *)
  0xc5; 0xa5; 0xfe; 0xff;  (* VPADDD (%_% ymm7) (%_% ymm11) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x25; 0x28; 0xda;
                           (* VPMULDQ (%_% ymm11) (%_% ymm11) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xde;
                           (* VPSUBD (%_% ymm11) (%_% ymm11) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm11) (%_% ymm12) (%_% ymm11) (Imm8 (word 170)) *)
  0xc5; 0x7d; 0x7f; 0x87; 0x40; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,576))) (%_% ymm8) *)
  0xc5; 0x7d; 0x7f; 0x8f; 0xc0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,704))) (%_% ymm9) *)
  0xc5; 0x7d; 0x7f; 0x97; 0x40; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,832))) (%_% ymm10) *)
  0xc5; 0x7d; 0x7f; 0x9f; 0xc0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,960))) (%_% ymm11) *)
  0xc5; 0xfd; 0x6f; 0x4e; 0x40;
                           (* VMOVDQA (%_% ymm1) (Memop Word256 (%% (rsi,64))) *)
  0xc5; 0xfd; 0x6f; 0x56; 0x60;
                           (* VMOVDQA (%_% ymm2) (Memop Word256 (%% (rsi,96))) *)
  0xc4; 0x62; 0x5d; 0x28; 0xe1;
                           (* VPMULDQ (%_% ymm12) (%_% ymm4) (%_% ymm1) *)
  0xc4; 0x62; 0x55; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm5) (%_% ymm1) *)
  0xc5; 0x7e; 0x16; 0xc4;  (* VMOVSHDUP (%_% ymm8) (%_% ymm4) *)
  0xc5; 0x7e; 0x16; 0xcd;  (* VMOVSHDUP (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x35; 0x28; 0xf9;
                           (* VPMULDQ (%_% ymm15) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0xe2; 0x5d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm4) (%_% ymm4) (%_% ymm2) *)
  0xc4; 0xe2; 0x55; 0x28; 0xea;
                           (* VPMULDQ (%_% ymm5) (%_% ymm5) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe0;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm0) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x62; 0x05; 0x28; 0xf8;
                           (* VPMULDQ (%_% ymm15) (%_% ymm15) (%_% ymm0) *)
  0xc4; 0xc1; 0x5d; 0xfa; 0xe4;
                           (* VPSUBD (%_% ymm4) (%_% ymm4) (%_% ymm12) *)
  0xc4; 0xc1; 0x55; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm5) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x35; 0xfa; 0xcf;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm15) *)
  0xc5; 0xfe; 0x16; 0xe4;  (* VMOVSHDUP (%_% ymm4) (%_% ymm4) *)
  0xc5; 0xfe; 0x16; 0xed;  (* VMOVSHDUP (%_% ymm5) (%_% ymm5) *)
  0xc4; 0xc3; 0x5d; 0x02; 0xe0; 0xaa;
                           (* VPBLENDD (%_% ymm4) (%_% ymm4) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc3; 0x55; 0x02; 0xe9; 0xaa;
                           (* VPBLENDD (%_% ymm5) (%_% ymm5) (%_% ymm9) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x4d; 0x28; 0xe1;
                           (* VPMULDQ (%_% ymm12) (%_% ymm6) (%_% ymm1) *)
  0xc4; 0x62; 0x45; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm7) (%_% ymm1) *)
  0xc5; 0x7e; 0x16; 0xc6;  (* VMOVSHDUP (%_% ymm8) (%_% ymm6) *)
  0xc5; 0x7e; 0x16; 0xcf;  (* VMOVSHDUP (%_% ymm9) (%_% ymm7) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x35; 0x28; 0xf9;
                           (* VPMULDQ (%_% ymm15) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0xe2; 0x4d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm6) (%_% ymm2) *)
  0xc4; 0xe2; 0x45; 0x28; 0xfa;
                           (* VPMULDQ (%_% ymm7) (%_% ymm7) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe0;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm0) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x62; 0x05; 0x28; 0xf8;
                           (* VPMULDQ (%_% ymm15) (%_% ymm15) (%_% ymm0) *)
  0xc4; 0xc1; 0x4d; 0xfa; 0xf4;
                           (* VPSUBD (%_% ymm6) (%_% ymm6) (%_% ymm12) *)
  0xc4; 0xc1; 0x45; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm7) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x35; 0xfa; 0xcf;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm15) *)
  0xc5; 0xfe; 0x16; 0xf6;  (* VMOVSHDUP (%_% ymm6) (%_% ymm6) *)
  0xc5; 0xfe; 0x16; 0xff;  (* VMOVSHDUP (%_% ymm7) (%_% ymm7) *)
  0xc4; 0xc3; 0x4d; 0x02; 0xf0; 0xaa;
                           (* VPBLENDD (%_% ymm6) (%_% ymm6) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc3; 0x45; 0x02; 0xf9; 0xaa;
                           (* VPBLENDD (%_% ymm7) (%_% ymm7) (%_% ymm9) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x7f; 0x67; 0x40;
                           (* VMOVDQA (Memop Word256 (%% (rdi,64))) (%_% ymm4) *)
  0xc5; 0xfd; 0x7f; 0xaf; 0xc0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,192))) (%_% ymm5) *)
  0xc5; 0xfd; 0x7f; 0xb7; 0x40; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,320))) (%_% ymm6) *)
  0xc5; 0xfd; 0x7f; 0xbf; 0xc0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,448))) (%_% ymm7) *)
  0xc5; 0xfd; 0x6f; 0x67; 0x60;
                           (* VMOVDQA (%_% ymm4) (Memop Word256 (%% (rdi,96))) *)
  0xc5; 0xfd; 0x6f; 0xaf; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm5) (Memop Word256 (%% (rdi,224))) *)
  0xc5; 0xfd; 0x6f; 0xb7; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm6) (Memop Word256 (%% (rdi,352))) *)
  0xc5; 0xfd; 0x6f; 0xbf; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm7) (Memop Word256 (%% (rdi,480))) *)
  0xc5; 0x7d; 0x6f; 0x87; 0x60; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm8) (Memop Word256 (%% (rdi,608))) *)
  0xc5; 0x7d; 0x6f; 0x8f; 0xe0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm9) (Memop Word256 (%% (rdi,736))) *)
  0xc5; 0x7d; 0x6f; 0x97; 0x60; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm10) (Memop Word256 (%% (rdi,864))) *)
  0xc5; 0x7d; 0x6f; 0x9f; 0xe0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (%_% ymm11) (Memop Word256 (%% (rdi,992))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x8c; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,140))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x2c; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1324))) *)
  0xc5; 0x4d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm6) (%_% ymm4) *)
  0xc5; 0xdd; 0xfe; 0xe6;  (* VPADDD (%_% ymm4) (%_% ymm4) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xf4;
                           (* VMOVSHDUP (%_% ymm6) (%_% ymm12) *)
  0xc4; 0x62; 0x4d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm6) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xf5;
                           (* VPSUBD (%_% ymm6) (%_% ymm12) (%_% ymm13) *)
  0xc5; 0x45; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm7) (%_% ymm5) *)
  0xc5; 0xd5; 0xfe; 0xef;  (* VPADDD (%_% ymm5) (%_% ymm5) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0xc1; 0x7e; 0x16; 0xfc;
                           (* VMOVSHDUP (%_% ymm7) (%_% ymm12) *)
  0xc4; 0x62; 0x45; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm7) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0xc1; 0x1d; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x88; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,136))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x28; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1320))) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xe0;
                           (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm8) *)
  0xc4; 0x41; 0x3d; 0xfe; 0xc2;
                           (* VPADDD (%_% ymm8) (%_% ymm8) (%_% ymm10) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xd5;
                           (* VPSUBD (%_% ymm10) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xe1;
                           (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm9) *)
  0xc4; 0x41; 0x35; 0xfe; 0xcb;
                           (* VPADDD (%_% ymm9) (%_% ymm9) (%_% ymm11) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x40; 0xe2;
                           (* VPMULLD (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x41; 0x7e; 0x16; 0xed;
                           (* VMOVSHDUP (%_% ymm13) (%_% ymm13) *)
  0xc4; 0x43; 0x15; 0x02; 0xee; 0xaa;
                           (* VPBLENDD (%_% ymm13) (%_% ymm13) (%_% ymm14) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x15; 0x40; 0xe8;
                           (* VPMULLD (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xdd;
                           (* VPSUBD (%_% ymm11) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x8e; 0x80; 0x00; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm1) (Memop Doubleword (%% (rsi,128))) *)
  0xc4; 0xe2; 0x7d; 0x58; 0x96; 0x20; 0x05; 0x00; 0x00;
                           (* VPBROADCASTD (%_% ymm2) (Memop Doubleword (%% (rsi,1312))) *)
  0xc5; 0x3d; 0xfa; 0xe4;  (* VPSUBD (%_% ymm12) (%_% ymm8) (%_% ymm4) *)
  0xc5; 0xbd; 0xfe; 0xe4;  (* VPADDD (%_% ymm4) (%_% ymm8) (%_% ymm4) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xc4;
                           (* VMOVSHDUP (%_% ymm8) (%_% ymm12) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xc0; 0xaa;
                           (* VPBLENDD (%_% ymm8) (%_% ymm12) (%_% ymm8) (Imm8 (word 170)) *)
  0xc5; 0x35; 0xfa; 0xe5;  (* VPSUBD (%_% ymm12) (%_% ymm9) (%_% ymm5) *)
  0xc5; 0xb5; 0xfe; 0xed;  (* VPADDD (%_% ymm5) (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xcc;
                           (* VMOVSHDUP (%_% ymm9) (%_% ymm12) *)
  0xc4; 0x62; 0x35; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x35; 0xfa; 0xce;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xc9; 0xaa;
                           (* VPBLENDD (%_% ymm9) (%_% ymm12) (%_% ymm9) (Imm8 (word 170)) *)
  0xc5; 0x2d; 0xfa; 0xe6;  (* VPSUBD (%_% ymm12) (%_% ymm10) (%_% ymm6) *)
  0xc5; 0xad; 0xfe; 0xf6;  (* VPADDD (%_% ymm6) (%_% ymm10) (%_% ymm6) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xd4;
                           (* VMOVSHDUP (%_% ymm10) (%_% ymm12) *)
  0xc4; 0x62; 0x2d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm10) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x2d; 0x28; 0xd2;
                           (* VPMULDQ (%_% ymm10) (%_% ymm10) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x2d; 0xfa; 0xd6;
                           (* VPSUBD (%_% ymm10) (%_% ymm10) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xd2; 0xaa;
                           (* VPBLENDD (%_% ymm10) (%_% ymm12) (%_% ymm10) (Imm8 (word 170)) *)
  0xc5; 0x25; 0xfa; 0xe7;  (* VPSUBD (%_% ymm12) (%_% ymm11) (%_% ymm7) *)
  0xc5; 0xa5; 0xfe; 0xff;  (* VPADDD (%_% ymm7) (%_% ymm11) (%_% ymm7) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm12) (%_% ymm1) *)
  0xc4; 0x41; 0x7e; 0x16; 0xdc;
                           (* VMOVSHDUP (%_% ymm11) (%_% ymm12) *)
  0xc4; 0x62; 0x25; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm11) (%_% ymm1) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm2) *)
  0xc4; 0x62; 0x25; 0x28; 0xda;
                           (* VPMULDQ (%_% ymm11) (%_% ymm11) (%_% ymm2) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x41; 0x1d; 0xfa; 0xe5;
                           (* VPSUBD (%_% ymm12) (%_% ymm12) (%_% ymm13) *)
  0xc4; 0x41; 0x25; 0xfa; 0xde;
                           (* VPSUBD (%_% ymm11) (%_% ymm11) (%_% ymm14) *)
  0xc4; 0x41; 0x7e; 0x16; 0xe4;
                           (* VMOVSHDUP (%_% ymm12) (%_% ymm12) *)
  0xc4; 0x43; 0x1d; 0x02; 0xdb; 0xaa;
                           (* VPBLENDD (%_% ymm11) (%_% ymm12) (%_% ymm11) (Imm8 (word 170)) *)
  0xc5; 0x7d; 0x7f; 0x87; 0x60; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,608))) (%_% ymm8) *)
  0xc5; 0x7d; 0x7f; 0x8f; 0xe0; 0x02; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,736))) (%_% ymm9) *)
  0xc5; 0x7d; 0x7f; 0x97; 0x60; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,864))) (%_% ymm10) *)
  0xc5; 0x7d; 0x7f; 0x9f; 0xe0; 0x03; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,992))) (%_% ymm11) *)
  0xc5; 0xfd; 0x6f; 0x4e; 0x40;
                           (* VMOVDQA (%_% ymm1) (Memop Word256 (%% (rsi,64))) *)
  0xc5; 0xfd; 0x6f; 0x56; 0x60;
                           (* VMOVDQA (%_% ymm2) (Memop Word256 (%% (rsi,96))) *)
  0xc4; 0x62; 0x5d; 0x28; 0xe1;
                           (* VPMULDQ (%_% ymm12) (%_% ymm4) (%_% ymm1) *)
  0xc4; 0x62; 0x55; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm5) (%_% ymm1) *)
  0xc5; 0x7e; 0x16; 0xc4;  (* VMOVSHDUP (%_% ymm8) (%_% ymm4) *)
  0xc5; 0x7e; 0x16; 0xcd;  (* VMOVSHDUP (%_% ymm9) (%_% ymm5) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x35; 0x28; 0xf9;
                           (* VPMULDQ (%_% ymm15) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0xe2; 0x5d; 0x28; 0xe2;
                           (* VPMULDQ (%_% ymm4) (%_% ymm4) (%_% ymm2) *)
  0xc4; 0xe2; 0x55; 0x28; 0xea;
                           (* VPMULDQ (%_% ymm5) (%_% ymm5) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe0;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm0) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x62; 0x05; 0x28; 0xf8;
                           (* VPMULDQ (%_% ymm15) (%_% ymm15) (%_% ymm0) *)
  0xc4; 0xc1; 0x5d; 0xfa; 0xe4;
                           (* VPSUBD (%_% ymm4) (%_% ymm4) (%_% ymm12) *)
  0xc4; 0xc1; 0x55; 0xfa; 0xed;
                           (* VPSUBD (%_% ymm5) (%_% ymm5) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x35; 0xfa; 0xcf;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm15) *)
  0xc5; 0xfe; 0x16; 0xe4;  (* VMOVSHDUP (%_% ymm4) (%_% ymm4) *)
  0xc5; 0xfe; 0x16; 0xed;  (* VMOVSHDUP (%_% ymm5) (%_% ymm5) *)
  0xc4; 0xc3; 0x5d; 0x02; 0xe0; 0xaa;
                           (* VPBLENDD (%_% ymm4) (%_% ymm4) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc3; 0x55; 0x02; 0xe9; 0xaa;
                           (* VPBLENDD (%_% ymm5) (%_% ymm5) (%_% ymm9) (Imm8 (word 170)) *)
  0xc4; 0x62; 0x4d; 0x28; 0xe1;
                           (* VPMULDQ (%_% ymm12) (%_% ymm6) (%_% ymm1) *)
  0xc4; 0x62; 0x45; 0x28; 0xe9;
                           (* VPMULDQ (%_% ymm13) (%_% ymm7) (%_% ymm1) *)
  0xc5; 0x7e; 0x16; 0xc6;  (* VMOVSHDUP (%_% ymm8) (%_% ymm6) *)
  0xc5; 0x7e; 0x16; 0xcf;  (* VMOVSHDUP (%_% ymm9) (%_% ymm7) *)
  0xc4; 0x62; 0x3d; 0x28; 0xf1;
                           (* VPMULDQ (%_% ymm14) (%_% ymm8) (%_% ymm1) *)
  0xc4; 0x62; 0x35; 0x28; 0xf9;
                           (* VPMULDQ (%_% ymm15) (%_% ymm9) (%_% ymm1) *)
  0xc4; 0xe2; 0x4d; 0x28; 0xf2;
                           (* VPMULDQ (%_% ymm6) (%_% ymm6) (%_% ymm2) *)
  0xc4; 0xe2; 0x45; 0x28; 0xfa;
                           (* VPMULDQ (%_% ymm7) (%_% ymm7) (%_% ymm2) *)
  0xc4; 0x62; 0x3d; 0x28; 0xc2;
                           (* VPMULDQ (%_% ymm8) (%_% ymm8) (%_% ymm2) *)
  0xc4; 0x62; 0x35; 0x28; 0xca;
                           (* VPMULDQ (%_% ymm9) (%_% ymm9) (%_% ymm2) *)
  0xc4; 0x62; 0x1d; 0x28; 0xe0;
                           (* VPMULDQ (%_% ymm12) (%_% ymm12) (%_% ymm0) *)
  0xc4; 0x62; 0x15; 0x28; 0xe8;
                           (* VPMULDQ (%_% ymm13) (%_% ymm13) (%_% ymm0) *)
  0xc4; 0x62; 0x0d; 0x28; 0xf0;
                           (* VPMULDQ (%_% ymm14) (%_% ymm14) (%_% ymm0) *)
  0xc4; 0x62; 0x05; 0x28; 0xf8;
                           (* VPMULDQ (%_% ymm15) (%_% ymm15) (%_% ymm0) *)
  0xc4; 0xc1; 0x4d; 0xfa; 0xf4;
                           (* VPSUBD (%_% ymm6) (%_% ymm6) (%_% ymm12) *)
  0xc4; 0xc1; 0x45; 0xfa; 0xfd;
                           (* VPSUBD (%_% ymm7) (%_% ymm7) (%_% ymm13) *)
  0xc4; 0x41; 0x3d; 0xfa; 0xc6;
                           (* VPSUBD (%_% ymm8) (%_% ymm8) (%_% ymm14) *)
  0xc4; 0x41; 0x35; 0xfa; 0xcf;
                           (* VPSUBD (%_% ymm9) (%_% ymm9) (%_% ymm15) *)
  0xc5; 0xfe; 0x16; 0xf6;  (* VMOVSHDUP (%_% ymm6) (%_% ymm6) *)
  0xc5; 0xfe; 0x16; 0xff;  (* VMOVSHDUP (%_% ymm7) (%_% ymm7) *)
  0xc4; 0xc3; 0x4d; 0x02; 0xf0; 0xaa;
                           (* VPBLENDD (%_% ymm6) (%_% ymm6) (%_% ymm8) (Imm8 (word 170)) *)
  0xc4; 0xc3; 0x45; 0x02; 0xf9; 0xaa;
                           (* VPBLENDD (%_% ymm7) (%_% ymm7) (%_% ymm9) (Imm8 (word 170)) *)
  0xc5; 0xfd; 0x7f; 0x67; 0x60;
                           (* VMOVDQA (Memop Word256 (%% (rdi,96))) (%_% ymm4) *)
  0xc5; 0xfd; 0x7f; 0xaf; 0xe0; 0x00; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,224))) (%_% ymm5) *)
  0xc5; 0xfd; 0x7f; 0xb7; 0x60; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,352))) (%_% ymm6) *)
  0xc5; 0xfd; 0x7f; 0xbf; 0xe0; 0x01; 0x00; 0x00;
                           (* VMOVDQA (Memop Word256 (%% (rdi,480))) (%_% ymm7) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0xc3                     (* RET *)
];;

let mldsa_intt_tmc = define_trimmed "mldsa_intt_tmc" mldsa_intt_mc;;
let MLDSA_INTT_TMC_EXEC = X86_MK_CORE_EXEC_RULE mldsa_intt_tmc;;

(* ------------------------------------------------------------------------- *)
(* Data tables that are assumed in the precondition.                         *)
(* ------------------------------------------------------------------------- *)

(*** The 624-word qdata table from mldsa-native mldsa/src/native/x86_64/src/
 *** consts.c (commit 06583155): 8XQ, 8XQINV, 8XDIV_QINV and 8XDIV at
 *** offsets 0, 8, 16 and 24, then the Barrett-twisted zetas at 32 and the
 *** plain zetas at 328. The last iNTT layer uses the Montgomery-twisted
 *** zeta at offset 32.
 ***)
let mldsa_complete_qdata = define `mldsa_complete_qdata:int list = [
  &8380417; &8380417; &8380417; &8380417; &8380417; &8380417; &8380417; &8380417;
  &58728449; &58728449; &58728449; &58728449; &58728449; &58728449; &58728449; &58728449;
  -- &8395782; -- &8395782; -- &8395782; -- &8395782; -- &8395782; -- &8395782; -- &8395782; -- &8395782;
  &41978; &41978; &41978; &41978; &41978; &41978; &41978; &41978;
  -- &151046689; -- &1830765815; &1929875198; &1927777021; -- &1640767044; -- &1477910808; -- &1612161320; -- &1640734244;
  -- &308362795; -- &308362795; -- &308362795; -- &308362795; &1815525077; &1815525077; &1815525077; &1815525077;
  &1374673747; &1374673747; &1374673747; &1374673747; &1091570561; &1091570561; &1091570561; &1091570561;
  &1929495947; &1929495947; &1929495947; &1929495947; -- &515185417; -- &515185417; -- &515185417; -- &515185417;
  &285697463; &285697463; &285697463; &285697463; -- &625853735; -- &625853735; -- &625853735; -- &625853735;
  -- &1727305304; -- &1727305304; -- &2082316400; -- &2082316400; &1364982364; &1364982364; -- &858240904; -- &858240904;
  -- &1806278032; -- &1806278032; -- &222489248; -- &222489248; &346752664; &346752664; -- &684667771; -- &684667771;
  -- &1654287830; -- &1654287830; &878576921; &878576921; &1257667337; &1257667337; &748618600; &748618600;
  -- &329347125; -- &329347125; -- &1837364258; -- &1837364258; &1443016191; &1443016191; &1170414139; &1170414139;
  &1846138265; &1631226336; &1404529459; -- &1838055109; -- &1594295555; &1076973524; &1898723372; &594436433;
  &202001019; &475984260; &561427818; -- &1797021249; &1061813248; -- &2059733581; &1661512036; &1104976547;
  &1750224323; &901666090; -- &418987550; -- &1831915353; &1925356481; -- &992097815; -- &879957084; -- &2024403852;
  -- &1484874664; &1636082790; &285388938; &1983539117; &1495136972; &950076368; &1714807468; &952438995;
  &1574918427; -- &1350681039; &2143979939; -- &1599739335; &1285853323; &993005454; &1440787840; -- &568627424;
  &783134478; &588790216; -- &289871779; &1262003603; -- &2135294594; &1018755525; &889861155; -- &1665705315;
  -- &1321868265; -- &1225434135; &1784632064; -- &666258756; -- &675310538; &1555941048; &1999506068; &1499481951;
  &695180180; &1375177022; -- &1777179795; -- &334803717; &178766299; &518252220; -- &1957047970; -- &1146323031;
  &654783359; &1974159335; -- &1651689966; -- &140455867; &1039411342; -- &1955560694; -- &1529189038; &2131021878;
  &247357819; -- &1518161567; &86965173; -- &1708872713; -- &1787797779; -- &1638590967; &120646188; &1669960606;
  &916321552; -- &1155548552; -- &2143745726; -- &1210558298; &1261461890; &318346816; -- &628664287; &1729304568;
  -- &1422575624; -- &1424130038; &1185330464; -- &235321234; -- &168022240; -- &1206536194; -- &985155484; &894060583;
  &898413; &1363460238; &605900043; -- &2027833504; -- &14253662; -- &1014493059; -- &863641633; -- &1819892093;
  -- &2124962073; &1223601433; &1920467227; &1637785316; &1536588520; -- &694382729; -- &235104446; &1045062172;
  -- &831969619; &300448763; -- &756955444; &260312805; -- &1554794072; -- &1339088280; &2040058690; &853476187;
  &2047270596; &1723816713; &1591599803; &440824168; -- &1119856484; -- &1544891539; -- &155290192; &973777462;
  -- &991903578; -- &912367099; &44694137; -- &1176904444; &421552614; &818371958; -- &1747917558; &325927722;
  -- &908452108; -- &1851023419; &1176751719; &1354528380; &72690498; &314284737; -- &985022747; -- &963438279;
  &1078959975; -- &604552167; &1021949428; -- &608791570; -- &173440395; &2126092136; &1316619236; &1039370342;
  -- &6087993; &110126092; -- &565464272; &1758099917; &1600929361; -- &879867909; &1809756372; -- &400711272;
  -- &1363007700; -- &30313375; &326425360; -- &1683520342; &517299994; -- &2027935492; &1372618620; -- &128353682;
  &1123881663; -- &137583815; &635454918; &642772911; -- &45766801; -- &671509323; &2070602178; -- &419615363;
  -- &1216882040; &270590488; &1276805128; -- &371462360; &1357098057; &384158533; -- &827959816; &596344473;
  -- &702390549; &279505433; &260424530; &71875110; &1208667171; &1499603926; -- &2036925262; &540420426;
  -- &746144248; &1420958686; -- &2032221021; -- &1904936414; -- &1257750362; -- &1926727420; -- &1931587462; -- &1258381762;
  -- &885133339; -- &1629985060; -- &1967222129; -- &6363718; &1287922800; -- &1136965286; -- &1779436847; -- &1116720494;
  -- &1042326957; -- &1405999311; -- &713994583; -- &940195359; &1542497137; -- &2061661095; &883155599; -- &1726753853;
  &1547952704; -- &394851342; -- &283780712; -- &776003547; -- &1123958025; -- &201262505; -- &1934038751; -- &374860238;
  -- &3975713; -- &3572223; &3765607; &3761513; -- &3201494; -- &2883726; -- &3145678; -- &3201430;
  -- &601683; -- &601683; -- &601683; -- &601683; &3542485; &3542485; &3542485; &3542485;
  &2682288; &2682288; &2682288; &2682288; &2129892; &2129892; &2129892; &2129892;
  &3764867; &3764867; &3764867; &3764867; -- &1005239; -- &1005239; -- &1005239; -- &1005239;
  &557458; &557458; &557458; &557458; -- &1221177; -- &1221177; -- &1221177; -- &1221177;
  -- &3370349; -- &3370349; -- &4063053; -- &4063053; &2663378; &2663378; -- &1674615; -- &1674615;
  -- &3524442; -- &3524442; -- &434125; -- &434125; &676590; &676590; -- &1335936; -- &1335936;
  -- &3227876; -- &3227876; &1714295; &1714295; &2453983; &2453983; &1460718; &1460718;
  -- &642628; -- &642628; -- &3585098; -- &3585098; &2815639; &2815639; &2283733; &2283733;
  &3602218; &3182878; &2740543; -- &3586446; -- &3110818; &2101410; &3704823; &1159875;
  &394148; &928749; &1095468; -- &3506380; &2071829; -- &4018989; &3241972; &2156050;
  &3415069; &1759347; -- &817536; -- &3574466; &3756790; -- &1935799; -- &1716988; -- &3950053;
  -- &2897314; &3192354; &556856; &3870317; &2917338; &1853806; &3345963; &1858416;
  &3073009; -- &2635473; &4183372; -- &3121440; &2508980; &1937570; &2811291; -- &1109516;
  &1528066; &1148858; -- &565603; &2462444; -- &4166425; &1987814; &1736313; -- &3250154;
  -- &2579253; -- &2391089; &3482206; -- &1300016; -- &1317678; &3035980; &3901472; &2925816;
  &1356448; &2683270; -- &3467665; -- &653275; &348812; &1011223; -- &3818627; -- &2236726;
  &1277625; &3852015; -- &3222807; -- &274060; &2028118; -- &3815725; -- &2983781; &4158088;
  &482649; -- &2962264; &169688; -- &3334383; -- &3488383; -- &3197248; &235407; &3258457;
  &1787943; -- &2254727; -- &4182915; -- &2362063; &2461387; &621164; -- &1226661; &3374250;
  -- &2775755; -- &2778788; &2312838; -- &459163; -- &327848; -- &2354215; -- &1922253; &1744507;
  &1753; &2660408; &1182243; -- &3956745; -- &27812; -- &1979497; -- &1685153; -- &3551006;
  -- &4146264; &2387513; &3747250; &3195676; &2998219; -- &1354892; -- &458740; &2039144;
  -- &1623354; &586241; -- &1476985; &507927; -- &3033742; -- &2612853; &3980599; &1665318;
  &3994671; &3363542; &3105558; &860144; -- &2185084; -- &3014420; -- &303005; &1900052;
  -- &1935420; -- &1780227; &87208; -- &2296397; &822541; &1596822; -- &3410568; &635956;
  -- &1772588; -- &3611750; &2296099; &2642980; &141835; &613238; -- &1921994; -- &1879878;
  &2105286; -- &1179613; &1994046; -- &1187885; -- &338420; &4148469; &2569011; &2028038;
  -- &11879; &214880; -- &1103344; &3430436; &3123762; -- &1716814; &3531229; -- &781875;
  -- &2659525; -- &59148; &636927; -- &3284915; &1009365; -- &3956944; &2678278; -- &250446;
  &2192938; -- &268456; &1239911; &1254190; -- &89301; -- &1310261; &4040196; -- &818761;
  -- &2374402; &527981; &2491325; -- &724804; &2647994; &749577; -- &1615530; &1163598;
  -- &1370517; &545376; &508145; &140244; &2358373; &2926054; -- &3974485; &1054478;
  -- &1455890; &2772600; -- &3965306; -- &3716946; -- &2454145; -- &3759465; -- &3768948; -- &2455377;
  -- &1727088; -- &3180456; -- &3838479; -- &12417; &2513018; -- &2218467; -- &3472069; -- &2178965;
  -- &2033807; -- &2743411; -- &1393159; -- &1834526; &3009748; -- &4022750; &1723229; -- &3369273;
  &3020393; -- &770441; -- &553718; -- &1514152; -- &2193087; -- &392707; -- &3773731; -- &731434
]`;;

let LENGTH_MLDSA_INTT_TMC =
  REWRITE_CONV[mldsa_intt_tmc] `LENGTH mldsa_intt_tmc`
  |> CONV_RULE(RAND_CONV LENGTH_CONV);;

let MLDSA_INTT_POSTAMBLE_LENGTH = new_definition
  `MLDSA_INTT_POSTAMBLE_LENGTH = 1`;;

let MLDSA_INTT_CORE_END = new_definition
  `MLDSA_INTT_CORE_END = LENGTH mldsa_intt_tmc - MLDSA_INTT_POSTAMBLE_LENGTH`;;

let LENGTH_SIMPLIFY_CONV =
  PURE_REWRITE_CONV[LENGTH_MLDSA_INTT_TMC;
                    MLDSA_INTT_CORE_END;
                    MLDSA_INTT_POSTAMBLE_LENGTH] THENC
  ONCE_DEPTH_CONV NUM_SUB_CONV;;

(* ------------------------------------------------------------------------- *)
(* Correctness proof.                                                        *)
(* ------------------------------------------------------------------------- *)


let MLDSA_INTT_CORRECT = prove
  (`forall a zetas (zetas_list:int32 list) x pc.
    aligned 32 a /\
    aligned 32 zetas /\
    nonoverlapping (word pc, LENGTH mldsa_intt_tmc) (a, 1024) /\
    nonoverlapping (word pc, LENGTH mldsa_intt_tmc) (zetas, 2496) /\
    nonoverlapping (a, 1024) (zetas, 2496)
    ==> ensures x86
          (\s. bytes_loaded s (word pc) (BUTLAST mldsa_intt_tmc) /\
              read RIP s = word pc /\
              C_ARGUMENTS [a; zetas] s /\
              wordlist_from_memory(zetas,624) s = MAP (iword: int -> 32 word) mldsa_complete_qdata /\
              (forall i. i < 256 ==> abs(ival(x i)) <= &8380416) /\
              forall i. i < 256
                  ==> read(memory :> bytes32(word_add a (word(4 * i)))) s =
                      x i)
          (\s. read RIP s = word(pc + MLDSA_INTT_CORE_END) /\
              (forall i. i < 256
                        ==> let zi =
                      read(memory :> bytes32(word_add a (word(4 * i)))) s in
                      (ival zi == mldsa_inverse_ntt (ival o x) i) (mod &8380417) /\
                      abs(ival zi) <= &6285312))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
          MAYCHANGE [RAX] ,, MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes(a,1024)])`,
  CONV_TAC LENGTH_SIMPLIFY_CONV THEN

  (*** Setup - introduce variables and break down assumptions ***)
  MAP_EVERY X_GEN_TAC
   [`a:int64`; `zetas:int64`; `zetas_list:int32 list`; `x:num->int32`; `pc:num`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; C_ARGUMENTS;
              NONOVERLAPPING_CLAUSES; ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

(*** Pull out the bounds assumption since we don't need to expand it
 *** until much later, and it keeps things a bit smaller and simpler
 ***)

  GLOBALIZE_PRECONDITION_TAC THEN

(*** But do expand all the input[i] = x i assumptions ***)

  CONV_TAC(RATOR_CONV(LAND_CONV(ONCE_DEPTH_CONV EXPAND_CASES_CONV))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN

  REWRITE_TAC [SOME_FLAGS; fst MLDSA_INTT_TMC_EXEC] THEN

  GHOST_INTRO_TAC `init_ymm0:int256` `read YMM0` THEN
  GHOST_INTRO_TAC `init_ymm1:int256` `read YMM1` THEN
  GHOST_INTRO_TAC `init_ymm2:int256` `read YMM2` THEN

  ENSURES_INIT_TAC "s0" THEN

(*** First restructure all the loads from the a pointer ***)

  MP_TAC(end_itlist CONJ (map (fun n ->
    READ_MEMORY_MERGE_CONV 3 (subst[mk_small_numeral(32*n),`n:num`]
      `read (memory :> bytes256(word_add a (word n))) s0`)) (0--31))) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`read (memory :> bytes32 a) s = x`] THEN
  CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN STRIP_TAC THEN

(*** Expand the qdata table ***)

  FIRST_X_ASSUM(MP_TAC o CONV_RULE (LAND_CONV WORDLIST_FROM_MEMORY_CONV)) THEN
  REWRITE_TAC[mldsa_complete_qdata; MAP; CONS_11] THEN
  STRIP_TAC THEN

(*** Restructure zeta entries ***)

  MP_TAC(end_itlist CONJ (map (fun n ->
    READ_MEMORY_MERGE_CONV 3 (subst[mk_small_numeral(32*n),`n:num`]
      `read (memory :> bytes256(word_add zetas (word n))) s0`)) (0--77))) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`read (memory :> bytes32 a) s = x`] THEN
  CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN STRIP_TAC THEN

(*** Restore some zeta entries for later use ***)

  FIRST_ASSUM(MP_TAC o check
   (can (term_match [] `read (memory :> bytes256 (word_add zetas (word 128))) s0 = xxx`) o concl)) THEN
  CONV_TAC(LAND_CONV(READ_MEMORY_SPLIT_CONV 3)) THEN
  CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN STRIP_TAC THEN

  FIRST_ASSUM(MP_TAC o check
   (can (term_match [] `read (memory :> bytes256 (word_add zetas (word 1312))) s0 = xxx`) o concl)) THEN
  CONV_TAC(LAND_CONV(READ_MEMORY_SPLIT_CONV 3)) THEN
  CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN STRIP_TAC THEN

(*** Execute the inverse NTT simulation ***)

  (let step = X86_STEPS_TAC MLDSA_INTT_TMC_EXEC
   and simplify = SIMD_SIMPLIFY_ABBREV_TAC[mldsa_barmul; mldsa_montmul]
                        [WORD_ADD_MLDSA_MONTMUL;
                         WORD_ADD_MLDSA_MONTMUL_ALT; WORD_SUB_MLDSA_MONTMUL] in
   MAP_EVERY (fun n -> step [n] THEN simplify) (1--1930)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

(**** Reverse the restructuring by splitting the 256-bit words up ***)

  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(SIMD_SIMPLIFY_CONV[]) o
    CONV_RULE(READ_MEMORY_SPLIT_CONV 3) o
    check (can (term_match [] `read qqq s:int256 = xxx`) o concl))) THEN

(*** Expand the cases in the conclusion ***)

  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[INT_ABS_BOUNDS; WORD_ADD_0] THEN

(*** Rewrite with assumptions then throw them away ***)

  ASM_REWRITE_TAC[] THEN DISCARD_MATCHING_ASSUMPTIONS [`read c s = x`] THEN

(*** Remove one other non-arithmetical oddity ***)

  W(fun (asl,w) ->
     let asms =
        map snd (filter (is_local_definition
                          [mldsa_barmul; mldsa_montmul] o concl o snd) asl) in
     MP_TAC(end_itlist CONJ (rev asms)) THEN
     MAP_EVERY (fun t -> UNDISCH_THEN (concl t) (K ALL_TAC)) asms) THEN

  REWRITE_TAC[WORD_BLAST `word_subword (x:int64) (0,64) = x`] THEN
  REWRITE_TAC[WORD_BLAST
   `word_subword (word_ushr (word_join (h:int32) (l:int32):int64) 32) (0,32) =
    h`] THEN

  STRIP_TAC THEN

(*** Try splitting into 256 subgoals and applying CONGBOUND ***)

  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN

  W(fun (asl,w) ->
    let lfn = PROCESS_BOUND_ASSUMPTIONS
      (CONJUNCTS(tryfind (CONV_RULE EXPAND_CASES_CONV o snd) asl))
    and asms =
      map snd (filter (is_local_definition
                        [mldsa_barmul; mldsa_montmul] o concl o snd) asl) in
    let lfn' = LOCAL_CONGBOUND_RULE lfn (rev asms) in

    REPEAT(GEN_REWRITE_TAC I
     [TAUT `p /\ q /\ r /\ s <=> (p /\ q /\ r) /\ s`] THEN CONJ_TAC) THEN
    W(MP_TAC o ASM_CONGBOUND_RULE lfn' o rand o lhand o rator o lhand o snd) THEN
   (MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
     [REWRITE_TAC[INVERSE_MOD_CONV `inverse_mod 8380417 4294967296`] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] INT_CONG_TRANS) THEN
      CONV_TAC(ONCE_DEPTH_CONV MLDSA_INVERSE_NTT_CONV) THEN
      REWRITE_TAC[GSYM INT_REM_EQ; o_THM] THEN CONV_TAC INT_REM_DOWN_CONV THEN
      REWRITE_TAC[INT_REM_EQ] THEN
      REWRITE_TAC[REAL_INT_CONGRUENCE; INT_OF_NUM_EQ; ARITH_EQ] THEN
      REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      (* Integer closure needs no execution assumptions. *)
      POP_ASSUM_LIST(K REAL_INTEGER_TAC);
      MATCH_MP_TAC(INT_ARITH
       `l':int <= l /\ u <= u'
        ==> l <= x /\ x <= u ==> l' <= x /\ x <= u'`) THEN
      CONV_TAC INT_REDUCE_CONV])));;

(* ------------------------------------------------------------------------- *)
(* Subroutine correctness theorems.                                          *)
(* ------------------------------------------------------------------------- *)

let MLDSA_INTT_NOIBT_SUBROUTINE_CORRECT = prove
 (`forall a zetas (zetas_list:int32 list) x pc stackpointer returnaddress.
    aligned 32 a /\
    aligned 32 zetas /\
    nonoverlapping (word pc,LENGTH mldsa_intt_tmc) (a, 1024) /\
    nonoverlapping (word pc,LENGTH mldsa_intt_tmc) (zetas, 2496) /\
    nonoverlapping (a, 1024) (zetas, 2496) /\
    nonoverlapping (stackpointer,8) (a, 1024) /\
    nonoverlapping (stackpointer,8) (zetas, 2496)
    ==> ensures x86
          (\s. bytes_loaded s (word pc) mldsa_intt_tmc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [a; zetas] s /\
              wordlist_from_memory(zetas,624) s = MAP (iword: int -> 32 word) mldsa_complete_qdata /\
              (forall i. i < 256 ==> abs(ival(x i)) <= &8380416) /\
              forall i. i < 256
                  ==> read(memory :> bytes32(word_add a (word(4 * i)))) s =
                      x i)
          (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              (forall i. i < 256
                        ==> let zi =
                      read(memory :> bytes32(word_add a (word(4 * i)))) s in
                      (ival zi == mldsa_inverse_ntt (ival o x) i) (mod &8380417) /\
                      abs(ival zi) <= &6285312))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(a,1024)])`,
  let TWEAK_CONV = ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV in
  CONV_TAC TWEAK_CONV THEN
  X86_PROMOTE_RETURN_NOSTACK_TAC mldsa_intt_tmc
    (CONV_RULE TWEAK_CONV (CONV_RULE LENGTH_SIMPLIFY_CONV MLDSA_INTT_CORRECT)));;

let MLDSA_INTT_SUBROUTINE_CORRECT = prove
 (`forall a zetas (zetas_list:int32 list) x pc stackpointer returnaddress.
    aligned 32 a /\
    aligned 32 zetas /\
    nonoverlapping (word pc,LENGTH mldsa_intt_mc) (a, 1024) /\
    nonoverlapping (word pc,LENGTH mldsa_intt_mc) (zetas, 2496) /\
    nonoverlapping (a, 1024) (zetas, 2496) /\
    nonoverlapping (stackpointer,8) (a, 1024) /\
    nonoverlapping (stackpointer,8) (zetas, 2496)
    ==> ensures x86
          (\s. bytes_loaded s (word pc) mldsa_intt_mc /\
              read RIP s = word pc /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [a; zetas] s /\
              wordlist_from_memory(zetas,624) s = MAP (iword: int -> 32 word) mldsa_complete_qdata /\
              (forall i. i < 256 ==> abs(ival(x i)) <= &8380416) /\
              forall i. i < 256
                  ==> read(memory :> bytes32(word_add a (word(4 * i)))) s =
                      x i)
          (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              (forall i. i < 256
                        ==> let zi =
                      read(memory :> bytes32(word_add a (word(4 * i)))) s in
                      (ival zi == mldsa_inverse_ntt (ival o x) i) (mod &8380417) /\
                      abs(ival zi) <= &6285312))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(a,1024)])`,
  let TWEAK_CONV = ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV in
  CONV_TAC TWEAK_CONV THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
  (CONV_RULE TWEAK_CONV MLDSA_INTT_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Windows ABI version.                                                      *)
(* ------------------------------------------------------------------------- *)

let mldsa_intt_windows_mc = define_from_elf
    "mldsa_intt_windows_mc" "x86/mldsa/mldsa_intt.obj";;

let mldsa_intt_windows_tmc = define_trimmed
    "mldsa_intt_windows_tmc" mldsa_intt_windows_mc;;

let MLDSA_INTT_WINDOWS_TMC_EXEC = X86_MK_EXEC_RULE mldsa_intt_windows_tmc;;

let MLDSA_INTT_NOIBT_WINDOWS_SUBROUTINE_CORRECT = prove
 (`forall a zetas (zetas_list:int32 list) x pc stackpointer returnaddress.
        aligned 32 a /\
        aligned 32 zetas /\
        nonoverlapping (word pc,LENGTH mldsa_intt_windows_tmc) (a, 1024) /\
        nonoverlapping (word pc,LENGTH mldsa_intt_windows_tmc) (zetas, 2496) /\
        nonoverlapping (a, 1024) (zetas, 2496) /\
        nonoverlapping (word_sub stackpointer (word 176),184) (a, 1024) /\
        nonoverlapping (word_sub stackpointer (word 176),176) (zetas, 2496) /\
        nonoverlapping (word pc,LENGTH mldsa_intt_windows_tmc)
                       (word_sub stackpointer (word 176),176)
        ==> ensures x86
              (\s. bytes_loaded s (word pc) mldsa_intt_windows_tmc /\
                   read RIP s = word pc /\
                   read RSP s = stackpointer /\
                   read (memory :> bytes64 stackpointer) s = returnaddress /\
                   WINDOWS_C_ARGUMENTS [a; zetas] s /\
                   wordlist_from_memory(zetas,624) s = MAP (iword: int -> 32 word) mldsa_complete_qdata /\
                   (forall i. i < 256 ==> abs(ival(x i)) <= &8380416) /\
                   forall i. i < 256
                       ==> read(memory :> bytes32(word_add a (word(4 * i)))) s =
                           x i)
              (\s. read RIP s = returnaddress /\
                   read RSP s = word_add stackpointer (word 8) /\
                   (forall i. i < 256
                             ==> let zi =
                           read(memory :> bytes32(word_add a (word(4 * i)))) s in
                           (ival zi == mldsa_inverse_ntt (ival o x) i) (mod &8380417) /\
                           abs(ival zi) <= &6285312))
              (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176)] ,,
              MAYCHANGE [memory :> bytes(a,1024)])`,

  CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN

  REPLICATE_TAC 5 GEN_TAC THEN
  WORD_FORALL_OFFSET_TAC 176 THEN REPEAT GEN_TAC THEN

  REWRITE_TAC[fst MLDSA_INTT_WINDOWS_TMC_EXEC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[WINDOWS_C_ARGUMENTS] THEN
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
  REWRITE_TAC(map GSYM [YMM6;YMM7;YMM8;YMM9;YMM10;YMM11;YMM12;YMM13;YMM14;YMM15]) THEN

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
  X86_STEPS_TAC MLDSA_INTT_WINDOWS_TMC_EXEC (1--15) THEN

  MP_TAC(SPECL [`a:int64`; `zetas:int64`; `zetas_list:int32 list`; `x:num->int32`; `pc + 92`]
    (CONV_RULE LENGTH_SIMPLIFY_CONV MLDSA_INTT_CORRECT)) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN

  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV)) THEN

  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  
  X86_BIGSTEP_TAC MLDSA_INTT_WINDOWS_TMC_EXEC "s16" THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
     (BYTES_LOADED_SUBPROGRAM_RULE mldsa_intt_windows_tmc
     (REWRITE_RULE[BUTLAST_CLAUSES]
      (AP_TERM `BUTLAST:byte list->byte list` mldsa_intt_tmc))
     92));
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV))] THEN

  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s16`;
    `ymm7_epilog = read YMM7 s16`;
    `ymm8_epilog = read YMM8 s16`;
    `ymm9_epilog = read YMM9 s16`;
    `ymm10_epilog = read YMM10 s16`;
    `ymm11_epilog = read YMM11 s16`;
    `ymm12_epilog = read YMM12 s16`;
    `ymm13_epilog = read YMM13 s16`;
    `ymm14_epilog = read YMM14 s16`;
    `ymm15_epilog = read YMM15 s16`] THEN

  X86_STEPS_TAC MLDSA_INTT_WINDOWS_TMC_EXEC (17--30) THEN

  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let MLDSA_INTT_WINDOWS_SUBROUTINE_CORRECT = prove
 (`forall a zetas (zetas_list:int32 list) x pc stackpointer returnaddress.
        aligned 32 a /\
        aligned 32 zetas /\
        nonoverlapping (word pc,LENGTH mldsa_intt_windows_mc) (a, 1024) /\
        nonoverlapping (word pc,LENGTH mldsa_intt_windows_mc) (zetas, 2496) /\
        nonoverlapping (a, 1024) (zetas, 2496) /\
        nonoverlapping (word_sub stackpointer (word 176),184) (a, 1024) /\
        nonoverlapping (word_sub stackpointer (word 176),176) (zetas, 2496) /\
        nonoverlapping (word pc,LENGTH mldsa_intt_windows_mc)
                       (word_sub stackpointer (word 176),176)
        ==> ensures x86
              (\s. bytes_loaded s (word pc) mldsa_intt_windows_mc /\
                   read RIP s = word pc /\
                   read RSP s = stackpointer /\
                   read (memory :> bytes64 stackpointer) s = returnaddress /\
                   WINDOWS_C_ARGUMENTS [a; zetas] s /\
                   wordlist_from_memory(zetas,624) s = MAP (iword: int -> 32 word) mldsa_complete_qdata /\
                   (forall i. i < 256 ==> abs(ival(x i)) <= &8380416) /\
                   forall i. i < 256
                       ==> read(memory :> bytes32(word_add a (word(4 * i)))) s =
                           x i)
              (\s. read RIP s = returnaddress /\
                   read RSP s = word_add stackpointer (word 8) /\
                   (forall i. i < 256
                             ==> let zi =
                           read(memory :> bytes32(word_add a (word(4 * i)))) s in
                           (ival zi == mldsa_inverse_ntt (ival o x) i) (mod &8380417) /\
                           abs(ival zi) <= &6285312))
              (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176)] ,,
              MAYCHANGE [memory :> bytes(a,1024)])`,
  let TWEAK_CONV = ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV in
  CONV_TAC TWEAK_CONV THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
  (CONV_RULE TWEAK_CONV MLDSA_INTT_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;
