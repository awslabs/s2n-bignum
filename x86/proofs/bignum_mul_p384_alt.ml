(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Multiplication modulo p_384 (alternative version).                        *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;

(**** print_literal_from_elf "x86/p384/bignum_mul_p384_alt.o";;
 ****)

let bignum_mul_p384_alt_mc =
  define_assert_from_elf "bignum_mul_p384_alt_mc" "x86/p384/bignum_mul_p384_alt.o"
[
  0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x30;  (* SUB (% rsp) (Imm8 (word 48)) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x4d; 0x11; 0xf6;        (* ADC (% r14) (% r14) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x11; 0xdb;        (* ADC (% rbx) (% rbx) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x48; 0x89; 0x6c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x11; 0xed;        (* ADC (% rbp) (% rbp) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x74; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r14) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x4d; 0x11; 0xc0;        (* ADC (% r8) (% r8) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x89; 0x5c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rbx) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x4d; 0x11; 0xc9;        (* ADC (% r9) (% r9) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x21;        (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rbp) *)
  0x45; 0x31; 0xd2;        (* XOR (% r10d) (% r10d) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4d; 0x11; 0xd2;        (* ADC (% r10) (% r10) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x61; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,8))) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x4d; 0x11; 0xdb;        (* ADC (% r11) (% r11) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x61; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,16))) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x4d; 0x11; 0xe4;        (* ADC (% r12) (% r12) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x61; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,24))) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x4d; 0x11; 0xed;        (* ADC (% r13) (% r13) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x61; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,32))) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0x61; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rcx,40))) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x48; 0xc1; 0xe0; 0x20;  (* SHL (% rax) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xcb;        (* MOV (% rbx) (% r9) *)
  0x4c; 0x0f; 0xa4; 0xc3; 0x20;
                           (* SHLD (% rbx) (% r8) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xd1;        (* MOV (% rcx) (% r10) *)
  0x4c; 0x0f; 0xa4; 0xc9; 0x20;
                           (* SHLD (% rcx) (% r9) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x0f; 0xa4; 0xd2; 0x20;
                           (* SHLD (% rdx) (% r10) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xe5;        (* MOV (% rbp) (% r12) *)
  0x4c; 0x0f; 0xa4; 0xdd; 0x20;
                           (* SHLD (% rbp) (% r11) (Imm8 (word 32)) *)
  0x4c; 0x89; 0xee;        (* MOV (% rsi) (% r13) *)
  0x4c; 0x0f; 0xa4; 0xe6; 0x20;
                           (* SHLD (% rsi) (% r12) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xee;        (* MOV (% r14) (% r13) *)
  0x49; 0xc1; 0xee; 0x20;  (* SHR (% r14) (Imm8 (word 32)) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x49; 0x29; 0xc7;        (* SUB (% r15) (% rax) *)
  0x48; 0x19; 0xd8;        (* SBB (% rax) (% rbx) *)
  0x48; 0x19; 0xcb;        (* SBB (% rbx) (% rcx) *)
  0x48; 0x19; 0xd1;        (* SBB (% rcx) (% rdx) *)
  0x48; 0x19; 0xea;        (* SBB (% rdx) (% rbp) *)
  0x48; 0x19; 0xf5;        (* SBB (% rbp) (% rsi) *)
  0x4c; 0x19; 0xf6;        (* SBB (% rsi) (% r14) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x4c; 0x03; 0x3c; 0x24;  (* ADD (% r15) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x13; 0x44; 0x24; 0x08;
                           (* ADC (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x13; 0x5c; 0x24; 0x10;
                           (* ADC (% rbx) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x13; 0x4c; 0x24; 0x18;
                           (* ADC (% rcx) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x13; 0x54; 0x24; 0x20;
                           (* ADC (% rdx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x13; 0x6c; 0x24; 0x28;
                           (* ADC (% rbp) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x83; 0xd6; 0x01;  (* ADC (% rsi) (Imm8 (word 1)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xc7;        (* ADD (% r15) (% r8) *)
  0x4c; 0x11; 0xc8;        (* ADC (% rax) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x4c; 0x11; 0xd9;        (* ADC (% rcx) (% r11) *)
  0x4c; 0x11; 0xe2;        (* ADC (% rdx) (% r12) *)
  0x4c; 0x11; 0xed;        (* ADC (% rbp) (% r13) *)
  0x48; 0x83; 0xd6; 0x00;  (* ADC (% rsi) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x4c; 0x11; 0xc9;        (* ADC (% rcx) (% r9) *)
  0x4c; 0x11; 0xd2;        (* ADC (% rdx) (% r10) *)
  0x4c; 0x11; 0xdd;        (* ADC (% rbp) (% r11) *)
  0x4c; 0x11; 0xe6;        (* ADC (% rsi) (% r12) *)
  0x4d; 0x11; 0xee;        (* ADC (% r14) (% r13) *)
  0x41; 0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r8d) (Imm32 (word 0)) *)
  0x4d; 0x11; 0xc0;        (* ADC (% r8) (% r8) *)
  0x49; 0x89; 0xf1;        (* MOV (% r9) (% rsi) *)
  0x49; 0xc1; 0xe1; 0x20;  (* SHL (% r9) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xf2;        (* MOV (% r10) (% r14) *)
  0x49; 0x0f; 0xa4; 0xf2; 0x20;
                           (* SHLD (% r10) (% rsi) (Imm8 (word 32)) *)
  0x4d; 0x89; 0xc3;        (* MOV (% r11) (% r8) *)
  0x4d; 0x0f; 0xa4; 0xf3; 0x20;
                           (* SHLD (% r11) (% r14) (Imm8 (word 32)) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x4d; 0x29; 0xcc;        (* SUB (% r12) (% r9) *)
  0x4d; 0x19; 0xd1;        (* SBB (% r9) (% r10) *)
  0x4d; 0x19; 0xda;        (* SBB (% r10) (% r11) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x49; 0x01; 0xf4;        (* ADD (% r12) (% rsi) *)
  0x4d; 0x11; 0xf1;        (* ADC (% r9) (% r14) *)
  0x4d; 0x11; 0xc2;        (* ADC (% r10) (% r8) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x49; 0x01; 0xf2;        (* ADD (% r10) (% rsi) *)
  0x4d; 0x11; 0xf3;        (* ADC (% r11) (% r14) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4d; 0x01; 0xe7;        (* ADD (% r15) (% r12) *)
  0x4c; 0x11; 0xc8;        (* ADC (% rax) (% r9) *)
  0x4c; 0x11; 0xd3;        (* ADC (% rbx) (% r10) *)
  0x4c; 0x11; 0xd9;        (* ADC (% rcx) (% r11) *)
  0x4c; 0x11; 0xc2;        (* ADC (% rdx) (% r8) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x41; 0xbd; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r13d) (Imm32 (word 0)) *)
  0x49; 0x83; 0xd5; 0xff;  (* ADC (% r13) (Imm8 (word 255)) *)
  0x49; 0xb9; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm64 (word 18446744069414584321)) *)
  0x4d; 0x21; 0xe9;        (* AND (% r9) (% r13) *)
  0x45; 0x89; 0xea;        (* MOV (% r10d) (% r13d) *)
  0x4d; 0x89; 0xeb;        (* MOV (% r11) (% r13) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x4d; 0x29; 0xcf;        (* SUB (% r15) (% r9) *)
  0x4c; 0x19; 0xd0;        (* SBB (% rax) (% r10) *)
  0x4c; 0x19; 0xdb;        (* SBB (% rbx) (% r11) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdd; 0x00;  (* SBB (% rbp) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x3f;        (* MOV (Memop Quadword (%% (rdi,0))) (% r15) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x89; 0x5f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rbx) *)
  0x48; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rcx) *)
  0x48; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rdx) *)
  0x48; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rbp) *)
  0x48; 0x83; 0xc4; 0x30;  (* ADD (% rsp) (Imm8 (word 48)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
];;

let bignum_mul_p384_alt_tmc = define_trimmed "bignum_mul_p384_alt_tmc" bignum_mul_p384_alt_mc;;

let BIGNUM_MUL_P384_ALT_EXEC = X86_MK_CORE_EXEC_RULE bignum_mul_p384_alt_tmc;;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the reduction. Since p_384 = 2^384 - c where                   *)
(* c = 2^128 + 2^96 - 2^32 + 1, a term 2^384 * h is congruent to c * h, and  *)
(* c * h = h + 2^128 * h + 2^64 * s - s where s = 2^32 * h. The code forms s *)
(* using shl, shld and shr, both for the 6-word h and for the 3-word part g  *)
(* of the first fold above 2^384, whose top word g2 is <= 1. The last lemma  *)
(* justifies ignoring a top carry and borrow that cancel.                    *)
(* ------------------------------------------------------------------------- *)

let p_384 = new_definition `p_384 = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319`;;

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

let p384_wrap_lemma = prove
 (`!k x y b c.
        &0 <= x /\ x < &2 pow k /\ &0 <= y /\ y < &2 pow k /\
        x = y + &2 pow k * (&(bitval b) - &(bitval c))
        ==> x = y`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof of the reduction, shared (verbatim) by bignum_mul_p384,         *)
(* bignum_sqr_p384, bignum_mul_p384_alt and bignum_sqr_p384_alt, whose       *)
(* reduction code is identical. It starts in a state just after step n0,     *)
(* where the goal's postcondition is about (l + 2^384 * h) MOD p_384 for the *)
(* 12-word product with the lists of low words ls and high words hs, the     *)
(* high words being in R8..R13 and the low words in the scratch area. The    *)
(* script below is written for n0 = 126; the step-numbered variables and the *)
(* product words are instantiated by P384_REDUCE_INST.                       *)
(* ------------------------------------------------------------------------- *)

let p384_stepname s =
  let digit c = mem c (explode "0123456789") in
  let rec split acc l =
    match l with
      "_"::"s"::(_::_ as ds) when forall digit ds ->
        Some(implode(rev acc),int_of_string(implode ds))
    | c::t -> split (c::acc) t
    | [] -> None in
  split [] (explode s);;

let p384_shift_vars d tm =
  let shift v =
    let s,ty = dest_var v in
    match p384_stepname s with
      Some(p,n) -> [mk_var(p^"_s"^string_of_int(n + d),ty),v]
    | None -> [] in
  if d = 0 then tm else vsubst (flat(map shift (frees tm))) tm;;

let P384_REDUCE_INST n0 ls hs =
  let pvs = map (fun i -> mk_var("l"^string_of_int i,`:int64`)) (0--5) @
            map (fun i -> mk_var("h"^string_of_int i,`:int64`)) (0--5) in
  vsubst (zip (ls @ hs) pvs) o p384_shift_vars (n0 - 126);;

let P384_REDUCE_TAC execth n0 ls hs =
  let RI = P384_REDUCE_INST n0 ls hs
  and N = map (fun i -> i + n0 - 126) in
  let USE_ID_TAC pat v =
    FIRST_X_ASSUM(MP_TAC o check
      (fun th -> can (term_match [] pat) (concl th) && free_in v (concl th))) in

  (*** Fold 1: e = 2^64 * s - s with s = 2^32 * h, by a wrap argument ***)

  X86_STEPS_TAC execth (N(127--141)) THEN
  X86_ACCSTEPS_TAC execth (N(142--149)) (N(142--149)) THEN
  SUBGOAL_THEN (RI
   `&(bignum_of_wordlist
       [sum_s142; sum_s143; sum_s144; sum_s145; sum_s146; sum_s147;
        sum_s148; sum_s149]):real =
    (&2 pow 64 - &1) * &2 pow 32 * &(bignum_of_wordlist [h0;h1;h2;h3;h4;h5])`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`512`; RI `carry_s149:bool`; `F`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL hs p384_shift6_lemma) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                  BITVAL_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Hence the top word of e is small ***)

  SUBGOAL_THEN (RI `val(sum_s149:int64) < 2 EXP 32`) ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    USE_ID_TAC `&(bignum_of_wordlist l):real = a * b * c` (RI `sum_s149:int64`) THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     (map RI [`sum_s142:int64`; `sum_s143:int64`; `sum_s144:int64`;
             `sum_s145:int64`; `sum_s146:int64`; `sum_s147:int64`;
             `sum_s148:int64`] @ hs) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The rest of fold 1: r1 = e + l + h + 2^128 * h + 2^384 ***)

  X86_ACCSTEPS_TAC execth (N((150--171) @ [173])) (N(150--173)) THEN
  SUBGOAL_THEN (RI
   `&(bignum_of_wordlist
       [sum_s158; sum_s159; sum_s166; sum_s167; sum_s168; sum_s169;
        sum_s170; sum_s171; word(bitval carry_s171)]):real =
    &(bignum_of_wordlist
       [sum_s142; sum_s143; sum_s144; sum_s145; sum_s146; sum_s147;
        sum_s148; sum_s149]) +
    &(bignum_of_wordlist [l0;l1;l2;l3;l4;l5]) +
    (&2 pow 128 + &1) * &(bignum_of_wordlist [h0;h1;h2;h3;h4;h5]) +
    &2 pow 384`)
  ASSUME_TAC THENL
   [ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      GEN_DECARRY_RULE
       [REWRITE_RULE[GSYM REAL_OF_NUM_LE]
         (MATCH_MP (ARITH_RULE `x < 2 EXP 32 ==> x <= 4294967295`)
                   (ASSUME (RI `val(sum_s149:int64) < 2 EXP 32`)))]) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Fold 2: e' = 2^64 * s' - s' with s' = 2^32 * g ***)

  X86_STEPS_TAC execth (N(174--180)) THEN
  X86_ACCSTEPS_TAC execth (N(181--184)) (N(181--184)) THEN
  SUBGOAL_THEN (RI
   `&(bignum_of_wordlist [sum_s181; sum_s182; sum_s183; sum_s184]):real =
    (&2 pow 64 - &1) * &2 pow 32 *
    &(bignum_of_wordlist [sum_s170; sum_s171; word(bitval carry_s171)])`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC p384_wrap_lemma THEN
    MAP_EVERY EXISTS_TAC [`256`; RI `carry_s184:bool`; `F`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                  VAL_WORD_BITVAL] THEN
      BOUNDER_TAC[];
      MP_TAC(SPECL (map RI [`sum_s170:int64`; `sum_s171:int64`;
                           `word(bitval carry_s171):int64`])
                   p384_shift3_lemma) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[VAL_WORD_BITVAL] THEN
        MP_TAC(SPEC (RI `carry_s171:bool`) BITVAL_BOUND) THEN ARITH_TAC;
        ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                  BITVAL_CLAUSES] THEN
      REAL_ARITH_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  SUBGOAL_THEN (RI `val(sum_s184:int64) < 2 EXP 33`) ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    USE_ID_TAC `&(bignum_of_wordlist l):real = a * b * c` (RI `sum_s184:int64`) THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
     (map RI [`sum_s181:int64`; `sum_s182:int64`; `sum_s183:int64`;
             `sum_s170:int64`; `sum_s171:int64`]) THEN
    MP_TAC(SPEC (RI `carry_s171:bool`) BITVAL_BOUND) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The rest of fold 2: t = r1 MOD 2^384 + g + 2^128 * g + e' ***)

  X86_ACCSTEPS_TAC execth (N(185--197)) (N(185--199)) THEN
  SUBGOAL_THEN (RI
   `&(bignum_of_wordlist
       [sum_s192; sum_s193; sum_s194; sum_s195; sum_s196; sum_s197;
        word(bitval carry_s197)]):real =
    &(bignum_of_wordlist
       [sum_s158; sum_s159; sum_s166; sum_s167; sum_s168; sum_s169]) +
    (&2 pow 128 + &1) *
    &(bignum_of_wordlist [sum_s170; sum_s171; word(bitval carry_s171)]) +
    &(bignum_of_wordlist [sum_s181; sum_s182; sum_s183; sum_s184])`)
  ASSUME_TAC THENL
   [ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      GEN_DECARRY_RULE
       [REWRITE_RULE[GSYM REAL_OF_NUM_LE]
         (MATCH_MP (ARITH_RULE `x < 2 EXP 33 ==> x <= 8589934591`)
                   (ASSUME (RI `val(sum_s184:int64) < 2 EXP 33`)))]) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Hence l + 2^384 * h + 2^384 = (h + g) * p_384 + t where g >= 1, ***)
  (*** so c <= t, and t < 2^384 + p_384                                ***)

  ABBREV_TAC (RI
   `t = bignum_of_wordlist
         [sum_s192; sum_s193; sum_s194; sum_s195; sum_s196; sum_s197;
          word(bitval carry_s197)]`) THEN
  ABBREV_TAC (RI `l = bignum_of_wordlist [l0;l1;l2;l3;l4;l5]`) THEN
  ABBREV_TAC (RI `h = bignum_of_wordlist [h0;h1;h2;h3;h4;h5]`) THEN
  ABBREV_TAC (RI
   `r = bignum_of_wordlist
         [sum_s158; sum_s159; sum_s166; sum_s167; sum_s168; sum_s169]`) THEN
  ABBREV_TAC (RI
   `g = bignum_of_wordlist [sum_s170; sum_s171; word(bitval carry_s171)]`) THEN
  SUBGOAL_THEN
   `&r + &2 pow 384 * &g:real =
    &l + (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) * &h + &2 pow 384`
  ASSUME_TAC THENL
   [SUBGOAL_THEN (RI
     `bignum_of_wordlist
       [sum_s158; sum_s159; sum_s166; sum_s167; sum_s168; sum_s169;
        sum_s170; sum_s171; word(bitval carry_s171)] =
      r + 2 EXP 384 * g`)
    MP_TAC THENL
     [MAP_EVERY EXPAND_TAC ["r"; "g"] THEN REWRITE_TAC[bignum_of_wordlist] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    USE_ID_TAC `&(bignum_of_wordlist l):real = a + b + c + d` `l:num` THEN
    USE_ID_TAC `&(bignum_of_wordlist l):real = a * b * c` `h:num` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&t:real = &r + (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) * &g`
  ASSUME_TAC THENL
   [USE_ID_TAC `&t:real = a + b + c` `g:num` THEN
    USE_ID_TAC `&(bignum_of_wordlist l):real = a * b * c` `g:num` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (RI
   `bignum_of_wordlist [l0;l1;l2;l3;l4;l5;h0;h1;h2;h3;h4;h5] =
    l + 2 EXP 384 * h`)
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l"; "h"] THEN REWRITE_TAC[bignum_of_wordlist] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `l < 2 EXP 384 /\ h < 2 EXP 384 /\ r < 2 EXP 384`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l"; "h"; "r"] THEN REPEAT CONJ_TAC THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(g:num = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `&r + &2 pow 384 * &0:real =
      &l + (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) * &h + &2 pow 384` THEN
    UNDISCH_TAC `r < 2 EXP 384` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `l + 2 EXP 384 * h + 2 EXP 384 = (h + g) * p_384 + t /\
    340282367000166625977638945021017194497 <= t /\
    t < 2 EXP 384 + p_384`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(g:num = 0)` THEN
    REWRITE_TAC[ARITH_RULE `~(g:num = 0) <=> 1 <= g`] THEN
    MAP_EVERY UNDISCH_TAC
     [`l < 2 EXP 384`; `h < 2 EXP 384`; `r < 2 EXP 384`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_LT; p_384] THEN
    UNDISCH_TAC
     `&r + &2 pow 384 * &g:real =
      &l + (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) * &h + &2 pow 384` THEN
    UNDISCH_TAC
     `&t:real = &r + (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) * &g` THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** So the reduced value is t - 2^384 if bit 384 of t is set, else t - c ***)

  SUBGOAL_THEN (RI
   `t = bignum_of_wordlist
         [sum_s192; sum_s193; sum_s194; sum_s195; sum_s196; sum_s197] +
        2 EXP 384 * bitval carry_s197`)
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[bignum_of_wordlist; VAL_WORD_BITVAL] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (RI
   `bignum_of_wordlist
     [sum_s192; sum_s193; sum_s194; sum_s195; sum_s196; sum_s197] <
    2 EXP 384`)
  ASSUME_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN

  (*** The final correction: subtract c masked by (bit 384 of t) - 1 ***)

  X86_ACCSTEPS_TAC execth (N(205--210)) (N(200--216)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`384`;
    RI `(if carry_s197 then &t - &2 pow 384
         else &t - &340282367000166625977638945021017194497):real`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC;
    SUBGOAL_THEN (RI
     `(l + 2 EXP 384 * h) MOD p_384 =
      if carry_s197 then t - 2 EXP 384
      else t - 340282367000166625977638945021017194497`)
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check
       (fun th -> let c = concl th in
                  not(is_eq c && type_of(lhand c) = `:real`)))) THEN
      REWRITE_TAC[p_384] THEN
      BOOL_CASES_TAC (RI `carry_s197:bool`) THEN
      REWRITE_TAC[BITVAL_CLAUSES] THENL
       [REPEAT STRIP_TAC THEN EXISTS_TAC `h + g:num` THEN ASM_ARITH_TAC;
        REPEAT STRIP_TAC THEN EXISTS_TAC `h + g - 1:num` THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
     (fun th -> let c = concl th in
                not(is_eq c && type_of(lhand c) = `:real`)))) THEN
    BOOL_CASES_TAC (RI `carry_s197:bool`) THEN
    REWRITE_TAC[BITVAL_CLAUSES; REAL_OF_NUM_POW] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN ASM_ARITH_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check
   (fun th -> is_eq(concl th) && lhs(concl th) = `t:num`)) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  BOOL_CASES_TAC (RI `carry_s197:bool`) THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REAL_INTEGER_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof of the main correctness goal, taking the EXEC theorem and the   *)
(* number k of instructions before the multiplication proper (1 here, for    *)
(* the "mov rcx, rdx" of the standalone function, and 0 for an inlined copy  *)
(* of the code) as parameters, so that it can be reused for inlined copies,  *)
(* e.g. in the P-384 point operations. The inputs are found from the         *)
(* assumptions, with the names m and n for x and y as in the postcondition   *)
(* (m * n) MOD p_384, and the steps are referred to by number.               *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MUL_P384_ALT_TAC execth k =
  let S = p384_shift_vars (k - 1)
  and N = map (fun i -> i + k - 1) in
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** The 12-word product l + 2^384 * h, by product scanning ***)

  X86_ACCSTEPS_TAC execth (N(2--194)) (1--(193 + k)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN (S
   `m * n =
    bignum_of_wordlist
     [mullo_s3; sum_s15; sum_s32; sum_s54; sum_s81; sum_s113;
      sum_s140; sum_s161; sum_s177; sum_s188; sum_s193; sum_s194]`)
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The reduction ***)

  P384_REDUCE_TAC execth (193 + k)
   (map S [`mullo_s3:int64`; `sum_s15:int64`; `sum_s32:int64`;
           `sum_s54:int64`; `sum_s81:int64`; `sum_s113:int64`])
   (map S [`sum_s140:int64`; `sum_s161:int64`; `sum_s177:int64`;
           `sum_s188:int64`; `sum_s193:int64`; `sum_s194:int64`]);;

(* ------------------------------------------------------------------------- *)
(* Correctness proof.                                                        *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MUL_P384_ALT_CORRECT = time prove
 (`!z x y m n pc stackpointer.
        ALL (nonoverlapping (stackpointer,48))
            [(word pc,0x409); (x,8 * 6); (y,8 * 6); (z,8 * 6)] /\
        nonoverlapping (word pc,0x409) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) (BUTLAST bignum_mul_p384_alt_tmc) /\
                  read RIP s = word(pc + 0x0e) /\
                  read RSP s = stackpointer /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = m /\
                  bignum_from_memory (y,6) s = n)
             (\s. read RIP s = word (pc + 0x3fa) /\
                  bignum_from_memory (z,6) s = (m * n) MOD p_384)
             (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI;
                         R8; R9; R10; R11; R12; R13; R14; R15] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(stackpointer,48)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `m:num`; `n:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
              ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_MUL_P384_ALT_TAC BIGNUM_MUL_P384_ALT_EXEC 1);;

let BIGNUM_MUL_P384_ALT_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!z x y m n pc stackpointer returnaddress.
        nonoverlapping (z,8 * 6) (word_sub stackpointer (word 96),104) /\
        ALL (nonoverlapping (word_sub stackpointer (word 96),96))
            [(word pc,LENGTH bignum_mul_p384_alt_tmc); (x,8 * 6); (y,8 * 6)] /\
        nonoverlapping (word pc,LENGTH bignum_mul_p384_alt_tmc) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_mul_p384_alt_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = m /\
                  bignum_from_memory (y,6) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,6) s = (m * n) MOD p_384)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(word_sub stackpointer (word 96),96)])`,
  X86_PROMOTE_RETURN_STACK_TAC
   bignum_mul_p384_alt_tmc BIGNUM_MUL_P384_ALT_CORRECT
   `[RBX; RBP; R12; R13; R14; R15]` 96);;

let BIGNUM_MUL_P384_ALT_SUBROUTINE_CORRECT = time prove
 (`!z x y m n pc stackpointer returnaddress.
        nonoverlapping (z,8 * 6) (word_sub stackpointer (word 96),104) /\
        ALL (nonoverlapping (word_sub stackpointer (word 96),96))
            [(word pc,LENGTH bignum_mul_p384_alt_mc); (x,8 * 6); (y,8 * 6)] /\
        nonoverlapping (word pc,LENGTH bignum_mul_p384_alt_mc) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_mul_p384_alt_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = m /\
                  bignum_from_memory (y,6) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,6) s = (m * n) MOD p_384)
             (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(word_sub stackpointer (word 96),96)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MUL_P384_ALT_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

let bignum_mul_p384_alt_windows_mc = define_from_elf
   "bignum_mul_p384_alt_windows_mc" "x86/p384/bignum_mul_p384_alt.obj";;

let bignum_mul_p384_alt_windows_tmc = define_trimmed "bignum_mul_p384_alt_windows_tmc" bignum_mul_p384_alt_windows_mc;;

let BIGNUM_MUL_P384_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x y m n pc stackpointer returnaddress.
        nonoverlapping (z,8 * 6) (word_sub stackpointer (word 112),120) /\
        ALL (nonoverlapping (word_sub stackpointer (word 112),112))
            [(word pc,LENGTH bignum_mul_p384_alt_windows_tmc); (x,8 * 6); (y,8 * 6)] /\
        nonoverlapping (word pc,LENGTH bignum_mul_p384_alt_windows_tmc) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_mul_p384_alt_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = m /\
                  bignum_from_memory (y,6) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,6) s = (m * n) MOD p_384)
             (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(word_sub stackpointer (word 112),112)])`,
  WINDOWS_X86_WRAP_STACK_TAC
   bignum_mul_p384_alt_windows_tmc bignum_mul_p384_alt_tmc
   BIGNUM_MUL_P384_ALT_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 96);;

let BIGNUM_MUL_P384_ALT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!z x y m n pc stackpointer returnaddress.
        nonoverlapping (z,8 * 6) (word_sub stackpointer (word 112),120) /\
        ALL (nonoverlapping (word_sub stackpointer (word 112),112))
            [(word pc,LENGTH bignum_mul_p384_alt_windows_mc); (x,8 * 6); (y,8 * 6)] /\
        nonoverlapping (word pc,LENGTH bignum_mul_p384_alt_windows_mc) (z,8 * 6)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) bignum_mul_p384_alt_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = m /\
                  bignum_from_memory (y,6) s = n)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  bignum_from_memory (z,6) s = (m * n) MOD p_384)
             (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                         memory :> bytes(word_sub stackpointer (word 112),112)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MUL_P384_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_mul_p384_alt" subroutine_signatures)
    BIGNUM_MUL_P384_ALT_CORRECT
    BIGNUM_MUL_P384_ALT_EXEC;;

let BIGNUM_MUL_P384_ALT_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer.
           ALL (nonoverlapping (stackpointer,48))
           [word pc,1033; x,8 * 6; y,8 * 6; z,8 * 6] /\
           nonoverlapping (word pc,1033) (z,8 * 6)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) (BUTLAST bignum_mul_p384_alt_tmc) /\
                    read RIP s = word (pc + 14) /\
                    read RSP s = stackpointer /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 1018) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc stackpointer /\
                         memaccess_inbounds e2
                         [x,48; y,48; z,48; stackpointer,48]
                         [z,48; stackpointer,48]))
               (MAYCHANGE
                [RIP; RAX; RBX; RCX; RDX; RBP; RSI; R8; R9; R10; R11; R12;
                 R13; R14; R15] ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6); memory :> bytes (stackpointer,48)] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MUL_P384_ALT_EXEC);;

let BIGNUM_MUL_P384_ALT_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           nonoverlapping (z,8 * 6) (word_sub stackpointer (word 96),104) /\
           ALL (nonoverlapping (word_sub stackpointer (word 96),96))
           [word pc,LENGTH bignum_mul_p384_alt_tmc; x,8 * 6; y,8 * 6] /\
           nonoverlapping (word pc,LENGTH bignum_mul_p384_alt_tmc) (z,8 * 6)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_mul_p384_alt_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x y z pc (word_sub stackpointer (word 96))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,48; y,48; z,48;
                          word_sub stackpointer (word 96),104]
                         [z,48; word_sub stackpointer (word 96),96]))
               (MAYCHANGE [RSP] ,,
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6);
                 memory :> bytes (word_sub stackpointer (word 96),96)])`,
  X86_PROMOTE_RETURN_STACK_TAC
   bignum_mul_p384_alt_tmc BIGNUM_MUL_P384_ALT_SAFE
   `[RBX; RBP; R12; R13; R14; R15]` 96 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_MUL_P384_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           nonoverlapping (z,8 * 6) (word_sub stackpointer (word 96),104) /\
           ALL (nonoverlapping (word_sub stackpointer (word 96),96))
           [word pc,LENGTH bignum_mul_p384_alt_mc; x,8 * 6; y,8 * 6] /\
           nonoverlapping (word pc,LENGTH bignum_mul_p384_alt_mc) (z,8 * 6)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_mul_p384_alt_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x y z pc (word_sub stackpointer (word 96))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,48; y,48; z,48;
                          word_sub stackpointer (word 96),104]
                         [z,48; word_sub stackpointer (word 96),96]))
               (MAYCHANGE [RSP] ,,
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6);
                 memory :> bytes (word_sub stackpointer (word 96),96)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MUL_P384_ALT_NOIBT_SUBROUTINE_SAFE));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MUL_P384_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           nonoverlapping (z,8 * 6) (word_sub stackpointer (word 112),120) /\
           ALL (nonoverlapping (word_sub stackpointer (word 112),112))
           [word pc,LENGTH bignum_mul_p384_alt_windows_tmc; x,8 * 6; y,8 * 6] /\
           nonoverlapping (word pc,LENGTH bignum_mul_p384_alt_windows_tmc)
           (z,8 * 6)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_mul_p384_alt_windows_tmc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x y z pc (word_sub stackpointer (word 112))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,48; y,48; z,48;
                          word_sub stackpointer (word 112),120]
                         [z,48; word_sub stackpointer (word 112),112]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6);
                 memory :> bytes (word_sub stackpointer (word 112),112)])`,
  WINDOWS_X86_WRAP_STACK_TAC
   bignum_mul_p384_alt_windows_tmc bignum_mul_p384_alt_tmc
   BIGNUM_MUL_P384_ALT_SAFE `[RBX; RBP; R12; R13; R14; R15]` 96 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let BIGNUM_MUL_P384_ALT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           nonoverlapping (z,8 * 6) (word_sub stackpointer (word 112),120) /\
           ALL (nonoverlapping (word_sub stackpointer (word 112),112))
           [word pc,LENGTH bignum_mul_p384_alt_windows_mc; x,8 * 6; y,8 * 6] /\
           nonoverlapping (word pc,LENGTH bignum_mul_p384_alt_windows_mc)
           (z,8 * 6)
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc) bignum_mul_p384_alt_windows_mc /\
                    read RIP s = word pc /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    WINDOWS_C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read RIP s = returnaddress /\
                    read RSP s = word_add stackpointer (word 8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x y z pc (word_sub stackpointer (word 112))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,48; y,48; z,48;
                          word_sub stackpointer (word 112),120]
                         [z,48; word_sub stackpointer (word 112),112]))
               (MAYCHANGE [RSP] ,,
                WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6);
                 memory :> bytes (word_sub stackpointer (word 112),112)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE BIGNUM_MUL_P384_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
