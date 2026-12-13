(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the NIST P-384 generator by a folded signed comb *)
(* (spacing 7, 8 blocks) with a precomputed table of affine multiples, all   *)
(* in plain (non-Montgomery) coordinates. The point operations are local     *)
(* routines that also scan the table for the next entry.                     *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/utils/p384_scalarmulbase_common.ml";;
needs "x86/proofs/bignum_mul_p384.ml";;
needs "x86/proofs/bignum_sqr_p384.ml";;

(**** print_literal_relocs_from_elf "x86/p384/p384_jscalarmulbase.o";;
 ****)

let p384_jscalarmulbase_body : 'a. int list -> (int list -> 'a) ->
                               (string * int -> 'a) -> 'a list =
  fun prefix b ADDR -> [b(prefix @ [
  0x41; 0x57;              (* PUSH (% r15) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x55;                    (* PUSH (% rbp) *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x81; 0xec; 0xd8; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 472)) *)
  0x48; 0x89; 0xbc; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,440))) (% rdi) *)
  0x4c; 0x8b; 0x06;        (* MOV (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x8b; 0x4e; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x56; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x5e; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x8b; 0x66; 0x20;  (* MOV (% r12) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x8b; 0x6e; 0x28;  (* MOV (% r13) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x89; 0xc3;        (* MOV (% rbx) (% r8) *)
  0x4c; 0x89; 0xc9;        (* MOV (% rcx) (% r9) *)
  0x4c; 0x89; 0xd2;        (* MOV (% rdx) (% r10) *)
  0x4c; 0x89; 0xdd;        (* MOV (% rbp) (% r11) *)
  0x4c; 0x89; 0xe7;        (* MOV (% rdi) (% r12) *)
  0x4c; 0x89; 0xee;        (* MOV (% rsi) (% r13) *)
  0x48; 0xb8; 0x73; 0x29; 0xc5; 0xcc; 0x6a; 0x19; 0xec; 0xec;
                           (* MOV (% rax) (Imm64 (word 17072048233947408755)) *)
  0x48; 0x29; 0xc3;        (* SUB (% rbx) (% rax) *)
  0x48; 0xb8; 0x7a; 0xa7; 0xb0; 0x48; 0xb2; 0x0d; 0x1a; 0x58;
                           (* MOV (% rax) (Imm64 (word 6348401684107011962)) *)
  0x48; 0x19; 0xc1;        (* SBB (% rcx) (% rax) *)
  0x48; 0xb8; 0xdf; 0x2d; 0x37; 0xf4; 0x81; 0x4d; 0x63; 0xc7;
                           (* MOV (% rax) (Imm64 (word 14367412456785391071)) *)
  0x48; 0x19; 0xc2;        (* SBB (% rdx) (% rax) *)
  0x48; 0x83; 0xdd; 0xff;  (* SBB (% rbp) (Imm8 (word 255)) *)
  0x48; 0x83; 0xdf; 0xff;  (* SBB (% rdi) (Imm8 (word 255)) *)
  0x48; 0x83; 0xde; 0xff;  (* SBB (% rsi) (Imm8 (word 255)) *)
  0x4c; 0x0f; 0x43; 0xc3;  (* CMOVAE (% r8) (% rbx) *)
  0x4c; 0x0f; 0x43; 0xc9;  (* CMOVAE (% r9) (% rcx) *)
  0x4c; 0x0f; 0x43; 0xd2;  (* CMOVAE (% r10) (% rdx) *)
  0x4c; 0x0f; 0x43; 0xdd;  (* CMOVAE (% r11) (% rbp) *)
  0x4c; 0x0f; 0x43; 0xe7;  (* CMOVAE (% r12) (% rdi) *)
  0x4c; 0x0f; 0x43; 0xee;  (* CMOVAE (% r13) (% rsi) *)
  0x48; 0xb8; 0xb9; 0x94; 0x62; 0x66; 0xb5; 0x0c; 0x76; 0x76;
                           (* MOV (% rax) (Imm64 (word 8536024116973704377)) *)
  0x4c; 0x29; 0xc0;        (* SUB (% rax) (% r8) *)
  0x48; 0xb8; 0xbd; 0x53; 0x58; 0x24; 0xd9; 0x06; 0x0d; 0xac;
                           (* MOV (% rax) (Imm64 (word 12397572878908281789)) *)
  0x4c; 0x19; 0xc8;        (* SBB (% rax) (% r9) *)
  0x48; 0xb8; 0xef; 0x96; 0x1b; 0xfa; 0xc0; 0xa6; 0xb1; 0xe3;
                           (* MOV (% rax) (Imm64 (word 16407078265247471343)) *)
  0x4c; 0x19; 0xd0;        (* SBB (% rax) (% r10) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x4c; 0x19; 0xd8;        (* SBB (% rax) (% r11) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967295)) *)
  0x4c; 0x19; 0xe0;        (* SBB (% rax) (% r12) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0x7f;
                           (* MOV (% rax) (Imm64 (word 9223372036854775807)) *)
  0x4c; 0x19; 0xe8;        (* SBB (% rax) (% r13) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xc8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,456))) (% rax) *)
  0x48; 0xbb; 0x73; 0x29; 0xc5; 0xcc; 0x6a; 0x19; 0xec; 0xec;
                           (* MOV (% rbx) (Imm64 (word 17072048233947408755)) *)
  0x4c; 0x29; 0xc3;        (* SUB (% rbx) (% r8) *)
  0x48; 0xb9; 0x7a; 0xa7; 0xb0; 0x48; 0xb2; 0x0d; 0x1a; 0x58;
                           (* MOV (% rcx) (Imm64 (word 6348401684107011962)) *)
  0x4c; 0x19; 0xc9;        (* SBB (% rcx) (% r9) *)
  0x48; 0xba; 0xdf; 0x2d; 0x37; 0xf4; 0x81; 0x4d; 0x63; 0xc7;
                           (* MOV (% rdx) (Imm64 (word 14367412456785391071)) *)
  0x4c; 0x19; 0xd2;        (* SBB (% rdx) (% r10) *)
  0x48; 0xc7; 0xc5; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm32 (word 4294967295)) *)
  0x4c; 0x19; 0xdd;        (* SBB (% rbp) (% r11) *)
  0x48; 0xc7; 0xc7; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdi) (Imm32 (word 4294967295)) *)
  0x4c; 0x19; 0xe7;        (* SBB (% rdi) (% r12) *)
  0x48; 0xc7; 0xc6; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rsi) (Imm32 (word 4294967295)) *)
  0x4c; 0x19; 0xee;        (* SBB (% rsi) (% r13) *)
  0x48; 0x85; 0xc0;        (* TEST (% rax) (% rax) *)
  0x4c; 0x0f; 0x45; 0xc3;  (* CMOVNE (% r8) (% rbx) *)
  0x4c; 0x0f; 0x45; 0xc9;  (* CMOVNE (% r9) (% rcx) *)
  0x4c; 0x0f; 0x45; 0xd2;  (* CMOVNE (% r10) (% rdx) *)
  0x4c; 0x0f; 0x45; 0xdd;  (* CMOVNE (% r11) (% rbp) *)
  0x4c; 0x0f; 0x45; 0xe7;  (* CMOVNE (% r12) (% rdi) *)
  0x4c; 0x0f; 0x45; 0xee;  (* CMOVNE (% r13) (% rsi) *)
  0x44; 0x89; 0xc0;        (* MOV (% eax) (% r8d) *)
  0xf7; 0xd0;              (* NOT (% eax) *)
  0x83; 0xe0; 0x01;        (* AND (% eax) (Imm8 (word 1)) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,448))) (% rax) *)
  0x4d; 0x0f; 0xac; 0xc8; 0x01;
                           (* SHRD (% r8) (% r9) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xd1; 0x01;
                           (* SHRD (% r9) (% r10) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xda; 0x01;
                           (* SHRD (% r10) (% r11) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xe3; 0x01;
                           (* SHRD (% r11) (% r12) (Imm8 (word 1)) *)
  0x4d; 0x0f; 0xac; 0xec; 0x01;
                           (* SHRD (% r12) (% r13) (Imm8 (word 1)) *)
  0x49; 0xd1; 0xed;        (* SHR (% r13) (Imm8 (word 1)) *)
  0x4c; 0x89; 0x84; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,384))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,392))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,400))) (% r10) *)
  0x4c; 0x89; 0x9c; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,408))) (% r11) *)
  0x4c; 0x89; 0xa4; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,416))) (% r12) *)
  0x4c; 0x89; 0xac; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,424))) (% r13) *)
  0x48; 0xc7; 0x84; 0x24; 0xb0; 0x01; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,432))) (Imm32 (word 1)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% rax) *)
  0x48; 0x89; 0x44; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rax) *)
  0x4c; 0x8d; 0x25]); ADDR ("WHOLE_READONLY_data",(-4)); b[
                           (* LEA (% r12) (Riprel (word_sx (iword (&WHOLE_READONLY_data - (&pc + &535))))) *)
  0x49; 0xc7; 0xc5; 0x07; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Imm32 (word 7)) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,424))) *)
  0x48; 0x8b; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,432))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x1d;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 29)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x07;  (* SHR (% rdx) (Imm8 (word 7)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0e;  (* SHR (% rdx) (Imm8 (word 14)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x15;  (* SHR (% rdx) (Imm8 (word 21)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x1c;  (* SHR (% rdx) (Imm8 (word 28)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x23;  (* SHR (% rdx) (Imm8 (word 35)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x05;  (* SHR (% r9d) (Imm8 (word 5)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x1f;        (* AND (% ecx) (Imm8 (word 31)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0xdc; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2268)) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,416))) *)
  0x48; 0x8b; 0x94; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,424))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x2c;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 44)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x07;  (* SHR (% rdx) (Imm8 (word 7)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0e;  (* SHR (% rdx) (Imm8 (word 14)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x15;  (* SHR (% rdx) (Imm8 (word 21)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x1c;  (* SHR (% rdx) (Imm8 (word 28)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x23;  (* SHR (% rdx) (Imm8 (word 35)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x2a;  (* SHR (% rdx) (Imm8 (word 42)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x0c; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,3072)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0xe6; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 6118)) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x48; 0x8b; 0x94; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,416))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x3b;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 59)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x07;  (* SHR (% rdx) (Imm8 (word 7)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0e;  (* SHR (% rdx) (Imm8 (word 14)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x15;  (* SHR (% rdx) (Imm8 (word 21)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x1c;  (* SHR (% rdx) (Imm8 (word 28)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x23;  (* SHR (% rdx) (Imm8 (word 35)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x2a;  (* SHR (% rdx) (Imm8 (word 42)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x24; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,9216)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x3d; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 5949)) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x48; 0x8b; 0x94; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,416))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x0a;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 10)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x07;  (* SHR (% rdx) (Imm8 (word 7)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0e;  (* SHR (% rdx) (Imm8 (word 14)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x15;  (* SHR (% rdx) (Imm8 (word 21)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x1c;  (* SHR (% rdx) (Imm8 (word 28)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x23;  (* SHR (% rdx) (Imm8 (word 35)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x2a;  (* SHR (% rdx) (Imm8 (word 42)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x3c; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,15360)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x94; 0x16; 0x00; 0x00;
                           (* CALL (Imm32 (word 5780)) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,400))) *)
  0x48; 0x8b; 0x94; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,408))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x19;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 25)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x07;  (* SHR (% rdx) (Imm8 (word 7)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0e;  (* SHR (% rdx) (Imm8 (word 14)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x15;  (* SHR (% rdx) (Imm8 (word 21)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x1c;  (* SHR (% rdx) (Imm8 (word 28)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x23;  (* SHR (% rdx) (Imm8 (word 35)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x2a;  (* SHR (% rdx) (Imm8 (word 42)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x54; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,21504)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0xeb; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5611)) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x8b; 0x94; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,400))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x28;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 40)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x07;  (* SHR (% rdx) (Imm8 (word 7)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0e;  (* SHR (% rdx) (Imm8 (word 14)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x15;  (* SHR (% rdx) (Imm8 (word 21)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x1c;  (* SHR (% rdx) (Imm8 (word 28)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x23;  (* SHR (% rdx) (Imm8 (word 35)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x2a;  (* SHR (% rdx) (Imm8 (word 42)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x6c; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,27648)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x42; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5442)) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,384))) *)
  0x48; 0x8b; 0x94; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x37;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 55)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x07;  (* SHR (% rdx) (Imm8 (word 7)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0e;  (* SHR (% rdx) (Imm8 (word 14)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x15;  (* SHR (% rdx) (Imm8 (word 21)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x1c;  (* SHR (% rdx) (Imm8 (word 28)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x23;  (* SHR (% rdx) (Imm8 (word 35)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x2a;  (* SHR (% rdx) (Imm8 (word 42)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x84; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,33792)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x99; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5273)) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,384))) *)
  0x48; 0x8b; 0x94; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x0f; 0xac; 0xd0; 0x06;
                           (* SHRD (% rax) (% rdx) (Imm8 (word 6)) *)
  0x89; 0xc1;              (* MOV (% ecx) (% eax) *)
  0x83; 0xe1; 0x01;        (* AND (% ecx) (Imm8 (word 1)) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x07;  (* SHR (% rdx) (Imm8 (word 7)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xd1; 0xe2;              (* SHL (% edx) (Imm8 (word 1)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x0e;  (* SHR (% rdx) (Imm8 (word 14)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x02;        (* SHL (% edx) (Imm8 (word 2)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x15;  (* SHR (% rdx) (Imm8 (word 21)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x03;        (* SHL (% edx) (Imm8 (word 3)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x1c;  (* SHR (% rdx) (Imm8 (word 28)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x04;        (* SHL (% edx) (Imm8 (word 4)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x23;  (* SHR (% rdx) (Imm8 (word 35)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x05;        (* SHL (% edx) (Imm8 (word 5)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x48; 0x89; 0xc2;        (* MOV (% rdx) (% rax) *)
  0x48; 0xc1; 0xea; 0x2a;  (* SHR (% rdx) (Imm8 (word 42)) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0xc1; 0xe2; 0x06;        (* SHL (% edx) (Imm8 (word 6)) *)
  0x09; 0xd1;              (* OR (% ecx) (% edx) *)
  0x41; 0x89; 0xc9;        (* MOV (% r9d) (% ecx) *)
  0x41; 0xc1; 0xe9; 0x06;  (* SHR (% r9d) (Imm8 (word 6)) *)
  0x41; 0x83; 0xf1; 0x01;  (* XOR (% r9d) (Imm8 (word 1)) *)
  0x44; 0x89; 0xc8;        (* MOV (% eax) (% r9d) *)
  0xf7; 0xd8;              (* NEG (% eax) *)
  0x31; 0xc1;              (* XOR (% ecx) (% eax) *)
  0x83; 0xe1; 0x3f;        (* AND (% ecx) (Imm8 (word 63)) *)
  0x44; 0x8d; 0x41; 0x01;  (* LEA (% r8d) (%% (rcx,1)) *)
  0x49; 0x8d; 0x8c; 0x24; 0x00; 0x9c; 0x00; 0x00;
                           (* LEA (% rcx) (%% (r12,39936)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0xf0; 0x13; 0x00; 0x00;
                           (* CALL (Imm32 (word 5104)) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0xd2; 0x13; 0x00; 0x00;
                           (* CALL (Imm32 (word 5074)) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,384))) *)
  0x48; 0x01; 0xc0;        (* ADD (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,384))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,392))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,400))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,400))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,408))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,416))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,416))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,424))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,424))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,432))) *)
  0x48; 0x11; 0xc0;        (* ADC (% rax) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,432))) (% rax) *)
  0x49; 0x83; 0xed; 0x01;  (* SUB (% r13) (Imm8 (word 1)) *)
  0x0f; 0x85; 0x1f; 0xfa; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294965791)) *)
  0x49; 0x8b; 0x84; 0x24; 0x00; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46080))) *)
  0x48; 0x89; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x08; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46088))) *)
  0x48; 0x89; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x10; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46096))) *)
  0x48; 0x89; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x18; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46104))) *)
  0x48; 0x89; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x20; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46112))) *)
  0x48; 0x89; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x28; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46120))) *)
  0x48; 0x89; 0x84; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x30; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46128))) *)
  0x48; 0x89; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x38; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46136))) *)
  0x48; 0x89; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x40; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46144))) *)
  0x48; 0x89; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x48; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46152))) *)
  0x48; 0x89; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x50; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46160))) *)
  0x48; 0x89; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% rax) *)
  0x49; 0x8b; 0x84; 0x24; 0x58; 0xb4; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (r12,46168))) *)
  0x48; 0x89; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% rax) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x61; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4705)) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,448))) *)
  0x48; 0x85; 0xc0;        (* TEST (% rax) (% rax) *)
  0x48; 0x8b; 0x0c; 0x24;  (* MOV (% rcx) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x0f; 0x45; 0x8c; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* CMOVNE (% rcx) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x89; 0x0c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rcx) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x0f; 0x45; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* CMOVNE (% rdx) (Memop Quadword (%% (rsp,248))) *)
  0x48; 0x89; 0x54; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rdx) *)
  0x4c; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x0f; 0x45; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r8) (Memop Quadword (%% (rsp,256))) *)
  0x4c; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r8) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x18;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x0f; 0x45; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r9) (Memop Quadword (%% (rsp,264))) *)
  0x4c; 0x89; 0x4c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r9) *)
  0x4c; 0x8b; 0x54; 0x24; 0x20;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x0f; 0x45; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r10) (Memop Quadword (%% (rsp,272))) *)
  0x4c; 0x89; 0x54; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r10) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x28;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x0f; 0x45; 0x9c; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r11) (Memop Quadword (%% (rsp,280))) *)
  0x4c; 0x89; 0x5c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r11) *)
  0x48; 0x8b; 0x4c; 0x24; 0x30;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x0f; 0x45; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* CMOVNE (% rcx) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x89; 0x4c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rcx) *)
  0x48; 0x8b; 0x54; 0x24; 0x38;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x0f; 0x45; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* CMOVNE (% rdx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x89; 0x54; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rdx) *)
  0x4c; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x0f; 0x45; 0x84; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r8) (Memop Quadword (%% (rsp,304))) *)
  0x4c; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% r8) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x48;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x0f; 0x45; 0x8c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r9) (Memop Quadword (%% (rsp,312))) *)
  0x4c; 0x89; 0x4c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% r9) *)
  0x4c; 0x8b; 0x54; 0x24; 0x50;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x0f; 0x45; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r10) (Memop Quadword (%% (rsp,320))) *)
  0x4c; 0x89; 0x54; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r10) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x58;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x0f; 0x45; 0x9c; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r11) (Memop Quadword (%% (rsp,328))) *)
  0x4c; 0x89; 0x5c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r11) *)
  0x48; 0x8b; 0x4c; 0x24; 0x60;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x0f; 0x45; 0x8c; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* CMOVNE (% rcx) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x89; 0x4c; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rcx) *)
  0x48; 0x8b; 0x54; 0x24; 0x68;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,104))) *)
  0x48; 0x0f; 0x45; 0x94; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* CMOVNE (% rdx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x89; 0x54; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rdx) *)
  0x4c; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x0f; 0x45; 0x84; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r8) (Memop Quadword (%% (rsp,352))) *)
  0x4c; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r8) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x78;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x0f; 0x45; 0x8c; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r9) (Memop Quadword (%% (rsp,360))) *)
  0x4c; 0x89; 0x4c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r9) *)
  0x4c; 0x8b; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x0f; 0x45; 0x94; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r10) (Memop Quadword (%% (rsp,368))) *)
  0x4c; 0x89; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r10) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x0f; 0x45; 0x9c; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* CMOVNE (% r11) (Memop Quadword (%% (rsp,376))) *)
  0x4c; 0x89; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r11) *)
  0x4c; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x38;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x40;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x48;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x8b; 0x64; 0x24; 0x50;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x58;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x09; 0xc8;        (* OR (% rax) (% r9) *)
  0x4c; 0x09; 0xd0;        (* OR (% rax) (% r10) *)
  0x4c; 0x09; 0xd8;        (* OR (% rax) (% r11) *)
  0x4c; 0x09; 0xe0;        (* OR (% rax) (% r12) *)
  0x4c; 0x09; 0xe8;        (* OR (% rax) (% r13) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x23; 0x84; 0x24; 0xc8; 0x01; 0x00; 0x00;
                           (* AND (% rax) (Memop Quadword (%% (rsp,456))) *)
  0x48; 0xbb; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967295)) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm64 (word 18446744069414584320)) *)
  0x48; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967294)) *)
  0x48; 0xc7; 0xc5; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm32 (word 4294967295)) *)
  0x48; 0xc7; 0xc6; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rsi) (Imm32 (word 4294967295)) *)
  0x48; 0xc7; 0xc7; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rdi) (Imm32 (word 4294967295)) *)
  0x4c; 0x29; 0xc3;        (* SUB (% rbx) (% r8) *)
  0x4c; 0x19; 0xc9;        (* SBB (% rcx) (% r9) *)
  0x4c; 0x19; 0xd2;        (* SBB (% rdx) (% r10) *)
  0x4c; 0x19; 0xdd;        (* SBB (% rbp) (% r11) *)
  0x4c; 0x19; 0xe6;        (* SBB (% rsi) (% r12) *)
  0x4c; 0x19; 0xef;        (* SBB (% rdi) (% r13) *)
  0x48; 0x85; 0xc0;        (* TEST (% rax) (% rax) *)
  0x4c; 0x0f; 0x45; 0xc3;  (* CMOVNE (% r8) (% rbx) *)
  0x4c; 0x0f; 0x45; 0xc9;  (* CMOVNE (% r9) (% rcx) *)
  0x4c; 0x0f; 0x45; 0xd2;  (* CMOVNE (% r10) (% rdx) *)
  0x4c; 0x0f; 0x45; 0xdd;  (* CMOVNE (% r11) (% rbp) *)
  0x4c; 0x0f; 0x45; 0xe6;  (* CMOVNE (% r12) (% rsi) *)
  0x4c; 0x0f; 0x45; 0xef;  (* CMOVNE (% r13) (% rdi) *)
  0x48; 0x8b; 0xbc; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,440))) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x89; 0x47; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x48; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x89; 0x47; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x89; 0x47; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x89; 0x47; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rax) *)
  0x4c; 0x89; 0x47; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r9) *)
  0x4c; 0x89; 0x57; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x48;  (* MOV (Memop Quadword (%% (rdi,72))) (% r11) *)
  0x4c; 0x89; 0x67; 0x50;  (* MOV (Memop Quadword (%% (rdi,80))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x58;  (* MOV (Memop Quadword (%% (rdi,88))) (% r13) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x89; 0x47; 0x60;  (* MOV (Memop Quadword (%% (rdi,96))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x48; 0x89; 0x47; 0x68;  (* MOV (Memop Quadword (%% (rdi,104))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x48; 0x89; 0x47; 0x70;  (* MOV (Memop Quadword (%% (rdi,112))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x78;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,120))) *)
  0x48; 0x89; 0x47; 0x78;  (* MOV (Memop Quadword (%% (rdi,120))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0x89; 0x87; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,128))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x48; 0x89; 0x87; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,136))) (% rax) *)
  0x48; 0x81; 0xc4; 0xd8; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 472)) *)
  0x5b;                    (* POP (% rbx) *)
  0x5d;                    (* POP (% rbp) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0xc3;                    (* RET *)
  0x48; 0x83; 0xec; 0x20;  (* SUB (% rsp) (Imm8 (word 32)) *)
  0x48; 0x89; 0x0c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rcx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0x48; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rdx) *)
  0xc4; 0x41; 0x79; 0x6e; 0xf8;
                           (* VMOVD (%_% xmm15) (% r8d) *)
  0xc4; 0x42; 0x7d; 0x79; 0xff;
                           (* VPBROADCASTW (%_% ymm15) (%_% xmm15) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0xc5; 0x79; 0x6e; 0xe8;  (* VMOVD (%_% xmm13) (% eax) *)
  0xc4; 0x42; 0x7d; 0x79; 0xed;
                           (* VPBROADCASTW (%_% ymm13) (%_% xmm13) *)
  0xc4; 0x41; 0x7d; 0x6f; 0xf5;
                           (* VMOVDQA (%_% ymm14) (%_% ymm13) *)
  0xc5; 0xfd; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm0) *)
  0xc5; 0xf5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm1) *)
  0xc5; 0xed; 0xef; 0xd2;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm2) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0x68; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 360)) *)
  0x48; 0x89; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rdi) *)
  0x48; 0x89; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,344))) (% rsi) *)
  0x48; 0x8b; 0x46; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0x03; 0x46; 0x60;  (* ADD (% rax) (Memop Quadword (%% (rsi,96))) *)
  0x48; 0x8b; 0x4e; 0x38;  (* MOV (% rcx) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x13; 0x4e; 0x68;  (* ADC (% rcx) (Memop Quadword (%% (rsi,104))) *)
  0x4c; 0x8b; 0x46; 0x40;  (* MOV (% r8) (Memop Quadword (%% (rsi,64))) *)
  0x4c; 0x13; 0x46; 0x70;  (* ADC (% r8) (Memop Quadword (%% (rsi,112))) *)
  0x4c; 0x8b; 0x4e; 0x48;  (* MOV (% r9) (Memop Quadword (%% (rsi,72))) *)
  0x4c; 0x13; 0x4e; 0x78;  (* ADC (% r9) (Memop Quadword (%% (rsi,120))) *)
  0x4c; 0x8b; 0x56; 0x50;  (* MOV (% r10) (Memop Quadword (%% (rsi,80))) *)
  0x4c; 0x13; 0x96; 0x80; 0x00; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsi,128))) *)
  0x4c; 0x8b; 0x5e; 0x58;  (* MOV (% r11) (Memop Quadword (%% (rsi,88))) *)
  0x4c; 0x13; 0x9e; 0x88; 0x00; 0x00; 0x00;
                           (* ADC (% r11) (Memop Quadword (%% (rsi,136))) *)
  0xba; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 0)) *)
  0x48; 0x11; 0xd2;        (* ADC (% rdx) (% rdx) *)
  0x48; 0xbd; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rbp) (Imm64 (word 18446744069414584321)) *)
  0x48; 0x01; 0xe8;        (* ADD (% rax) (% rbp) *)
  0xbd; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebp) (Imm32 (word 4294967295)) *)
  0x48; 0x11; 0xe9;        (* ADC (% rcx) (% rbp) *)
  0x49; 0x83; 0xd0; 0x01;  (* ADC (% r8) (Imm8 (word 1)) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x83; 0xd2; 0xff;  (* ADC (% rdx) (Imm8 (word 255)) *)
  0xbb; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% ebx) (Imm32 (word 1)) *)
  0x48; 0x21; 0xd3;        (* AND (% rbx) (% rdx) *)
  0x48; 0x21; 0xea;        (* AND (% rdx) (% rbp) *)
  0x48; 0x31; 0xed;        (* XOR (% rbp) (% rbp) *)
  0x48; 0x29; 0xd5;        (* SUB (% rbp) (% rdx) *)
  0x48; 0x29; 0xe8;        (* SUB (% rax) (% rbp) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x19; 0xd1;        (* SBB (% rcx) (% rdx) *)
  0x48; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rcx) *)
  0x49; 0x19; 0xd8;        (* SBB (% r8) (% rbx) *)
  0x4c; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x54; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r11) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0x78; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10360)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x18;  (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,0))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x20;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,32))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x40;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,64))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x60;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,96))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,128))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,160))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,192))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,224))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,256))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,288))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,320))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,352))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x03; 0x44; 0x24; 0x30;
                           (* ADD (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x13; 0x4c; 0x24; 0x38;
                           (* ADC (% rcx) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x13; 0x44; 0x24; 0x40;
                           (* ADC (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x13; 0x4c; 0x24; 0x48;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x8b; 0x56; 0x20;  (* MOV (% r10) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x13; 0x54; 0x24; 0x50;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x8b; 0x5e; 0x28;  (* MOV (% r11) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x13; 0x5c; 0x24; 0x58;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,88))) *)
  0x48; 0x19; 0xd2;        (* SBB (% rdx) (% rdx) *)
  0xbb; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% ebx) (Imm32 (word 1)) *)
  0x48; 0x21; 0xd3;        (* AND (% rbx) (% rdx) *)
  0xbd; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebp) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xea;        (* AND (% rdx) (% rbp) *)
  0x48; 0x31; 0xed;        (* XOR (% rbp) (% rbp) *)
  0x48; 0x29; 0xd5;        (* SUB (% rbp) (% rdx) *)
  0x48; 0x01; 0xe8;        (* ADD (% rax) (% rbp) *)
  0x48; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x89; 0x4c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rcx) *)
  0x49; 0x11; 0xd8;        (* ADC (% r8) (% rbx) *)
  0x4c; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r8) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r9) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r10) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r11) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x2b; 0x44; 0x24; 0x30;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x1b; 0x54; 0x24; 0x38;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x40;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x48;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x8b; 0x56; 0x20;  (* MOV (% r10) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x1b; 0x54; 0x24; 0x50;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x8b; 0x5e; 0x28;  (* MOV (% r11) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x1b; 0x5c; 0x24; 0x58;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,88))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
  0x48; 0x31; 0xdb;        (* XOR (% rbx) (% rbx) *)
  0x48; 0x29; 0xcb;        (* SUB (% rbx) (% rcx) *)
  0x48; 0x29; 0xd8;        (* SUB (% rax) (% rbx) *)
  0x48; 0x89; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% r11) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x76; 0x30;  (* LEA (% rsi) (%% (rsi,48)) *)
  0xe8; 0x85; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9861)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,384))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,416))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,448))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,480))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,512))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,544))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,576))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,608))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,640))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,672))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,704))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,736))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0x75; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8565)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,768))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,800))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,832))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,864))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,896))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,928))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,960))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,992))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1024))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1056))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1088))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1120))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x36;        (* LEA (% rsi) (%% (rsi,0)) *)
  0xe8; 0x89; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8329)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1152))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1184))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1216))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1248))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1280))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1312))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1344))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1376))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1408))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1440))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1472))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1504))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0xc8; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9160)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1536))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1568))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1600))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1632))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1664))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1696))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1728))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1760))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1792))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1824))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1856))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1888))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0xe7; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8935)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1920))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1952))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1984))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2016))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2048))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2080))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2112))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2144))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2176))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2208))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2240))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2272))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x49; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Imm64 (word 4294967295)) *)
  0x4c; 0x2b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,240))) *)
  0x49; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,248))) *)
  0x49; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% r10) (Imm32 (word 4294967294)) *)
  0x4c; 0x1b; 0x94; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,256))) *)
  0x49; 0xc7; 0xc3; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r11) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,264))) *)
  0x49; 0xc7; 0xc4; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r12) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xa4; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,272))) *)
  0x49; 0xc7; 0xc5; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r13) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xac; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0xc7; 0xc2; 0x09; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm32 (word 9)) *)
  0xc4; 0xc2; 0xbb; 0xf6; 0xc0;
                           (* MULX4 (% rax,% r8) (% rdx,% r8) *)
  0xc4; 0xc2; 0xb3; 0xf6; 0xc9;
                           (* MULX4 (% rcx,% r9) (% rdx,% r9) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0xc4; 0xc2; 0xab; 0xf6; 0xc2;
                           (* MULX4 (% rax,% r10) (% rdx,% r10) *)
  0x49; 0x11; 0xca;        (* ADC (% r10) (% rcx) *)
  0xc4; 0xc2; 0xa3; 0xf6; 0xcb;
                           (* MULX4 (% rcx,% r11) (% rdx,% r11) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0xc4; 0xc2; 0x9b; 0xf6; 0xc4;
                           (* MULX4 (% rax,% r12) (% rdx,% r12) *)
  0x49; 0x11; 0xcc;        (* ADC (% r12) (% rcx) *)
  0xc4; 0x42; 0x93; 0xf6; 0xf5;
                           (* MULX4 (% r14,% r13) (% rdx,% r13) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0x49; 0x83; 0xd6; 0x01;  (* ADC (% r14) (Imm8 (word 1)) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xc7; 0xc2; 0x0c; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm32 (word 12)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,144))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,152))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,160))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,168))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,176))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x94; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MULX4 (% rdx,% rax) (% rdx,Memop Quadword (%% (rsp,184))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x49; 0x0f; 0x38; 0xf6; 0xd6;
                           (* ADOX (% rdx) (% r14) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADCX (% rdx) (% rcx) *)
  0x48; 0x31; 0xc9;        (* XOR (% rcx) (% rcx) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xc8;
                           (* MULX4 (% rcx,% rax) (% rdx,% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xb8; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% eax) (Imm32 (word 4294967295)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xc8;
                           (* MULX4 (% rcx,% rax) (% rdx,% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% rdx) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0xb9; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 0)) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADOX (% rax) (% rax) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x11; 0xcc;        (* ADC (% r12) (% rcx) *)
  0x49; 0x11; 0xcd;        (* ADC (% r13) (% rcx) *)
  0x48; 0x11; 0xc9;        (* ADC (% rcx) (% rcx) *)
  0x48; 0x83; 0xe9; 0x01;  (* SUB (% rcx) (Imm8 (word 1)) *)
  0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967295)) *)
  0x48; 0x31; 0xc0;        (* XOR (% rax) (% rax) *)
  0x48; 0x21; 0xca;        (* AND (% rdx) (% rcx) *)
  0x48; 0x29; 0xd0;        (* SUB (% rax) (% rdx) *)
  0x48; 0x83; 0xe1; 0x01;  (* AND (% rcx) (Imm8 (word 1)) *)
  0x49; 0x29; 0xc0;        (* SUB (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% r8) *)
  0x49; 0x19; 0xd1;        (* SBB (% r9) (% rdx) *)
  0x4c; 0x89; 0x8c; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,248))) (% r9) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x4c; 0x89; 0x94; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,256))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,264))) (% r11) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xa4; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,272))) (% r12) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xac; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% r13) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x2b; 0x44; 0x24; 0x30;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x1b; 0x54; 0x24; 0x38;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x40;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x18;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x48;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x20;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x1b; 0x54; 0x24; 0x50;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x28;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x1b; 0x5c; 0x24; 0x58;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,88))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
  0x48; 0x31; 0xdb;        (* XOR (% rbx) (% rbx) *)
  0x48; 0x29; 0xcb;        (* SUB (% rbx) (% rcx) *)
  0x48; 0x29; 0xd8;        (* SUB (% rax) (% rbx) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x54; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x54; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r11) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0xe8; 0x9e; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8094)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2304))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2336))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2368))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2400))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2432))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2464))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2496))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2528))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2560))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2592))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2624))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2656))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0xe8; 0x8e; 0x1a; 0x00; 0x00;
                           (* CALL (Imm32 (word 6798)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2688))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2720))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2752))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2784))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2816))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2848))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2880))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2912))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2944))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2976))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3008))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3040))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x94; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,184))) *)
  0x49; 0x89; 0xd5;        (* MOV (% r13) (% rdx) *)
  0x48; 0xc1; 0xea; 0x3e;  (* SHR (% rdx) (Imm8 (word 62)) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,176))) *)
  0x4d; 0x0f; 0xa4; 0xe5; 0x02;
                           (* SHLD (% r13) (% r12) (Imm8 (word 2)) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,168))) *)
  0x4d; 0x0f; 0xa4; 0xdc; 0x02;
                           (* SHLD (% r12) (% r11) (Imm8 (word 2)) *)
  0x4c; 0x8b; 0x94; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,160))) *)
  0x4d; 0x0f; 0xa4; 0xd3; 0x02;
                           (* SHLD (% r11) (% r10) (Imm8 (word 2)) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,152))) *)
  0x4d; 0x0f; 0xa4; 0xca; 0x02;
                           (* SHLD (% r10) (% r9) (Imm8 (word 2)) *)
  0x4c; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,144))) *)
  0x4d; 0x0f; 0xa4; 0xc1; 0x02;
                           (* SHLD (% r9) (% r8) (Imm8 (word 2)) *)
  0x49; 0xc1; 0xe0; 0x02;  (* SHL (% r8) (Imm8 (word 2)) *)
  0x48; 0x83; 0xc2; 0x01;  (* ADD (% rdx) (Imm8 (word 1)) *)
  0x4c; 0x2b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,240))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,248))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,256))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,264))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,272))) *)
  0x4c; 0x1b; 0xac; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x48; 0x31; 0xc9;        (* XOR (% rcx) (% rcx) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xc8;
                           (* MULX4 (% rcx,% rax) (% rdx,% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xb8; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% eax) (Imm32 (word 4294967295)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xc8;
                           (* MULX4 (% rcx,% rax) (% rdx,% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% rdx) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0xb9; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 0)) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADOX (% rax) (% rax) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x11; 0xcc;        (* ADC (% r12) (% rcx) *)
  0x49; 0x11; 0xcd;        (* ADC (% r13) (% rcx) *)
  0x48; 0x11; 0xc9;        (* ADC (% rcx) (% rcx) *)
  0x48; 0x83; 0xe9; 0x01;  (* SUB (% rcx) (Imm8 (word 1)) *)
  0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967295)) *)
  0x48; 0x31; 0xc0;        (* XOR (% rax) (% rax) *)
  0x48; 0x21; 0xca;        (* AND (% rdx) (% rcx) *)
  0x48; 0x29; 0xd0;        (* SUB (% rax) (% rdx) *)
  0x48; 0x83; 0xe1; 0x01;  (* AND (% rcx) (Imm8 (word 1)) *)
  0x49; 0x29; 0xc0;        (* SUB (% r8) (% rax) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x49; 0x19; 0xd1;        (* SBB (% r9) (% rdx) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x67; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r12) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r13) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x2b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x1b; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x1b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x18;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x20;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x28;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
  0x48; 0x31; 0xdb;        (* XOR (% rbx) (% rbx) *)
  0x48; 0x29; 0xcb;        (* SUB (% rbx) (% rcx) *)
  0x48; 0x29; 0xd8;        (* SUB (% rax) (% rbx) *)
  0x48; 0x89; 0x47; 0x60;  (* MOV (Memop Quadword (%% (rdi,96))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x57; 0x68;  (* MOV (Memop Quadword (%% (rdi,104))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x47; 0x70;  (* MOV (Memop Quadword (%% (rdi,112))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4f; 0x78;  (* MOV (Memop Quadword (%% (rdi,120))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x97; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,128))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9f; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,136))) (% r11) *)
  0x49; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Imm64 (word 4294967295)) *)
  0x4c; 0x2b; 0x44; 0x24; 0x30;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,48))) *)
  0x49; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x38;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,56))) *)
  0x49; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% r10) (Imm32 (word 4294967294)) *)
  0x4c; 0x1b; 0x54; 0x24; 0x40;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,64))) *)
  0x49; 0xc7; 0xc3; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r11) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x5c; 0x24; 0x48;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,72))) *)
  0x49; 0xc7; 0xc4; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r12) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x64; 0x24; 0x50;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,80))) *)
  0x49; 0xc7; 0xc5; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r13) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x6c; 0x24; 0x58;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,88))) *)
  0x4d; 0x89; 0xee;        (* MOV (% r14) (% r13) *)
  0x49; 0xc1; 0xee; 0x3d;  (* SHR (% r14) (Imm8 (word 61)) *)
  0x4d; 0x0f; 0xa4; 0xe5; 0x03;
                           (* SHLD (% r13) (% r12) (Imm8 (word 3)) *)
  0x4d; 0x0f; 0xa4; 0xdc; 0x03;
                           (* SHLD (% r12) (% r11) (Imm8 (word 3)) *)
  0x4d; 0x0f; 0xa4; 0xd3; 0x03;
                           (* SHLD (% r11) (% r10) (Imm8 (word 3)) *)
  0x4d; 0x0f; 0xa4; 0xca; 0x03;
                           (* SHLD (% r10) (% r9) (Imm8 (word 3)) *)
  0x4d; 0x0f; 0xa4; 0xc1; 0x03;
                           (* SHLD (% r9) (% r8) (Imm8 (word 3)) *)
  0x49; 0xc1; 0xe0; 0x03;  (* SHL (% r8) (Imm8 (word 3)) *)
  0x49; 0x83; 0xc6; 0x01;  (* ADD (% r14) (Imm8 (word 1)) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xc7; 0xc2; 0x03; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm32 (word 3)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x60;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,96))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x68;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,104))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x70;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,112))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5c; 0x24; 0x78;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,120))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,128))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x94; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MULX4 (% rdx,% rax) (% rdx,Memop Quadword (%% (rsp,136))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x49; 0x0f; 0x38; 0xf6; 0xd6;
                           (* ADOX (% rdx) (% r14) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADCX (% rdx) (% rcx) *)
  0x48; 0x31; 0xc9;        (* XOR (% rcx) (% rcx) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xc8;
                           (* MULX4 (% rcx,% rax) (% rdx,% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xb8; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% eax) (Imm32 (word 4294967295)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xc8;
                           (* MULX4 (% rcx,% rax) (% rdx,% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% rdx) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0xb9; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 0)) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADOX (% rax) (% rax) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x49; 0x11; 0xcc;        (* ADC (% r12) (% rcx) *)
  0x49; 0x11; 0xcd;        (* ADC (% r13) (% rcx) *)
  0x48; 0x11; 0xc9;        (* ADC (% rcx) (% rcx) *)
  0x48; 0x83; 0xe9; 0x01;  (* SUB (% rcx) (Imm8 (word 1)) *)
  0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967295)) *)
  0x48; 0x31; 0xc0;        (* XOR (% rax) (% rax) *)
  0x48; 0x21; 0xca;        (* AND (% rdx) (% rcx) *)
  0x48; 0x29; 0xd0;        (* SUB (% rax) (% rdx) *)
  0x48; 0x83; 0xe1; 0x01;  (* AND (% rcx) (Imm8 (word 1)) *)
  0x49; 0x29; 0xc0;        (* SUB (% r8) (% rax) *)
  0x4c; 0x89; 0x47; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r8) *)
  0x49; 0x19; 0xd1;        (* SBB (% r9) (% rdx) *)
  0x4c; 0x89; 0x4f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r9) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x4c; 0x89; 0x57; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5f; 0x48;  (* MOV (Memop Quadword (%% (rdi,72))) (% r11) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x67; 0x50;  (* MOV (Memop Quadword (%% (rdi,80))) (% r12) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x6f; 0x58;  (* MOV (Memop Quadword (%% (rdi,88))) (% r13) *)
  0x48; 0x81; 0xc4; 0x68; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 360)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0x48; 0x8b; 0x74; 0x24; 0x10;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,16))) *)
  0xc5; 0xfe; 0x7f; 0x06;  (* VMOVDQU (Memop Word256 (%% (rsi,0))) (%_% ymm0) *)
  0xc5; 0xfe; 0x7f; 0x4e; 0x20;
                           (* VMOVDQU (Memop Word256 (%% (rsi,32))) (%_% ymm1) *)
  0xc5; 0xfe; 0x7f; 0x56; 0x40;
                           (* VMOVDQU (Memop Word256 (%% (rsi,64))) (%_% ymm2) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x4c; 0x8b; 0x5c; 0x24; 0x08;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0x2b; 0x46; 0x30;  (* SUB (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x1b; 0x4e; 0x38;  (* SBB (% rcx) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967294)) *)
  0x48; 0x1b; 0x56; 0x40;  (* SBB (% rdx) (Memop Quadword (%% (rsi,64))) *)
  0x49; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm32 (word 4294967295)) *)
  0x4d; 0x89; 0xc1;        (* MOV (% r9) (% r8) *)
  0x4c; 0x1b; 0x46; 0x48;  (* SBB (% r8) (Memop Quadword (%% (rsi,72))) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x1b; 0x4e; 0x50;  (* SBB (% r9) (Memop Quadword (%% (rsi,80))) *)
  0x4c; 0x1b; 0x56; 0x58;  (* SBB (% r10) (Memop Quadword (%% (rsi,88))) *)
  0x4d; 0x85; 0xdb;        (* TEST (% r11) (% r11) *)
  0x48; 0x0f; 0x44; 0x46; 0x30;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0x0f; 0x44; 0x4e; 0x38;
                           (* CMOVE (% rcx) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x0f; 0x44; 0x56; 0x40;
                           (* CMOVE (% rdx) (Memop Quadword (%% (rsi,64))) *)
  0x4c; 0x0f; 0x44; 0x46; 0x48;
                           (* CMOVE (% r8) (Memop Quadword (%% (rsi,72))) *)
  0x4c; 0x0f; 0x44; 0x4e; 0x50;
                           (* CMOVE (% r9) (Memop Quadword (%% (rsi,80))) *)
  0x4c; 0x0f; 0x44; 0x56; 0x58;
                           (* CMOVE (% r10) (Memop Quadword (%% (rsi,88))) *)
  0x48; 0x89; 0x46; 0x30;  (* MOV (Memop Quadword (%% (rsi,48))) (% rax) *)
  0x48; 0x89; 0x4e; 0x38;  (* MOV (Memop Quadword (%% (rsi,56))) (% rcx) *)
  0x48; 0x89; 0x56; 0x40;  (* MOV (Memop Quadword (%% (rsi,64))) (% rdx) *)
  0x4c; 0x89; 0x46; 0x48;  (* MOV (Memop Quadword (%% (rsi,72))) (% r8) *)
  0x4c; 0x89; 0x4e; 0x50;  (* MOV (Memop Quadword (%% (rsi,80))) (% r9) *)
  0x4c; 0x89; 0x56; 0x58;  (* MOV (Memop Quadword (%% (rsi,88))) (% r10) *)
  0x48; 0x83; 0xc4; 0x20;  (* ADD (% rsp) (Imm8 (word 32)) *)
  0xc3;                    (* RET *)
  0x48; 0x83; 0xec; 0x20;  (* SUB (% rsp) (Imm8 (word 32)) *)
  0x48; 0x89; 0x0c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rcx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0x48; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rdx) *)
  0xc4; 0x41; 0x79; 0x6e; 0xf8;
                           (* VMOVD (%_% xmm15) (% r8d) *)
  0xc4; 0x42; 0x7d; 0x79; 0xff;
                           (* VPBROADCASTW (%_% ymm15) (%_% xmm15) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0xc5; 0x79; 0x6e; 0xe8;  (* VMOVD (%_% xmm13) (% eax) *)
  0xc4; 0x42; 0x7d; 0x79; 0xed;
                           (* VPBROADCASTW (%_% ymm13) (%_% xmm13) *)
  0xc4; 0x41; 0x7d; 0x6f; 0xf5;
                           (* VMOVDQA (%_% ymm14) (%_% ymm13) *)
  0xc5; 0xfd; 0xef; 0xc0;  (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm0) *)
  0xc5; 0xf5; 0xef; 0xc9;  (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm1) *)
  0xc5; 0xed; 0xef; 0xd2;  (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm2) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0x68; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 360)) *)
  0x48; 0x89; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rsi) *)
  0x48; 0x89; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% rdx) *)
  0x48; 0x89; 0xbc; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,352))) (% rdi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0x68; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6504)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x18;  (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,0))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x20;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,32))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x40;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,64))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x58; 0x60;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,96))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,128))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,160))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,192))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x00; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,224))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,256))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,288))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,320))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,352))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8d; 0x51; 0x30;  (* LEA (% rdx) (%% (rcx,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0x52; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5202)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,384))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,416))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,448))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x01; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,480))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,512))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,544))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,576))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,608))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,640))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,672))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,704))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x02; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,736))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8d; 0x11;        (* LEA (% rdx) (%% (rcx,0)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x5d; 0x13; 0x00; 0x00;
                           (* CALL (Imm32 (word 4957)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,768))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,800))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,832))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,864))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,896))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,928))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,960))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x03; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,992))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1024))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1056))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1088))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1120))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x2b; 0x06;        (* SUB (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x8b; 0x54; 0x24; 0x68;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,104))) *)
  0x48; 0x1b; 0x56; 0x08;  (* SBB (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x1b; 0x46; 0x10;  (* SBB (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x78;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x1b; 0x4e; 0x18;  (* SBB (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x1b; 0x56; 0x20;  (* SBB (% r10) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x1b; 0x5e; 0x28;  (* SBB (% r11) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xce;        (* SUB (% rsi) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,184))) (% r11) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1152))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1184))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1216))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x04; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1248))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1280))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1312))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1344))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1376))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1408))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1440))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1472))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x05; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1504))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x00; 0x11; 0x00; 0x00;
                           (* CALL (Imm32 (word 4352)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1536))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1568))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1600))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1632))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1664))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1696))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1728))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x06; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1760))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1792))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1824))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1856))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1888))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x2b; 0x46; 0x30;  (* SUB (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0x8b; 0x54; 0x24; 0x38;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x1b; 0x56; 0x38;  (* SBB (% rdx) (Memop Quadword (%% (rsi,56))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x1b; 0x46; 0x40;  (* SBB (% r8) (Memop Quadword (%% (rsi,64))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x48;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x1b; 0x4e; 0x48;  (* SBB (% r9) (Memop Quadword (%% (rsi,72))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x50;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x1b; 0x56; 0x50;  (* SBB (% r10) (Memop Quadword (%% (rsi,80))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x58;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x1b; 0x5e; 0x58;  (* SBB (% r11) (Memop Quadword (%% (rsi,88))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xce;        (* SUB (% rsi) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x54; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x54; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x5c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r11) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1920))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1952))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,1984))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x07; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2016))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2048))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2080))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2112))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2144))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2176))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2208))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2240))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x08; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2272))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0xe1; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4833)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2304))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2336))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2368))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2400))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2432))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2464))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2496))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x09; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2528))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2560))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2592))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2624))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2656))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0xf3; 0x11; 0x00; 0x00;
                           (* CALL (Imm32 (word 4595)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2688))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2720))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2752))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0a; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2784))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2816))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2848))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2880))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2912))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2944))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,2976))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3008))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0b; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3040))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8d; 0x16;        (* LEA (% rdx) (%% (rsi,0)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0xd6; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3286)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3072))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3104))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3136))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3168))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3200))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3232))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3264))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0c; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3296))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3328))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3360))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3392))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3424))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0xe8; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 3048)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3456))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3488))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3520))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0d; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3552))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3584))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3616))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3648))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3680))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3712))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3744))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3776))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0e; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3808))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x2b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x8b; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x1b; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,248))) *)
  0x4c; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x1b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,256))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,264))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,272))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xce;        (* SUB (% rsi) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% r11) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3840))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3872))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3904))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3936))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,3968))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4000))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4032))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x0f; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4064))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4096))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4128))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4160))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4192))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x2b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x1b; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,248))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x1b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,256))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x18;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,264))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x20;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,272))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x28;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xce;        (* SUB (% rsi) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x54; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x4c; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r11) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4224))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4256))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4288))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x10; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4320))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4352))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4384))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4416))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4448))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4480))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4512))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4544))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x11; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4576))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x2b; 0x04; 0x24;  (* SUB (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x1b; 0x54; 0x24; 0x08;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x10;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x18;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x1b; 0x54; 0x24; 0x20;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x1b; 0x5c; 0x24; 0x28;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xce;        (* SUB (% rsi) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% r11) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4608))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4640))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4672))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4704))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4736))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4768))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4800))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x12; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4832))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4864))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4896))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4928))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4960))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8d; 0x56; 0x60;  (* LEA (% rdx) (%% (rsi,96)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0x7c; 0x06; 0x00; 0x00;
                           (* CALL (Imm32 (word 1660)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,4992))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5024))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5056))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x13; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5088))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5120))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5152))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5184))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5216))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5248))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5280))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5312))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x14; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5344))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x2b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,248))) *)
  0x48; 0x1b; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,256))) *)
  0x4c; 0x1b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,264))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,272))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,280))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xce;        (* SUB (% rsi) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,248))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,256))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,264))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,272))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% r11) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5376))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5408))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5440))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5472))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5504))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5536))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5568))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x15; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5600))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5632))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5664))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5696))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5728))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8d; 0x56; 0x30;  (* LEA (% rdx) (%% (rsi,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0xfa; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 1018)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5760))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5792))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5824))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x16; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5856))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x00; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5888))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x20; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5920))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x40; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5952))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x60; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,5984))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0x80; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6016))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0xc4; 0x41; 0x0d; 0x75; 0xe7;
                           (* VPCMPEQW (%_% ymm12) (%_% ymm14) (%_% ymm15) *)
  0xc4; 0x41; 0x0d; 0xfd; 0xf5;
                           (* VPADDW (%_% ymm14) (%_% ymm14) (%_% ymm13) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xa0; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6048))) *)
  0xc4; 0xc1; 0x7d; 0xef; 0xc3;
                           (* VPXOR (%_% ymm0) (%_% ymm0) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xc0; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6080))) *)
  0xc4; 0xc1; 0x75; 0xef; 0xcb;
                           (* VPXOR (%_% ymm1) (%_% ymm1) (%_% ymm11) *)
  0xc5; 0x1d; 0xdb; 0x98; 0xe0; 0x17; 0x00; 0x00;
                           (* VPAND (%_% ymm11) (%_% ymm12) (Memop Word256 (%% (rax,6112))) *)
  0xc4; 0xc1; 0x6d; 0xef; 0xd3;
                           (* VPXOR (%_% ymm2) (%_% ymm2) (%_% ymm11) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0x04; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 772)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x2b; 0x44; 0x24; 0x60;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x8b; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,248))) *)
  0x48; 0x1b; 0x54; 0x24; 0x68;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,256))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x70;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,264))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x78;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,272))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,280))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,136))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xce;        (* SUB (% rsi) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,248))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,256))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,264))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,272))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% r11) *)
  0x48; 0x8b; 0xbc; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,352))) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x46; 0x60;  (* MOV (% rax) (Memop Quadword (%% (rsi,96))) *)
  0x48; 0x8b; 0x56; 0x68;  (* MOV (% rdx) (Memop Quadword (%% (rsi,104))) *)
  0x48; 0x0b; 0x46; 0x70;  (* OR (% rax) (Memop Quadword (%% (rsi,112))) *)
  0x48; 0x0b; 0x56; 0x78;  (* OR (% rdx) (Memop Quadword (%% (rsi,120))) *)
  0x48; 0x0b; 0x86; 0x80; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsi,128))) *)
  0x48; 0x0b; 0x96; 0x88; 0x00; 0x00; 0x00;
                           (* OR (% rdx) (Memop Quadword (%% (rsi,136))) *)
  0x48; 0x09; 0xd0;        (* OR (% rax) (% rdx) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x01;        (* MOV (% rax) (Memop Quadword (%% (rcx,0))) *)
  0x4c; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x48; 0x8b; 0x41; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rcx,8))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x0f; 0x44; 0xc8;  (* CMOVE (% r9) (% rax) *)
  0x48; 0x8b; 0x41; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rcx,16))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x0f; 0x44; 0xd0;  (* CMOVE (% r10) (% rax) *)
  0x48; 0x8b; 0x41; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rcx,24))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x0f; 0x44; 0xd8;  (* CMOVE (% r11) (% rax) *)
  0x48; 0x8b; 0x41; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rcx,32))) *)
  0x48; 0x8b; 0x9c; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x0f; 0x44; 0xd8;  (* CMOVE (% rbx) (% rax) *)
  0x48; 0x8b; 0x41; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rcx,40))) *)
  0x48; 0x8b; 0xac; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x0f; 0x44; 0xe8;  (* CMOVE (% rbp) (% rax) *)
  0x48; 0x8b; 0x41; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rcx,48))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,240))) *)
  0x4c; 0x0f; 0x44; 0xe0;  (* CMOVE (% r12) (% rax) *)
  0x48; 0x8b; 0x41; 0x38;  (* MOV (% rax) (Memop Quadword (%% (rcx,56))) *)
  0x4c; 0x8b; 0xac; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,248))) *)
  0x4c; 0x0f; 0x44; 0xe8;  (* CMOVE (% r13) (% rax) *)
  0x48; 0x8b; 0x41; 0x40;  (* MOV (% rax) (Memop Quadword (%% (rcx,64))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,256))) *)
  0x4c; 0x0f; 0x44; 0xf0;  (* CMOVE (% r14) (% rax) *)
  0x48; 0x8b; 0x41; 0x48;  (* MOV (% rax) (Memop Quadword (%% (rcx,72))) *)
  0x4c; 0x8b; 0xbc; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% r15) (Memop Quadword (%% (rsp,264))) *)
  0x4c; 0x0f; 0x44; 0xf8;  (* CMOVE (% r15) (% rax) *)
  0x48; 0x8b; 0x41; 0x50;  (* MOV (% rax) (Memop Quadword (%% (rcx,80))) *)
  0x48; 0x8b; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x0f; 0x44; 0xd0;  (* CMOVE (% rdx) (% rax) *)
  0x48; 0x8b; 0x41; 0x58;  (* MOV (% rax) (Memop Quadword (%% (rcx,88))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x0f; 0x44; 0xc8;  (* CMOVE (% rcx) (% rax) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x48; 0x89; 0x5f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rbx) *)
  0x48; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rbp) *)
  0x4c; 0x89; 0x67; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r13) *)
  0x4c; 0x89; 0x77; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% r14) *)
  0x4c; 0x89; 0x7f; 0x48;  (* MOV (Memop Quadword (%% (rdi,72))) (% r15) *)
  0x48; 0x89; 0x57; 0x50;  (* MOV (Memop Quadword (%% (rdi,80))) (% rdx) *)
  0x48; 0x89; 0x4f; 0x58;  (* MOV (Memop Quadword (%% (rdi,88))) (% rcx) *)
  0x4c; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x8b; 0x9c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x8b; 0xac; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,184))) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x4c; 0x0f; 0x44; 0xc8;  (* CMOVE (% r9) (% rax) *)
  0x4c; 0x0f; 0x44; 0xd0;  (* CMOVE (% r10) (% rax) *)
  0x4c; 0x0f; 0x44; 0xd8;  (* CMOVE (% r11) (% rax) *)
  0x48; 0x0f; 0x44; 0xd8;  (* CMOVE (% rbx) (% rax) *)
  0x48; 0x0f; 0x44; 0xe8;  (* CMOVE (% rbp) (% rax) *)
  0x4c; 0x89; 0x47; 0x60;  (* MOV (Memop Quadword (%% (rdi,96))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x68;  (* MOV (Memop Quadword (%% (rdi,104))) (% r9) *)
  0x4c; 0x89; 0x57; 0x70;  (* MOV (Memop Quadword (%% (rdi,112))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x78;  (* MOV (Memop Quadword (%% (rdi,120))) (% r11) *)
  0x48; 0x89; 0x9f; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,128))) (% rbx) *)
  0x48; 0x89; 0xaf; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,136))) (% rbp) *)
  0x48; 0x81; 0xc4; 0x68; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 360)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0x48; 0x8b; 0x74; 0x24; 0x10;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,16))) *)
  0xc5; 0xfe; 0x7f; 0x06;  (* VMOVDQU (Memop Word256 (%% (rsi,0))) (%_% ymm0) *)
  0xc5; 0xfe; 0x7f; 0x4e; 0x20;
                           (* VMOVDQU (Memop Word256 (%% (rsi,32))) (%_% ymm1) *)
  0xc5; 0xfe; 0x7f; 0x56; 0x40;
                           (* VMOVDQU (Memop Word256 (%% (rsi,64))) (%_% ymm2) *)
  0xc5; 0xf8; 0x77;        (* VZEROUPPER *)
  0x4c; 0x8b; 0x5c; 0x24; 0x08;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0x2b; 0x46; 0x30;  (* SUB (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x1b; 0x4e; 0x38;  (* SBB (% rcx) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967294)) *)
  0x48; 0x1b; 0x56; 0x40;  (* SBB (% rdx) (Memop Quadword (%% (rsi,64))) *)
  0x49; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm32 (word 4294967295)) *)
  0x4d; 0x89; 0xc1;        (* MOV (% r9) (% r8) *)
  0x4c; 0x1b; 0x46; 0x48;  (* SBB (% r8) (Memop Quadword (%% (rsi,72))) *)
  0x4d; 0x89; 0xca;        (* MOV (% r10) (% r9) *)
  0x4c; 0x1b; 0x4e; 0x50;  (* SBB (% r9) (Memop Quadword (%% (rsi,80))) *)
  0x4c; 0x1b; 0x56; 0x58;  (* SBB (% r10) (Memop Quadword (%% (rsi,88))) *)
  0x4d; 0x85; 0xdb;        (* TEST (% r11) (% r11) *)
  0x48; 0x0f; 0x44; 0x46; 0x30;
                           (* CMOVE (% rax) (Memop Quadword (%% (rsi,48))) *)
  0x48; 0x0f; 0x44; 0x4e; 0x38;
                           (* CMOVE (% rcx) (Memop Quadword (%% (rsi,56))) *)
  0x48; 0x0f; 0x44; 0x56; 0x40;
                           (* CMOVE (% rdx) (Memop Quadword (%% (rsi,64))) *)
  0x4c; 0x0f; 0x44; 0x46; 0x48;
                           (* CMOVE (% r8) (Memop Quadword (%% (rsi,72))) *)
  0x4c; 0x0f; 0x44; 0x4e; 0x50;
                           (* CMOVE (% r9) (Memop Quadword (%% (rsi,80))) *)
  0x4c; 0x0f; 0x44; 0x56; 0x58;
                           (* CMOVE (% r10) (Memop Quadword (%% (rsi,88))) *)
  0x48; 0x89; 0x46; 0x30;  (* MOV (Memop Quadword (%% (rsi,48))) (% rax) *)
  0x48; 0x89; 0x4e; 0x38;  (* MOV (Memop Quadword (%% (rsi,56))) (% rcx) *)
  0x48; 0x89; 0x56; 0x40;  (* MOV (Memop Quadword (%% (rsi,64))) (% rdx) *)
  0x4c; 0x89; 0x46; 0x48;  (* MOV (Memop Quadword (%% (rsi,72))) (% r8) *)
  0x4c; 0x89; 0x4e; 0x50;  (* MOV (Memop Quadword (%% (rsi,80))) (% r9) *)
  0x4c; 0x89; 0x56; 0x58;  (* MOV (Memop Quadword (%% (rsi,88))) (% r10) *)
  0x48; 0x83; 0xc4; 0x20;  (* ADD (% rsp) (Imm8 (word 32)) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x30;  (* SUB (% rsp) (Imm8 (word 48)) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r8) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADCX (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADCX (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x6e; 0x20;
                           (* MULX4 (% r13,% rbx) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADCX (% r12) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% rbx) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADCX (% r13) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc5;
                           (* ADCX (% r8) (% rbp) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% r9,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% r9) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADCX (% r9) (% rbp) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0x4c; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r10) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x56; 0x28;
                           (* MULX4 (% r10,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADOX (% r10) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd5;
                           (* ADCX (% r10) (% rbp) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x4c; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r11) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADOX (% r11) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xdd;
                           (* ADCX (% r11) (% rbp) *)
  0x48; 0x8b; 0x51; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rcx,32))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x4c; 0x89; 0x64; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r12) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADOX (% r12) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe5;
                           (* ADCX (% r12) (% rbp) *)
  0x48; 0x8b; 0x51; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rcx,40))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x6e; 0x28;
                           (* MULX4 (% r13,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADOX (% r13) (% rbp) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% rbp) *)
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
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x30;  (* SUB (% rsp) (Imm8 (word 48)) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0x6e; 0x08;
                           (* MULX4 (% rbp,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0x8b; 0xf6; 0x7e; 0x18;
                           (* MULX4 (% r15,% r14) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x46; 0x28;
                           (* MULX4 (% r8,% r13) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x20;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% rbp) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf1;
                           (* ADOX (% r14) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x08;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf9;
                           (* ADOX (% r15) (% rcx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xcc;
                           (* ADCX (% r9) (% r12) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADOX (% r10) (% r12) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd4;
                           (* ADCX (% r10) (% r12) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x0e;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe9;
                           (* ADOX (% r13) (% rcx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x18;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADOX (% r9) (% rcx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x4e; 0x28;
                           (* MULX4 (% rcx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd1;
                           (* ADOX (% r10) (% rcx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% r11,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xdc;
                           (* ADOX (% r11) (% r12) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0x62; 0xfb; 0xf6; 0x66; 0x28;
                           (* MULX4 (% r12,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% rbx) (% rbx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% rbx) (% rdx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% rbp) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% rbp) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf2;
                           (* ADOX (% r14) (% rdx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x89; 0x6c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rbp) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xff;
                           (* ADCX (% r15) (% r15) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADOX (% r15) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xea;
                           (* ADOX (% r13) (% rdx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x89; 0x74; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r14) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% r8) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADOX (% r8) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xca;
                           (* ADOX (% r9) (% rdx) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x89; 0x7c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% r15) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2;
                           (* ADCX (% r10) (% r10) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADOX (% r10) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% r11) (% r11) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% r11) (% rdx) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% r13) *)
  0xc4; 0x62; 0xfb; 0xf6; 0xea;
                           (* MULX4 (% r13,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% r13) (% rax) *)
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
]];;

let p384_jscalarmulbase_mc,
    (p384_jscalarmulbase_table_data::_) =
  define_assert_relocs_from_elf "p384_jscalarmulbase_mc"
    "x86/p384/p384_jscalarmulbase.o"
    (fun b ADDR -> p384_jscalarmulbase_body
       [0xf3; 0x0f; 0x1e; 0xfa]  (* ENDBR64 *)
       b ADDR);;

let p384_jscalarmulbase_tmc =
  define_trimmed "p384_jscalarmulbase_tmc" p384_jscalarmulbase_mc;;

let P384_JSCALARMULBASE_EXEC = X86_MK_EXEC_RULE p384_jscalarmulbase_tmc;;

(* ------------------------------------------------------------------------- *)
(* The precomputed table (see HMB_TABLE_TAC).                                *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p384_jscalarmulbase_table_data <=>
   read (memory :> bytes(tab,46176)) s =
   num_of_bytelist p384_jscalarmulbase_table_data`,
  HMB_BYTES_LOADED_TAC p384_jscalarmulbase_table_data);;

let P384_JSCALARMULBASE_TABLE_LEMMA = time prove
 (`read (memory :> bytes(wpc,46176)) s =
   num_of_bytelist p384_jscalarmulbase_table_data
   ==> (!idx. idx < 32
              ==> represents2_plain_p384
                   (group_zpow p384_group G_384 (hmb_entry 7 idx))
                   (bignum_from_memory (word_add wpc (word(96 * idx)),6) s,
                    bignum_from_memory
                     (word_add wpc (word(96 * idx + 48)),6) s) /\
                  ~(bignum_from_memory
                     (word_add wpc (word(96 * idx + 48)),6) s = 0)) /\
       (!m. m < 7
            ==> !idx. idx < 64
                ==> represents2_plain_p384
                     (group_zpow p384_group G_384 (hmb_entry m idx))
                     (bignum_from_memory
                       (word_add wpc
                         (word(3072 + 6144 * (6 - m) + 96 * idx)),6) s,
                      bignum_from_memory
                       (word_add wpc
                         (word(3072 + 6144 * (6 - m) + 96 * idx + 48)),6) s) /\
                    ~(bignum_from_memory
                       (word_add wpc
                         (word(3072 + 6144 * (6 - m) + 96 * idx + 48)),6) s =
                      0)) /\
       represents2_plain_p384 (group_inv p384_group G_384)
        (bignum_from_memory (word_add wpc (word 46080),6) s,
         bignum_from_memory (word_add wpc (word 46128),6) s)`,
  HMB_TABLE_TAC hmb_plain_repr P384_JSCALARMULBASE_BYTES_LOADED_DATA
   p384_jscalarmulbase_table_data);;

(* ------------------------------------------------------------------------- *)
(* The local routines, verified on the routines blob: the code from 0xb8f of *)
(* the object (0xb8b of the trimmed code) to the end, which has no           *)
(* relocations. JDOUBLESEL (at offset 0) doubles a point and scans the 32    *)
(* entries of the top block, JMIXADDSEL (at 0xfb3) adds an affine point and  *)
(* scans the 64 entries of a block, with AVX2; they call the local copies of *)
(* bignum_mul_p384 (at 0x2567) and bignum_sqr_p384 (at 0x298c).              *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmulbase_routines_mc =
  let text,_,_ = load_elf_x86 (load_file "x86/p384/p384_jscalarmulbase.o") in
  define_word_list "p384_jscalarmulbase_routines_mc"
    (term_of_bytes (Bytes.sub text 0xb8f (0x387c - 0xb8f)));;

let P384_JSCALARMULBASE_ROUTINES_EXEC =
  X86_MK_EXEC_RULE p384_jscalarmulbase_routines_mc;;

(* The inline field operations of the doubling (as in p384_jdouble.ml)
   and of the mixed addition (as in p384_jmixadd.ml), with the local
   variables of each. *)

let cb_blob =
  (p384_jscalarmulbase_routines_mc,
   P384_JSCALARMULBASE_ROUTINES_EXEC);;

let cb_msim = X86_MACRO_SIM_ABBREV_TAC p384_jscalarmulbase_routines_mc;;

let cb_macro tac = tac cb_msim P384_JSCALARMULBASE_ROUTINES_EXEC;;

let jd_lvs =
 ["x_1",[`RSI`; `0`];
  "y_1",[`RSI`; `48`];
  "z_1",[`RSI`; `96`];
  "x_3",[`RDI`; `0`];
  "y_3",[`RDI`; `48`];
  "z_3",[`RDI`; `96`];
  "t1b",[`RSP`; `0`];
  "t2b",[`RSP`; `0`];
  "t1c",[`RSP`; `0`];
  "z2",[`RSP`; `48`];
  "y4",[`RSP`; `48`];
  "t1a",[`RSP`; `96`];
  "x2p",[`RSP`; `96`];
  "dx2",[`RSP`; `96`];
  "t2a",[`RSP`; `144`];
  "xy2",[`RSP`; `144`];
  "y2",[`RSP`; `192`];
  "x4p",[`RSP`; `240`];
  "d",[`RSP`; `240`]];;

let JD_SUB_P384_TAC = cb_macro CB_SUB_P384_TAC jd_lvs;;
let JD_WEAKADD_P384_TAC = cb_macro CB_WEAKADD_P384_TAC jd_lvs;;
let JD_ADD_P384_TAC = cb_macro CB_ADD_P384_TAC jd_lvs;;
let JD_CMSUBC9_P384_TAC = cb_macro CB_CMSUBC9_P384_TAC jd_lvs;;
let JD_CMSUB41_P384_TAC = cb_macro CB_CMSUB41_P384_TAC jd_lvs;;
let JD_CMSUB38_P384_TAC = cb_macro CB_CMSUB38_P384_TAC jd_lvs;;

let jm_lvs =
 ["x_1",[`RSI`; `0`];
  "y_1",[`RSI`; `48`];
  "z_1",[`RSI`; `96`];
  "x_2",[`RCX`; `0`];
  "y_2",[`RCX`; `48`];
  "x_3",[`RDI`; `0`];
  "y_3",[`RDI`; `48`];
  "z_3",[`RDI`; `96`];
  "zp2",[`RSP`; `0`];
  "zz",[`RSP`; `0`];
  "zzx2",[`RSP`; `0`];
  "y2a",[`RSP`; `48`];
  "yd",[`RSP`; `48`];
  "x2a",[`RSP`; `96`];
  "t1",[`RSP`; `96`];
  "xd",[`RSP`; `144`];
  "resz",[`RSP`; `144`];
  "ww",[`RSP`; `192`];
  "resx",[`RSP`; `192`];
  "zzx1",[`RSP`; `240`];
  "t2",[`RSP`; `240`];
  "resy",[`RSP`; `240`]];;

let JM_SUB_P384_TAC = cb_macro CB_MSUB_P384_TAC jm_lvs;;

(* The calls of the local field multiplication and squaring. *)

let BL_MUL_TAC =
  CB_LOCAL_MUL_TAC cb_blob 0x2567
   (bignum_mul_p384_tmc,
    BIGNUM_MUL_P384_NOIBT_SUBROUTINE_CORRECT,
    BIGNUM_MUL_P384_CORRECT,96);;

let BL_SQR_TAC =
  CB_LOCAL_SQR_TAC cb_blob 0x298c
   (bignum_sqr_p384_tmc,
    BIGNUM_SQR_P384_NOIBT_SUBROUTINE_CORRECT,
    BIGNUM_SQR_P384_CORRECT,96);;

(* The scan groups (offset and length in the blob) of the doubling, with
   the window pointer at [rsp + 408], and of the mixed addition, with the
   window pointer at [rsp + 408]. *)

let CB_JD_GROUP =
  CB256_GROUPS P384_JSCALARMULBASE_ROUTINES_EXEC
   [0x011c,191; 0x030f,204; 0x03fa,204; 0x04e6,204;
    0x05cc,204; 0x06ad,204; 0x09f6,204; 0x0ae1,204] 408 32;;

let CB_JM_GROUP =
  CB256_GROUPS P384_JSCALARMULBASE_ROUTINES_EXEC
   [0x1034,191; 0x1125,204; 0x121a,204; 0x1388,204;
    0x1477,204; 0x15ce,204; 0x16bb,204; 0x17a9,204;
    0x18a1,204; 0x198f,204; 0x1b1a,204; 0x1c86,204;
    0x1dfe,204; 0x1efb,204; 0x2086,204; 0x217d,204] 408 64;;

(* ------------------------------------------------------------------------- *)
(* Correctness of the local routines.                                        *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmulbase_jdoublesel_goal =
 `!p3 p1 t1 out win w bf neg pc stackpointer returnaddress.
     val bf <= 32 /\
     ALL (nonoverlapping (word_sub stackpointer (word 544),552))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc);
          (p1,144); (out,96); (p3,144); (win,3072)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc);
          (out,96); (win,3072)] /\
     ALL (nonoverlapping (out,96))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc);
          (p1,144); (win,3072)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmulbase_routines_mc /\
               read RIP s = word pc /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; out; win; bf; neg] s /\
               bignum_triple_from_memory (p1,6) s = t1 /\
               read (memory :> bytes(win,3072)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P. represents_plain_p384 P t1
                    ==> represents_plain_p384 (group_mul p384_group P P)
                          (bignum_triple_from_memory(p3,6) s)) /\
               bignum_pair_from_memory (out,6) s =
               hmb_comb_sel w (val bf) (val neg))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,144); memory :> bytes(out,96);
             memory :> bytes(word_sub stackpointer (word 544),544)])`;;

let p384_jscalarmulbase_jmixaddsel_goal =
 `!p3 p1 t1 p2 t2 win w bf neg pc stackpointer returnaddress.
     val bf <= 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 544),552))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc);
          (p1,144); (p2,96); (p3,144); (win,6144)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc);
          (p2,96); (win,6144)] /\
     ALL (nonoverlapping (p2,96))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (win,6144)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmulbase_routines_mc /\
               read RIP s = word(pc + 0xfb3) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; p2; win; bf; neg] s /\
               bignum_triple_from_memory (p1,6) s = t1 /\
               bignum_pair_from_memory (p2,6) s = t2 /\
               read (memory :> bytes(win,6144)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P1 P2. represents_plain_p384 P1 t1 /\
                        represents2_plain_p384 P2 t2 /\
                        ~(P1 = P2)
                        ==> represents_plain_p384 (group_mul p384_group P1 P2)
                              (bignum_triple_from_memory(p3,6) s)) /\
               bignum_pair_from_memory (p2,6) s =
               hmb_comb_sel w (val bf) (val neg))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,144); memory :> bytes(p2,96);
             memory :> bytes(word_sub stackpointer (word 544),544)])`;;

(* The routines as lists of actions: steps, field operations (calls, with
   the result named, and inline macros) and scan groups. *)

(* The doubling: 22 entry steps, then these actions; 7 exit steps follow
   (add rsp and the pops), then the 33 of the selected entry's store. *)

let cb_jd_body =
  [Cbmacro(JD_ADD_P384_TAC,["t1b";"y_1";"z_1"]);
   Cbsteps 3; Cbsqr("z2",48); Cbsteps 1; Cbgroup CB_JD_GROUP.(0);
   Cbmacro(JD_WEAKADD_P384_TAC,["t1a";"x_1";"z2"]);
   Cbmacro(JD_SUB_P384_TAC,["t2a";"x_1";"z2"]);
   Cbsteps 3; Cbsqr("y2",192); Cbsteps 1; Cbgroup CB_JD_GROUP.(1);
   Cbsteps 4; Cbmul("x2p",96); Cbsteps 1; Cbgroup CB_JD_GROUP.(2);
   Cbsteps 4; Cbmul("xy2",144); Cbsteps 1; Cbgroup CB_JD_GROUP.(3);
   Cbsteps 3; Cbsqr("x4p",240); Cbsteps 1; Cbgroup CB_JD_GROUP.(4);
   Cbsteps 3; Cbsqr("t2b",0); Cbsteps 1; Cbgroup CB_JD_GROUP.(5);
   Cbmacro(JD_CMSUBC9_P384_TAC,["d";"xy2";"x4p"]);
   Cbmacro(JD_SUB_P384_TAC,["t1c";"t2b";"z2"]);
   Cbsteps 3; Cbsqr("y4",48); Cbsteps 1; Cbgroup CB_JD_GROUP.(6);
   Cbsteps 4; Cbmul("dx2",96); Cbsteps 1; Cbgroup CB_JD_GROUP.(7);
   Cbsteps 1;
   Cbmacro(JD_CMSUB41_P384_TAC,["x_3";"xy2";"d"]);
   Cbmacro(JD_SUB_P384_TAC,["z_3";"t1c";"y2"]);
   Cbmacro(JD_CMSUB38_P384_TAC,["y_3";"dx2";"y4"])];;

(* The mixed addition: 23 entry steps, then these actions; 85 steps of
   the z_1 = 0 multiplex, output and exit follow, then the 33 of the
   selected entry's store. *)

let cb_jm_body =
  [Cbsteps 3; Cbsqr("zp2",0); Cbsteps 2; Cbgroup CB_JM_GROUP.(0);
   Cbsteps 6; Cbmul("y2a",48); Cbsteps 2; Cbgroup CB_JM_GROUP.(1);
   Cbsteps 5; Cbmul("x2a",96); Cbsteps 2; Cbgroup CB_JM_GROUP.(2);
   Cbsteps 1; Cbmacro(JM_SUB_P384_TAC,["xd";"x2a";"x_1"]);
   Cbgroup CB_JM_GROUP.(3);
   Cbsteps 4; Cbmul("y2a",48); Cbsteps 2; Cbgroup CB_JM_GROUP.(4);
   Cbsteps 1; Cbmacro(JM_SUB_P384_TAC,["yd";"y2a";"y_1"]);
   Cbgroup CB_JM_GROUP.(5);
   Cbsteps 3; Cbsqr("zz",0); Cbsteps 2; Cbgroup CB_JM_GROUP.(6);
   Cbsteps 3; Cbsqr("ww",192); Cbsteps 2; Cbgroup CB_JM_GROUP.(7);
   Cbsteps 5; Cbmul("zzx1",240); Cbsteps 2; Cbgroup CB_JM_GROUP.(8);
   Cbsteps 4; Cbmul("zzx2",0); Cbsteps 2; Cbgroup CB_JM_GROUP.(9);
   Cbmacro(JM_SUB_P384_TAC,["resx";"ww";"zzx1"]); Cbgroup CB_JM_GROUP.(10);
   Cbmacro(JM_SUB_P384_TAC,["t1";"zzx2";"zzx1"]); Cbgroup CB_JM_GROUP.(11);
   Cbmacro(JM_SUB_P384_TAC,["resx";"resx";"zzx2"]); Cbgroup CB_JM_GROUP.(12);
   Cbsteps 5; Cbmul("resz",144); Cbsteps 2; Cbgroup CB_JM_GROUP.(13);
   Cbmacro(JM_SUB_P384_TAC,["t2";"zzx1";"resx"]); Cbgroup CB_JM_GROUP.(14);
   Cbsteps 5; Cbmul("t1",96); Cbsteps 2; Cbgroup CB_JM_GROUP.(15);
   Cbsteps 4; Cbmul("t2",240); Cbsteps 2;
   Cbmacro(JM_SUB_P384_TAC,["resy";"t2";"t1"])];;

let CB_BODY_TAC =
  CB_ACTIONS_TAC P384_JSCALARMULBASE_ROUTINES_EXEC
   (BL_MUL_TAC,BL_SQR_TAC,104);;

let P384_JSCALARMULBASE_JDOUBLESEL = time prove
 (p384_jscalarmulbase_jdoublesel_goal,
  CB_ROUTINE_INTRO_TAC P384_JSCALARMULBASE_ROUTINES_EXEC cb_jd_vars 544
   ALL_TAC THEN

  (*** Entry: frame, argument saves, AVX2 scan setup, pushes, locals ***)

  X86_STEPS_TAC P384_JSCALARMULBASE_ROUTINES_EXEC (1--22) THEN
  CB256_SCAN_INIT_TAC THEN

  (*** The doubling with the scan of the 32-entry window ***)

  CB_BODY_TAC cb_jd_body THEN

  (*** Exit, stores of the entry, conditional negation of y, return ***)

  W(fun (asl,w) ->
    let k = cb_state_num (asl,w) in
    let blk0 = k + 7 in
    X86_STEPS_TAC P384_JSCALARMULBASE_ROUTINES_EXEC
     ((k+1)--(blk0+4)) THEN
    MEMORY_SPLIT_TAC 0 THEN MEMORY_SPLIT_TAC 1 THEN
    ABBREV_TAC `E = if val(bf:int64) = 0 then 0
                    else (w DIV 2 EXP (768 * (val bf - 1))) MOD 2 EXP 768` THEN
    CB256_SEL_WORDS_TAC 32 `out:int64` THEN
    CB_ACCSTEPS_TAC P384_JSCALARMULBASE_ROUTINES_EXEC
     (map (fun j -> blk0 + j) [8;10;12;15;17;18]) ((blk0+5)--(blk0+33)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [CB_JD_POINT_TAC ("s"^string_of_int(blk0+33)); CB_SEL_TAC]));;

let P384_JSCALARMULBASE_JMIXADDSEL = time prove
 (p384_jscalarmulbase_jmixaddsel_goal,
  CB_ROUTINE_INTRO_TAC P384_JSCALARMULBASE_ROUTINES_EXEC cb_jm_vars 544
   ALL_TAC THEN

  (*** Entry: frame, argument saves, AVX2 scan setup, pushes, locals ***)

  X86_STEPS_TAC P384_JSCALARMULBASE_ROUTINES_EXEC (1--23) THEN
  CB256_SCAN_INIT_TAC THEN

  (*** The mixed addition with the scan of the 64-entry window ***)

  CB_BODY_TAC cb_jm_body THEN

  (*** The z_1 = 0 multiplex, the exit, the stores, negation, return ***)

  W(fun (asl,w) ->
    let k = cb_state_num (asl,w) in
    let st i = "s"^string_of_int i in
    let sv = mk_var(st k,`:x86state`) in
    let rd a = subst [a,`a:int64`; sv,`s:x86state`]
                 `read (memory :> bytes(a,8 * 6)) s` in
    let blk0 = k + 85 in
    BIGNUM_LDIGITIZE_TAC "z1_" (rd `word_add p1 (word 96):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "x2_" (rd `p2:int64`) THEN
    BIGNUM_LDIGITIZE_TAC "y2_" (rd `word_add p2 (word 48):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resx_"
     (rd `word_add stackpointer (word 296):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resy_"
     (rd `word_add stackpointer (word 344):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resz_"
     (rd `word_add stackpointer (word 248):int64`) THEN
    X86_STEPS_TAC P384_JSCALARMULBASE_ROUTINES_EXEC
     ((k+1)--(blk0+4)) THEN
    MEMORY_SPLIT_TAC 0 THEN MEMORY_SPLIT_TAC 1 THEN
    ABBREV_TAC `E = if val(bf:int64) = 0 then 0
                    else (w DIV 2 EXP (768 * (val bf - 1))) MOD 2 EXP 768` THEN
    CB256_SEL_WORDS_TAC 64 `p2:int64` THEN
    CB_ACCSTEPS_TAC P384_JSCALARMULBASE_ROUTINES_EXEC
     (map (fun j -> blk0 + j) [8;10;12;15;17;18]) ((blk0+5)--(blk0+33)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CB_JM_POINT_TAC (st(blk0+33)); CB_SEL_TAC]));;

(* ------------------------------------------------------------------------- *)
(* Correctness of the main code.                                             *)
(* ------------------------------------------------------------------------- *)

let p384_jscalarmulbase_config =
  {hmb_tmc = p384_jscalarmulbase_tmc;
   hmb_exec = P384_JSCALARMULBASE_EXEC;
   hmb_routines = p384_jscalarmulbase_routines_mc;
   hmb_jdsel = P384_JSCALARMULBASE_JDOUBLESEL;
   hmb_jmsel = P384_JSCALARMULBASE_JMIXADDSEL;
   hmb_fb = 600;
   hmb_bytes_loaded = P384_JSCALARMULBASE_BYTES_LOADED_DATA;
   hmb_table = P384_JSCALARMULBASE_TABLE_LEMMA;
   hmb_repr = hmb_plain_repr};;

let P384_JSCALARMULBASE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer.
        riprel32_within_bounds tables (pc + 0x213) /\
        ALL (nonoverlapping (stackpointer,1072))
            [(word pc,0x3878); (word tables,46176); (res,144); (scalar,48)] /\
        ALL (nonoverlapping (res,144)) [(word pc,0x3878); (word tables,46176)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p384_jscalarmulbase_tmc pc tables) /\
                  read RIP s = word(pc + 0x11) /\
                  bytes_loaded s (word tables)
                    p384_jscalarmulbase_table_data /\
                  read RSP s = word_add stackpointer (word 600) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read RIP s = word (pc + 0xb79) /\
                  represents_plain_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,1072)])`,
  HMB_DRIVER_TAC p384_jscalarmulbase_config);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

(* The standard ABI subroutine theorem, first with the precise SIMD frame
   that the Windows wrapper needs, as it saves only xmm6-xmm15. *)

let p384_jscalarmulbase_noibt_goal =
 `!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 531) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1120),1120))
        [(word pc,LENGTH (p384_jscalarmulbase_tmc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_jscalarmulbase_tmc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1120),1128)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmulbase_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_plain_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :>
                     bytes(word_sub stackpointer (word 1120),1120)])`;;

let P384_JSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA = time prove
 (hmb_simd_frame 15 p384_jscalarmulbase_noibt_goal,
  REWRITE_TAC[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
              fst P384_JSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_JSCALARMULBASE_EXEC]
    P384_JSCALARMULBASE_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 1120);;

let P384_JSCALARMULBASE_NOIBT_SUBROUTINE_CORRECT = time prove
 (p384_jscalarmulbase_noibt_goal,
  HMB_FRAME_WEAKEN_TAC P384_JSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA);;

(* Bridge equation relating the IBT mc to the trimmed mc, for ADD_IBT_RULE
   on these relocatable (pc- and table-parametrized) mcs. *)

let P384_JSCALARMULBASE_MC_BRIDGE = prove
 (`!pc tables. p384_jscalarmulbase_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p384_jscalarmulbase_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_jscalarmulbase_mc;
              p384_jscalarmulbase_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &531:int = &pc + &535`]);;

let LENGTH_P384_JSCALARMULBASE_MC = prove
 (`!pc tables. LENGTH (p384_jscalarmulbase_mc pc tables) = 0x387c`,
  REWRITE_TAC[P384_JSCALARMULBASE_MC_BRIDGE; LENGTH_APPEND; LENGTH;
              fst P384_JSCALARMULBASE_EXEC] THEN ARITH_TAC);;

let P384_JSCALARMULBASE_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 535) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1120),1120))
        [(word pc,LENGTH (p384_jscalarmulbase_mc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_jscalarmulbase_mc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1120),1128)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmulbase_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_plain_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 1120),1120)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULBASE_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULBASE_MC_BRIDGE)
    (REWRITE_RULE[fst P384_JSCALARMULBASE_EXEC]
      P384_JSCALARMULBASE_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

(* The Windows entry prepends an ABI dispatcher to the standard ABI body:
   it saves rdi, rsi and xmm6-xmm15, calls the standard code and restores
   them. *)

let p384_jscalarmulbase_windows_mc,_ =
  define_assert_relocs_from_elf
    "p384_jscalarmulbase_windows_mc"
    "x86/p384/p384_jscalarmulbase.obj"
    (fun b ADDR -> p384_jscalarmulbase_body
       [0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
        0x57;                    (* PUSH (% rdi) *)
        0x56;                    (* PUSH (% rsi) *)
        0x48; 0x81; 0xec; 0xa8; 0x00; 0x00; 0x00;
                                 (* SUB (% rsp) (Imm32 (word 168)) *)
        0x0f; 0x11; 0x34; 0x24;  (* MOVUPS (Memop Word128 (%% (rsp,0))) (%_% xmm6) *)
        0x0f; 0x11; 0x7c; 0x24; 0x10;
                                 (* MOVUPS (Memop Word128 (%% (rsp,16))) (%_% xmm7) *)
        0x44; 0x0f; 0x11; 0x44; 0x24; 0x20;
                                 (* MOVUPS (Memop Word128 (%% (rsp,32))) (%_% xmm8) *)
        0x44; 0x0f; 0x11; 0x4c; 0x24; 0x30;
                                 (* MOVUPS (Memop Word128 (%% (rsp,48))) (%_% xmm9) *)
        0x44; 0x0f; 0x11; 0x54; 0x24; 0x40;
                                 (* MOVUPS (Memop Word128 (%% (rsp,64))) (%_% xmm10) *)
        0x44; 0x0f; 0x11; 0x5c; 0x24; 0x50;
                                 (* MOVUPS (Memop Word128 (%% (rsp,80))) (%_% xmm11) *)
        0x44; 0x0f; 0x11; 0x64; 0x24; 0x60;
                                 (* MOVUPS (Memop Word128 (%% (rsp,96))) (%_% xmm12) *)
        0x44; 0x0f; 0x11; 0x6c; 0x24; 0x70;
                                 (* MOVUPS (Memop Word128 (%% (rsp,112))) (%_% xmm13) *)
        0x44; 0x0f; 0x11; 0xb4; 0x24; 0x80; 0x00; 0x00; 0x00;
                                 (* MOVUPS (Memop Word128 (%% (rsp,128))) (%_% xmm14) *)
        0x44; 0x0f; 0x11; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                                 (* MOVUPS (Memop Word128 (%% (rsp,144))) (%_% xmm15) *)
        0x48; 0x89; 0xcf;        (* MOV (% rdi) (% rcx) *)
        0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
        0xe8; 0x49; 0x00; 0x00; 0x00;
                                 (* CALL (Imm32 (word 73)) *)
        0x0f; 0x10; 0x34; 0x24;  (* MOVUPS (%_% xmm6) (Memop Word128 (%% (rsp,0))) *)
        0x0f; 0x10; 0x7c; 0x24; 0x10;
                                 (* MOVUPS (%_% xmm7) (Memop Word128 (%% (rsp,16))) *)
        0x44; 0x0f; 0x10; 0x44; 0x24; 0x20;
                                 (* MOVUPS (%_% xmm8) (Memop Word128 (%% (rsp,32))) *)
        0x44; 0x0f; 0x10; 0x4c; 0x24; 0x30;
                                 (* MOVUPS (%_% xmm9) (Memop Word128 (%% (rsp,48))) *)
        0x44; 0x0f; 0x10; 0x54; 0x24; 0x40;
                                 (* MOVUPS (%_% xmm10) (Memop Word128 (%% (rsp,64))) *)
        0x44; 0x0f; 0x10; 0x5c; 0x24; 0x50;
                                 (* MOVUPS (%_% xmm11) (Memop Word128 (%% (rsp,80))) *)
        0x44; 0x0f; 0x10; 0x64; 0x24; 0x60;
                                 (* MOVUPS (%_% xmm12) (Memop Word128 (%% (rsp,96))) *)
        0x44; 0x0f; 0x10; 0x6c; 0x24; 0x70;
                                 (* MOVUPS (%_% xmm13) (Memop Word128 (%% (rsp,112))) *)
        0x44; 0x0f; 0x10; 0xb4; 0x24; 0x80; 0x00; 0x00; 0x00;
                                 (* MOVUPS (%_% xmm14) (Memop Word128 (%% (rsp,128))) *)
        0x44; 0x0f; 0x10; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                                 (* MOVUPS (%_% xmm15) (Memop Word128 (%% (rsp,144))) *)
        0x48; 0x81; 0xc4; 0xa8; 0x00; 0x00; 0x00;
                                 (* ADD (% rsp) (Imm32 (word 168)) *)
        0x5e;                    (* POP (% rsi) *)
        0x5f;                    (* POP (% rdi) *)
        0xc3]                    (* RET *)
       b ADDR);;

let p384_jscalarmulbase_windows_tmc =
  define_trimmed "p384_jscalarmulbase_windows_tmc"
                 p384_jscalarmulbase_windows_mc;;

let WINDOWS_P384_JSCALARMULBASE_EXEC =
  X86_MK_EXEC_RULE p384_jscalarmulbase_windows_tmc;;

let P384_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 687) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1312),1312))
        [(word pc,LENGTH (p384_jscalarmulbase_windows_tmc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_jscalarmulbase_windows_tmc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1312),1320)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmulbase_windows_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_plain_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :>
                     bytes(word_sub stackpointer (word 1312),1312)])`,
  HMB_WINDOWS_CORRECT_TAC
   (p384_jscalarmulbase_windows_tmc,
    WINDOWS_P384_JSCALARMULBASE_EXEC)
   (p384_jscalarmulbase_tmc,P384_JSCALARMULBASE_EXEC,
    P384_JSCALARMULBASE_NOIBT_SUBROUTINE_LEMMA)
   P384_JSCALARMULBASE_BYTES_LOADED_DATA 1312 (15,0x9c,17,31));;

let P384_JSCALARMULBASE_WINDOWS_MC_BRIDGE = prove
 (`!pc tables. p384_jscalarmulbase_windows_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p384_jscalarmulbase_windows_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_jscalarmulbase_windows_mc;
              p384_jscalarmulbase_windows_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &687:int = &pc + &691`]);;

let LENGTH_P384_JSCALARMULBASE_WINDOWS_MC = prove
 (`!pc tables.
     LENGTH (p384_jscalarmulbase_windows_mc pc tables) = 0x3918`,
  REWRITE_TAC[P384_JSCALARMULBASE_WINDOWS_MC_BRIDGE; LENGTH_APPEND;
              LENGTH; fst WINDOWS_P384_JSCALARMULBASE_EXEC] THEN
  ARITH_TAC);;

let P384_JSCALARMULBASE_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 691) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1312),1312))
        [(word pc,LENGTH (p384_jscalarmulbase_windows_mc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_jscalarmulbase_windows_mc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1312),1320)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmulbase_windows_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmulbase_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_plain_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :>
                     bytes(word_sub stackpointer (word 1312),1312)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULBASE_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULBASE_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P384_JSCALARMULBASE_EXEC]
      P384_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

(* The local routines. Each is simulated instruction by instruction from
   its entry to its return, the calls of the local field operations by
   their safety theorems. No address and no branch depends on bf or neg:
   the scan loads every table entry and bf only enters the masks. *)

let p384_jscalarmulbase_jdoublesel_safe_goal =
 `exists f_events.
    forall e p3 p1 out win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 544),552))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc);
          (p1,144); (out,96); (p3,144); (win,3072)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc);
          (out,96); (win,3072)] /\
     ALL (nonoverlapping (out,96))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc);
          (p1,144); (win,3072)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmulbase_routines_mc /\
               read RIP s = word pc /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; out; win; bf; neg] s /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events p3 p1 out win pc stackpointer returnaddress /\
                  memaccess_inbounds e2
                   [(p1,144); (out,96); (p3,144); (win,3072);
                    (word_sub stackpointer (word 544),552)]
                   [(p3,144); (out,96);
                    (word_sub stackpointer (word 544),544)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,144); memory :> bytes(out,96);
             memory :> bytes(word_sub stackpointer (word 544),544)])`;;

let p384_jscalarmulbase_jmixaddsel_safe_goal =
 `exists f_events.
    forall e p3 p1 p2 win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 544),552))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc);
          (p1,144); (p2,96); (p3,144); (win,6144)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc);
          (p2,96); (win,6144)] /\
     ALL (nonoverlapping (p2,96))
         [(word pc,LENGTH p384_jscalarmulbase_routines_mc); (win,6144)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_jscalarmulbase_routines_mc /\
               read RIP s = word(pc + 0xfb3) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; p2; win; bf; neg] s /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events p3 p1 p2 win pc stackpointer returnaddress /\
                  memaccess_inbounds e2
                   [(p1,144); (p2,96); (p3,144); (win,6144);
                    (word_sub stackpointer (word 544),552)]
                   [(p3,144); (p2,96);
                    (word_sub stackpointer (word 544),544)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,144); memory :> bytes(p2,96);
             memory :> bytes(word_sub stackpointer (word 544),544)])`;;

let CB_LOCAL_ROUTINE_SAFE_TAC =
  CB_SAFE_ROUTINE_TAC cb_blob
   (0x2567,bignum_mul_p384_tmc,
    CB_LOCAL_SAFE
     (bignum_mul_p384_tmc,
      BIGNUM_MUL_P384_NOIBT_SUBROUTINE_SAFE,
      BIGNUM_MUL_P384_SAFE,96))
   (0x298c,bignum_sqr_p384_tmc,
    CB_LOCAL_SAFE
     (bignum_sqr_p384_tmc,
      BIGNUM_SQR_P384_NOIBT_SUBROUTINE_SAFE,
      BIGNUM_SQR_P384_SAFE,96));;

let P384_JSCALARMULBASE_JDOUBLESEL_SAFE = time prove
 (p384_jscalarmulbase_jdoublesel_safe_goal,
  CB_LOCAL_ROUTINE_SAFE_TAC 544);;

let P384_JSCALARMULBASE_JMIXADDSEL_SAFE = time prove
 (p384_jscalarmulbase_jmixaddsel_safe_goal,
  CB_LOCAL_ROUTINE_SAFE_TAC 544);;

(* The main code. *)

let full_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`46176`]
    ~keep_maychanges:true
    (assoc "p384_jscalarmulbase" subroutine_signatures)
    P384_JSCALARMULBASE_CORRECT
    P384_JSCALARMULBASE_EXEC;;

let P384_JSCALARMULBASE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           riprel32_within_bounds tables (pc + 531) /\
           ALL (nonoverlapping (stackpointer,1072))
           [word pc,14456; word tables,46176; res,144; scalar,48] /\
           ALL (nonoverlapping (res,144)) [word pc,14456; word tables,46176]
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc)
                    (p384_jscalarmulbase_tmc pc tables) /\
                    read RIP s = word (pc + 17) /\
                    bytes_loaded s (word tables)
                    p384_jscalarmulbase_table_data /\
                    read RSP s = word_add stackpointer (word 600) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 2937) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                         [scalar,48; res,144; stackpointer,1072;
                          word tables,46176]
                         [res,144; stackpointer,1072]))
               (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                MAYCHANGE
                [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9;
                 ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
                MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
                MAYCHANGE
                [memory :> bytes (res,144);
                 memory :> bytes (stackpointer,1072)])`,
  ASSERT_CONCL_TAC full_spec THEN
  HMB_SAFE_TAC p384_jscalarmulbase_config
   P384_JSCALARMULBASE_JDOUBLESEL_SAFE
   P384_JSCALARMULBASE_JMIXADDSEL_SAFE);;

(* The subroutine, first with the precise SIMD frame. *)

let p384_jscalarmulbase_noibt_safe_goal =
 `exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 531) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1120),1120))
        [word pc,LENGTH (p384_jscalarmulbase_tmc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_jscalarmulbase_tmc pc tables);
         word tables,46176; word_sub stackpointer (word 1120),1128]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_jscalarmulbase_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_jscalarmulbase_table_data /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [res; scalar] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar res tables pc
                        (word_sub stackpointer (word 1120))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 1120),1128;
                         word tables,46176]
                        [res,144; word_sub stackpointer (word 1120),1120]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 1120),1120)])`;;

let P384_JSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA = time prove
 (hmb_simd_frame 15 p384_jscalarmulbase_noibt_safe_goal,
  REWRITE_TAC[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
              fst P384_JSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_JSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_JSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_JSCALARMULBASE_EXEC]
    P384_JSCALARMULBASE_SAFE)
   `[RBX; RBP; R12; R13; R14; R15]` 1120 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P384_JSCALARMULBASE_NOIBT_SUBROUTINE_SAFE = time prove
 (p384_jscalarmulbase_noibt_safe_goal,
  HMB_FRAME_WEAKEN_SAFE_TAC
   P384_JSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA);;

let P384_JSCALARMULBASE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 535) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1120),1120))
        [word pc,LENGTH (p384_jscalarmulbase_mc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_jscalarmulbase_mc pc tables);
         word tables,46176; word_sub stackpointer (word 1120),1128]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_jscalarmulbase_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_jscalarmulbase_table_data /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [res; scalar] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar res tables pc
                        (word_sub stackpointer (word 1120))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 1120),1128;
                         word tables,46176]
                        [res,144; word_sub stackpointer (word 1120),1120]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 1120),1120)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULBASE_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULBASE_MC_BRIDGE)
    (REWRITE_RULE[fst P384_JSCALARMULBASE_EXEC]
      P384_JSCALARMULBASE_NOIBT_SUBROUTINE_SAFE)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 687) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1312),1312))
        [word pc,LENGTH (p384_jscalarmulbase_windows_tmc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_jscalarmulbase_windows_tmc pc tables);
         word tables,46176; word_sub stackpointer (word 1312),1320]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_jscalarmulbase_windows_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_jscalarmulbase_table_data /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [res; scalar] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar res tables pc
                        (word_sub stackpointer (word 1312))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 1312),1320;
                         word tables,46176]
                        [res,144; word_sub stackpointer (word 1312),1312]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 1312),1312)])`,
  HMB_WINDOWS_SAFE_TAC
   (p384_jscalarmulbase_windows_tmc,
    WINDOWS_P384_JSCALARMULBASE_EXEC)
   (p384_jscalarmulbase_tmc,P384_JSCALARMULBASE_EXEC,
    P384_JSCALARMULBASE_NOIBT_SAFE_SUBROUTINE_LEMMA)
   P384_JSCALARMULBASE_BYTES_LOADED_DATA 1312 (15,0x9c,17,31));;

let P384_JSCALARMULBASE_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 691) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1312),1312))
        [word pc,LENGTH (p384_jscalarmulbase_windows_mc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_jscalarmulbase_windows_mc pc tables);
         word tables,46176; word_sub stackpointer (word 1312),1320]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_jscalarmulbase_windows_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_jscalarmulbase_table_data /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [res; scalar] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar res tables pc
                        (word_sub stackpointer (word 1312))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 1312),1320;
                         word tables,46176]
                        [res,144; word_sub stackpointer (word 1312),1312]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 1312),1312)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULBASE_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULBASE_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P384_JSCALARMULBASE_EXEC]
      P384_JSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_SAFE)));;
