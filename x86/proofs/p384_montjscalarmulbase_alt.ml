(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Montgomery-Jacobian scalar multiplication of the NIST P-384 generator by  *)
(* a folded signed comb (spacing 7, 8 blocks) with a precomputed table of    *)
(* affine multiples in Montgomery form. The point operations are local       *)
(* routines that also scan the table for the next entry.                     *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;
needs "common/p384_signed_comb.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "x86/proofs/bignum_montmul_p384_alt.ml";;
needs "x86/proofs/bignum_montsqr_p384_alt.ml";;
needs "x86/proofs/p384_montjdouble_alt.ml";;
needs "x86/proofs/p384_montjmixadd_alt.ml";;

(**** print_literal_relocs_from_elf "x86/p384/p384_montjscalarmulbase_alt.o";;
 ****)

let p384_montjscalarmulbase_alt_body : 'a. int list -> (int list -> 'a) ->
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
  0xe8; 0x92; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8850)) *)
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
  0xe8; 0xe9; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8681)) *)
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
  0xe8; 0x40; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8512)) *)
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
  0xe8; 0x97; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8343)) *)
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
  0xe8; 0xee; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8174)) *)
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
  0xe8; 0x45; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8005)) *)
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
  0xe8; 0x9c; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7836)) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x7e; 0x1e; 0x00; 0x00;
                           (* CALL (Imm32 (word 7806)) *)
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
  0xe8; 0x0d; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7437)) *)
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
  0x66; 0x41; 0x0f; 0x6e; 0xf0;
                           (* MOVD (%_% xmm6) (% r8d) *)
  0x66; 0x0f; 0x70; 0xf6; 0x00;
                           (* PSHUFD (%_% xmm6) (%_% xmm6) (Imm8 (word 0)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967296)) *)
  0x66; 0x48; 0x0f; 0x6e; 0xf8;
                           (* MOVQ (%_% xmm7) (% rax) *)
  0x66; 0x0f; 0x70; 0xff; 0x44;
                           (* PSHUFD (%_% xmm7) (%_% xmm7) (Imm8 (word 68)) *)
  0x48; 0xb8; 0x02; 0x00; 0x00; 0x00; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 8589934594)) *)
  0x66; 0x4c; 0x0f; 0x6e; 0xc8;
                           (* MOVQ (%_% xmm9) (% rax) *)
  0x66; 0x45; 0x0f; 0x70; 0xc9; 0x4e;
                           (* PSHUFD (%_% xmm9) (%_% xmm9) (Imm8 (word 78)) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf9;
                           (* PADDD (%_% xmm7) (%_% xmm9) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x66; 0x44; 0x0f; 0x6e; 0xe0;
                           (* MOVD (%_% xmm12) (% eax) *)
  0x66; 0x45; 0x0f; 0x70; 0xe4; 0x00;
                           (* PSHUFD (%_% xmm12) (%_% xmm12) (Imm8 (word 0)) *)
  0x66; 0x45; 0x0f; 0x6f; 0xc4;
                           (* MOVDQA (%_% xmm8) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xfe; 0xc0;
                           (* PADDD (%_% xmm8) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xc0;
                           (* PADDD (%_% xmm8) (%_% xmm8) *)
  0x66; 0x44; 0x0f; 0xfe; 0xe7;
                           (* PADDD (%_% xmm12) (%_% xmm7) *)
  0x66; 0x0f; 0xef; 0xc0;  (* PXOR (%_% xmm0) (%_% xmm0) *)
  0x66; 0x0f; 0xef; 0xc9;  (* PXOR (%_% xmm1) (%_% xmm1) *)
  0x66; 0x0f; 0xef; 0xd2;  (* PXOR (%_% xmm2) (%_% xmm2) *)
  0x66; 0x0f; 0xef; 0xdb;  (* PXOR (%_% xmm3) (%_% xmm3) *)
  0x66; 0x0f; 0xef; 0xe4;  (* PXOR (%_% xmm4) (%_% xmm4) *)
  0x66; 0x0f; 0xef; 0xed;  (* PXOR (%_% xmm5) (%_% xmm5) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0x68; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 360)) *)
  0x48; 0x89; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,336))) (% rdi) *)
  0x48; 0x89; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,344))) (% rsi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0x5f; 0x48; 0x00; 0x00;
                           (* CALL (Imm32 (word 18527)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x18;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,0))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x10;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,16))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x20;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,32))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x30;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,48))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x40;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,64))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x50;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,80))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x60;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,96))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x70;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,112))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,128))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,144))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,160))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,176))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,192))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,208))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,224))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,240))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,256))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,272))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,288))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,304))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,320))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,336))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,352))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,368))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x76; 0x30;  (* LEA (% rsi) (%% (rsi,48)) *)
  0xe8; 0x4f; 0x46; 0x00; 0x00;
                           (* CALL (Imm32 (word 17999)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,384))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,400))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,416))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,432))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,448))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,464))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,480))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,496))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,512))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,528))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,544))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,560))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,576))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,592))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,608))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,624))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,640))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,656))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,672))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,688))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,704))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,720))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,736))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,752))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x03; 0x04; 0x24;  (* ADD (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x4e; 0x08;  (* MOV (% rcx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x13; 0x4c; 0x24; 0x08;
                           (* ADC (% rcx) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x13; 0x44; 0x24; 0x10;
                           (* ADC (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x13; 0x4c; 0x24; 0x18;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x8b; 0x56; 0x20;  (* MOV (% r10) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x13; 0x54; 0x24; 0x20;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x8b; 0x5e; 0x28;  (* MOV (% r11) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x13; 0x5c; 0x24; 0x28;
                           (* ADC (% r11) (Memop Quadword (%% (rsp,40))) *)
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
  0x48; 0x89; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x89; 0x8c; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,248))) (% rcx) *)
  0x49; 0x11; 0xd8;        (* ADC (% r8) (% rbx) *)
  0x4c; 0x89; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,256))) (% r8) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,264))) (% r9) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,272))) (% r10) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% r11) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x2b; 0x04; 0x24;  (* SUB (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x1b; 0x54; 0x24; 0x08;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x10;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x8b; 0x4e; 0x18;  (* MOV (% r9) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x18;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x8b; 0x56; 0x20;  (* MOV (% r10) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x1b; 0x54; 0x24; 0x20;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x8b; 0x5e; 0x28;  (* MOV (% r11) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x1b; 0x5c; 0x24; 0x28;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
  0x48; 0x31; 0xdb;        (* XOR (% rbx) (% rbx) *)
  0x48; 0x29; 0xcb;        (* SUB (% rbx) (% rcx) *)
  0x48; 0x29; 0xd8;        (* SUB (% rax) (% rbx) *)
  0x48; 0x89; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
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
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0xe8; 0x04; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 15876)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,768))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,784))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,800))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,816))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,832))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,848))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,864))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,880))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,896))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,912))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,928))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,944))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,960))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,976))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,992))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1008))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1024))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1040))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1056))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1072))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1088))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1104))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1120))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1136))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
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
  0x48; 0x89; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% rax) *)
  0x48; 0x19; 0xd1;        (* SBB (% rcx) (% rdx) *)
  0x48; 0x89; 0x8c; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,248))) (% rcx) *)
  0x49; 0x19; 0xd8;        (* SBB (% r8) (% rbx) *)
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
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0x0b; 0x40; 0x00; 0x00;
                           (* CALL (Imm32 (word 16395)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1152))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1168))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1184))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1200))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1216))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1232))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1248))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1264))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1280))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1296))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1312))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1328))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1344))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1360))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1376))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1392))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1408))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1424))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1440))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1456))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1472))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1488))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1504))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1520))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x36;        (* LEA (% rsi) (%% (rsi,0)) *)
  0xe8; 0xea; 0x38; 0x00; 0x00;
                           (* CALL (Imm32 (word 14570)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1536))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1552))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1568))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1584))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1600))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1616))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1632))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1648))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1664))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1680))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1696))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1712))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1728))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1744))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1760))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1776))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1792))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1808))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1824))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1840))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1856))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1872))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1888))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1904))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0xe8; 0xab; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15275)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1920))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1936))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1952))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1968))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1984))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2000))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2016))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2032))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2048))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2064))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2080))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2096))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2112))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2128))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2144))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2160))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2176))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2192))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2208))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2224))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2240))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2256))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2272))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2288))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x49; 0xb9; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Imm64 (word 4294967295)) *)
  0x4c; 0x2b; 0x8c; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* SUB (% r9) (Memop Quadword (%% (rsp,288))) *)
  0x49; 0xba; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x1b; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,296))) *)
  0x49; 0xc7; 0xc3; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% r11) (Imm32 (word 4294967294)) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,304))) *)
  0x49; 0xc7; 0xc4; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r12) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xa4; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,312))) *)
  0x49; 0xc7; 0xc5; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r13) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xac; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,320))) *)
  0x49; 0xc7; 0xc6; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r14) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xb4; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,328))) *)
  0x48; 0xc7; 0xc1; 0x09; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Imm32 (word 9)) *)
  0x4c; 0x89; 0xc8;        (* MOV (% rax) (% r9) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x49; 0x89; 0xd1;        (* MOV (% r9) (% rdx) *)
  0x4c; 0x89; 0xd0;        (* MOV (% rax) (% r10) *)
  0x45; 0x31; 0xd2;        (* XOR (% r10d) (% r10d) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x4c; 0x89; 0xd8;        (* MOV (% rax) (% r11) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x4c; 0x89; 0xe8;        (* MOV (% rax) (% r13) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x4c; 0x89; 0xf0;        (* MOV (% rax) (% r14) *)
  0x41; 0xbe; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% r14d) (Imm32 (word 1)) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0xb9; 0x0c; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 12)) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,152))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4d; 0x11; 0xf2;        (* ADC (% r10) (% r14) *)
  0x4c; 0x89; 0xf0;        (* MOV (% rax) (% r14) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967295)) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% rdx) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0x48; 0xf7; 0xd1;        (* NOT (% rcx) *)
  0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967295)) *)
  0x48; 0x31; 0xc0;        (* XOR (% rax) (% rax) *)
  0x48; 0x21; 0xca;        (* AND (% rdx) (% rcx) *)
  0x48; 0x29; 0xd0;        (* SUB (% rax) (% rdx) *)
  0x48; 0x83; 0xe1; 0x01;  (* AND (% rcx) (Imm8 (word 1)) *)
  0x49; 0x29; 0xc0;        (* SUB (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% r8) *)
  0x49; 0x19; 0xd1;        (* SBB (% r9) (% rdx) *)
  0x4c; 0x89; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% r9) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x4c; 0x89; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% r11) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xa4; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% r12) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xac; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,328))) (% r13) *)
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
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
  0x48; 0x31; 0xdb;        (* XOR (% rbx) (% rbx) *)
  0x48; 0x29; 0xcb;        (* SUB (% rbx) (% rcx) *)
  0x48; 0x29; 0xd8;        (* SUB (% rax) (% rbx) *)
  0x48; 0x89; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,248))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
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
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0xf3; 0x36; 0x00; 0x00;
                           (* CALL (Imm32 (word 14067)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2304))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2320))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2336))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2352))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2368))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2384))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2400))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2416))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2432))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2448))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2464))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2480))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2496))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2512))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2528))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2544))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2560))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2576))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2592))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2608))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2624))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2640))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2656))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2672))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x2b; 0x44; 0x24; 0x30;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8b; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,248))) *)
  0x48; 0x1b; 0x54; 0x24; 0x38;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,256))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x40;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,264))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x48;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,272))) *)
  0x4c; 0x1b; 0x54; 0x24; 0x50;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,280))) *)
  0x4c; 0x1b; 0x5c; 0x24; 0x58;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,88))) *)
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
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,288)) *)
  0xe8; 0x2a; 0x2f; 0x00; 0x00;
                           (* CALL (Imm32 (word 12074)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,408))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2688))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2704))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2720))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2736))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2752))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2768))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2784))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2800))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2816))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2832))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2848))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2864))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2880))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2896))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2912))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2928))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2944))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2960))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2976))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2992))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3008))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3024))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3040))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3056))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8b; 0x8c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,184))) *)
  0x49; 0x89; 0xcd;        (* MOV (% r13) (% rcx) *)
  0x48; 0xc1; 0xe9; 0x3e;  (* SHR (% rcx) (Imm8 (word 62)) *)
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
  0x48; 0x83; 0xc1; 0x01;  (* ADD (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x2b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,288))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,296))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,304))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,312))) *)
  0x4c; 0x1b; 0xa4; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,320))) *)
  0x4c; 0x1b; 0xac; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,328))) *)
  0x48; 0x83; 0xd9; 0x00;  (* SBB (% rcx) (Imm8 (word 0)) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x11; 0xca;        (* ADC (% r10) (% rcx) *)
  0x48; 0x89; 0xc8;        (* MOV (% rax) (% rcx) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967295)) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% rdx) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0x48; 0xf7; 0xd1;        (* NOT (% rcx) *)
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
  0x49; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Imm64 (word 4294967295)) *)
  0x4c; 0x2b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,192))) *)
  0x49; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,200))) *)
  0x49; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% r10) (Imm32 (word 4294967294)) *)
  0x4c; 0x1b; 0x94; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,208))) *)
  0x49; 0xc7; 0xc3; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r11) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,216))) *)
  0x49; 0xc7; 0xc4; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r12) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xa4; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,224))) *)
  0x49; 0xc7; 0xc5; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r13) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xac; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,232))) *)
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
  0xb9; 0x03; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 3)) *)
  0x48; 0x8b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,248))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4d; 0x11; 0xf2;        (* ADC (% r10) (% r14) *)
  0x4c; 0x89; 0xf0;        (* MOV (% rax) (% r14) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xba; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% edx) (Imm32 (word 4294967295)) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x48; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% rdx) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x49; 0x11; 0xcb;        (* ADC (% r11) (% rcx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0x48; 0xf7; 0xd1;        (* NOT (% rcx) *)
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
  0xf3; 0x0f; 0x7f; 0x06;  (* MOVDQU (Memop Word128 (%% (rsi,0))) (%_% xmm0) *)
  0xf3; 0x0f; 0x7f; 0x4e; 0x10;
                           (* MOVDQU (Memop Word128 (%% (rsi,16))) (%_% xmm1) *)
  0xf3; 0x0f; 0x7f; 0x56; 0x20;
                           (* MOVDQU (Memop Word128 (%% (rsi,32))) (%_% xmm2) *)
  0xf3; 0x0f; 0x7f; 0x5e; 0x30;
                           (* MOVDQU (Memop Word128 (%% (rsi,48))) (%_% xmm3) *)
  0xf3; 0x0f; 0x7f; 0x66; 0x40;
                           (* MOVDQU (Memop Word128 (%% (rsi,64))) (%_% xmm4) *)
  0xf3; 0x0f; 0x7f; 0x6e; 0x50;
                           (* MOVDQU (Memop Word128 (%% (rsi,80))) (%_% xmm5) *)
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
  0x66; 0x41; 0x0f; 0x6e; 0xf0;
                           (* MOVD (%_% xmm6) (% r8d) *)
  0x66; 0x0f; 0x70; 0xf6; 0x00;
                           (* PSHUFD (%_% xmm6) (%_% xmm6) (Imm8 (word 0)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967296)) *)
  0x66; 0x48; 0x0f; 0x6e; 0xf8;
                           (* MOVQ (%_% xmm7) (% rax) *)
  0x66; 0x0f; 0x70; 0xff; 0x44;
                           (* PSHUFD (%_% xmm7) (%_% xmm7) (Imm8 (word 68)) *)
  0x48; 0xb8; 0x02; 0x00; 0x00; 0x00; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 8589934594)) *)
  0x66; 0x4c; 0x0f; 0x6e; 0xc8;
                           (* MOVQ (%_% xmm9) (% rax) *)
  0x66; 0x45; 0x0f; 0x70; 0xc9; 0x4e;
                           (* PSHUFD (%_% xmm9) (%_% xmm9) (Imm8 (word 78)) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf9;
                           (* PADDD (%_% xmm7) (%_% xmm9) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 1)) *)
  0x66; 0x44; 0x0f; 0x6e; 0xe0;
                           (* MOVD (%_% xmm12) (% eax) *)
  0x66; 0x45; 0x0f; 0x70; 0xe4; 0x00;
                           (* PSHUFD (%_% xmm12) (%_% xmm12) (Imm8 (word 0)) *)
  0x66; 0x45; 0x0f; 0x6f; 0xc4;
                           (* MOVDQA (%_% xmm8) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xfe; 0xc0;
                           (* PADDD (%_% xmm8) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xc0;
                           (* PADDD (%_% xmm8) (%_% xmm8) *)
  0x66; 0x44; 0x0f; 0xfe; 0xe7;
                           (* PADDD (%_% xmm12) (%_% xmm7) *)
  0x66; 0x0f; 0xef; 0xc0;  (* PXOR (%_% xmm0) (%_% xmm0) *)
  0x66; 0x0f; 0xef; 0xc9;  (* PXOR (%_% xmm1) (%_% xmm1) *)
  0x66; 0x0f; 0xef; 0xd2;  (* PXOR (%_% xmm2) (%_% xmm2) *)
  0x66; 0x0f; 0xef; 0xdb;  (* PXOR (%_% xmm3) (%_% xmm3) *)
  0x66; 0x0f; 0xef; 0xe4;  (* PXOR (%_% xmm4) (%_% xmm4) *)
  0x66; 0x0f; 0xef; 0xed;  (* PXOR (%_% xmm5) (%_% xmm5) *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0x38; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 312)) *)
  0x48; 0x89; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rsi) *)
  0x48; 0x89; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% rdx) *)
  0x48; 0x89; 0xbc; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% rdi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0xf8; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11768)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x18;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,0))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x10;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,16))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x20;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,32))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x30;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,48))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x40;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,64))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x50;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,80))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x60;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,96))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x58; 0x70;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,112))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,128))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,144))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,160))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,176))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,192))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,208))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,224))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x00; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,240))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,256))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,272))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,288))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,304))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,320))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,336))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,352))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,368))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8d; 0x51; 0x30;  (* LEA (% rdx) (%% (rcx,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0xe3; 0x26; 0x00; 0x00;
                           (* CALL (Imm32 (word 9955)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,384))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,400))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,416))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,432))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,448))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,464))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,480))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x01; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,496))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,512))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,528))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,544))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,560))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,576))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,592))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,608))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,624))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,640))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,656))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,672))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,688))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,704))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,720))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,736))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x02; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,752))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8d; 0x11;        (* LEA (% rdx) (%% (rcx,0)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0xaf; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9391)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,768))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,784))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,800))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,816))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,832))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,848))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,864))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,880))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,896))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,912))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,928))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,944))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,960))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,976))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,992))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x03; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1008))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1024))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1040))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1056))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1072))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1088))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1104))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1120))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1136))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x81; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8833)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1152))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1168))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1184))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1200))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1216))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1232))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1248))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x04; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1264))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1280))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1296))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1312))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1328))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1344))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1360))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1376))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1392))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1408))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1424))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1440))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1456))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1472))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1488))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1504))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x05; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1520))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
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
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1536))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1552))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1568))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1584))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1600))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1616))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1632))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1648))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1664))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1680))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1696))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1712))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1728))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1744))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1760))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x06; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1776))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1792))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1808))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1824))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1840))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1856))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1872))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1888))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1904))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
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
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1920))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1936))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1952))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1968))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,1984))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2000))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2016))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x07; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2032))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2048))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2064))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2080))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2096))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2112))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2128))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2144))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2160))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2176))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2192))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2208))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2224))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2240))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2256))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2272))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x08; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2288))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0xe8; 0xff; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8191)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2304))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2320))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2336))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2352))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2368))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2384))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2400))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2416))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2432))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2448))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2464))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2480))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2496))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2512))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2528))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x09; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2544))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2560))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2576))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2592))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2608))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2624))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2640))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2656))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2672))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0xd6; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7638)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2688))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2704))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2720))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2736))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2752))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2768))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2784))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x0a; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2800))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2816))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2832))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2848))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2864))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2880))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2896))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2912))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2928))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2944))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2960))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2976))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,2992))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3008))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3024))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3040))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x0b; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3056))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8d; 0x16;        (* LEA (% rdx) (%% (rsi,0)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0xaa; 0x16; 0x00; 0x00;
                           (* CALL (Imm32 (word 5802)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3072))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3088))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3104))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3120))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3136))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3152))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3168))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3184))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3200))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3216))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3232))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3248))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3264))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3280))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3296))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x0c; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3312))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3328))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3344))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3360))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3376))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3392))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3408))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3424))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3440))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0x78; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5240)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3456))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3472))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3488))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3504))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3520))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3536))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3552))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x0d; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3568))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3584))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3600))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3616))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3632))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3648))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3664))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3680))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3696))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3712))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3728))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3744))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3760))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3776))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3792))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3808))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x0e; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3824))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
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
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xce;        (* SUB (% rsi) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x54; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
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
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3840))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3856))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3872))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3888))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3904))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3920))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3936))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3952))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3968))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,3984))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4000))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4016))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4032))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4048))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4064))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x0f; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4080))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4096))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4112))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4128))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4144))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4160))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4176))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4192))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4208))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x2b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0x54; 0x24; 0x68;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,104))) *)
  0x48; 0x1b; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x1b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x78;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,232))) *)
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
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4224))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4240))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4256))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4272))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4288))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4304))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4320))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x10; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4336))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4352))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4368))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4384))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4400))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4416))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4432))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4448))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4464))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4480))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4496))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4512))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4528))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4544))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4560))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4576))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x11; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4592))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8d; 0x56; 0x60;  (* LEA (% rdx) (%% (rsi,96)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0xe8; 0xda; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3290)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4608))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4624))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4640))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4656))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4672))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4688))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4704))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4720))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4736))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4752))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4768))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4784))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4800))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4816))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4832))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x12; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4848))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4864))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4880))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4896))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4912))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4928))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4944))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4960))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4976))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x2b; 0x44; 0x24; 0x60;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0x48; 0x1b; 0x54; 0x24; 0x68;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x70;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x18;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x78;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x20;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x28;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,136))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xce;        (* SUB (% rsi) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x54; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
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
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,4992))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5008))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5024))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5040))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5056))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5072))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5088))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x13; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5104))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5120))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5136))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5152))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5168))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5184))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5200))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5216))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5232))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5248))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5264))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5280))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5296))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5312))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5328))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5344))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x14; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5360))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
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
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5376))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5392))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5408))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5424))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5440))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5456))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5472))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5488))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5504))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5520))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5536))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5552))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5568))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5584))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5600))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x15; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5616))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5632))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5648))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5664))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5680))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5696))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5712))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5728))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5744))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8d; 0x56; 0x30;  (* LEA (% rdx) (%% (rsi,48)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0x4f; 0x05; 0x00; 0x00;
                           (* CALL (Imm32 (word 1359)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
  0x66; 0x44; 0x0f; 0x6f; 0xce;
                           (* MOVDQA (%_% xmm9) (%_% xmm6) *)
  0x66; 0x44; 0x0f; 0x66; 0xcf;
                           (* PCMPGTD (%_% xmm9) (%_% xmm7) *)
  0x66; 0x44; 0x0f; 0x6f; 0xd6;
                           (* MOVDQA (%_% xmm10) (%_% xmm6) *)
  0x66; 0x45; 0x0f; 0x66; 0xd4;
                           (* PCMPGTD (%_% xmm10) (%_% xmm12) *)
  0x66; 0x45; 0x0f; 0xef; 0xca;
                           (* PXOR (%_% xmm9) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xfe; 0xf8;
                           (* PADDD (%_% xmm7) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0xfe; 0xe0;
                           (* PADDD (%_% xmm12) (%_% xmm8) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x00;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 0)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5760))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5776))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5792))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5808))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5824))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5840))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0x55;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 85)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5856))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x16; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5872))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x00; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5888))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x10; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5904))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x20; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5920))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x30; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5936))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xaa;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 170)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x40; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5952))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x50; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5968))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x60; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,5984))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x70; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,6000))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x80; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,6016))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0x90; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,6032))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x66; 0x45; 0x0f; 0x70; 0xd1; 0xff;
                           (* PSHUFD (%_% xmm10) (%_% xmm9) (Imm8 (word 255)) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xa0; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,6048))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xc3;
                           (* PXOR (%_% xmm0) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xb0; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,6064))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xcb;
                           (* PXOR (%_% xmm1) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xc0; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,6080))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xd3;
                           (* PXOR (%_% xmm2) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xd0; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,6096))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xdb;
                           (* PXOR (%_% xmm3) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xe0; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,6112))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xe3;
                           (* PXOR (%_% xmm4) (%_% xmm11) *)
  0xf3; 0x44; 0x0f; 0x6f; 0x98; 0xf0; 0x17; 0x00; 0x00;
                           (* MOVDQU (%_% xmm11) (Memop Word128 (%% (rax,6128))) *)
  0x66; 0x45; 0x0f; 0xdb; 0xda;
                           (* PAND (%_% xmm11) (%_% xmm10) *)
  0x66; 0x41; 0x0f; 0xef; 0xeb;
                           (* PXOR (%_% xmm5) (%_% xmm11) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0x1a; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 794)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x2b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x48; 0x8b; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x1b; 0x94; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x1b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,184))) *)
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
  0x48; 0x8b; 0xbc; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,304))) *)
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
  0x4c; 0x8b; 0x04; 0x24;  (* MOV (% r8) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x48; 0x8b; 0x41; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rcx,8))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x08;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x0f; 0x44; 0xc8;  (* CMOVE (% r9) (% rax) *)
  0x48; 0x8b; 0x41; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rcx,16))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x10;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x0f; 0x44; 0xd0;  (* CMOVE (% r10) (% rax) *)
  0x48; 0x8b; 0x41; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rcx,24))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x18;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x0f; 0x44; 0xd8;  (* CMOVE (% r11) (% rax) *)
  0x48; 0x8b; 0x41; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rcx,32))) *)
  0x48; 0x8b; 0x5c; 0x24; 0x20;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x0f; 0x44; 0xd8;  (* CMOVE (% rbx) (% rax) *)
  0x48; 0x8b; 0x41; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rcx,40))) *)
  0x48; 0x8b; 0x6c; 0x24; 0x28;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x0f; 0x44; 0xe8;  (* CMOVE (% rbp) (% rax) *)
  0x48; 0x8b; 0x41; 0x30;  (* MOV (% rax) (Memop Quadword (%% (rcx,48))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x0f; 0x44; 0xe0;  (* CMOVE (% r12) (% rax) *)
  0x48; 0x8b; 0x41; 0x38;  (* MOV (% rax) (Memop Quadword (%% (rcx,56))) *)
  0x4c; 0x8b; 0xac; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x0f; 0x44; 0xe8;  (* CMOVE (% r13) (% rax) *)
  0x48; 0x8b; 0x41; 0x40;  (* MOV (% rax) (Memop Quadword (%% (rcx,64))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x0f; 0x44; 0xf0;  (* CMOVE (% r14) (% rax) *)
  0x48; 0x8b; 0x41; 0x48;  (* MOV (% rax) (Memop Quadword (%% (rcx,72))) *)
  0x4c; 0x8b; 0xbc; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% r15) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x0f; 0x44; 0xf8;  (* CMOVE (% r15) (% rax) *)
  0x48; 0x8b; 0x41; 0x50;  (* MOV (% rax) (Memop Quadword (%% (rcx,80))) *)
  0x48; 0x8b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x0f; 0x44; 0xd0;  (* CMOVE (% rdx) (% rax) *)
  0x48; 0x8b; 0x41; 0x58;  (* MOV (% rax) (Memop Quadword (%% (rcx,88))) *)
  0x48; 0x8b; 0x8c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,232))) *)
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
  0x4c; 0x8b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,240))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,248))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,256))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x8b; 0x9c; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x8b; 0xac; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0xb8; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% eax) (Imm32 (word 4294967295)) *)
  0x4c; 0x0f; 0x44; 0xc8;  (* CMOVE (% r9) (% rax) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm32 (word 1)) *)
  0x4c; 0x0f; 0x44; 0xd0;  (* CMOVE (% r10) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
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
  0x48; 0x81; 0xc4; 0x38; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 312)) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0x48; 0x8b; 0x74; 0x24; 0x10;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,16))) *)
  0xf3; 0x0f; 0x7f; 0x06;  (* MOVDQU (Memop Word128 (%% (rsi,0))) (%_% xmm0) *)
  0xf3; 0x0f; 0x7f; 0x4e; 0x10;
                           (* MOVDQU (Memop Word128 (%% (rsi,16))) (%_% xmm1) *)
  0xf3; 0x0f; 0x7f; 0x56; 0x20;
                           (* MOVDQU (Memop Word128 (%% (rsi,32))) (%_% xmm2) *)
  0xf3; 0x0f; 0x7f; 0x5e; 0x30;
                           (* MOVDQU (Memop Word128 (%% (rsi,48))) (%_% xmm3) *)
  0xf3; 0x0f; 0x7f; 0x66; 0x40;
                           (* MOVDQU (Memop Word128 (%% (rsi,64))) (%_% xmm4) *)
  0xf3; 0x0f; 0x7f; 0x6e; 0x50;
                           (* MOVDQU (Memop Word128 (%% (rsi,80))) (%_% xmm5) *)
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
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x8b; 0x19;        (* MOV (% rbx) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x49; 0x89; 0xd1;        (* MOV (% r9) (% rdx) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x45; 0x31; 0xd2;        (* XOR (% r10d) (% r10d) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x4c; 0x89; 0xc3;        (* MOV (% rbx) (% r8) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd0;        (* MOV (% r8) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x01; 0xc0;        (* ADD (% rax) (% r8) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc1;        (* SUB (% r9) (% rax) *)
  0x49; 0x19; 0xd2;        (* SBB (% r10) (% rdx) *)
  0x49; 0x19; 0xeb;        (* SBB (% r11) (% rbp) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xde;        (* ADD (% r14) (% rbx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x59; 0x08;  (* MOV (% rbx) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x4d; 0x19; 0xc0;        (* SBB (% r8) (% r8) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xc2;        (* SUB (% rdx) (% r8) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x4d; 0x19; 0xc0;        (* SBB (% r8) (% r8) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xc2;        (* SUB (% rdx) (% r8) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x4d; 0x19; 0xc0;        (* SBB (% r8) (% r8) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xc2;        (* SUB (% rdx) (% r8) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x4d; 0x19; 0xc0;        (* SBB (% r8) (% r8) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xc2;        (* SUB (% rdx) (% r8) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x4d; 0x19; 0xc0;        (* SBB (% r8) (% r8) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xc2;        (* SUB (% rdx) (% r8) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x4d; 0x19; 0xc0;        (* SBB (% r8) (% r8) *)
  0x49; 0xf7; 0xd8;        (* NEG (% r8) *)
  0x4c; 0x89; 0xcb;        (* MOV (% rbx) (% r9) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xcb;        (* ADD (% rbx) (% r9) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd1;        (* MOV (% r9) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x01; 0xc8;        (* ADD (% rax) (% r9) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc2;        (* SUB (% r10) (% rax) *)
  0x49; 0x19; 0xd3;        (* SBB (% r11) (% rdx) *)
  0x49; 0x19; 0xec;        (* SBB (% r12) (% rbp) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xdf;        (* ADD (% r15) (% rbx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x59; 0x10;  (* MOV (% rbx) (Memop Quadword (%% (rcx,16))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x4d; 0x19; 0xc9;        (* SBB (% r9) (% r9) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xca;        (* SUB (% rdx) (% r9) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x4d; 0x19; 0xc9;        (* SBB (% r9) (% r9) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xca;        (* SUB (% rdx) (% r9) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x4d; 0x19; 0xc9;        (* SBB (% r9) (% r9) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xca;        (* SUB (% rdx) (% r9) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x4d; 0x19; 0xc9;        (* SBB (% r9) (% r9) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xca;        (* SUB (% rdx) (% r9) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x4d; 0x19; 0xc9;        (* SBB (% r9) (% r9) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xca;        (* SUB (% rdx) (% r9) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x4d; 0x19; 0xc9;        (* SBB (% r9) (% r9) *)
  0x49; 0xf7; 0xd9;        (* NEG (% r9) *)
  0x4c; 0x89; 0xd3;        (* MOV (% rbx) (% r10) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xd3;        (* ADD (% rbx) (% r10) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd2;        (* MOV (% r10) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x01; 0xd0;        (* ADD (% rax) (% r10) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc3;        (* SUB (% r11) (% rax) *)
  0x49; 0x19; 0xd4;        (* SBB (% r12) (% rdx) *)
  0x49; 0x19; 0xed;        (* SBB (% r13) (% rbp) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdf; 0x00;  (* SBB (% r15) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xd8;        (* ADD (% r8) (% rbx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x59; 0x18;  (* MOV (% rbx) (Memop Quadword (%% (rcx,24))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x4d; 0x19; 0xd2;        (* SBB (% r10) (% r10) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x4d; 0x19; 0xd2;        (* SBB (% r10) (% r10) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x4d; 0x19; 0xd2;        (* SBB (% r10) (% r10) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x4d; 0x19; 0xd2;        (* SBB (% r10) (% r10) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x4d; 0x19; 0xd2;        (* SBB (% r10) (% r10) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xd2;        (* SUB (% rdx) (% r10) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4d; 0x19; 0xd2;        (* SBB (% r10) (% r10) *)
  0x49; 0xf7; 0xda;        (* NEG (% r10) *)
  0x4c; 0x89; 0xdb;        (* MOV (% rbx) (% r11) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xdb;        (* ADD (% rbx) (% r11) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd3;        (* MOV (% r11) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x01; 0xd8;        (* ADD (% rax) (% r11) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc4;        (* SUB (% r12) (% rax) *)
  0x49; 0x19; 0xd5;        (* SBB (% r13) (% rdx) *)
  0x49; 0x19; 0xee;        (* SBB (% r14) (% rbp) *)
  0x49; 0x83; 0xdf; 0x00;  (* SBB (% r15) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xd9;        (* ADD (% r9) (% rbx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x59; 0x20;  (* MOV (% rbx) (Memop Quadword (%% (rcx,32))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xda;        (* SUB (% rdx) (% r11) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xda;        (* SUB (% rdx) (% r11) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xda;        (* SUB (% rdx) (% r11) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xda;        (* SUB (% rdx) (% r11) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xda;        (* SUB (% rdx) (% r11) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x4d; 0x19; 0xdb;        (* SBB (% r11) (% r11) *)
  0x49; 0xf7; 0xdb;        (* NEG (% r11) *)
  0x4c; 0x89; 0xe3;        (* MOV (% rbx) (% r12) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xe3;        (* ADD (% rbx) (% r12) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x01; 0xe0;        (* ADD (% rax) (% r12) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc5;        (* SUB (% r13) (% rax) *)
  0x49; 0x19; 0xd6;        (* SBB (% r14) (% rdx) *)
  0x49; 0x19; 0xef;        (* SBB (% r15) (% rbp) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xda;        (* ADD (% r10) (% rbx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x59; 0x28;  (* MOV (% rbx) (Memop Quadword (%% (rcx,40))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x4d; 0x19; 0xe4;        (* SBB (% r12) (% r12) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xe2;        (* SUB (% rdx) (% r12) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x4d; 0x19; 0xe4;        (* SBB (% r12) (% r12) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xe2;        (* SUB (% rdx) (% r12) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0x4d; 0x19; 0xe4;        (* SBB (% r12) (% r12) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xe2;        (* SUB (% rdx) (% r12) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4d; 0x19; 0xe4;        (* SBB (% r12) (% r12) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xe2;        (* SUB (% rdx) (% r12) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x4d; 0x19; 0xe4;        (* SBB (% r12) (% r12) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x29; 0xe2;        (* SUB (% rdx) (% r12) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x4d; 0x19; 0xe4;        (* SBB (% r12) (% r12) *)
  0x49; 0xf7; 0xdc;        (* NEG (% r12) *)
  0x4c; 0x89; 0xeb;        (* MOV (% rbx) (% r13) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xeb;        (* ADD (% rbx) (% r13) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd5;        (* MOV (% r13) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x4c; 0x01; 0xe8;        (* ADD (% rax) (% r13) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc6;        (* SUB (% r14) (% rax) *)
  0x49; 0x19; 0xd7;        (* SBB (% r15) (% rdx) *)
  0x49; 0x19; 0xe8;        (* SBB (% r8) (% rbp) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x48; 0x83; 0xdb; 0x00;  (* SBB (% rbx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xdb;        (* ADD (% r11) (% rbx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x31; 0xd2;              (* XOR (% edx) (% edx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x4c; 0x01; 0xf0;        (* ADD (% rax) (% r14) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x4c; 0x11; 0xfb;        (* ADC (% rbx) (% r15) *)
  0xb9; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 1)) *)
  0x4c; 0x11; 0xc1;        (* ADC (% rcx) (% r8) *)
  0x4c; 0x11; 0xca;        (* ADC (% rdx) (% r9) *)
  0x4c; 0x11; 0xd5;        (* ADC (% rbp) (% r10) *)
  0x4d; 0x11; 0xdd;        (* ADC (% r13) (% r11) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x4c; 0x0f; 0x45; 0xf0;  (* CMOVNE (% r14) (% rax) *)
  0x4c; 0x0f; 0x45; 0xfb;  (* CMOVNE (% r15) (% rbx) *)
  0x4c; 0x0f; 0x45; 0xc1;  (* CMOVNE (% r8) (% rcx) *)
  0x4c; 0x0f; 0x45; 0xca;  (* CMOVNE (% r9) (% rdx) *)
  0x4c; 0x0f; 0x45; 0xd5;  (* CMOVNE (% r10) (% rbp) *)
  0x4d; 0x0f; 0x45; 0xdd;  (* CMOVNE (% r11) (% r13) *)
  0x4c; 0x89; 0x37;        (* MOV (Memop Quadword (%% (rdi,0))) (% r14) *)
  0x4c; 0x89; 0x7f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r15) *)
  0x4c; 0x89; 0x47; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r9) *)
  0x4c; 0x89; 0x57; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r11) *)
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
  0x48; 0x8b; 0x1e;        (* MOV (% rbx) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xc1;        (* MOV (% r9) (% rax) *)
  0x49; 0x89; 0xd2;        (* MOV (% r10) (% rdx) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xc3;        (* MOV (% r11) (% rax) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xc5;        (* MOV (% r13) (% rax) *)
  0x49; 0x89; 0xd6;        (* MOV (% r14) (% rdx) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x66; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,32))) *)
  0x49; 0x89; 0xc7;        (* MOV (% r15) (% rax) *)
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x8b; 0x5e; 0x10;  (* MOV (% rbx) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x48; 0x29; 0xea;        (* SUB (% rdx) (% rbp) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0x8b; 0x5e; 0x08;  (* MOV (% rbx) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x48; 0x29; 0xea;        (* SUB (% rdx) (% rbp) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x48; 0x29; 0xea;        (* SUB (% rdx) (% rbp) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x48; 0x29; 0xea;        (* SUB (% rdx) (% rbp) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x83; 0xd1; 0x00;  (* ADC (% rcx) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x5e; 0x20;  (* MOV (% rbx) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0x8b; 0x5e; 0x10;  (* MOV (% rbx) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x48; 0x29; 0xea;        (* SUB (% rdx) (% rbp) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x48; 0x29; 0xea;        (* SUB (% rdx) (% rbp) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x48; 0x29; 0xea;        (* SUB (% rdx) (% rbp) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x66; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x29; 0xea;        (* SUB (% rdx) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x66; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x4d; 0x01; 0xc9;        (* ADD (% r9) (% r9) *)
  0x4d; 0x11; 0xd2;        (* ADC (% r10) (% r10) *)
  0x4d; 0x11; 0xdb;        (* ADC (% r11) (% r11) *)
  0x4d; 0x11; 0xe4;        (* ADC (% r12) (% r12) *)
  0x4d; 0x11; 0xed;        (* ADC (% r13) (% r13) *)
  0x4d; 0x11; 0xf6;        (* ADC (% r14) (% r14) *)
  0x4d; 0x11; 0xff;        (* ADC (% r15) (% r15) *)
  0x48; 0x11; 0xc9;        (* ADC (% rcx) (% rcx) *)
  0x48; 0x11; 0xdb;        (* ADC (% rbx) (% rbx) *)
  0x48; 0x11; 0xed;        (* ADC (% rbp) (% rbp) *)
  0x45; 0x11; 0xc0;        (* ADC (% r8d) (% r8d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x89; 0x6f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% rbp) *)
  0x49; 0x01; 0xd1;        (* ADD (% r9) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0xf7; 0xdd;        (* NEG (% rbp) *)
  0x49; 0x11; 0xc2;        (* ADC (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0xf7; 0xdd;        (* NEG (% rbp) *)
  0x49; 0x11; 0xc4;        (* ADC (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0xf7; 0xdd;        (* NEG (% rbp) *)
  0x49; 0x11; 0xc6;        (* ADC (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0xf7; 0xdd;        (* NEG (% rbp) *)
  0x48; 0x11; 0xc1;        (* ADC (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x19; 0xed;        (* SBB (% rbp) (% rbp) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0xf7; 0xdd;        (* NEG (% rbp) *)
  0x48; 0x13; 0x47; 0x08;  (* ADC (% rax) (Memop Quadword (%% (rdi,8))) *)
  0x48; 0x13; 0x17;        (* ADC (% rdx) (Memop Quadword (%% (rdi,0))) *)
  0x48; 0x89; 0xc5;        (* MOV (% rbp) (% rax) *)
  0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
  0x48; 0x89; 0x1f;        (* MOV (Memop Quadword (%% (rdi,0))) (% rbx) *)
  0x4c; 0x89; 0xc3;        (* MOV (% rbx) (% r8) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xc3;        (* ADD (% rbx) (% r8) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd0;        (* MOV (% r8) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xc0;              (* ADC (% eax) (% eax) *)
  0x4d; 0x29; 0xc1;        (* SUB (% r9) (% r8) *)
  0x49; 0x19; 0xd2;        (* SBB (% r10) (% rdx) *)
  0x49; 0x19; 0xc3;        (* SBB (% r11) (% rax) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd8;        (* MOV (% r8) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xcb;        (* MOV (% rbx) (% r9) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xcb;        (* ADD (% rbx) (% r9) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd1;        (* MOV (% r9) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xc0;              (* ADC (% eax) (% eax) *)
  0x4d; 0x29; 0xca;        (* SUB (% r10) (% r9) *)
  0x49; 0x19; 0xd3;        (* SBB (% r11) (% rdx) *)
  0x49; 0x19; 0xc4;        (* SBB (% r12) (% rax) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd9;        (* MOV (% r9) (% rbx) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xd3;        (* MOV (% rbx) (% r10) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xd3;        (* ADD (% rbx) (% r10) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd2;        (* MOV (% r10) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xc0;              (* ADC (% eax) (% eax) *)
  0x4d; 0x29; 0xd3;        (* SUB (% r11) (% r10) *)
  0x49; 0x19; 0xd4;        (* SBB (% r12) (% rdx) *)
  0x49; 0x19; 0xc5;        (* SBB (% r13) (% rax) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x89; 0xda;        (* MOV (% r10) (% rbx) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xdb;        (* MOV (% rbx) (% r11) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xdb;        (* ADD (% rbx) (% r11) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd3;        (* MOV (% r11) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xc0;              (* ADC (% eax) (% eax) *)
  0x4d; 0x29; 0xdc;        (* SUB (% r12) (% r11) *)
  0x49; 0x19; 0xd5;        (* SBB (% r13) (% rdx) *)
  0x49; 0x19; 0xc0;        (* SBB (% r8) (% rax) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x89; 0xdb;        (* MOV (% r11) (% rbx) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xe3;        (* MOV (% rbx) (% r12) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xe3;        (* ADD (% rbx) (% r12) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xc0;              (* ADC (% eax) (% eax) *)
  0x4d; 0x29; 0xe5;        (* SUB (% r13) (% r12) *)
  0x49; 0x19; 0xd0;        (* SBB (% r8) (% rdx) *)
  0x49; 0x19; 0xc1;        (* SBB (% r9) (% rax) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x49; 0x89; 0xdc;        (* MOV (% r12) (% rbx) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xeb;        (* MOV (% rbx) (% r13) *)
  0x48; 0xc1; 0xe3; 0x20;  (* SHL (% rbx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xeb;        (* ADD (% rbx) (% r13) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x89; 0xd5;        (* MOV (% r13) (% rdx) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0xf7; 0xe3;        (* MUL2 (% rdx,% rax) (% rbx) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x11; 0xc0;              (* ADC (% eax) (% eax) *)
  0x4d; 0x29; 0xe8;        (* SUB (% r8) (% r13) *)
  0x49; 0x19; 0xd1;        (* SBB (% r9) (% rdx) *)
  0x49; 0x19; 0xc2;        (* SBB (% r10) (% rax) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x89; 0xdd;        (* MOV (% r13) (% rbx) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x1f;        (* MOV (% rbx) (Memop Quadword (%% (rdi,0))) *)
  0x4d; 0x01; 0xc6;        (* ADD (% r14) (% r8) *)
  0x4d; 0x11; 0xcf;        (* ADC (% r15) (% r9) *)
  0x4c; 0x11; 0xd1;        (* ADC (% rcx) (% r10) *)
  0x4c; 0x11; 0xdb;        (* ADC (% rbx) (% r11) *)
  0x4c; 0x11; 0xe5;        (* ADC (% rbp) (% r12) *)
  0x4c; 0x11; 0xee;        (* ADC (% rsi) (% r13) *)
  0x41; 0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r8d) (Imm32 (word 0)) *)
  0x4d; 0x11; 0xc0;        (* ADC (% r8) (% r8) *)
  0x4d; 0x31; 0xdb;        (* XOR (% r11) (% r11) *)
  0x4d; 0x31; 0xe4;        (* XOR (% r12) (% r12) *)
  0x4d; 0x31; 0xed;        (* XOR (% r13) (% r13) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0x4c; 0x01; 0xf0;        (* ADD (% rax) (% r14) *)
  0x41; 0xb9; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9d) (Imm32 (word 4294967295)) *)
  0x4d; 0x11; 0xf9;        (* ADC (% r9) (% r15) *)
  0x41; 0xba; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% r10d) (Imm32 (word 1)) *)
  0x49; 0x11; 0xca;        (* ADC (% r10) (% rcx) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0x49; 0x11; 0xec;        (* ADC (% r12) (% rbp) *)
  0x49; 0x11; 0xf5;        (* ADC (% r13) (% rsi) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x4c; 0x0f; 0x45; 0xf0;  (* CMOVNE (% r14) (% rax) *)
  0x4d; 0x0f; 0x45; 0xf9;  (* CMOVNE (% r15) (% r9) *)
  0x49; 0x0f; 0x45; 0xca;  (* CMOVNE (% rcx) (% r10) *)
  0x49; 0x0f; 0x45; 0xdb;  (* CMOVNE (% rbx) (% r11) *)
  0x49; 0x0f; 0x45; 0xec;  (* CMOVNE (% rbp) (% r12) *)
  0x49; 0x0f; 0x45; 0xf5;  (* CMOVNE (% rsi) (% r13) *)
  0x4c; 0x89; 0x37;        (* MOV (Memop Quadword (%% (rdi,0))) (% r14) *)
  0x4c; 0x89; 0x7f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r15) *)
  0x48; 0x89; 0x4f; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% rcx) *)
  0x48; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% rbx) *)
  0x48; 0x89; 0x6f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rbp) *)
  0x48; 0x89; 0x77; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rsi) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x5d;                    (* POP (% rbp) *)
  0x5b;                    (* POP (% rbx) *)
  0xc3                     (* RET *)
]];;

let p384_montjscalarmulbase_alt_mc,
    (p384_montjscalarmulbase_alt_table_data::_) =
  define_assert_relocs_from_elf "p384_montjscalarmulbase_alt_mc"
    "x86/p384/p384_montjscalarmulbase_alt.o"
    (fun b ADDR -> p384_montjscalarmulbase_alt_body
       [0xf3; 0x0f; 0x1e; 0xfa]  (* ENDBR64 *)
       b ADDR);;

let p384_montjscalarmulbase_alt_tmc =
  define_trimmed "p384_montjscalarmulbase_alt_tmc"
    p384_montjscalarmulbase_alt_mc;;

let P384_MONTJSCALARMULBASE_ALT_EXEC =
  X86_MK_EXEC_RULE p384_montjscalarmulbase_alt_tmc;;

(* ------------------------------------------------------------------------- *)
(* Verification of the precomputed table. Entries of 96 bytes (x then y,     *)
(* 6 little-endian words each): 32 entries of the top block m = 7, then      *)
(* 64 entries of each block m = 6, 5, ..., 0, then -G; entry idx of block    *)
(* m is the affine point hmb_entry m idx * G in Montgomery form (each        *)
(* coordinate times 2^384 mod p_384). Each entry is proved by a chain of     *)
(* chord additions of points with known integer multiples, starting from     *)
(* G, 2 * G and -G; the chord congruences are checked with quotient          *)
(* witnesses computed outside the logic, so no field inversion or curve      *)
(* arithmetic is done inside HOL apart from 2 * G.                           *)
(* ------------------------------------------------------------------------- *)

let ODD_P384 = prove
 (`ODD p_384`,
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let WEIERSTRASS_ADD_CHORD = prove
 (`!f a (b:A) x1 y1 x2 y2 l.
        field f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        l IN ring_carrier f /\ ~(x1 = x2) /\
        ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1
        ==> weierstrass_add (f,a,b) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(ring_sub f (ring_pow f l 2) (ring_add f x1 x2),
                 ring_sub f (ring_mul f l (ring_sub f x1
                   (ring_sub f (ring_pow f l 2) (ring_add f x1 x2)))) y1)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[weierstrass_add] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1):A = l`
   (fun th -> REWRITE_TAC[th]) THEN
  FIELD_TAC);;

let CONG_SCALE_LEMMA = INTEGER_RULE
 `!p i l a b c d:int.
    (l * (a - b) == c - d) (mod p)
    ==> (l * (i * a - i * b) == i * c - i * d) (mod p)`;;

let P384_MONTGOMERY_INVERSE = prove
 (`(&(inverse_mod p_384 (2 EXP 384)) * &2 pow 384 == &1:int) (mod &p_384)`,
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  REWRITE_TAC[COPRIME_LEXP; COPRIME_2; ODD_P384]);;

let CHORD_X_LEMMA = INTEGER_RULE
 `!p i r l a1 a2 a3:int.
    (i * r == &1) (mod p) /\ (a3 == r * l pow 2 - a1 - a2) (mod p)
    ==> (i * a3 == l pow 2 - (i * a1 + i * a2)) (mod p)`;;

let CHORD_Y_LEMMA = INTEGER_RULE
 `!p i r l a1 a2 a3 b1 b3:int.
    (i * r == &1) (mod p) /\ (a3 == r * l pow 2 - a1 - a2) (mod p) /\
    (b3 == l * (a1 - a3) - b1) (mod p)
    ==> (i * b3 == l * (i * a1 - (l pow 2 - (i * a1 + i * a2))) - i * b1)
        (mod p)`;;

(* The chord addition of two affine points with distinct x coordinates, in
   terms of their Montgomery coordinates, given a slope l with
   l * (x2 - x1) == y2 - y1 (mod p_384) (the slope of the points, as the
   factor 2^384 cancels); then x3 needs the factor 2^384 on l^2. *)

let REPRESENTS2_P384_CHORD = prove
 (`!P1 P2 x1 y1 x2 y2 x3 y3 (l:int).
        represents2_p384 P1 (x1,y1) /\ represents2_p384 P2 (x2,y2) /\
        x3 < p_384 /\ y3 < p_384 /\ ~(x1 = x2) /\
        (l * (&x2 - &x1) == &y2 - &y1) (mod &p_384) /\
        (&x3 == &2 pow 384 * l pow 2 - &x1 - &x2) (mod &p_384) /\
        (&y3 == l * (&x1 - &x3) - &y1) (mod &p_384)
        ==> represents2_p384 (group_mul p384_group P1 P2) (x3,y3)`,
  REWRITE_TAC[represents2_p384; paired] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(rand(concl th))))) THEN
  REWRITE_TAC[P384_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_384`; `ring_neg (integer_mod_ring p_384) (&3)`;
    `&b_384:int`;
    `montgomery_decode(384,p_384) x1`; `montgomery_decode(384,p_384) y1`;
    `montgomery_decode(384,p_384) x2`; `montgomery_decode(384,p_384) y2`;
    `l rem &p_384`] WEIERSTRASS_ADD_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
              IN_INTEGER_MOD_RING_CARRIER] THEN
  SIMP_TAC[MONTGOMERY_DECODE; ODD_P384] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM p_384] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `montgomery_encode(384,p_384)`) THEN
      ASM_SIMP_TAC[MONTGOMERY_ENCODE_DECODE; ODD_P384];
      REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode] THEN
      CONV_TAC INT_REM_DOWN_CONV THEN
      REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
      MATCH_MP_TAC CONG_SCALE_LEMMA THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CHORD_X_LEMMA; MATCH_MP_TAC CHORD_Y_LEMMA] THEN
  EXISTS_TAC `(&2:int) pow 384` THEN
  ASM_REWRITE_TAC[P384_MONTGOMERY_INVERSE] THEN
  EXISTS_TAC `&x3:int` THEN ASM_REWRITE_TAC[]);;

let REPRESENTS2_P384_ZPOW_CHORD = prove
 (`!m1 m2 x1 y1 x2 y2 x3 y3 (l:int).
        represents2_p384 (group_zpow p384_group G_384 m1) (x1,y1) /\
        represents2_p384 (group_zpow p384_group G_384 m2) (x2,y2) /\
        x3 < p_384 /\ y3 < p_384 /\ ~(x1 = x2) /\
        (l * (&x2 - &x1) == &y2 - &y1) (mod &p_384) /\
        (&x3 == &2 pow 384 * l pow 2 - &x1 - &x2) (mod &p_384) /\
        (&y3 == l * (&x1 - &x3) - &y1) (mod &p_384)
        ==> represents2_p384
             (group_zpow p384_group G_384 (m1 + m2)) (x3,y3)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GROUP_ZPOW_ADD; GENERATOR_IN_GROUP_CARRIER_384] THEN
  MATCH_MP_TAC REPRESENTS2_P384_CHORD THEN
  MAP_EVERY EXISTS_TAC [`x1:num`; `y1:num`; `x2:num`; `y2:num`; `l:int`] THEN
  ASM_REWRITE_TAC[]);;

(* Negation of an affine point in Montgomery form. *)

let REPRESENTS2_P384_NEG = prove
 (`!P x y. represents2_p384 P (x,y) /\ ~(y = 0)
           ==> represents2_p384 (group_inv p384_group P) (x,p_384 - y)`,
  REWRITE_TAC[represents2_p384; paired] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[P384_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

let REPRESENTS2_P384_ZPOW_NEG = prove
 (`!m x y. represents2_p384 (group_zpow p384_group G_384 m) (x,y) /\
           ~(y = 0)
           ==> represents2_p384 (group_zpow p384_group G_384 (--m))
                 (x,p_384 - y)`,
  SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_384;
           REPRESENTS2_P384_NEG]);;

let CONG_WITNESS = prove
 (`!a b n d:int. a - b = n * d ==> (a == b) (mod n)`,
  REWRITE_TAC[int_congruent] THEN MESON_TAC[]);;

(* Arithmetic outside the logic, used only to find the chord slopes and the *)
(* quotient witnesses; every result is checked by inference.               *)

let bm_p = dest_numeral(rand(concl p_384));;
let bm_r = power_num (num 2) (num 384);;
let bm_mod a = let r = mod_num a bm_p in if r </ num 0 then r +/ bm_p else r;;
let bm_inv a =
  let rec gcdex(m,n) =
    if n </ m then let (x,y) = gcdex(n,m) in (y,x)
    else if m =/ num 0 then (num 0,num 1) else
    let q = quo_num n m in
    let r = n -/ q */ m in
    let (x,y) = gcdex(r,m) in (y -/ q */ x,x) in
  let (x,_) = gcdex(bm_mod a,bm_p) in bm_mod x;;

let bm_mk_int n =
  if n </ num 0
  then mk_comb(`(--):int->int`,mk_comb(`(&):num->int`,mk_numeral(minus_num n)))
  else mk_comb(`(&):num->int`,mk_numeral n);;

let bm_p_tm = `&p_384:int`;;
let bm_isub = mk_binop `(-):int->int->int`
and bm_imul = mk_binop `( * ):int->int->int`;;

let BM_P384_RED = REWRITE_CONV[p_384] THENC INT_REDUCE_CONV;;

(* Prove (a == b) (mod &p_384) given the values va and vb of a and b. *)

let bm_cong a b va vb =
  let d = quo_num (va -/ vb) bm_p in
  if not (va -/ vb =/ d */ bm_p) then failwith "bm_cong: not congruent" else
  let tm = mk_eq(bm_isub a b,bm_imul bm_p_tm (bm_mk_int d)) in
  MATCH_MP CONG_WITNESS (EQT_ELIM(BM_P384_RED tm));;

let BM_NUM_P384_RED = REWRITE_CONV[p_384] THENC NUM_REDUCE_CONV;;

(* One chord step: from represents2_p384 facts for m1 * G and m2 * G
   (integer multiples) with numeral coordinates, derive the one for
   (m1 + m2) * G. *)

let bm_zchord th1 th2 =
  let pt1 = rand(concl th1) and pt2 = rand(concl th2) in
  let x1t,y1t = dest_pair pt1 and x2t,y2t = dest_pair pt2 in
  let x1 = dest_numeral x1t and y1 = dest_numeral y1t
  and x2 = dest_numeral x2t and y2 = dest_numeral y2t in
  let l = bm_mod ((y2 -/ y1) */ bm_inv (x2 -/ x1)) in
  let x3 = bm_mod (bm_r */ l */ l -/ x1 -/ x2) in
  let y3 = bm_mod (l */ (x1 -/ x3) -/ y1) in
  let x3t = mk_numeral x3 and y3t = mk_numeral y3 and lt = bm_mk_int l in
  let ix1 = mk_comb(`(&):num->int`,x1t) and iy1 = mk_comb(`(&):num->int`,y1t)
  and ix2 = mk_comb(`(&):num->int`,x2t) and iy2 = mk_comb(`(&):num->int`,y2t)
  and ix3 = mk_comb(`(&):num->int`,x3t) and iy3 = mk_comb(`(&):num->int`,y3t) in
  let c1 = bm_cong (bm_imul lt (bm_isub ix2 ix1)) (bm_isub iy2 iy1)
                   (l */ (x2 -/ x1)) (y2 -/ y1)
  and c2 = bm_cong ix3
             (bm_isub (bm_isub (bm_imul `(&2:int) pow 384`
                (mk_binop `(pow):int->num->int` lt `2`)) ix1) ix2)
             x3 (bm_r */ l */ l -/ x1 -/ x2)
  and c3 = bm_cong iy3 (bm_isub (bm_imul lt (bm_isub ix1 ix3)) iy1)
             y3 (l */ (x1 -/ x3) -/ y1) in
  let lt_p t = mk_binop `(<):num->num->bool` t `p_384` in
  let b3x = EQT_ELIM(BM_NUM_P384_RED (lt_p x3t))
  and b3y = EQT_ELIM(BM_NUM_P384_RED (lt_p y3t))
  and ne = EQT_ELIM(NUM_REDUCE_CONV (mk_neg(mk_eq(x1t,x2t)))) in
  let th = MATCH_MP REPRESENTS2_P384_ZPOW_CHORD
    (end_itlist CONJ [th1;th2;b3x;b3y;ne;c1;c2;c3]) in
  CONV_RULE (LAND_CONV(RAND_CONV INT_REDUCE_CONV)) th;;

(* Negation: from the fact for m * G derive the one for (-m) * G. *)

let bm_zneg th =
  let yt = snd(dest_pair(rand(concl th))) in
  let ne = EQT_ELIM(NUM_REDUCE_CONV (mk_neg(mk_eq(yt,`0`)))) in
  let th1 = MATCH_MP REPRESENTS2_P384_ZPOW_NEG (CONJ th ne) in
  CONV_RULE (LAND_CONV(RAND_CONV INT_REDUCE_CONV) THENC
             RAND_CONV(RAND_CONV BM_NUM_P384_RED)) th1;;

(* The starting points G and 2 * G (the latter by explicit group arithmetic),
   as integer multiples, and -G. *)

let bm_mk_represents2 n thg =
  let pt = rand(rand(concl thg)) in
  let gx = dest_numeral(rand(fst(dest_pair pt)))
  and gy = dest_numeral(rand(snd(dest_pair pt))) in
  let xg = bm_mod (bm_r */ gx) and yg = bm_mod (bm_r */ gy) in
  let tm = vsubst [mk_numeral xg,`xg:num`; mk_numeral yg,`yg:num`;
                   mk_small_numeral n,`n:num`]
    `represents2_p384 (group_pow p384_group G_384 n) (xg,yg)` in
  prove(tm,
    REWRITE_TAC[thg] THEN
    REWRITE_TAC[represents2_p384; paired; montgomery_decode; p_384] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    CONV_TAC INT_REDUCE_CONV);;

let REPRESENTS2_P384_ZG1 =
  REWRITE_RULE[GSYM GROUP_NPOW]
   (bm_mk_represents2 1
     ((REWRITE_CONV[G_384] THENC ECGROUP_POW_CONV)
      `group_pow p384_group G_384 1`));;

let REPRESENTS2_P384_ZG2 =
  REWRITE_RULE[GSYM GROUP_NPOW]
   (bm_mk_represents2 2
     ((REWRITE_CONV[G_384] THENC ECGROUP_POW_CONV)
      `group_pow p384_group G_384 2`));;

let REPRESENTS2_P384_ZGNEG = bm_zneg REPRESENTS2_P384_ZG1;;

(* 2^j * G for j = 0..379 by the ladder (P_j, Q_j) = (2^j, 2^j + 1) * G:
   Q_(j+1) = P_j + Q_j and P_(j+1) = Q_(j+1) + (-G), all chords. *)

let bm_pow2 =
  let arr = Array.make 380 TRUTH in
  arr.(0) <- REPRESENTS2_P384_ZG1;
  arr.(1) <- REPRESENTS2_P384_ZG2;
  let q = ref (bm_zchord REPRESENTS2_P384_ZG1 REPRESENTS2_P384_ZG2) in
  for j = 1 to 378 do
    let q' = bm_zchord arr.(j) !q in
    arr.(j+1) <- bm_zchord q' REPRESENTS2_P384_ZGNEG;
    q := q'
  done;
  arr;;

(* The entries of block m: entry 0 is 2^(49m) * (2^(7(T-1)) - sum_{t<T-1}
   2^(7t)) * G, and entry idx = entry (idx - 2^h) + 2^(49m+7h+1) * G for the
   highest set bit h of idx. *)

let bm_comb_block m =
  let tt = if m = 7 then 6 else 7 in
  let base = ref bm_pow2.(49*m + 7*(tt-1)) in
  for t = 0 to tt - 2 do
    base := bm_zchord !base (bm_zneg bm_pow2.(49*m + 7*t))
  done;
  let n = 1 lsl (tt - 1) in
  let arr = Array.make n TRUTH in
  arr.(0) <- !base;
  for idx = 1 to n - 1 do
    let rec hb k = if idx lsr (k + 1) = 0 then k else hb (k + 1) in
    let h = hb 0 in
    arr.(idx) <- bm_zchord arr.(idx - (1 lsl h)) bm_pow2.(49*m + 7*h + 1)
  done;
  Array.to_list arr;;

let bm_comb_rows = map bm_comb_block (0--7);;

(* hmb_entry m idx as an integer numeral, for numerals m and idx. *)

let BM_ENTRY_CONV =
  REWRITE_CONV[hmb_entry; hmb_teeth] THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV[] THENC NUM_REDUCE_CONV THENC
  DEPTH_CONV EXPAND_ISUM_CONV THENC DEPTH_CONV BETA_CONV THENC
  NUM_REDUCE_CONV THENC INT_REDUCE_CONV;;

(* Sanity check: each chain result has the multiple hmb_entry m idx. *)

let () =
  List.iteri (fun m row ->
    List.iteri (fun idx th ->
      let e = rand(rand(rator(concl th))) in
      let v = rhs(concl(BM_ENTRY_CONV
                (list_mk_comb(`hmb_entry`,[mk_small_numeral m; mk_small_numeral idx])))) in
      if not (e = v) then failwith (Printf.sprintf "bm_comb_rows: %d %d" m idx))
     row) bm_comb_rows;;

(* ------------------------------------------------------------------------- *)
(* The table in memory.                                                      *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p384_montjscalarmulbase_alt_table_data <=>
   read (memory :> bytes(tab,46176)) s =
   num_of_bytelist p384_montjscalarmulbase_alt_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num`
              p384_montjscalarmulbase_alt_table_data)]);;

(* Rewriting with the read facts by REWRITE_TAC is quadratic here, so the
   reads are resolved by a hash table keyed on the read term. *)

let bm_read_tbl : (string, thm) Hashtbl.t = Hashtbl.create 10000;;

let bm_is_read64 tm =
  match tm with
    Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                   Comb(Const("bytes64",_),_))),_) -> true
  | _ -> false;;

let BM_READ_CONV tm =
  if bm_is_read64 tm then
    try Hashtbl.find bm_read_tbl (string_of_term tm)
    with Not_found -> failwith "BM_READ_CONV: not found"
  else failwith "BM_READ_CONV";;

let BM_FILL_READ_TABLE_TAC (asl,w) =
  Hashtbl.clear bm_read_tbl;
  List.iter
   (fun c -> Hashtbl.replace bm_read_tbl (string_of_term(lhs(concl c))) c)
   (CONJUNCTS(snd(hd asl)));
  ALL_TAC (asl,w);;

let bm_table_thms =
  SIMP_RULE[GROUP_ZPOW_POW; GROUP_POW_1; GENERATOR_IN_GROUP_CARRIER_384]
   REPRESENTS2_P384_ZGNEG ::
  List.concat bm_comb_rows;;

let P384_MONTJSCALARMULBASE_ALT_TABLE_LEMMA = prove
 (`read (memory :> bytes(wpc,46176)) s =
   num_of_bytelist p384_montjscalarmulbase_alt_table_data
   ==> (!idx. idx < 32
              ==> represents2_p384
                   (group_zpow p384_group G_384 (hmb_entry 7 idx))
                   (bignum_from_memory (word_add wpc (word(96 * idx)),6) s,
                    bignum_from_memory
                     (word_add wpc (word(96 * idx + 48)),6) s) /\
                  ~(bignum_from_memory
                     (word_add wpc (word(96 * idx + 48)),6) s = 0)) /\
       (!m. m < 7
            ==> !idx. idx < 64
                ==> represents2_p384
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
       represents2_p384 (group_inv p384_group G_384)
        (bignum_from_memory (word_add wpc (word 46080),6) s,
         bignum_from_memory (word_add wpc (word 46128),6) s)`,
  REWRITE_TAC[GSYM P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              p384_montjscalarmulbase_alt_table_data] THEN
  SUBST1_TAC(WORD_RULE `wpc:int64 = word(val wpc + 0)`) THEN
  SPEC_TAC(`val(wpc:int64)`,`pc:num`) THEN GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  BM_FILL_READ_TABLE_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV BM_READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV BM_ENTRY_CONV) THEN
  REWRITE_TAC bm_table_thms THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The comb digits as computed by the main code. Each digit reads two      *)
(* two words a, b of the scalar word w and gathers T teeth at stride 7 from *)
(* the 64-bit chunk c = word_subword (word_join b a) (r,64); the result is  *)
(* r9 = negation flag and r8 = index + 1. The value terms of r8 and r9 in c *)
(* are taken from a simulation of one occurrence of the code (T = 7 at      *)
(* pc + 0x2af, T = 6 at pc + 0x21a); every occurrence gives the same terms  *)
(* in its own chunk.                                                         *)
(* ------------------------------------------------------------------------- *)

let bm_dwin = new_definition
 `bm_dwin x nt = nsum (0..nt-1) (\t. ((x DIV 2 EXP (7 * t)) MOD 2) * 2 EXP t)`;;

let bm_dneg = new_definition
 `bm_dneg v nt = if v < 2 EXP (nt - 1) then 1 else 0`;;

let bm_didx = new_definition
 `bm_didx v nt =
    if v < 2 EXP (nt - 1) then 2 EXP (nt - 1) - 1 - v else v - 2 EXP (nt - 1)`;;

let BM_VAL_BIT = prove
 (`!c:int64 k. (val c DIV 2 EXP k) MOD 2 = bitval(bit k c)`,
  REWRITE_TAC[BIT_VAL; bitval] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[ODD_MOD; GSYM NOT_EVEN; EVEN_MOD] THEN
  MP_TAC(SPECL [`val(c:int64) DIV 2 EXP k`; `2`] MOD_LT) THEN
  SIMP_TAC[MOD_2_CASES] THEN ARITH_TAC);;

let BM_DIGIT_TAC teeth =
  REWRITE_TAC[bm_dwin; bm_dneg; bm_didx; BM_VAL_BIT] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV EXPAND_NSUM_CONV THENC
           DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_USHR;
              DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun k ->
    BOOL_CASES_TAC (subst [mk_small_numeral k,`k:num`] `bit k (c:int64)`))
   (map (fun t -> 7 * t) (0--(teeth-1))) THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV);;

(* The r8 / r9 terms of one digit occurrence, as functions of the chunk.    *)

let bm_digit_terms off len qoff r =
  let tm = subst [mk_small_numeral off,`off:num`;
                  mk_small_numeral (off + len),`offe:num`;
                  mk_small_numeral qoff,`qoff:num`;
                  mk_small_numeral (qoff + 8),`qoff8:num`]
   `!pc tables sp a b.
     ensures x86
      (\s. bytes_loaded s (word pc) (p384_montjscalarmulbase_alt_tmc pc tables) /\
           read RIP s = word(pc + off) /\
           read RSP s = sp /\
           read (memory :> bytes64 (word_add sp (word qoff))) s = a /\
           read (memory :> bytes64 (word_add sp (word qoff8))) s = b)
      (\s. read RIP s = word(pc + offe))
      (MAYCHANGE [RIP; RAX; RCX; RDX; R8; R9] ,, MAYCHANGE SOME_FLAGS)` in
  let n = if len = 0x7d then 38 else 43 in
  let _,gls,_ = (REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
                 ENSURES_INIT_TAC "s0" THEN
                 X86_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_EXEC (1--n)) ([],tm) in
  let asl = map (concl o snd) (fst(hd gls)) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let get r = rand(find (fun t -> is_eq t &&
                                  lhand t = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,[r;sv]))
                        asl) in
  let ctm = subst [mk_small_numeral r,`r:num`]
    `word_subword (word_join (b:int64) (a:int64):int128) (r,64):int64` in
  subst [`c:int64`,ctm] (get `R8`), subst [`c:int64`,ctm] (get `R9`);;

let bm_r8_7,bm_r9_7 = bm_digit_terms 0x2af 0x90 416 44;;
let bm_r8_6,bm_r9_6 = bm_digit_terms 0x21a 0x7d 424 29;;

let BM_DIGIT7 = prove
 (mk_conj(mk_eq(mk_comb(`val:int64->num`,bm_r8_7),
                `bm_didx (bm_dwin (val(c:int64)) 7) 7 + 1`),
          mk_eq(mk_comb(`val:int64->num`,bm_r9_7),
                `bm_dneg (bm_dwin (val(c:int64)) 7) 7`)),
  BM_DIGIT_TAC 7);;

let BM_DIGIT6 = prove
 (mk_conj(mk_eq(mk_comb(`val:int64->num`,bm_r8_6),
                `bm_didx (bm_dwin (val(c:int64)) 6) 6 + 1`),
          mk_eq(mk_comb(`val:int64->num`,bm_r9_6),
                `bm_dneg (bm_dwin (val(c:int64)) 6) 6`)),
  BM_DIGIT_TAC 6);;

(* ------------------------------------------------------------------------- *)
(* From the digit chunks to the comb mathematics: with w = 2^(6-i) * u as  *)
(* the 7 words of the scalar word, the chunk of block m gives hmb_window u  *)
(* m i, hence hmb_idx and hmb_neg, and the digit decodes as the signed      *)
(* table multiplier (the shared file has the generic HMB_DIGIT_DECODE).     *)
(* ------------------------------------------------------------------------- *)

let BM_MOD2_TRUNC = prove
 (`!x k n. k < n ==> ((x MOD 2 EXP n) DIV 2 EXP k) MOD 2 = (x DIV 2 EXP k) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DIV_MOD] THEN
  SUBGOAL_THEN `2 EXP k * 2 = 2 EXP (k + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN n (k + 1) = k + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let BM_VAL_BIT_GEN = prove
 (`!(x:N word) k. (val x DIV 2 EXP k) MOD 2 = bitval(bit k x)`,
  REWRITE_TAC[BIT_VAL; bitval] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[ODD_MOD; GSYM NOT_EVEN; EVEN_MOD] THEN
  MP_TAC(SPECL [`val(x:N word) DIV 2 EXP k`; `2`] MOD_LT) THEN
  SIMP_TAC[MOD_2_CASES] THEN ARITH_TAC);;

let BM_VAL_JOIN_64 = prove
 (`!(a:int64) (b:int64).
     val(word_join b a:int128) = val a + 2 EXP 64 * val b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC(RAND_CONV(ONCE_REWRITE_CONV[ADD_SYM])) THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let BM_JOIN_BIT = prove
 (`!(a:int64) (b:int64) k. k < 128
     ==> ((val a + 2 EXP 64 * val b) DIV 2 EXP k) MOD 2 =
         bitval(if k < 64 then bit k a else bit (k - 64) b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM BM_VAL_JOIN_64; BM_VAL_BIT_GEN] THEN
  ASM_REWRITE_TAC[BIT_WORD_JOIN; DIMINDEX_64; DIMINDEX_128]);;

let BM_CHUNK_BIT = prove
 (`!W q r t (a:int64) (b:int64).
     (W DIV 2 EXP (64 * q)) MOD 2 EXP 128 = val a + 2 EXP 64 * val b /\
     r < 64 /\ t < 64 /\ r + t < 128
     ==> (val(word_subword (word_join b a:int128) (r,64):int64) DIV 2 EXP t) MOD 2 =
         (W DIV 2 EXP (64 * q + r + t)) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BM_VAL_BIT_GEN] THEN
  REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `b:int64`; `r + t:num`] BM_JOIN_BIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MP_TAC(SPECL [`W DIV 2 EXP (64 * q)`; `r + t:num`; `128`] BM_MOD2_TRUNC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; ADD_ASSOC]);;

let BM_DIV_SHIFT = prove
 (`!u a k. (2 EXP a * u) DIV 2 EXP (a + k) = u DIV 2 EXP k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ]);;

let BM_DWIN_HMB = prove
 (`!W u i m (a:int64) (b:int64) q r.
     i <= 6 /\ W = 2 EXP (6 - i) * u /\
     (W DIV 2 EXP (64 * q)) MOD 2 EXP 128 = val a + 2 EXP 64 * val b /\
     64 * q + r = 6 + 49 * m /\ r < 64 /\
     r + 7 * (hmb_teeth m - 1) < 128 /\ 7 * (hmb_teeth m - 1) < 64
     ==> bm_dwin (val(word_subword (word_join b a:int128) (r,64):int64))
                 (hmb_teeth m) = hmb_window u m i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bm_dwin; hmb_window] THEN
  MATCH_MP_TAC NSUM_EQ_NUMSEG THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`W:num`; `q:num`; `r:num`; `7 * t`; `a:int64`; `b:int64`]
    BM_CHUNK_BIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `64 * q + r + 7 * t = (6 - i) + (49 * m + 7 * t + i)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[BM_DIV_SHIFT]]);;

let BM_DIGIT_HMB = prove
 (`!u m i. bm_didx (hmb_window u m i) (hmb_teeth m) = hmb_idx u m i /\
           bm_dneg (hmb_window u m i) (hmb_teeth m) =
           (if hmb_neg u m i then 1 else 0)`,
  REWRITE_TAC[bm_didx; bm_dneg; hmb_idx; hmb_neg] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local routines (point operations with the table scan, field           *)
(* multiplication and squaring) as a relocation-free code blob: the          *)
(* object bytes from 0xb8f to the end of the code. Offsets in the blob:      *)
(* p384_montjdouble 0, p384_montjmixadd 0x1a5f, bignum_montmul_p384_alt      *)
(* 0x4422 and bignum_montsqr_p384_alt 0x4913.                                *)
(* ------------------------------------------------------------------------- *)

let p384_montjscalarmulbase_alt_routines_mc =
  let text,_,_ = load_elf_x86 (load_file "x86/p384/p384_montjscalarmulbase_alt.o") in
  define_word_list "p384_montjscalarmulbase_alt_routines_mc"
   (term_of_bytes (Bytes.sub text 0xb8f (0x58b2 - 0xb8f)));;

let P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC =
  X86_MK_EXEC_RULE p384_montjscalarmulbase_alt_routines_mc;;

(* In the routines the stack pointer is word_add stackpointer (word 56),
   and ACCUMULATE_ARITH_TAC would take that sum for the result of a step that
   computes nothing (it picks the first arithmetic register fact), so the
   accumulating steps here exclude RSP. *)

let CB_ACCSTEP_TAC th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let CB_ACCSTEPS_TAC th anums snums =
  MAP_EVERY (fun n -> CB_ACCSTEP_TAC th (mem n anums) ("s"^string_of_int n))
            snums;;


(* The same for X86_GEN_ACCSTEPS_TAC (with a preprocessing tactic before
   each accumulation), used by some of the _alt macro proofs. *)

let CB_GEN_ACCSTEP_TAC acc_preproc th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then
     acc_preproc THEN TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let CB_GEN_ACCSTEPS_TAC acc_preproc th anums snums =
  MAP_EVERY (fun n ->
    let sn = "s"^string_of_int n in
    CB_GEN_ACCSTEP_TAC (acc_preproc sn) th (mem n anums) sn) snums;;

(* ------------------------------------------------------------------------- *)
(* Inline field-operation macro tactics on the routines blob (from           *)
(* p384_montjdouble_alt.ml and p384_montjmixadd_alt.ml, whose macro code     *)
(* and tactic texts equal those of p384_jdouble_alt.ml and                   *)
(* p384_jmixadd_alt.ml: the tactics of p384_jscalarmulbase_alt on the        *)
(* new blob, with the montj stack layouts), and the call tactics for the     *)
(* local bignum_montmul_p384_alt / bignum_montsqr_p384_alt copies            *)
(* (frame-sharpened, no ZMMs).                                               *)
(* ------------------------------------------------------------------------- *)

let mbld_lvs =
 ["x_1",[`RSI`; `0`];
  "y_1",[`RSI`; `48`];
  "z_1",[`RSI`; `96`];
  "x_3",[`RDI`; `0`];
  "y_3",[`RDI`; `48`];
  "z_3",[`RDI`; `96`];
  "z2",[`RSP`; `0`];
  "y2",[`RSP`; `48`];
  "x2p",[`RSP`; `96`];
  "xy2",[`RSP`; `144`];
  "y4",[`RSP`; `192`];
  "t2",[`RSP`; `192`];
  "dx2",[`RSP`; `240`];
  "t1",[`RSP`; `240`];
  "d",[`RSP`; `288`];
  "x4p",[`RSP`; `288`]];;

let MBLD_SUB_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_alt_routines_mc 32 mbld_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x4d23) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read RIP s = pcout /\
                  (m < p_384 /\ n < p_384
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s) = (&m - &n) rem &p_384))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9; R10; R11] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC [18;20;25;27;29;31] (13--32) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s32" THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN

  EXISTS_TAC `--(&(bitval(m < n))):int` THEN REWRITE_TAC[INT_ABS_NUM] THEN
  REWRITE_TAC[INT_ARITH `m - n:int = --b * p + z <=> z = b * p + m - n`] THEN
  REWRITE_TAC[int_eq; int_le; int_lt] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_sub_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(REAL_ARITH
  `!t:real. p < t /\
            (&0 <= a /\ a < p) /\
            (&0 <= z /\ z < t) /\
            ((&0 <= z /\ z < t) /\ (&0 <= a /\ a < t) ==> z = a)
            ==> z = a /\ &0 <= z /\ z < p`) THEN
  EXISTS_TAC `(&2:real) pow 384` THEN

  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_384`; `n < p_384`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    ASM_CASES_TAC `&m:real < &n` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[p_384] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN

  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[WORD_BITVAL_EQ_0; WORD_NEG_EQ_0] THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let MBLD_WEAKADD_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_alt_routines_mc 31 mbld_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x4d23) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read RIP s = pcout /\
                  (m + n < 2 EXP 384 + p_384
                   ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s < 2 EXP 384 /\
                       (&(read(memory :> bytes(word_add (read p3 t) (word n3),
                               8 * 6)) s):int == &m + &n) (mod &p_384)))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9; R10; R11; RBP] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN
  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--12) (1--12) THEN
  SUBGOAL_THEN `carry_s12 <=> 2 EXP 384 <= m + n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC [20;22;24;26;28;30] (13--31) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `!x. (x < 2 EXP 384 /\ P x) /\ y = x ==> y < 2 EXP 384 /\ P y`) THEN
  EXISTS_TAC `if m + n < 2 EXP 384 then m + n else (m + n) - p_384` THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `m + n < 2 EXP 384 + p_384` THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; INT_CONG_REFL] THEN
    MATCH_MP_TAC(INTEGER_RULE `y - p:int = x ==> (x == y) (mod p)`) THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN MATCH_MP_TAC INT_OF_NUM_SUB THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_LT]) THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SYM(NUM_REDUCE_CONV `2 EXP 384`)]) THEN
  ABBREV_TAC `b <=> 2 EXP 384 <= m + n` THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[GSYM NOT_LE] THEN DISCARD_STATE_TAC "s27" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; COND_SWAP] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    UNDISCH_TAC `m + n < 2 EXP 384 + p_384` THEN
    EXPAND_TAC "b" THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  SUBGOAL_THEN
   `&(if b then (m + n) - p_384 else m + n):real =
    if b then (&m + &n) - &p_384 else &m + &n`
  SUBST1_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN
    UNDISCH_TAC `b:bool` THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC);;

let MBLD_ADD_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_alt_routines_mc 40 mbld_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x4d23) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < p_384 /\ n < p_384
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 6)) s = (m + n) MOD p_384))
            (MAYCHANGE [RIP; RAX; RBX; RBP; RCX; RDX; R8; R9; R10; R11] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--23) (1--23) THEN
  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC [29;31;33;35;37;39] (24--40) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN

  SUBGOAL_THEN
   `sum_s23:int64 = word_neg(word(bitval(m + n < p_384))) /\
    (carry_s23 <=> ~(m + n < p_384))`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ONCE_REWRITE_TAC[TAUT `(p <=> ~q) <=> (~p <=> q)`] THEN
    MATCH_MP_TAC FLAG_AND_MASK_FROM_CARRY_LT THEN
    EXISTS_TAC `384` THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    GEN_REWRITE_TAC I [CONJ_ASSOC] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m < p_384`; `n < p_384`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
      REWRITE_TAC[p_384; REAL_BITVAL_NOT; GSYM REAL_OF_NUM_CLAUSES] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_BITVAL; REAL_BITVAL_NOT]) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[]];
    ALL_TAC] THEN

  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s40" THEN
  ASM_SIMP_TAC[MOD_CASES; ARITH_RULE `m < p /\ n < p ==> m + n < 2 * p`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD] THEN
  ONCE_REWRITE_TAC[COND_RAND] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM NOT_LT] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_384`; `n < p_384`] THEN
    REWRITE_TAC[p_384; GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN

  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[WORD_BITVAL_EQ_0; WORD_NEG_EQ_0] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_BITVAL; BITVAL_CLAUSES; REAL_BITVAL_NOT] THEN
  CONV_TAC WORD_REDUCE_CONV THENL
   [ALL_TAC;
    REWRITE_TAC[REAL_ARITH
     `&2 pow 64 * (&1 - &0) + &0:real = b + &18446744073709551615 + c <=>
      c = &1 - b`] THEN
    ASM_CASES_TAC `&(bitval carry_s22):real = &1 - &(bitval carry_s12)` THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[p_384] THEN
  DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE' o CONJUNCTS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let MBLD_CMSUBC9_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_alt_routines_mc 111 mbld_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x4d23) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
         (\s. read RIP s = pcout /\
              (n <= p_384
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                     8 * 6)) s) = (&12 * &m - &9 * &n) rem &p_384))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9;
                        R10; R11; R12; R13; R14] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  ASM_CASES_TAC `n <= p_384` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--111)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  SUBGOAL_THEN
   `(&12 * &m - &9 * &n) rem &p_384 =
    (&12 * &m + &9 * (&p_384 - &n)) rem &p_384`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** Initial negation of n ***)

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--12) (1--12) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
           [sum_s2; sum_s4; sum_s6; sum_s8; sum_s10; sum_s12]` THEN
  SUBGOAL_THEN `p_384 - n = n'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_384` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES]] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; p_384]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Instantiate the quotient approximation lemma ***)

  MP_TAC(SPEC `12 * m + 9 * n'` p384shortishredlemma) THEN ANTS_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN REWRITE_TAC[p_384] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE
   `x DIV 2 EXP 384 + 1 = (2 EXP 384 + x) DIV 2 EXP 384`]) THEN

  (*** Main sum of products computation +1 ***)

  CB_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]))
    P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (13--77) (13--77) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s46; sum_s52; sum_s58; sum_s64; sum_s70; sum_s76; sum_s77]` THEN
  SUBGOAL_THEN `2 EXP 384 + 12 * m + 9 * n'= ca` MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n'"; "ca"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN
       SUBST_ALL_TAC th THEN ASSUME_TAC th THEN DISCH_TAC) THEN
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s77` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s77:int64` o concl))) THEN
  SUBGOAL_THEN `ca DIV 2 EXP 384 = val(q:int64)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC
    [79;80;81;82; 87;88;89;90;91;92; 100;102;104;106;108;110]
    (78--111) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_NEG_NEG; VAL_WORD_BITVAL]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`val(q:int64)`; `384`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN `12 * m + 9 * n' < val(q:int64) * p_384 <=> ~carry_s92`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `a < b <=> 2 EXP 384 + a < b + 2 EXP 384`] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
    EXISTS_TAC `384` THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ONCE_REWRITE_TAC[REAL_ARITH
     `&(12 * m + 9 * n'):real =
      (&2 pow 384 + &(12 * m + 9 * n')) - &2 pow 384`] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `carry_s92:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;

let MBLD_CMSUB41_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_alt_routines_mc 56 mbld_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x4d23) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
         (\s. read RIP s = pcout /\
              (n <= p_384
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                          8 * 6)) s) = (&4 * &m - &n) rem &p_384))
         (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9;
                     R10; R11; R12; R13; R14] ,,
          MAYCHANGE
            [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the n <= p_384 assumption ***)

  ASM_CASES_TAC `n <= p_384` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--56)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  (*** Instantiate the (integer) quotient approximation lemma ***)

  MP_TAC(SPEC `&4 * &m - &n:int` p384shortintredlemma) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_384` THEN REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
      INT_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[p_384] THEN
      CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[]];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN

  (*** Main shift-subtract block ***)

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (15--22) (1--22) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s16; sum_s17; sum_s18; sum_s19; sum_s20; sum_s21; sum_s22]` THEN
  SUBGOAL_THEN `&2 pow 384 + &4 * &m - &n:int = &ca`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
  THENL
   [REWRITE_TAC[int_eq; int_add_th; int_sub_th; int_pow_th;
                int_mul_th; int_of_num_th] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REPLICATE_TAC 2
     (CONJ_TAC THENL
       [MAP_EVERY EXPAND_TAC ["m"; "n"; "ca"] THEN
        REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
        BOUNDER_TAC[];
        ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&4 * &m:real =
      &(bignum_of_wordlist
         [word_shl m_0 2;
          word_subword ((word_join:int64->int64->int128) m_1 m_0) (62,64);
          word_subword ((word_join:int64->int64->int128) m_2 m_1) (62,64);
          word_subword ((word_join:int64->int64->int128) m_3 m_2) (62,64);
          word_subword ((word_join:int64->int64->int128) m_4 m_3) (62,64);
          word_subword ((word_join:int64->int64->int128) m_5 m_4) (62,64);
          word_ushr m_5 62])`
    SUBST1_TAC THENL
     [EXPAND_TAC "m" THEN
      REWRITE_TAC[bignum_of_wordlist; REAL_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
      REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
      REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
      REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR;
                  BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_RING;
      MAP_EVERY EXPAND_TAC ["n"; "ca"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s22` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s22:int64` o concl))) THEN
  SUBGOAL_THEN `&ca div &2 pow 384 = &(val(q:int64))` SUBST_ALL_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_DIV] THEN
    EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  CB_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]))
    P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC
     [24;25;26;27; 32;33;34;35;36;37; 45;47;49;51;53;55] (23--56) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_NEG_NEG; VAL_WORD_BITVAL]) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ_BALANCED_MOD THEN
  MAP_EVERY EXISTS_TAC [`&(val(q:int64)):int`; `384`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES; p_384] THEN BOUNDER_TAC[]; ALL_TAC]) THEN
  ONCE_REWRITE_TAC[INT_ARITH
   `&4 * m - n:int = (&2 pow 384 + &4 * m - n) - &2 pow 384`] THEN
  ASM_REWRITE_TAC[] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN
    `(&ca - &2 pow 384):int < &(val(q:int64)) * &p_384 <=> ~carry_s37`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_LT_SUB_RADD; INT_OF_NUM_CLAUSES] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
    EXISTS_TAC `384` THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    REWRITE_TAC[INTEGER_RULE
     `(a:int == b + c - p) (mod p) <=> (a == b + c) (mod p)`] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
    REWRITE_TAC[REAL_CONGRUENCE; EXP_EQ_0; ARITH_EQ] THEN
    EXPAND_TAC "ca" THEN REWRITE_TAC[REAL_BITVAL_NOT] THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[WORD_AND_MASK; WORD_XOR_MASK] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `carry_s37:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;

let MBLD_CMSUB38_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_alt_routines_mc 90 mbld_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x4d23) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read RIP s = pcout /\
                  (n <= p_384
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s) = (&3 * &m - &8 * &n) rem &p_384))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9;
                        R10; R11; R12; R13; R14] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  ASM_CASES_TAC `n <= p_384` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--90)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  SUBGOAL_THEN
   `(&3 * &m - &8 * &n) rem &p_384 =
    (&3 * &m + &8 * (&p_384 - &n)) rem &p_384`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** Initial negation of n ***)

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--12) (1--12) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
           [sum_s2; sum_s4; sum_s6; sum_s8; sum_s10; sum_s12]` THEN
  SUBGOAL_THEN `p_384 - n = n'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_384` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES]] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; p_384]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Instantiate the quotient approximation lemma ***)

  MP_TAC(SPEC `3 * m + 8 * n'` p384shortishredlemma) THEN ANTS_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN REWRITE_TAC[p_384] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE
   `x DIV 2 EXP 384 + 1 = (2 EXP 384 + x) DIV 2 EXP 384`]) THEN

  (*** Main sum of products computation +1 ***)

  CB_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]))
    P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC
     [21;24;25;26; 29;30;31;32; 35;36;37;38;
      41;42;43;44; 47;48;49;50; 53;54;55;56] (13--56) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s25; sum_s31; sum_s37; sum_s43; sum_s49; sum_s55; sum_s56]` THEN
  SUBGOAL_THEN `2 EXP 384 + 3 * m + 8 * n'= ca` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REPLICATE_TAC 2
     (CONJ_TAC THENL
       [MAP_EVERY EXPAND_TAC ["m"; "n'"; "ca"] THEN
        REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
        BOUNDER_TAC[];
        ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&8 * &n':real =
      &(bignum_of_wordlist
      [word_shl sum_s2 3;
       word_subword ((word_join:int64->int64->int128) sum_s4 sum_s2) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s6 sum_s4) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s8 sum_s6) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s10 sum_s8) (61,64);
       word_subword ((word_join:int64->int64->int128) sum_s12 sum_s10) (61,64);
       word_ushr sum_s12 61])`
    SUBST1_TAC THENL
     [EXPAND_TAC "n'" THEN
      REWRITE_TAC[bignum_of_wordlist; REAL_OF_NUM_CLAUSES] THEN
      CONV_TAC WORD_BLAST;
      MAP_EVERY EXPAND_TAC ["m"; "ca"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        filter (is_ratconst o rand o concl) o DECARRY_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN
      SUBST_ALL_TAC th THEN ASSUME_TAC th THEN DISCH_TAC) THEN
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s56` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s56:int64` o concl))) THEN
  SUBGOAL_THEN `ca DIV 2 EXP 384 = val(q:int64)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC
    [58; 59; 60; 61; 66; 67; 68; 69; 70; 71; 79; 81; 83; 85; 87; 89]
    (57--90) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_NEG_NEG; VAL_WORD_BITVAL]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`val(q:int64)`; `384`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN `3 * m + 8 * n' < val(q:int64) * p_384 <=> ~carry_s71`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `a < b <=> 2 EXP 384 + a < b + 2 EXP 384`] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
    EXISTS_TAC `384` THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ONCE_REWRITE_TAC[REAL_ARITH
     `&(3 * m + 8 * n'):real =
      (&2 pow 384 + &(3 * m + 8 * n')) - &2 pow 384`] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[REAL_BITVAL_NOT] THEN
    REWRITE_TAC[p_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[WORD_AND_MASK; WORD_XOR_MASK] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `carry_s71:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;

let mblm_lvs =
 ["x_1",[`RSI`;`0`];
  "y_1",[`RSI`;`48`];
  "z_1",[`RSI`;`96`];
  "x_2",[`RCX`;`0`];
  "y_2",[`RCX`;`48`];
  "x_3",[`RDI`;`0`];
  "y_3",[`RDI`;`48`];
  "z_3",[`RDI`;`96`];
  "zp2",[`RSP`;`0`];
  "ww",[`RSP`;`0`];
  "resx",[`RSP`;`0`];
  "yd",[`RSP`;`48`];
  "y2a",[`RSP`;`48`];
  "x2a",[`RSP`;`96`];
  "zzx2",[`RSP`;`96`];
  "zz",[`RSP`;`144`];
  "t1",[`RSP`;`144`];
  "t2",[`RSP`;`192`];
  "zzx1",[`RSP`;`192`];
  "resy",[`RSP`;`192`];
  "xd",[`RSP`;`240`];
  "resz",[`RSP`;`240`]];;

let MBLM_SUB_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_alt_routines_mc 32 mblm_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x4d23) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RCX s = read RCX t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read RIP s = pcout /\
                  (m < p_384 /\ n < p_384
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s) = (&m - &n) rem &p_384))
            (MAYCHANGE [RIP; RSI; RAX; RCX; RDX; R8; R9; R10; R11] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC [18;20;25;27;29;31] (13--32) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s32" THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN

  EXISTS_TAC `--(&(bitval(m < n))):int` THEN REWRITE_TAC[INT_ABS_NUM] THEN
  REWRITE_TAC[INT_ARITH `m - n:int = --b * p + z <=> z = b * p + m - n`] THEN
  REWRITE_TAC[int_eq; int_le; int_lt] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_sub_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(REAL_ARITH
  `!t:real. p < t /\
            (&0 <= a /\ a < p) /\
            (&0 <= z /\ z < t) /\
            ((&0 <= z /\ z < t) /\ (&0 <= a /\ a < t) ==> z = a)
            ==> z = a /\ &0 <= z /\ z < p`) THEN
  EXISTS_TAC `(&2:real) pow 384` THEN

  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_384`; `n < p_384`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    ASM_CASES_TAC `&m:real < &n` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[p_384] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN

  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[WORD_BITVAL_EQ_0; WORD_NEG_EQ_0] THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let MBL_MONTMUL_TAC =
  let th =
    X86_SIMD_SHARPEN_RULE BIGNUM_MONTMUL_P384_ALT_NOIBT_SUBROUTINE_CORRECT
    (X86_PROMOTE_RETURN_STACK_TAC bignum_montmul_p384_alt_tmc
      BIGNUM_MONTMUL_P384_ALT_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 48) in
  X86_SUBROUTINE_SIM_TAC
   (p384_montjscalarmulbase_alt_routines_mc,
    P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC,
    0x4422,bignum_montmul_p384_alt_tmc,th)
  [`read RDI s`; `read RSI s`; `read RDX s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s`;
   `read(memory :> bytes(read RDX s,8 * 6)) s`;
   `pc + 0x4422`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let MBL_MONTSQR_TAC =
  let th =
    X86_SIMD_SHARPEN_RULE BIGNUM_MONTSQR_P384_ALT_NOIBT_SUBROUTINE_CORRECT
    (X86_PROMOTE_RETURN_STACK_TAC bignum_montsqr_p384_alt_tmc
      BIGNUM_MONTSQR_P384_ALT_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 48) in
  X86_SUBROUTINE_SIM_TAC
   (p384_montjscalarmulbase_alt_routines_mc,
    P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC,
    0x4913,bignum_montsqr_p384_alt_tmc,th)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s`;
   `pc + 0x4913`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* ------------------------------------------------------------------------- *)
(* The SSE2 table-scan groups inside the local routines of                   *)
(* p384_montjscalarmulbase_alt (the routines blob). The definitions and      *)
(* lemmas are those of p384_jscalarmulbase_alt (cb128_..., CB128_...)        *)
(* verbatim; the group statements, their tactic and the group tables are     *)
(* on the new blob (mcb128_..., MCB128_...). Each group (84 instructions)    *)
(* is mov rax,[rsp+winoff] and the four-entry group of masks and             *)
(* accumulators.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The four dword lanes [n; n+1; n+2; n+3] (n lowest) of a 128-bit word.   *)

let cb128_cvec = new_definition
 `cb128_cvec n =
    word_join (word_join (word(n + 3):int32) (word(n + 2):int32):int64)
              (word_join (word(n + 1):int32) (word n:int32):int64):int128`;;

let cb128_chunk = new_definition
 `cb128_chunk (w:num) k = (word((w DIV 2 EXP (8 * k)) MOD 2 EXP 128):int128)`;;

let cb128_scan = new_definition
 `cb128_scan (w:num) (bf:int64) n c =
    if 0 < val bf /\ val bf <= n then cb128_chunk w (96 * (val bf - 1) + 16 * c)
    else word 0`;;

let CB128_READ_BYTES128 = prove
 (`!win n w s k.
     read (memory :> bytes(win,n)) s = w /\ k + 16 <= n
     ==> read (memory :> bytes128 (word_add win (word k))) s = cb128_chunk w k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cb128_chunk] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `128 = 8 * 16`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let CB128_SCAN_STEP = prove
 (`!w bf n c.
     word_xor
      (word_xor
        (word_xor
          (word_xor (cb128_scan w bf n c)
           (if val bf = n + 1 then cb128_chunk w (96 * n + 16 * c)
            else word 0))
          (if val bf = n + 2 then cb128_chunk w (96 * (n + 1) + 16 * c)
           else word 0))
        (if val bf = n + 3 then cb128_chunk w (96 * (n + 2) + 16 * c)
         else word 0))
      (if val bf = n + 4 then cb128_chunk w (96 * (n + 3) + 16 * c)
       else word 0) =
     cb128_scan w bf (n + 4) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cb128_scan] THEN
  SUBGOAL_THEN
   `val(bf:int64) <= n \/ val bf = n + 1 \/ val bf = n + 2 \/
    val bf = n + 3 \/ val bf = n + 4 \/ n + 4 < val bf`
  MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `~(val(bf:int64) = n + 1) /\ ~(val bf = n + 2) /\
      ~(val bf = n + 3) /\ ~(val bf = n + 4) /\ val bf <= n + 4`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[WORD_XOR_0]];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
    SUBGOAL_THEN
     `~(val(bf:int64) = n + 1) /\ ~(val bf = n + 2) /\
      ~(val bf = n + 3) /\ ~(val bf = n + 4) /\ ~(val bf <= n + 4) /\
      ~(val bf <= n)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[WORD_XOR_0]]] THEN
  ASM_REWRITE_TAC[EQ_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `~(n + 1 <= n) /\ ~(n + 2 <= n) /\
                          ~(n + 3 <= n) /\ ~(n + 4 <= n)`;
              ARITH_RULE `0 < n + 1 /\ 0 < n + 2 /\ 0 < n + 3 /\ 0 < n + 4`;
              ARITH_RULE `n + 1 <= n + 4 /\ n + 2 <= n + 4 /\
                          n + 3 <= n + 4 /\ n + 4 <= n + 4`;
              ARITH_RULE `(n + 1) - 1 = n /\ (n + 2) - 1 = n + 1 /\
                          (n + 3) - 1 = n + 2 /\ (n + 4) - 1 = n + 3`] THEN
  REWRITE_TAC[WORD_XOR_0]);;

(* The signed dword compare of the zero-extended index with a lane value,  *)
(* the XOR of two compare results, the broadcast of one lane and the mask   *)
(* of a table word (as in the old selection loop).                         *)

let CB128_IGT_ZX = prove
 (`!bf:int64 x. val bf <= 64 /\ x < 2 EXP 31
                ==> (word_igt (word_zx bf:int32) (word x) <=> x < val bf)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_igt; irelational2; INT_GT] THEN
  SUBGOAL_THEN
   `val(word_zx (bf:int64):int32) = val bf /\ val(word x:int32) = x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32] THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `word_zx (bf:int64):int32` IVAL_EQ_VAL) THEN
  MP_TAC(ISPEC `word x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LT]);;

let CB128_XOR_COND = prove
 (`!c d. word_xor (if c then word 4294967295 else word 0:int32)
                  (if d then word 4294967295 else word 0) =
         if (c <=> ~d) then word 4294967295 else word 0`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`c:bool`; `d:bool`] THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let CB128_BCAST = prove
 (`!b. word_join (word_join (if b then word 4294967295 else word 0:int32)
                            (if b then word 4294967295 else word 0:int32)
                            :int64)
                 (word_join (if b then word 4294967295 else word 0:int32)
                            (if b then word 4294967295 else word 0:int32)
                            :int64)
       :int128 =
       if b then word 340282366920938463463374607431768211455 else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let CB128_AND_MASK = prove
 (`!b x:int128.
     word_and x (if b then word 340282366920938463463374607431768211455
                 else word 0) =
     if b then x else word 0`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[WORD_AND_0] THEN CONV_TAC WORD_BLAST);;

let CB128_ZX_JOIN = prove
 (`!h l:int128. word_zx (word_join h l:int256):int128 = l`,
  CONV_TAC WORD_BLAST);;

let CB128_SUBWORD_XOR_CONV =
  GEN_REWRITE_CONV I [WORD_SUBWORD_XOR] THENC
  BINOP_CONV (TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THENC
  TRY_CONV (GEN_REWRITE_CONV I [CB128_XOR_COND]);;

let CB128_SEL_CONVS =
  [CB128_SUBWORD_XOR_CONV; GEN_REWRITE_CONV I [CB128_BCAST; CB128_AND_MASK];
   WORD_SIMPLE_SUBWORD_CONV];;

(* (n < b <=> ~(n + 1 < b)) as b = n + 1, for numerals n. *)

let CB128_EQ_CONV tm =
  match tm with
    Comb(Comb(Const("=",_),l),Comb(Const("~",_),r))
      when is_binary "<" l && is_binary "<" r &&
           is_numeral(lhand l) && is_numeral(lhand r) &&
           rand l = rand r ->
      let n = dest_small_numeral(lhand l) in
      if dest_small_numeral(lhand r) <> n + 1 then failwith "CB128_EQ_CONV" else
      let tm' = mk_eq(tm, mk_eq(rand l, mk_small_numeral(n + 1))) in
      ARITH_RULE tm'
  | _ -> failwith "CB128_EQ_CONV";;

(* Mapping XMM assumptions into YMM ones, as in mlkem_rej_uniform. *)

let CB128_XMM_EXISTSTOP = prove
 (`forall c s:S. read (c :> zerotop_128) s = l
           ==> exists h. read c s = (word_join:int128->int128->int256) h l`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `word_subword (read c (s:S):int256) (128,128):int128` THEN
  REWRITE_TAC[READ_ZEROTOP_128] THEN CONV_TAC WORD_BLAST);;

let CB128_XMM_EXISTSTOP_TAC n =
  let y = mk_const("YMM"^string_of_int n,[])
  and top = mk_var("top"^string_of_int n,`:int128`) in
  let th = REWRITE_RULE (map GSYM
   [XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7;
    XMM8; XMM9; XMM10; XMM11; XMM12; XMM13; XMM14; XMM15])
   (ISPEC y CB128_XMM_EXISTSTOP) in
  FIRST_X_ASSUM(MP_TAC o MATCH_MP th) THEN
  DISCH_THEN(X_CHOOSE_TAC top);;

let CB128_GHOST_YMM_TAC n =
  GHOST_INTRO_TAC (mk_var("ymm"^string_of_int n^"_init",`:int256`))
   (mk_comb(`read:(x86state,int256)component->x86state->int256`,
            mk_const("YMM"^string_of_int n,[])));;

let CB128_XMM_READ_TAC =
  REWRITE_TAC[XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7;
              XMM8; XMM9; XMM10; XMM11; XMM12; READ_ZEROTOP_128] THEN
  ASM_REWRITE_TAC[CB128_ZX_JOIN];;

let cb128_bfvec = `word_join (word_join (word_zx (bf:int64):int32)
                                        (word_zx bf:int32):int64)
                             (word_join (word_zx bf:int32)
                                        (word_zx bf:int32):int64):int128`;;

(* The statement for group g at blob offset off (len bytes), window pointer *)
(* at [rsp + winoff], window of nw bytes, bf <= nb.                         *)

let mcb128_group_goal off len g winoff nw nb =
  let num n = mk_small_numeral n in
  subst [num off,`off:num`; num (off+len),`offe:num`;
         num (4*g),`n0:num`; num (4*g+1),`n1:num`;
         num (4*g+4),`n4:num`; num (4*g+5),`n5:num`;
         num winoff,`winoff:num`; num nw,`nw:num`; num nb,`nb:num`]
  `!pc sp win w bf.
     val (bf:int64) <= nb
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
           read RIP s = word(pc + off) /\
           read RSP s = sp /\
           read (memory :> bytes64 (word_add sp (word winoff))) s = win /\
           read (memory :> bytes(win,nw)) s = w /\
           read XMM6 s = word_join (word_join (word_zx bf:int32)
                                              (word_zx bf:int32):int64)
                                   (word_join (word_zx bf:int32)
                                              (word_zx bf:int32):int64) /\
           read XMM7 s = cb128_cvec n0 /\
           read XMM12 s = cb128_cvec n1 /\
           read XMM8 s = word 316912650130844326686193876996 /\
           read XMM0 s = cb128_scan w bf n0 0 /\
           read XMM1 s = cb128_scan w bf n0 1 /\
           read XMM2 s = cb128_scan w bf n0 2 /\
           read XMM3 s = cb128_scan w bf n0 3 /\
           read XMM4 s = cb128_scan w bf n0 4 /\
           read XMM5 s = cb128_scan w bf n0 5)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read XMM7 s = cb128_cvec n4 /\
           read XMM12 s = cb128_cvec n5 /\
           read XMM0 s = cb128_scan w bf n4 0 /\
           read XMM1 s = cb128_scan w bf n4 1 /\
           read XMM2 s = cb128_scan w bf n4 2 /\
           read XMM3 s = cb128_scan w bf n4 3 /\
           read XMM4 s = cb128_scan w bf n4 4 /\
           read XMM5 s = cb128_scan w bf n4 5)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM7;
                  ZMM9; ZMM10; ZMM11; ZMM12] ,,
       MAYCHANGE [events])`;;

let CB128_GROUP_READS_TAC g nw =
  let mk (j,c) =
    let k = 96 * (4 * g + j) + 16 * c in
    let th0 = SPECL [`win:int64`; mk_small_numeral nw; `w:num`;
                     `s0:x86state`; mk_small_numeral k] CB128_READ_BYTES128 in
    let th1 = CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th0 in
    let th2 = REWRITE_RULE[] th1 in
    k,CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) th2 in
  let pairs = List.concat (map (fun j -> map (fun c -> (j,c)) (0--5)) (0--3)) in
  MAP_EVERY (fun p ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(win,n)) s0 = w`) (concl wth)
      then let k,ith = mk p in
           let th = MP ith wth in
           ASSUME_TAC th THEN
           (if k = 0 then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else ALL_TAC)
      else NO_TAC)) pairs;;

let CB128_SCAN_STEP_INST g c =
  let th = SPECL [`w:num`; `bf:int64`; mk_small_numeral (4 * g);
                  mk_small_numeral c] CB128_SCAN_STEP in
  CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) th;;

let MCB128_GROUP_TAC g nw =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[cb128_cvec] THEN
  MAP_EVERY CB128_GHOST_YMM_TAC [9;10;11] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY CB128_XMM_EXISTSTOP_TAC [0;1;2;3;4;5;6;7;8;12] THEN
  CB128_GROUP_READS_TAC g nw THEN
  X86_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--84) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CB128_XMM_READ_TAC THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`bf:int64`; t] CB128_IGT_ZX) THEN
                      ANTS_TAC THENL [ASM_ARITH_TAC;
                                      DISCH_THEN(fun th -> REWRITE_TAC[th])])
   (map (fun k -> mk_small_numeral(4 * g + k)) (0--4)) THEN
  CONV_TAC(DEPTH_CONV CB128_EQ_CONV) THEN
  REWRITE_TAC(map (CB128_SCAN_STEP_INST g) (0--5));;

(* The 8 groups of the doubling (32-entry window at [rsp+408]) and the 16   *)
(* of the mixed addition (64-entry window at [rsp+360]): blob offset and    *)
(* byte length of each.                                                     *)

let mcb128_jd_groups =
  [0x00c4,498; 0x02d4,523; 0x062e,523; 0x0918,523;
   0x0b48,523; 0x0d78,523; 0x1230,523; 0x1508,523];;

let mcb128_jm_groups =
  [0x1b2b,498; 0x1d4f,523; 0x1f83,523; 0x21b1,523;
   0x245e,523; 0x26f4,523; 0x2924,523; 0x2b4d,523;
   0x2d88,523; 0x2fba,523; 0x325e,523; 0x351c,523;
   0x3758,523; 0x39f0,523; 0x3ca7,523; 0x3ee3,523];;

let cb128_org_extra_word_conv = !extra_word_CONV;;
extra_word_CONV := CB128_SEL_CONVS @ cb128_org_extra_word_conv;;

let MCB128_JD_GROUP =
  Array.of_list
   (map (fun (g,(off,len)) ->
      prove(mcb128_group_goal off len g 408 3072 32, MCB128_GROUP_TAC g 3072))
    (zip (0--7) mcb128_jd_groups));;

let MCB128_JM_GROUP =
  Array.of_list
   (map (fun (g,(off,len)) ->
      prove(mcb128_group_goal off len g 360 6144 64, MCB128_GROUP_TAC g 6144))
    (zip (0--15) mcb128_jm_groups));;

extra_word_CONV := cb128_org_extra_word_conv;;

(* ------------------------------------------------------------------------- *)
(* The selection computed by the routines and the routine statements.        *)
(* ------------------------------------------------------------------------- *)

(* The selection result for a window w (a number, entry j at bits 768 * j),  *)
(* index bf (entry bf - 1, nothing if bf = 0) and negation flag neg, exactly *)
(* as the code computes it.                                                 *)

let bm_comb_sel = new_definition
 `bm_comb_sel (w:num) bf neg =
    let X = if bf = 0 then 0 else (w DIV 2 EXP (768 * (bf - 1))) MOD 2 EXP 384
    and Y = if bf = 0 then 0
            else (w DIV 2 EXP (768 * (bf - 1) + 384)) MOD 2 EXP 384 in
    (X, if neg = 0 then Y else ((2 EXP 384 + p_384) - Y) MOD 2 EXP 384)`;;

(* The statements of the routine theorems. *)

let p384_montjscalarmulbase_alt_jmixaddsel_goal =
 `!p3 p1 t1 p2 t2 win w bf neg pc stackpointer returnaddress.
     val bf <= 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 448),456))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc);
          (p1,144); (p2,96); (p3,144); (win,6144)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc);
          (p2,96); (win,6144)] /\
     ALL (nonoverlapping (p2,96))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc); (win,6144)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
               read RIP s = word(pc + 0x1a5f) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; p2; win; bf; neg] s /\
               bignum_triple_from_memory (p1,6) s = t1 /\
               bignum_pair_from_memory (p2,6) s = t2 /\
               read (memory :> bytes(win,6144)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P1 P2. represents_p384 P1 t1 /\
                        represents2_p384 P2 t2 /\
                        ~(P1 = P2)
                        ==> represents_p384 (group_mul p384_group P1 P2)
                              (bignum_triple_from_memory(p3,6) s)) /\
               bignum_pair_from_memory (p2,6) s =
               bm_comb_sel w (val bf) (val neg))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144); memory :> bytes(p2,96);
                      memory :> bytes(word_sub stackpointer (word 448),448)])`;;

let p384_montjscalarmulbase_alt_jdoublesel_goal =
 `!p3 p1 t1 out win w bf neg pc stackpointer returnaddress.
     val bf <= 32 /\
     ALL (nonoverlapping (word_sub stackpointer (word 496),504))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc);
          (p1,144); (out,96); (p3,144); (win,3072)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc);
          (out,96); (win,3072)] /\
     ALL (nonoverlapping (out,96))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc);
          (p1,144); (win,3072)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
               read RIP s = word pc /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; out; win; bf; neg] s /\
               bignum_triple_from_memory (p1,6) s = t1 /\
               read (memory :> bytes(win,3072)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P. represents_p384 P t1
                    ==> represents_p384 (group_mul p384_group P P)
                          (bignum_triple_from_memory(p3,6) s)) /\
               bignum_pair_from_memory (out,6) s =
               bm_comb_sel w (val bf) (val neg))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144); memory :> bytes(out,96);
                      memory :> bytes(word_sub stackpointer (word 496),496)])`;;

(* ========================================================================= *)
(* Code shared by the routine proofs of p384_montjscalarmulbase and          *)
(* p384_montjscalarmulbase_alt: the action driver and the generic            *)
(* selection lemmas (as in p384_jscalarmulbase_alt, except                   *)
(* MCB_ABBREV_OUT_TAC and MCB_GEN_ACTIONS_TAC for the routines' RSP =        *)
(* stackpointer + 56), and the montj point algebra (MCB_JD_POINT_TAC,        *)
(* MCB_JM_POINT_TAC).                                                        *)
(* ========================================================================= *)

type cb_action = Cbsteps of int | Cbgroup of thm |
  Cbmul of string * int | Cbsqr of string * int |
  Cbmacro of (int -> string list -> tactic) * string list;;

let cb_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

(* Apply a scan-group lemma as one big step from the current state, with the
   pc of the blob, the current RSP, the window ghost and bf. *)

let CB_GEN_GROUP_STEP_TAC exec th (asl,w) =
  let n = cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rspth = find (fun th -> let c = concl th in
     is_eq c && lhand c = mk_comb(`read RSP`,sv)) (map snd asl) in
  let sp = rand(concl rspth) in
  let gth = SPECL [`pc:num`; sp; `win:int64`; `w:num`; `bf:int64`] th in
  let gth' = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) gth in
  (FIRST_ASSUM(fun bth ->
     if concl bth = lhand(concl gth') then MP_TAC(MP gth' bth)
     else NO_TAC) THEN
   X86_BIGSTEP_TAC exec
     ("s"^string_of_int(n+1)))
  (asl,w);;

(* Name the output of a local montmul/montsqr call, a stack temporary at
   offset off from the routine's RSP = stackpointer + 56, as in the original
   proofs. *)

let MCB_ABBREV_OUT_TAC v off n (asl,w) =
  let addr = subst [mk_small_numeral(56 + off),`k:num`]
               `word_add stackpointer (word k):int64` in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rd = subst [addr,`a:int64`; sv,`s:x86state`]
             `read (memory :> bytes(a,8 * 6)) s` in
  let avoids = itlist (union o thm_frees o snd) asl (frees w) in
  let abv = mk_primed_var avoids (mk_var(v,`:num`)) in
  ABBREV_TAC(mk_eq(abv,rd)) (asl,w);;

let MCB_GEN_ACTIONS_TAC exec multac sqrtac =
  let act a (asl,w) =
    let n = cb_state_num (asl,w) in
    match a with
      Cbsteps k -> X86_STEPS_TAC exec ((n+1)--(n+k)) (asl,w)
    | Cbmacro(tac,args) -> tac 0 args (asl,w)
    | Cbmul(v,off) -> (multac (n+1) THEN MCB_ABBREV_OUT_TAC v off (n+1)) (asl,w)
    | Cbsqr(v,off) -> (sqrtac (n+1) THEN MCB_ABBREV_OUT_TAC v off (n+1)) (asl,w)
    | Cbgroup th -> CB_GEN_GROUP_STEP_TAC exec th (asl,w) in
  MAP_EVERY act;;

let CB_MOD_DIV = prove
 (`!x a b. b <= a
           ==> (x MOD 2 EXP a) DIV 2 EXP b = (x DIV 2 EXP b) MOD 2 EXP (a - b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP a = 2 EXP b * 2 EXP (a - b)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM DIV_MOD]]);;

let CB_JOIN6_0 = prove
 (`!x. bignum_of_wordlist
         [word(x MOD 2 EXP 64):int64;
          word((x DIV 2 EXP 64) MOD 2 EXP 64);
          word((x DIV 2 EXP 128) MOD 2 EXP 64);
          word((x DIV 2 EXP 192) MOD 2 EXP 64);
          word((x DIV 2 EXP 256) MOD 2 EXP 64);
          word((x DIV 2 EXP 320) MOD 2 EXP 64)] =
       x MOD 2 EXP 384`,
  GEN_TAC THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64; MOD_MOD_REFL] THEN
  MAP_EVERY (fun k ->
    let tm = if k = 0 then `x:num`
             else subst [mk_small_numeral k,`k:num`] `x DIV 2 EXP k` in
    MP_TAC(SPECL [tm; `2 EXP 64`] (CONJUNCT1 DIVISION_SIMP)))
   [0;64;128;192;256;320] THEN
  MP_TAC(SPECL [`x:num`; `2 EXP 384`] (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let CB_JOIN6 = prove
 (`!x k. bignum_of_wordlist
          [word((x DIV 2 EXP k) MOD 2 EXP 64):int64;
           word((x DIV 2 EXP (k + 64)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 128)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 192)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 256)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 320)) MOD 2 EXP 64)] =
         (x DIV 2 EXP k) MOD 2 EXP 384`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV; CB_JOIN6_0]);;

(* The halves of the selected entry against bm_comb_sel. *)

let CB_SEL_XY = prove
 (`!w b. (if b = 0 then 0 else (w DIV 2 EXP (768 * (b - 1))) MOD 2 EXP 768)
         MOD 2 EXP 384 =
         (if b = 0 then 0 else (w DIV 2 EXP (768 * (b - 1))) MOD 2 EXP 384) /\
         ((if b = 0 then 0 else (w DIV 2 EXP (768 * (b - 1))) MOD 2 EXP 768)
          DIV 2 EXP 384) MOD 2 EXP 384 =
         (if b = 0 then 0
          else (w DIV 2 EXP (768 * (b - 1) + 384)) MOD 2 EXP 384)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[MOD_0; DIV_0; MOD_MOD_EXP_MIN; ARITH_RULE `MIN 768 384 = 384`] THEN
  SIMP_TAC[CB_MOD_DIV; ARITH_RULE `384 <= 768`] THEN
  REWRITE_TAC[ARITH_RULE `768 - 384 = 384`; MOD_MOD_REFL] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD]);;

(* Replace e0..e11 by their defining terms (the memory facts about the same
   variables must not be used for this). *)

let CB_EXPAND_E_TAC (asl,w) =
  let ths = filter (fun th ->
     let c = concl th in
     is_eq c && is_var(rhs c) &&
     can (term_match [] `word((E DIV 2 EXP k) MOD 2 EXP 64):int64`) (lhs c))
    (map snd asl) in
  REWRITE_TAC(map SYM ths) (asl,w);;
let CB_SEL_TAC selth =
  (* The x and y halves of the stored entry against bm_comb_sel. *)
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [e0;e1;e2;e3;e4;e5] = E MOD 2 EXP 384 /\
    bignum_of_wordlist [e6;e7;e8;e9;e10;e11] = (E DIV 2 EXP 384) MOD 2 EXP 384`
  STRIP_ASSUME_TAC THENL
   [CB_EXPAND_E_TAC THEN
    REWRITE_TAC[CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                  (SPECL [`E:num`; `0`] CB_JOIN6);
                CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                  (SPECL [`E:num`; `384`] CB_JOIN6)] THEN
    REWRITE_TAC[EXP; DIV_1];
    ALL_TAC] THEN
  REWRITE_TAC[selth] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "E" THEN REWRITE_TAC[CB_SEL_XY] THEN
  SUBGOAL_THEN
   `(E DIV 2 EXP 384) MOD 2 EXP 384 =
    (if val(bf:int64) = 0 then 0
     else (w DIV 2 EXP (768 * (val bf - 1) + 384)) MOD 2 EXP 384)`
  ASSUME_TAC THENL [EXPAND_TAC "E" THEN REWRITE_TAC[CB_SEL_XY]; ALL_TAC] THEN
  ABBREV_TAC `Y = if val(bf:int64) = 0 then 0
                  else (w DIV 2 EXP (768 * (val bf - 1) + 384)) MOD 2 EXP 384` THEN
  ASM_CASES_TAC `val(neg:int64) = 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `bignum_of_wordlist [e6;e7;e8;e9;e10;e11] = Y`
   (SUBST1_TAC o SYM) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
     let c = concl th in is_eq c &&
     (rhs c = `Y:num` ||
      can (term_match [] `bignum_of_wordlist l = (E DIV 2 EXP 384) MOD 2 EXP 384`)
          c)))) THEN
  MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 384` THEN
  REPEAT CONJ_TAC THENL
   [BOUNDER_TAC[];
    REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
    REWRITE_TAC[CONG_RMOD]] THEN
  SUBGOAL_THEN `bignum_of_wordlist [e6;e7;e8;e9;e10;e11] <= 2 EXP 384 + p_384`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x < 2 EXP 384 ==> x <= 2 EXP 384 + p`) THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
  REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

(* ------------------------------------------------------------------------- *)
(* The point algebra at the end of the Montgomery routine proofs,            *)
(* verbatim from P384_MONTJDOUBLE_CORRECT / P384_MONTJMIXADD_CORRECT (the   *)
(* _alt texts are identical) from DISCARD_STATE_TAC on, with the final      *)
(* state name as a parameter.                                               *)
(* ------------------------------------------------------------------------- *)

let MCB_JD_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  X_GEN_TAC `P:(int#int)option` THEN
  REWRITE_TAC[represents_p384; tripled] THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (MP_TAC o C SPEC unreplemma) [`z1:num`; `y1:num`; `x1:num`] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN POP_ASSUM(K ALL_TAC))
   [`x1d = inverse_mod p_384 (2 EXP 384) * x1`;
    `y1d = inverse_mod p_384 (2 EXP 384) * y1`;
    `z1d = inverse_mod p_384 (2 EXP 384) * z1`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[lemont; demont]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_REM] THEN
  REWRITE_TAC[pumont; dismont; unmont] THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_double THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_double_unexceptional; nistp384;
                  INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

let MCB_JM_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  REWRITE_TAC[WORD_BITWISE_RULE
    `word_or (word_or (word_or x0 x2) x4)
             (word_or (word_or x1 x3) x5) =
     word_or x0 (word_or x1 (word_or x2 (word_or x3 (word_or x4 x5))))`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[represents_p384; represents2_p384; tripled; paired] THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; INT_OF_NUM_EQ; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC `[z1_0:int64;z1_1;z1_2;z1_3;z1_4;z1_5]`
    BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL; GSYM INT_OF_NUM_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[bignum_of_wordlist] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[p_384] THEN
    CONV_TAC(LAND_CONV(funpow 3 RAND_CONV
     (ONCE_DEPTH_CONV INVERSE_MOD_CONV))) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    ONCE_REWRITE_TAC[GSYM MOD_MOD_REFL] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MOD_CONV) THEN
    REWRITE_TAC[GSYM p_384; GSYM(NUM_REDUCE_CONV `2 EXP 384`)] THEN
    REWRITE_TAC[MOD_MOD_REFL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[weierstrass_of_affine_p384] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "P1" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P384_GROUP; weierstrass_add];
    ALL_TAC] THEN
  MAP_EVERY (MP_TAC o C SPEC unreplemma)
   [`y2:num`; `x2:num`; `z1:num`; `y1:num`; `x1:num`] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN POP_ASSUM(K ALL_TAC))
   [`x1d = inverse_mod p_384 (2 EXP 384) * x1`;
    `y1d = inverse_mod p_384 (2 EXP 384) * y1`;
    `z1d = inverse_mod p_384 (2 EXP 384) * z1`;
    `x2d = inverse_mod p_384 (2 EXP 384) * x2`;
    `y2d = inverse_mod p_384 (2 EXP 384) * y2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[lemont; demont]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_REM] THEN
  REWRITE_TAC[pumont; dismont; unmont] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GSYM
    weierstrass_of_affine_p384]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_add THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; nistp384;
                  INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `~(&z1d rem &p_384 = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(&z1:int = &0)` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    REWRITE_TAC[INT_REM_EQ_0] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM p_384] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

(* ========================================================================= *)
(* The routine theorems of p384_montjscalarmulbase_alt (SSE2 scan):          *)
(* P384_MONTJSCALARMULBASE_ALT_JDOUBLESEL / _JMIXADDSEL, with the SSE2       *)
(* group lemmas MCB128_JD_GROUP / MCB128_JM_GROUP, the local tactics         *)
(* MBLD_*, MBLM_SUB, MBL_MONTMUL / MBL_MONTSQR and the shared code. The      *)
(* entry and selection lemmas are those of p384_jscalarmulbase_alt           *)
(* (CB128_...).                                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The selected entry: 16-byte chunks (the XMM accumulators) and words.      *)
(* ------------------------------------------------------------------------- *)

let CB128_SCAN_ENTRY = prove
 (`!w bf n c. val(bf:int64) <= n /\ c < 6
     ==> cb128_scan w bf n c =
         word(((if val bf = 0 then 0
                else (w DIV 2 EXP (768 * (val bf - 1))) MOD 2 EXP 768)
               DIV 2 EXP (128 * c)) MOD 2 EXP 128)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cb128_scan; cb128_chunk] THEN
  ASM_CASES_TAC `val(bf:int64) = 0` THEN
  ASM_REWRITE_TAC[LT_REFL; DIV_0; MOD_0] THEN
  SUBGOAL_THEN `0 < val(bf:int64)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (96 * b + 16 * c) = 768 * b + 128 * c`] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SUBGOAL_THEN `2 EXP 768 = 2 EXP (128 * c) * 2 EXP (768 - 128 * c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let CB128_WORD_OF_ENTRY = prove
 (`!E c q. c < 6 /\ q + 64 <= 128
           ==> word_subword (word((E DIV 2 EXP (128 * c)) MOD 2 EXP 128)
                             :int128) (q,64):int64 =
               word((E DIV 2 EXP (128 * c + q)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_subword; VAL_WORD; DIMINDEX_128] THEN
  AP_TERM_TAC THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  ASM_SIMP_TAC[CB_MOD_DIV; ARITH_RULE `q + 64 <= 128 ==> q <= 128`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV; GSYM EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

(* The 12 split store facts (6 movdqu, then MEMORY_SPLIT_TAC 1) as
   read(bytes64(out + 8 i)) = e_i, e_i = word((E DIV 2 EXP (64 * i)) MOD
   2 EXP 64), as CB_SEL_WORDS_TAC does for the AVX2 version. *)

let CB128_SEL_WORDS_TAC nb outv (asl,w) =
  let n = cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let nbtm = mk_small_numeral nb in
  let bound = subst [nbtm,`nb:num`] `val(bf:int64) <= nb` in
  let bth = find (fun th -> concl th = bound) (map snd asl) in
  let eabbr = find (fun th -> let c = concl th in
                    is_eq c && rhs c = `E:num`) (map snd asl) in
  let scans_tac =
    MAP_EVERY (fun c ->
      let ith = SPECL [`w:num`; `bf:int64`; nbtm; mk_small_numeral c]
                      CB128_SCAN_ENTRY in
      let cth = ARITH_RULE(mk_binop `(<):num->num->bool`
                           (mk_small_numeral c) `6`) in
      MP_TAC(MP ith (CONJ (ASSUME bound) cth))) (0--5) THEN
    REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if rhs(concl th) = `E:num`
                            then RULE_ASSUM_TAC(REWRITE_RULE[th])
                            else NO_TAC) THEN
    ASM_REWRITE_TAC[] in
  let addr i = if i = 0 then outv
               else mk_comb(mk_comb(`word_add:int64->int64->int64`,outv),
                            mk_comb(`word:num->int64`,mk_small_numeral(8*i))) in
  let fix i (asl,w) =
    let lt = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
              [mk_comb(mk_comb(`(:>):(x86state,(int64->byte))component->
                                   ((int64->byte),int64)component->
                                   (x86state,int64)component`,`memory`),
                       mk_comb(`bytes64:int64->((int64->byte),int64)component`,
                               addr i)); sv]) in
    let th = find (fun th -> let c = concl th in is_eq c && lhs c = lt)
                  (map snd asl) in
    let tm = rhs(concl th) in
    let ev = mk_var("e"^string_of_int i,`:int64`) in
    let target = subst [mk_small_numeral(64*i),`k:num`]
                   `word((E DIV 2 EXP k) MOD 2 EXP 64):int64` in
    let gth = prove(mk_imp(mk_conj(bound,concl eabbr),mk_eq(tm,target)),
       STRIP_TAC THEN scans_tac THEN
       W(fun (_,g) ->
         MP_TAC(PART_MATCH (lhs o rand) CB128_WORD_OF_ENTRY (lhs g))) THEN
       CONV_TAC(LAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN
       REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
       CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
       REFL_TAC) in
    let eth = MP gth (CONJ bth eabbr) in
    (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
     ASSUME_TAC(TRANS th eth) THEN
     ABBREV_TAC(mk_eq(ev,target))) (asl,w) in
  MAP_EVERY fix (0--11) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The canonical SSE2 scan state for group 0 after the entry, from the      *)
(* simulated register values (the YMM tops are ghosts).                      *)
(* ------------------------------------------------------------------------- *)

let CB128_FIX_XMM_TAC (reg,target,tac) (asl,w) =
  let n = cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let lt = list_mk_comb(`read:(x86state,int128)component->x86state->int128`,
                        [reg; sv]) in
  (SUBGOAL_THEN (mk_eq(lt,target)) ASSUME_TAC THENL [tac; ALL_TAC]) (asl,w);;

let CB128_SCAN_INIT_TAC =
  let xtac = CB128_XMM_READ_TAC THEN
             CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
             REWRITE_TAC[cb128_cvec; cb128_scan;
                         ARITH_RULE `~(0 < n /\ n <= 0)`] THEN
             CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
             TRY(CONV_TAC WORD_BLAST) in
  MAP_EVERY CB128_FIX_XMM_TAC
   [`XMM6`,cb128_bfvec,xtac;
    `XMM7`,`cb128_cvec 0`,xtac;
    `XMM12`,`cb128_cvec 1`,xtac;
    `XMM8`,`word 316912650130844326686193876996:int128`,xtac;
    `XMM0`,`cb128_scan w bf 0 0`,xtac;
    `XMM1`,`cb128_scan w bf 0 1`,xtac;
    `XMM2`,`cb128_scan w bf 0 2`,xtac;
    `XMM3`,`cb128_scan w bf 0 3`,xtac;
    `XMM4`,`cb128_scan w bf 0 4`,xtac;
    `XMM5`,`cb128_scan w bf 0 5`,xtac];;

(* ------------------------------------------------------------------------- *)
(* The bodies.                                                               *)
(* ------------------------------------------------------------------------- *)

let MCB_ACTIONS_ALT_TAC =
  MCB_GEN_ACTIONS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC
    MBL_MONTMUL_TAC MBL_MONTSQR_TAC;;

(* The doubling: 35 entry steps, then these actions; 7 exit steps follow *)
(* (add rsp and the pops), then the 35 of the selected entry's store.    *)

let mcb_jda_body =
  [Cbsteps 3; Cbsqr("z2",0); Cbsteps 2; Cbgroup MCB128_JD_GROUP.(0);
   Cbsteps 3; Cbsqr("y2",48); Cbsteps 2; Cbgroup MCB128_JD_GROUP.(1);
   Cbmacro(MBLD_WEAKADD_P384_TAC,["t1";"x_1";"z2"]);
   Cbmacro(MBLD_SUB_P384_TAC,["t2";"x_1";"z2"]); Cbsteps 4;
   Cbmul("x2p",96); Cbsteps 2; Cbgroup MCB128_JD_GROUP.(2);
   Cbmacro(MBLD_ADD_P384_TAC,["t1";"y_1";"z_1"]); Cbsteps 3;
   Cbsqr("x4p",288); Cbsteps 2; Cbgroup MCB128_JD_GROUP.(3); Cbsteps 4;
   Cbmul("xy2",144); Cbsteps 2; Cbgroup MCB128_JD_GROUP.(4); Cbsteps 3;
   Cbsqr("t2",192); Cbsteps 2; Cbgroup MCB128_JD_GROUP.(5);
   Cbmacro(MBLD_CMSUBC9_P384_TAC,["d";"xy2";"x4p"]);
   Cbmacro(MBLD_SUB_P384_TAC,["t1";"t2";"z2"]); Cbsteps 3; Cbsqr("y4",192);
   Cbsteps 2; Cbgroup MCB128_JD_GROUP.(6); Cbsteps 1;
   Cbmacro(MBLD_SUB_P384_TAC,["z_3";"t1";"y2"]); Cbsteps 4;
   Cbmul("dx2",240); Cbsteps 2; Cbgroup MCB128_JD_GROUP.(7);
   Cbmacro(MBLD_CMSUB41_P384_TAC,["x_3";"xy2";"d"]);
   Cbmacro(MBLD_CMSUB38_P384_TAC,["y_3";"dx2";"y4"])];;

(* The mixed addition: 36 entry steps, then these actions; 87 steps of   *)
(* the z_1 = 0 multiplex, output and exit follow, then the 35 of the     *)
(* selected entry's store.                                                *)

let mcb_jma_body =
  [Cbsteps 3; Cbsqr("zp2",0); Cbsteps 2; Cbgroup MCB128_JM_GROUP.(0);
   Cbsteps 6; Cbmul("y2a",48); Cbsteps 2; Cbgroup MCB128_JM_GROUP.(1);
   Cbsteps 5; Cbmul("x2a",96); Cbsteps 2; Cbgroup MCB128_JM_GROUP.(2);
   Cbsteps 4; Cbmul("y2a",48); Cbsteps 2; Cbgroup MCB128_JM_GROUP.(3);
   Cbsteps 1; Cbmacro(MBLM_SUB_P384_TAC,["xd";"x2a";"x_1"]);
   Cbgroup MCB128_JM_GROUP.(4); Cbsteps 1;
   Cbmacro(MBLM_SUB_P384_TAC,["yd";"y2a";"y_1"]);
   Cbgroup MCB128_JM_GROUP.(5); Cbsteps 3; Cbsqr("zz",144); Cbsteps 2;
   Cbgroup MCB128_JM_GROUP.(6); Cbsteps 3; Cbsqr("ww",0); Cbsteps 2;
   Cbgroup MCB128_JM_GROUP.(7); Cbsteps 5; Cbmul("zzx1",192); Cbsteps 2;
   Cbgroup MCB128_JM_GROUP.(8); Cbsteps 4; Cbmul("zzx2",96); Cbsteps 2;
   Cbgroup MCB128_JM_GROUP.(9);
   Cbmacro(MBLM_SUB_P384_TAC,["resx";"ww";"zzx1"]);
   Cbgroup MCB128_JM_GROUP.(10);
   Cbmacro(MBLM_SUB_P384_TAC,["t1";"zzx2";"zzx1"]);
   Cbgroup MCB128_JM_GROUP.(11); Cbsteps 5; Cbmul("resz",240); Cbsteps 2;
   Cbgroup MCB128_JM_GROUP.(12);
   Cbmacro(MBLM_SUB_P384_TAC,["resx";"resx";"zzx2"]);
   Cbgroup MCB128_JM_GROUP.(13);
   Cbmacro(MBLM_SUB_P384_TAC,["t2";"zzx1";"resx"]);
   Cbgroup MCB128_JM_GROUP.(14); Cbsteps 5; Cbmul("t1",144); Cbsteps 2;
   Cbgroup MCB128_JM_GROUP.(15); Cbsteps 4; Cbmul("t2",192); Cbsteps 2;
   Cbmacro(MBLM_SUB_P384_TAC,["resy";"t2";"t1"])];;

(* ------------------------------------------------------------------------- *)
(* The proofs.                                                               *)
(* ------------------------------------------------------------------------- *)

let MCB_JDOUBLESEL_ALT_TAC selth =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `out:int64`;
    `win:int64`; `w:num`; `bf:int64`; `neg:int64`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 496 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory;
              bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  MAP_EVERY CB128_GHOST_YMM_TAC (0--12) THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** Entry: frame, argument saves, SSE2 scan setup, pushes, locals ***)

  X86_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--35) THEN
  CB128_SCAN_INIT_TAC THEN

  (*** The doubling with the scan of the 32-entry window ***)

  MCB_ACTIONS_ALT_TAC mcb_jda_body THEN

  (*** Exit, stores of the entry, conditional negation of y, return ***)

  W(fun (asl,w) ->
    let k = cb_state_num (asl,w) in
    let blk0 = k + 7 in
    MAP_EVERY CB128_XMM_EXISTSTOP_TAC (0--5) THEN
    X86_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC ((k+1)--(blk0+7)) THEN
    RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
    MEMORY_SPLIT_TAC 1 THEN
    ABBREV_TAC `E = if val(bf:int64) = 0 then 0
                    else (w DIV 2 EXP (768 * (val bf - 1))) MOD 2 EXP 768` THEN
    CB128_SEL_WORDS_TAC 32 `out:int64` THEN
    CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC
     (map (fun j -> blk0 + j) [10;12;14;17;19;20]) ((blk0+8)--(blk0+35)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MCB_JD_POINT_TAC ("s"^string_of_int(blk0+35)); CB_SEL_TAC selth]);;

let MCB_JMIXADDSEL_ALT_TAC selth =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
    `x2:num`; `y2:num`; `win:int64`; `w:num`; `bf:int64`; `neg:int64`;
    `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 448 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory;
              bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  MAP_EVERY CB128_GHOST_YMM_TAC (0--12) THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** Entry: frame, argument saves, SSE2 scan setup, pushes, locals ***)

  X86_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC (1--36) THEN
  CB128_SCAN_INIT_TAC THEN

  (*** The mixed addition with the scan of the 64-entry window ***)

  MCB_ACTIONS_ALT_TAC mcb_jma_body THEN

  (*** The z_1 = 0 multiplex, the exit, the stores, negation, return ***)

  W(fun (asl,w) ->
    let k = cb_state_num (asl,w) in
    let st i = "s"^string_of_int i in
    let sv = mk_var(st k,`:x86state`) in
    let rd a = subst [a,`a:int64`; sv,`s:x86state`]
                 `read (memory :> bytes(a,8 * 6)) s` in
    let blk0 = k + 87 in
    BIGNUM_LDIGITIZE_TAC "z1_" (rd `word_add p1 (word 96):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "x2_" (rd `p2:int64`) THEN
    BIGNUM_LDIGITIZE_TAC "y2_" (rd `word_add p2 (word 48):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resx_" (rd `word_add stackpointer (word 56):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resy_" (rd `word_add stackpointer (word 248):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resz_" (rd `word_add stackpointer (word 296):int64`) THEN
    MAP_EVERY CB128_XMM_EXISTSTOP_TAC (0--5) THEN
    X86_STEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC ((k+1)--(blk0+7)) THEN
    RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
    MEMORY_SPLIT_TAC 1 THEN
    ABBREV_TAC `E = if val(bf:int64) = 0 then 0
                    else (w DIV 2 EXP (768 * (val bf - 1))) MOD 2 EXP 768` THEN
    CB128_SEL_WORDS_TAC 64 `p2:int64` THEN
    CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC
     (map (fun j -> blk0 + j) [10;12;14;17;19;20]) ((blk0+8)--(blk0+35)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MCB_JM_POINT_TAC (st(blk0+35)); CB_SEL_TAC selth]);;

(* ------------------------------------------------------------------------- *)
(* The routine theorems.                                                     *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_ALT_JDOUBLESEL = time prove
 (p384_montjscalarmulbase_alt_jdoublesel_goal,
  MCB_JDOUBLESEL_ALT_TAC bm_comb_sel);;

let P384_MONTJSCALARMULBASE_ALT_JMIXADDSEL = time prove
 (p384_montjscalarmulbase_alt_jmixaddsel_goal,
  MCB_JMIXADDSEL_ALT_TAC bm_comb_sel);;

(* ------------------------------------------------------------------------- *)
(* The mathematics of the main code of the comb.                            *)
(* ------------------------------------------------------------------------- *)

(* The accumulator scalar at the head of loop iteration j = 0, ..., 7 (the  *)
(* comb iteration done by loop iteration j is i = 6 - j; the loop starts    *)
(* from the point at infinity).                                              *)

let bm_acc = new_definition
 `bm_acc u j = if j = 0 then &0 else hmb_acc u (7 - j) 0`;;

let BM_ACC_NEXT = prove
 (`!u j. j < 7 ==> bm_acc u (j + 1) = hmb_acc u (6 - j) 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bm_acc; ADD_EQ_0; ARITH_EQ] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let BM_ACC_TOP = prove
 (`!u j. j < 7
         ==> &2 * bm_acc u j + hmb_comb u 7 (6 - j) = hmb_acc u (6 - j) 7`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bm_acc] THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[SUB_0; HMB_ACC_FIRST] THEN INT_ARITH_TAC;
    MP_TAC(SPECL [`u:num`; `6 - j`] HMB_ACC_DOUBLE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `6 - j + 1 = 7 - j` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

let BM_NODOUBLE_TOP = prove
 (`!u j. 2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ j < 7
         ==> ~(group_zpow p384_group G_384 (&2 * bm_acc u j) =
               group_zpow p384_group G_384 (hmb_comb u 7 (6 - j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[bm_acc] THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[SUB_0; GSYM HMB_ACC_FIRST; HMB_ZPOW_EQ] THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN MATCH_MP_TAC HMB_NOT_CONG THEN
    MP_TAC(SPECL [`u:num`; `6`; `7`] HMB_ACC_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; INT_ARITH_TAC];
    MP_TAC(SPECL [`u:num`; `6 - j`] HMB_NO_DOUBLING_DOUBLE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `6 - j + 1 = 7 - j` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

(* One routine call: the doubling, the addition of the top block after the *)
(* doubling, the addition of block m < 7.                                  *)

let BM_DOUBLE_STEP = prove
 (`!a t1 t3.
     represents_p384 (group_zpow p384_group G_384 a) t1 /\
     (!P. represents_p384 P t1
          ==> represents_p384 (group_mul p384_group P P) t3)
     ==> represents_p384 (group_zpow p384_group G_384 (&2 * a)) t3`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * a:int = a + a`; GSYM HMB_ZPOW_ADD] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let BM_ADD_TOP = prove
 (`!u j t1 t2 t3.
     2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ j < 7 /\
     represents_p384
      (group_zpow p384_group G_384 (&2 * bm_acc u j)) t1 /\
     represents2_p384
      (group_zpow p384_group G_384 (hmb_comb u 7 (6 - j))) t2 /\
     (!P1 P2. represents_p384 P1 t1 /\ represents2_p384 P2 t2 /\
              ~(P1 = P2)
              ==> represents_p384 (group_mul p384_group P1 P2) t3)
     ==> represents_p384
          (group_zpow p384_group G_384 (hmb_acc u (6 - j) 7)) t3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `j:num`] BM_ACC_TOP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM HMB_ZPOW_ADD] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BM_NODOUBLE_TOP THEN ASM_REWRITE_TAC[]);;

let BM_ADD_STEP = prove
 (`!u i m t1 t2 t3.
     2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\ i < 7 /\ m < 7 /\
     represents_p384
      (group_zpow p384_group G_384 (hmb_acc u i (m + 1))) t1 /\
     represents2_p384
      (group_zpow p384_group G_384 (hmb_comb u m i)) t2 /\
     (!P1 P2. represents_p384 P1 t1 /\ represents2_p384 P2 t2 /\
              ~(P1 = P2)
              ==> represents_p384 (group_mul p384_group P1 P2) t3)
     ==> represents_p384
          (group_zpow p384_group G_384 (hmb_acc u i m)) t3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `m:num`] HMB_ACC_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM HMB_ZPOW_ADD] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HMB_NO_DOUBLING_STEP_GROUP THEN
  ASM_REWRITE_TAC[]);;

(* The zeroed accumulator represents the identity, 0 * G.                   *)

let BM_ACC0_REP = prove
 (`!u. represents_p384 (group_zpow p384_group G_384 (bm_acc u 0)) (0,0,0)`,
  GEN_TAC THEN REWRITE_TAC[bm_acc; GROUP_ZPOW_0] THEN
  REWRITE_TAC[represents_p384; P384_GROUP; tripled; montgomery_decode] THEN
  REWRITE_TAC[MULT_CLAUSES; INT_REM_ZERO; weierstrass_of_jacobian] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Negation of a point in Montgomery-Jacobian coordinates (as in           *)
(* p384_montjscalarmul_alt).                                                *)

let BM_REPRESENTS_P384_NEG = prove
 (`!P x y z.
        represents_p384 P (x,y,z)
        ==> P IN group_carrier p384_group
            ==> represents_p384 (group_inv p384_group P)
                   (x,(if y = 0 then 0 else p_384 - y),z)`,
  REWRITE_TAC[represents_p384] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_384`; `ring_neg (integer_mod_ring p_384) (&3)`;
    `&b_384:int`;
    `tripled (montgomery_decode (384,p_384)) (x,y,z)`]
   WEIERSTRASS_OF_JACOBIAN_NEG) THEN
  ASM_REWRITE_TAC[jacobian_point; GSYM nistp384; P384_GROUP; tripled] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384] THEN
    REWRITE_TAC[b_384; IN_INTEGER_MOD_RING_CARRIER; p_384;
                INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[GSYM p_384] THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THEN
    MATCH_MP_TAC MONTGOMERY_DECODE THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[jacobian_neg; INTEGER_MOD_RING_CLAUSES; nistp384] THEN
    REWRITE_TAC[PAIR_EQ] THEN REWRITE_TAC[montgomery_decode] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(--x:int == y) (mod n) ==> (--(a * x) == a * y) (mod n)`) THEN
    REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_LNEG] THEN
    REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    ASM_SIMP_TAC[MOD_LT] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MOD_0] THEN
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; LT_IMP_LE] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The table windows of the routine calls and the selected entries.          *)
(* ------------------------------------------------------------------------- *)

let bm_toff = new_definition
 `bm_toff m = if m = 7 then 0 else 3072 + 6144 * (6 - m)`;;

let bm_tlen = new_definition
 `bm_tlen m = if m = 7 then 3072 else 6144`;;

let bm_win = new_definition
 `bm_win m =
    (num_of_bytelist p384_montjscalarmulbase_alt_table_data DIV
     2 EXP (8 * bm_toff m)) MOD 2 EXP (8 * bm_tlen m)`;;

let BM_TOFF_TLEN = prove
 (`!m. m <= 7 ==> bm_toff m + bm_tlen m <= 46176`,
  REWRITE_TAC[bm_toff; bm_tlen] THEN GEN_TAC THEN COND_CASES_TAC THEN
  ARITH_TAC);;

let BM_WINDOW = prove
 (`!s tab m.
     read (memory :> bytes(tab,46176)) s =
     num_of_bytelist p384_montjscalarmulbase_alt_table_data /\ m <= 7
     ==> read (memory :> bytes(word_add tab (word(bm_toff m)),bm_tlen m)) s =
         bm_win m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[bm_win] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BM_TOFF_TLEN) THEN ARITH_TAC);;

let BM_WIN_XY = prove
 (`!s tab m idx.
     read (memory :> bytes(tab,46176)) s =
     num_of_bytelist p384_montjscalarmulbase_alt_table_data /\
     m <= 7 /\ 96 * (idx + 1) <= bm_tlen m
     ==> (bm_win m DIV 2 EXP (768 * idx)) MOD 2 EXP 384 =
         bignum_from_memory (word_add tab (word(bm_toff m + 96 * idx)),6) s /\
         (bm_win m DIV 2 EXP (768 * idx + 384)) MOD 2 EXP 384 =
         bignum_from_memory
          (word_add tab (word(bm_toff m + 96 * idx + 48)),6) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:x86state`; `tab:int64`; `m:num`] BM_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; READ_COMPONENT_COMPOSE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `768 * idx = 8 * (96 * idx)`;
                ARITH_RULE `384 = 8 * 48`];
    REWRITE_TAC[ARITH_RULE `768 * idx + 384 = 8 * (96 * idx + 48)`;
                ARITH_RULE `384 = 8 * 48`]] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN
  (CONJ_TAC THENL [CONV_TAC WORD_RULE; ASM_ARITH_TAC]));;

let BM_WIN_SEL = prove
 (`!s tab m idx neg.
     read (memory :> bytes(tab,46176)) s =
     num_of_bytelist p384_montjscalarmulbase_alt_table_data /\
     m <= 7 /\ idx < 2 EXP (hmb_teeth m - 1)
     ==> represents2_p384
          (group_zpow p384_group G_384
            (if neg then --(hmb_entry m idx) else hmb_entry m idx))
          (bm_comb_sel (bm_win m) (idx + 1) (if neg then 1 else 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `96 * (idx + 1) <= bm_tlen m` ASSUME_TAC THENL
   [UNDISCH_TAC `idx < 2 EXP (hmb_teeth m - 1)` THEN
    REWRITE_TAC[bm_tlen; hmb_teeth] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`s:x86state`; `tab:int64`; `m:num`; `idx:num`] BM_WIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[bm_comb_sel; ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `represents2_p384 (group_zpow p384_group G_384 (hmb_entry m idx))
     (bignum_from_memory (word_add tab (word(bm_toff m + 96 * idx)),6) s,
      bignum_from_memory (word_add tab (word(bm_toff m + 96 * idx + 48)),6) s) /\
    ~(bignum_from_memory (word_add tab (word(bm_toff m + 96 * idx + 48)),6) s =
      0)`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP P384_MONTJSCALARMULBASE_ALT_TABLE_LEMMA) THEN
    ASM_CASES_TAC `m = 7` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REWRITE_TAC[bm_toff; ADD_CLAUSES] THEN
      DISCH_THEN(MP_TAC o SPEC `idx:num` o CONJUNCT1) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `idx < 2 EXP (hmb_teeth 7 - 1)` THEN
      REWRITE_TAC[hmb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      ASM_REWRITE_TAC[bm_toff; GSYM ADD_ASSOC] THEN
      DISCH_THEN(MP_TAC o SPEC `m:num` o CONJUNCT1 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `idx:num`) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `idx < 2 EXP (hmb_teeth m - 1)` THEN
      ASM_REWRITE_TAC[hmb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC];
    ALL_TAC] THEN
  SPEC_TAC
   (`bignum_from_memory (word_add tab (word(bm_toff m + 96 * idx + 48)),6) s`,
    `y:num`) THEN
  SPEC_TAC
   (`bignum_from_memory (word_add tab (word(bm_toff m + 96 * idx)),6) s`,
    `x:num`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `neg:bool` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_384] THEN
  SUBGOAL_THEN `((2 EXP 384 + p_384) - y) MOD 2 EXP 384 = p_384 - y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
     [represents2_p384]) THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    MATCH_MP_TAC REPRESENTS2_P384_NEG THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The digits of the comb, from the 7 words of the shifted scalar.          *)
(* ------------------------------------------------------------------------- *)

let BM_WL_CHUNK = prove
 (`!(l:int64 list) a b r.
     (bignum_of_wordlist (APPEND l (CONS a (CONS b r))) DIV
      2 EXP (64 * LENGTH l)) MOD 2 EXP 128 =
     val a + 2 EXP 64 * val b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIGNUM_OF_WORDLIST_APPEND] THEN
  SUBGOAL_THEN
   `(bignum_of_wordlist l +
     2 EXP (64 * LENGTH l) * bignum_of_wordlist (CONS a (CONS b r))) DIV
    2 EXP (64 * LENGTH l) =
    bignum_of_wordlist (CONS a (CONS b r))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `bignum_of_wordlist (l:int64 list)` THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_BOUND_LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `bignum_of_wordlist (r:int64 list)` THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND_64) THEN MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let BM_VAL_IMP_WORD = prove
 (`!(t:int64) n. val t = n ==> t = word n`,
  MESON_TAC[WORD_VAL]);;

(* The digit of block m at comb iteration 6 - j: the gathered window starts *)
(* at bit r of scalar word q, 64 * q + r = 6 + 49 * m.                      *)

let bm_digit_qr m = let p = 6 + 49 * m in (p / 64, p mod 64);;

let BM_DIGIT_LEMMA m =
  let q,r = bm_digit_qr m in
  let hs = map (fun k -> mk_var("h"^string_of_int k,`:int64`)) (0--6) in
  let ctm = list_mk_comb(`word_subword:int128->num#num->int64`,
              [list_mk_comb(`word_join:int64->int64->int128`,
                            [el (q+1) hs; el q hs]);
               mk_pair(mk_small_numeral r,`64`)]) in
  let r8t,r9t = if m = 7 then bm_r8_6,bm_r9_6 else bm_r8_7,bm_r9_7 in
  let digth = if m = 7 then BM_DIGIT6 else BM_DIGIT7 in
  let mt = mk_small_numeral m in
  let wl = mk_list(hs,`:int64`) in
  let tm = subst [wl,`wl:int64 list`; mt,`m:num`;
                  vsubst[ctm,`c:int64`] r8t,`r8t:int64`;
                  vsubst[ctm,`c:int64`] r9t,`r9t:int64`]
   `!u j. bignum_of_wordlist wl = 2 EXP j * u /\ j <= 6
          ==> (r8t:int64) = word(hmb_idx u m (6 - j) + 1) /\
              (r9t:int64) = word(if hmb_neg u m (6 - j) then 1 else 0)` in
  let chunkth =
    let l = mk_list(fst(chop_list q hs),`:int64`)
    and rest = mk_list(snd(chop_list (q+2) hs),`:int64`) in
    CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV)
     (REWRITE_RULE[APPEND]
       (ISPECL [l; el q hs; el (q+1) hs; rest] BM_WL_CHUNK)) in
  prove(tm,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   CONJ_TAC THEN MATCH_MP_TAC BM_VAL_IMP_WORD THEN
   REWRITE_TAC[INST [ctm,`c:int64`] digth] THEN
   W(fun _ ->
   MP_TAC(SPECL [mk_comb(`bignum_of_wordlist`,wl); `u:num`; `6 - j`; mt;
                 el q hs; el (q+1) hs;
                 mk_small_numeral q; mk_small_numeral r] BM_DWIN_HMB) THEN
   REWRITE_TAC[chunkth; hmb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `6 - (6 - j) = j` (fun th -> REWRITE_TAC[th]) THEN
     ASM_ARITH_TAC;
     DISCH_THEN SUBST1_TAC] THEN
   MP_TAC(SPECL [`u:num`; mt; `6 - j`] BM_DIGIT_HMB) THEN
   REWRITE_TAC[hmb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[]));;

let BM_DIGIT_THMS = map BM_DIGIT_LEMMA (0--7);;

(* ------------------------------------------------------------------------- *)
(* After the loop: the fix-up addition of -G, the select by the parity and  *)
(* the conditional negation by the fold.                                    *)
(* ------------------------------------------------------------------------- *)

let BM_GROUP_INV_G = prove
 (`group_inv p384_group G_384 = group_zpow p384_group G_384 (-- &1)`,
  SIMP_TAC[GROUP_ZPOW_NEG; GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_384]);;

let BM_FIXUP_STEP = prove
 (`!u t1 t2 t3.
     2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382 /\
     represents_p384 (group_zpow p384_group G_384 (hmb_acc u 0 0)) t1 /\
     represents2_p384 (group_inv p384_group G_384) t2 /\
     (!P1 P2. represents_p384 P1 t1 /\ represents2_p384 P2 t2 /\
              ~(P1 = P2)
              ==> represents_p384 (group_mul p384_group P1 P2) t3)
     ==> represents_p384
          (group_zpow p384_group G_384 (hmb_acc u 0 0 - &1)) t3`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `a - &1:int = a + -- &1`; GSYM HMB_ZPOW_ADD] THEN
  REWRITE_TAC[GSYM BM_GROUP_INV_G] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[BM_GROUP_INV_G] THEN
  MATCH_MP_TAC HMB_NO_DOUBLING_FIXUP_GROUP THEN ASM_REWRITE_TAC[]);;

let BM_SELECT_KF = prove
 (`!n u t a.
     hmb_u n = u /\
     represents_p384 (group_zpow p384_group G_384 (hmb_acc u 0 0)) a /\
     represents_p384 (group_zpow p384_group G_384 (hmb_acc u 0 0 - &1)) t
     ==> represents_p384 (group_zpow p384_group G_384 (&(hmb_kf n)))
          (if hmb_even n then t else a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[HMB_ACC_FINAL; HMB_KODD_ALT; GSYM INT_OF_NUM_ADD] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[INT_ARITH `(x + &1) - &1:int = x`; INT_ADD_RID] THEN
  MESON_TAC[]);;

let BM_FINAL = prove
 (`!n x y z.
     represents_p384 (group_zpow p384_group G_384 (&(hmb_kf n))) (x,y,z)
     ==> represents_p384 (group_pow p384_group G_384 n)
          (x,(if hmb_fold n then (if y = 0 then 0 else p_384 - y) else y),z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow p384_group G_384 n =
    group_zpow p384_group G_384
     (if hmb_fold n then --(&(hmb_kf n)) else &(hmb_kf n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM GROUP_NPOW; HMB_ZPOW_EQ] THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN REWRITE_TAC[HMB_FOLD_CONG];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_384] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BM_REPRESENTS_P384_NEG) THEN
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_384]);;

(* The scalar word u = kf DIV 2 + 2^384 from the words of kf.               *)

let BM_SHIFT1 = prove
 (`!s0 s1 s2 s3 s4 s5:int64.
     bignum_of_wordlist
      [word_subword (word_join s1 s0:int128) (1,64);
       word_subword (word_join s2 s1:int128) (1,64);
       word_subword (word_join s3 s2:int128) (1,64);
       word_subword (word_join s4 s3:int128) (1,64);
       word_subword (word_join s5 s4:int128) (1,64);
       word_ushr s5 1; word 1] =
     bignum_of_wordlist [s0; s1; s2; s3; s4; s5] DIV 2 + 2 EXP 384`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [word_subword (word_join s1 s0:int128) (1,64);
      word_subword (word_join s2 s1:int128) (1,64);
      word_subword (word_join s3 s2:int128) (1,64);
      word_subword (word_join s4 s3:int128) (1,64);
      word_subword (word_join s5 s4:int128) (1,64);
      word_ushr s5 1] =
    bignum_of_wordlist [s0; s1; s2; s3; s4; s5] DIV 2`
  (SUBST1_TAC o SYM) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(s0:int64) MOD 2` THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_1] THEN ARITH_TAC]);;

(* The even mask from the low word of kf.                                   *)

let BM_EVEN_WORD = prove
 (`!(f0:int64) l.
     EVEN(bignum_of_wordlist (CONS f0 l)) <=> ~bit 0 f0`,
  REWRITE_TAC[bignum_of_wordlist; EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH] THEN
  REWRITE_TAC[BIT_LSB; NOT_ODD]);;

(* ------------------------------------------------------------------------- *)
(* The main correctness proof of the comb (generic part, also used for      *)
(* p384_montjscalarmulbase_alt and p384_montjscalarmulbase).                        *)
(* ------------------------------------------------------------------------- *)

(* The routine calls, at the routine entry after the call instruction.      *)

(* The two routine calls, for a code (tmc', EXEC) whose routines blob is   *)
(* at offset 0xb8b, JDOUBLESEL at blob offset 0, JMIXADDSEL at jmoff.      *)
(* Applied at the routine entry, just after the call instruction.          *)

let bm_call_tacs (tmc',execth,routines_mc,jdth,jmth) =
  let prep th = CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
    (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory] th) in
  X86_SUBROUTINE_SIM_TAC (tmc',execth,0xb8b,routines_mc,prep jdth)
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 6)) s,
     read(memory :> bytes(word_add (read RSI s) (word 48),8 * 6)) s,
     read(memory :> bytes(word_add (read RSI s) (word 96),8 * 6)) s`;
    `read RDX s`; `read RCX s`; `read(memory :> bytes(read RCX s,3072)) s`;
    `read R8 s`; `read R9 s`;
    `pc + 0xb8b`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`],
  X86_SUBROUTINE_SIM_TAC (tmc',execth,0xb8b,routines_mc,prep jmth)
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 6)) s,
     read(memory :> bytes(word_add (read RSI s) (word 48),8 * 6)) s,
     read(memory :> bytes(word_add (read RSI s) (word 96),8 * 6)) s`;
    `read RDX s`;
    `read(memory :> bytes(read RDX s,8 * 6)) s,
     read(memory :> bytes(word_add (read RDX s) (word 48),8 * 6)) s`;
    `read RCX s`; `read(memory :> bytes(read RCX s,6144)) s`;
    `read R8 s`; `read R9 s`;
    `pc + 0xb8b`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* The table window of block m in memory, as a closed term.                 *)

let bm_window_th m =
  GEN `s:x86state`
   (REWRITE_RULE[WORD_ADD_0]
     (CONV_RULE NUM_REDUCE_CONV
       (REWRITE_RULE[bm_toff; bm_tlen]
         (SPECL [`s:x86state`; `word tables:int64`; mk_small_numeral m]
                BM_WINDOW))));;

(* The stack frame, relative to stackpointer = the RSP of the main code     *)
(* minus 504 (the routines use up to 504 bytes below the main RSP):         *)
(*   504 acc (x,y,z); 648 the selected entry (x,y); 744 the fix-up sum;    *)
(*   888 the scalar word (7 words); 944 res; 952 even mask; 960 fold.     *)

let bm_acc_rd =
 `read (memory :> bytes(word_add stackpointer (word 504),8 * 6)) s,
  read (memory :> bytes(word_add stackpointer (word 552),8 * 6)) s,
  read (memory :> bytes(word_add stackpointer (word 600),8 * 6)) s`;;

let bm_tab_rd =
 `read (memory :> bytes(word_add stackpointer (word 648),8 * 6)) s,
  read (memory :> bytes(word_add stackpointer (word 696),8 * 6)) s`;;

let bm_common =
 `read (memory :> bytes(word tables,46176)) s =
  num_of_bytelist p384_montjscalarmulbase_alt_table_data /\
  read RSP s = word_add stackpointer (word 504) /\
  read R12 s = word tables /\
  read R13 s = word(7 - j) /\
  read (memory :> bytes64 (word_add stackpointer (word 944))) s = res /\
  read (memory :> bytes64 (word_add stackpointer (word 952))) s =
  (if hmb_even n then word 18446744073709551615 else word 0) /\
  read (memory :> bytes64 (word_add stackpointer (word 960))) s =
  (if hmb_fold n then word 18446744073709551615 else word 0) /\
  read (memory :> bytes(word_add stackpointer (word 888),8 * 7)) s =
  2 EXP j * u`;;

let bm_rep a =
  list_mk_comb(`represents_p384`,
   [mk_comb(`group_zpow p384_group G_384`,a); bm_acc_rd]);;

let bm_rep2 a =
  list_mk_comb(`represents2_p384`,
   [mk_comb(`group_zpow p384_group G_384`,a); bm_tab_rd]);;

let bm_main_inv =
  list_mk_abs([`j:num`; `s:x86state`],
   list_mk_conj(conjuncts bm_common @ [bm_rep `bm_acc u j`]));;

let bm_main_pq =
  list_mk_abs([`j:num`; `s:x86state`],
   mk_conj(list_mk_conj(conjuncts bm_common @ [bm_rep `bm_acc u j`]),
           `read ZF s <=> j = 7`));;

(* The state after routine call c = 0, ..., 8 of a loop iteration j:       *)
(* call 0 doubles and selects block 7, call c = 1..7 adds block 8 - c and *)
(* selects block 7 - c, call 8 adds block 0.                               *)

let bm_ret = [0x2af; 0x358; 0x401; 0x4aa; 0x553; 0x5fc; 0x6a5; 0x74e; 0x76c];;

let bm_accval c =
  if c = 0 then `&2 * bm_acc u j`
  else list_mk_comb(`hmb_acc`,[`u:num`; `6 - j`; mk_small_numeral(8 - c)]);;

let bm_mid c =
  let tabrep =
    if c <= 7 then
      [bm_rep2(list_mk_comb(`hmb_comb`,
                [`u:num`; mk_small_numeral(7 - c); `6 - j`]))]
    else [] in
  mk_abs(`s:x86state`,
    list_mk_conj(conjuncts bm_common @ [bm_rep(bm_accval c)] @ tabrep));;

(* ------------------------------------------------------------------------- *)
(* Tactics for one routine call of the loop body.                            *)
(* ------------------------------------------------------------------------- *)

let BM_ABBREV_READS_TAC sv l =
  MAP_EVERY (fun (v,a) ->
    ABBREV_TAC(mk_eq(mk_var(v,`:num`),
      subst [mk_small_numeral a,`a:num`; sv,`s:x86state`]
       `read (memory :> bytes(word_add stackpointer (word a),8 * 6)) s`))) l;;

let BM_DIGIT_FIX_TAC m =
  let th = INST (map (fun k -> mk_var("h_"^string_of_int k,`:int64`),
                               mk_var("h"^string_of_int k,`:int64`)) (0--6))
                (el m BM_DIGIT_THMS) in
  MP_TAC(SPECL [`u:num`; `j:num`] th) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th]) THEN
                       RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 th]));;

let BM_VAL_WORD_COND = prove
 (`!b. val(word(if b then 1 else 0):int64) = if b then 1 else 0`,
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[VAL_WORD_0; VAL_WORD_1]);;

let BM_VAL_WORD_IDX = prove
 (`!u m i. m <= 7 ==> val(word(hmb_idx u m i + 1):int64) = hmb_idx u m i + 1 /\
                      hmb_idx u m i + 1 <= 2 EXP (hmb_teeth m - 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASSUME_TAC(SPECL [`u:num`; `m:num`; `i:num`] HMB_IDX_BOUND) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
  TRANS_TAC LET_TRANS `2 EXP (hmb_teeth m - 1)` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LT_EXP; hmb_teeth] THEN ARITH_TAC);;

(* The bound val bf <= 2 EXP (T - 1) needed by the routine call.            *)

let BM_IDX_BOUND_TAC m =
  let mt = mk_small_numeral m in
  let th = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[hmb_teeth]
             (MP (SPECL [`u:num`; mt; `6 - j`] BM_VAL_WORD_IDX)
                 (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool` mt `7`))))) in
  let th1,th2 = CONJ_PAIR th in
  ASSUME_TAC(CONV_RULE(LAND_CONV(REWR_CONV(SYM th1))) th2);;

(* The selected entry after call c represents the comb value.               *)

let BM_SEL_REP_TAC m sv =
  let mt = mk_small_numeral m in
  let mle = EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool` mt `7`)) in
  let decth = CONJ (SPECL [`u:num`; mt; `6 - j`] HMB_IDX_BOUND)
                   (SPECL [`u:num`; mt; `6 - j`] HMB_COMB_ENTRY) in
  let valth = CONJUNCT1(MP (SPECL [`u:num`; mt; `6 - j`] BM_VAL_WORD_IDX) mle) in
  let gl = subst [mt,`m:num`]
   `represents2_p384
     (group_zpow p384_group G_384 (hmb_comb u m (6 - j))) (xu,yu)` in
  SUBGOAL_THEN gl ASSUME_TAC THENL
   [STRIP_ASSUME_TAC decth THEN ASM_REWRITE_TAC[valth; BM_VAL_WORD_COND] THEN
    MATCH_MP_TAC(SPECL [sv; `word tables:int64`] BM_WIN_SEL) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `xu:num,yu:num`))];;

(* The accumulator after call c, from the routine's implication.            *)

let BM_ADD_REP_TAC c =
  let gl = list_mk_comb(`represents_p384`,
             [mk_comb(`group_zpow p384_group G_384`,bm_accval c);
              `(xb,yb,zb):num#num#num`]) in
  let th =
    if c = 1 then
      SPECL [`u:num`; `j:num`; `(xa,ya,za):num#num#num`; `(xt,yt):num#num`;
             `(xb,yb,zb):num#num#num`] BM_ADD_TOP
    else
      CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
       (SPECL [`u:num`; `6 - j`; mk_small_numeral(8 - c);
               `(xa,ya,za):num#num#num`; `(xt,yt):num#num`;
               `(xb,yb,zb):num#num#num`] BM_ADD_STEP) in
  SUBGOAL_THEN gl ASSUME_TAC THENL
   [MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_ARITH_TAC);
    ALL_TAC];;

(* Calls 1..7 of a loop iteration: digit of block m = 7 - c, the routine    *)
(* adding the entry selected by the previous call and selecting block m.    *)

let BM_CHUNK_TAC (execth,jdtac,jmtac) c =
  let m = 7 - c in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_"
   `read (memory :> bytes(word_add stackpointer (word 888),8 * 7)) s0` THEN
  BM_ABBREV_READS_TAC `s0:x86state`
   ["xa",504; "ya",552; "za",600; "xt",648; "yt",696] THEN
  X86_STEPS_TAC execth (1--48) THEN
  BM_DIGIT_FIX_TAC m THEN BM_IDX_BOUND_TAC m THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (bm_window_th m)) THEN
  jmtac 49 THEN
  BM_ABBREV_READS_TAC `s49:x86state`
   ["xb",504; "yb",552; "zb",600; "xu",648; "yu",696] THEN
  BM_SEL_REP_TAC m `s49:x86state` THEN
  BM_ADD_REP_TAC c THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* Call 8: the addition of the entry of block 0 (selecting nothing).        *)

let BM_CHUNK8_TAC (execth,jdtac,jmtac) =
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_"
   `read (memory :> bytes(word_add stackpointer (word 888),8 * 7)) s0` THEN
  BM_ABBREV_READS_TAC `s0:x86state`
   ["xa",504; "ya",552; "za",600; "xt",648; "yt",696] THEN
  X86_STEPS_TAC execth (1--7) THEN
  jmtac 8 THEN
  BM_ABBREV_READS_TAC `s8:x86state` ["xb",504; "yb",552; "zb",600] THEN
  BM_ADD_REP_TAC 8 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* Accumulating steps that never accumulate RSP, R12 or R13.                *)

let BM_ACCSTEPS_TAC execth anums snums =
  MAP_EVERY (fun n ->
    let s = "s"^string_of_int n in
    X86_SINGLE_STEP_TAC execth s THEN
    (if mem n anums then
       TRY(ACCUMULATEX_ARITH_TAC [`RSP`; `R12`; `R13`] s THEN CLARIFY_TAC)
     else ALL_TAC)) snums;;

let BM_SHIFT_BOUND = prove
 (`!j u. j <= 6 /\ u < 2 EXP 384 + 2 EXP 382 ==> 2 * (2 EXP j * u) < 2 EXP 448`,
  REPEAT STRIP_TAC THEN TRANS_TAC LET_TRANS `2 * (2 EXP 6 * u)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL; LE_MULT_RCANCEL; LE_EXP] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `u < 2 EXP 384 + 2 EXP 382` THEN ARITH_TAC]);;

(* The end of the loop body: the scalar word doubled, the counter.          *)

let BM_CHUNK9_TAC (execth,jdtac,jmtac) =
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_"
   `read (memory :> bytes(word_add stackpointer (word 888),8 * 7)) s0` THEN
  BM_ABBREV_READS_TAC `s0:x86state` ["xa",504; "ya",552; "za",600] THEN
  BM_ACCSTEPS_TAC execth [2;5;8;11;14;17;20] (1--22) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[BM_ACC_NEXT] THEN
  SUBGOAL_THEN `word_sub (word (7 - j)) (word 1):int64 = word (7 - (j + 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `7 - (j + 1) = (7 - j) - 1`] THEN
    MATCH_MP_TAC WORD_SUB2 THEN ASM_ARITH_TAC;
    REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 EXP (j + 1) * u = 2 * bignum_of_wordlist
                    [h_0; h_1; h_2; h_3; h_4; h_5; h_6]`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
      MP_TAC(ISPEC `[sum_s2; sum_s5; sum_s8; sum_s11; sum_s14; sum_s17;
                     sum_s20]:int64 list` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
      REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[REAL_POS];
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BM_SHIFT_BOUND THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REAL_INTEGER_TAC;
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `7 - (j + 1) < 2 EXP 64`
     (fun th -> SIMP_TAC[MOD_LT; th]) THENL
     [CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ASM_ARITH_TAC]];;

(* Call 0: the digit of block 7 and the doubling, selecting block 7.        *)

let BM_CHUNK0_TAC (execth,jdtac,jmtac) =
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_"
   `read (memory :> bytes(word_add stackpointer (word 888),8 * 7)) s0` THEN
  BM_ABBREV_READS_TAC `s0:x86state` ["xa",504; "ya",552; "za",600] THEN
  X86_STEPS_TAC execth (1--43) THEN
  BM_DIGIT_FIX_TAC 7 THEN BM_IDX_BOUND_TAC 7 THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (bm_window_th 7)) THEN
  jdtac 44 THEN
  BM_ABBREV_READS_TAC `s44:x86state`
   ["xb",504; "yb",552; "zb",600; "xu",648; "yu",696] THEN
  BM_SEL_REP_TAC 7 `s44:x86state` THEN
  SUBGOAL_THEN
   `represents_p384 (group_zpow p384_group G_384 (&2 * bm_acc u j))
     (xb,yb,zb)` ASSUME_TAC THENL
   [MATCH_MP_TAC BM_DOUBLE_STEP THEN EXISTS_TAC `(xa,ya,za):num#num#num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* The loop body: the 9 routine calls, then the doubling of the scalar word.*)

let BM_BODY_TAC cfg =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MAP_EVERY (fun c ->
    ENSURES_SEQUENCE_TAC
     (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral(el c bm_ret)))
     (bm_mid c) THEN
    CONJ_TAC THENL
     [if c = 0 then BM_CHUNK0_TAC cfg
      else if c = 8 then BM_CHUNK8_TAC cfg
      else BM_CHUNK_TAC cfg c;
      ALL_TAC])
   (0--8) THEN
  BM_CHUNK9_TAC cfg;;

(* The back edge of the loop.                                               *)

let BM_BACKEDGE_TAC (execth,jdtac,jmtac) =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  BM_ABBREV_READS_TAC `s0:x86state` ["xa",504; "ya",552; "za",600] THEN
  X86_STEPS_TAC execth (1--1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* After the loop: -G, the fix-up call, the select and the negation.         *)
(* ------------------------------------------------------------------------- *)

let BM_WORD_AND_ONES = prove
 (`!x:int64. word_and x (word 18446744073709551615) = x`,
  CONV_TAC WORD_BLAST);;

(* The final mathematics, the selected point having prefix sp (xc or xa).  *)

let BM_TAIL_MATH_TAC sp =
  let yv = mk_var("y"^sp,`:num`) in
  let ywl = mk_list(map (fun k -> mk_var("y"^sp^"_"^string_of_int k,`:int64`))
                        (0--5),`:int64`) in
  REWRITE_TAC[bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `u:num`; `(xc,yc,zc):num#num#num`;
                `(xa,ya,za):num#num#num`] BM_SELECT_KF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP BM_FINAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN
  REWRITE_TAC[WORD_AND_0; BM_WORD_AND_ONES; VAL_WORD_0; VAL_EQ_0;
              WORD_NEG_EQ_0; WORD_BITVAL_EQ_0; COND_SWAP] THEN
  REWRITE_TAC[WORD_OR_EQ_0; GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC ywl BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  ASM_CASES_TAC (mk_eq(yv,`0`)) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool` yv `p_384`) ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `represents_p384 P (x,y,z)`) (concl th) &&
      free_in yv (concl th))) THEN
    SIMP_TAC[represents_p384];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CONG_IMP_EQ THEN
  EXISTS_TAC `2 EXP 384` THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC (mk_binop `(<):num->num->bool` yv `p_384`) THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
  REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = yv &&
    lhs(concl th) = mk_comb(`bignum_of_wordlist`,ywl))) THEN
  REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let BM_EXIT_TAC (execth,jdtac,jmtac) =
  REWRITE_TAC[ARITH_RULE `7 - 7 = 0`] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP P384_MONTJSCALARMULBASE_ALT_TABLE_LEMMA) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  BIGNUM_LDIGITIZE_TAC "gx_"
   `read (memory :> bytes(word_add (word tables) (word 46080),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gy_"
   `read (memory :> bytes(word_add (word tables) (word 46128),8 * 6)) s0` THEN
  BM_ABBREV_READS_TAC `s0:x86state` ["xa",504; "ya",552; "za",600] THEN

  (*** Copy -G to the entry, then add it into the fix-up sum ***)

  X86_STEPS_TAC execth (1--32) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 648),8 * 6)) s32 =
    bignum_of_wordlist [gx_0; gx_1; gx_2; gx_3; gx_4; gx_5] /\
    read (memory :> bytes(word_add stackpointer (word 696),8 * 6)) s32 =
    bignum_of_wordlist [gy_0; gy_1; gy_2; gy_3; gy_4; gy_5]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  jmtac 33 THEN
  BM_ABBREV_READS_TAC `s33:x86state` ["xc",744; "yc",792; "zc",840] THEN
  SUBGOAL_THEN
   `represents_p384 (group_zpow p384_group G_384 (hmb_acc u 0 0))
     (xa,ya,za)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (free_in `bm_acc u 7` o concl)) THEN
    REWRITE_TAC[bm_acc] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `represents_p384
     (group_zpow p384_group G_384 (hmb_acc u 0 0 - &1)) (xc,yc,zc)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BM_FIXUP_STEP THEN
    MAP_EVERY EXISTS_TAC
     [`(xa,ya,za):num#num#num`;
      `(bignum_of_wordlist [gx_0; gx_1; gx_2; gx_3; gx_4; gx_5],
        bignum_of_wordlist [gy_0; gy_1; gy_2; gy_3; gy_4; gy_5]):num#num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (p,a) ->
    BIGNUM_LDIGITIZE_TAC p
     (subst [mk_small_numeral a,`a:num`]
       `read (memory :> bytes(word_add stackpointer (word a),8 * 6)) s33`))
   ["xa_",504; "ya_",552; "za_",600; "xc_",744; "yc_",792; "zc_",840] THEN

  (*** The select by the parity, the negation by the fold, the output ***)

  FIRST_X_ASSUM(MP_TAC o check (free_in `hmb_even n` o concl)) THEN
  COND_CASES_TAC THEN DISCH_TAC THEN
  X86_STEPS_TAC execth (34--89) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `hmb_fold n` o concl)) THEN
  COND_CASES_TAC THEN DISCH_TAC THEN
  BM_ACCSTEPS_TAC execth [111;112;113;114;115;116]
   (90--154) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    BM_TAIL_MATH_TAC
     (if exists (fun (_,th) -> concl th = `hmb_even n`) asl then "c"
      else "a"));;

(* ------------------------------------------------------------------------- *)
(* Before the loop: k = n MOD n_384, then the fold (kf and the fold mask),  *)
(* then the even mask, the scalar word u and the zero accumulator.          *)
(* ------------------------------------------------------------------------- *)

let bm_regs_wl =
 `[read R8 s; read R9 s; read R10 s; read R11 s; read R12 s; read R13 s]`;;

let bm_init_a = mk_abs(`s:x86state`, list_mk_conj
 [`read (memory :> bytes(word tables,46176)) s =
   num_of_bytelist p384_montjscalarmulbase_alt_table_data`;
  `read RSP s = word_add stackpointer (word 504)`;
  `read (memory :> bytes64 (word_add stackpointer (word 944))) s = res`;
  mk_eq(mk_comb(`bignum_of_wordlist`,bm_regs_wl),`n MOD n_384`)]);;

let bm_init_b = mk_abs(`s:x86state`, list_mk_conj
 [`read (memory :> bytes(word tables,46176)) s =
   num_of_bytelist p384_montjscalarmulbase_alt_table_data`;
  `read RSP s = word_add stackpointer (word 504)`;
  `read (memory :> bytes64 (word_add stackpointer (word 944))) s = res`;
  `read (memory :> bytes64 (word_add stackpointer (word 960))) s =
   (if hmb_fold n then word 18446744073709551615 else word 0)`;
  mk_eq(mk_comb(`bignum_of_wordlist`,bm_regs_wl),`hmb_kf n`)]);;

let BM_ABBREV_REGS_TAC p =
  MAP_EVERY (fun (k,r) ->
    ABBREV_TAC(mk_eq(mk_var(p^string_of_int k,`:int64`),
      list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                   [r;`s0:x86state`]))))
   [0,`R8`; 1,`R9`; 2,`R10`; 3,`R11`; 4,`R12`; 5,`R13`];;

let BM_INIT_A_TAC (execth,jdtac,jmtac) =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 6)) s0` THEN
  BM_ACCSTEPS_TAC execth [15;17;19;20;21;22] (1--28) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `carry_s22 <=> n < n_384` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o snd) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `n < 2 EXP (64 * 6)` THEN REWRITE_TAC[n_384] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COND_SWAP] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM NOT_LT] THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

let BM_INIT_B_TAC (execth,jdtac,jmtac) =
  ENSURES_INIT_TAC "s0" THEN BM_ABBREV_REGS_TAC "k_" THEN
  BM_ACCSTEPS_TAC execth
   [2;4;6;8;10;12;16;18;20;22;24;26] (1--33) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_NEG_EQ_0; WORD_BITVAL_EQ_0] THEN
  SUBGOAL_THEN `carry_s12 <=> hmb_fold n` SUBST_ALL_TAC THENL
   [REWRITE_TAC[hmb_fold] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `n MOD n_384`)) THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    REWRITE_TAC[CONJUNCT1 HMB_N384_HALF] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [BOOL_CASES_TAC `hmb_fold n` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[hmb_kf] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n MOD n_384`)) THEN
  SUBGOAL_THEN `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5] < n_384`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[n_384] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~carry_s26` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `carry_s26 <=> n_384 < bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5]`
     SUBST1_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
      REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE; ASSUME
   `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5] < n_384`] THEN
  REWRITE_TAC[n_384; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

let BM_INIT_C_TAC (execth,jdtac,jmtac) =
  ENSURES_INIT_TAC "s0" THEN BM_ABBREV_REGS_TAC "f_" THEN
  X86_STEPS_TAC execth (1--39) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhand(concl th) = `read R12 s39`)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[hmb_even] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `hmb_kf n`)) THEN
    REWRITE_TAC[BM_EVEN_WORD] THEN
    REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_NOT; DIMINDEX_32;
                DIMINDEX_64; ARITH] THEN
    BOOL_CASES_TAC `bit 0 (f_0:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV;
    REWRITE_TAC[EXP; MULT_CLAUSES; BM_SHIFT1] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `hmb_u n`)) THEN
    REWRITE_TAC[hmb_u] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BM_ACC0_REP]];;

let BM_INIT_TAC cfg =
  ENSURES_SEQUENCE_TAC `pc + 0x8d` bm_init_a THEN CONJ_TAC THENL
   [BM_INIT_A_TAC cfg; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x140` bm_init_b THEN CONJ_TAC THENL
   [BM_INIT_B_TAC cfg; BM_INIT_C_TAC cfg];;

(* ------------------------------------------------------------------------- *)
(* The main correctness theorem of the code from pc + 0x11 to pc + 0xb79.   *)
(* ------------------------------------------------------------------------- *)

let BM_OPEN_TAC bldth =
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; bldth] THEN
  BIGNUM_TERMRANGE_TAC `6` `n:num` THEN
  ABBREV_TAC `u = hmb_u n` THEN
  SUBGOAL_THEN `2 EXP 384 <= u /\ u < 2 EXP 384 + 2 EXP 382`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[HMB_U_BOUNDS]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_WHILE_PUP_TAC `7` `pc + 0x21a` `pc + 0x7f5` bm_main_pq THEN
  REPEAT CONJ_TAC;;

let BM_DRIVER_TAC bldth cfg =
  BM_OPEN_TAC bldth THENL
   [ARITH_TAC; BM_INIT_TAC cfg; BM_BODY_TAC cfg; BM_BACKEDGE_TAC cfg;
    BM_EXIT_TAC cfg];;

(* ------------------------------------------------------------------------- *)
(* The main correctness theorem of p384_montjscalarmulbase_alt.                  *)
(* ------------------------------------------------------------------------- *)

let p384_montjscalarmulbase_alt_tmc' =
  SPECL [`pc:num`; `tables:num`] p384_montjscalarmulbase_alt_tmc;;

let bm_correct_goal = `!res scalar n tables pc stackpointer.
        riprel32_within_bounds tables (pc + 0x213) /\
        ALL (nonoverlapping (stackpointer,976))
            [(word pc,0x58ae); (word tables,46176); (res,144); (scalar,48)] /\
        ALL (nonoverlapping (res,144)) [(word pc,0x58ae); (word tables,46176)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_alt_tmc pc tables) /\
                  read RIP s = word(pc + 0x11) /\
                  bytes_loaded s (word tables)
                    p384_montjscalarmulbase_alt_table_data /\
                  read RSP s = word_add stackpointer (word 504) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read RIP s = word (pc + 0xb79) /\
                  represents_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,976)])`;;

let BM_JDSEL_ALT_TAC,BM_JMSEL_ALT_TAC =
  bm_call_tacs
   (p384_montjscalarmulbase_alt_tmc',P384_MONTJSCALARMULBASE_ALT_EXEC,
    p384_montjscalarmulbase_alt_routines_mc,
    P384_MONTJSCALARMULBASE_ALT_JDOUBLESEL,P384_MONTJSCALARMULBASE_ALT_JMIXADDSEL);;

let P384_MONTJSCALARMULBASE_ALT_CORRECT = time prove
 (bm_correct_goal,
  BM_DRIVER_TAC P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA
   (P384_MONTJSCALARMULBASE_ALT_EXEC,BM_JDSEL_ALT_TAC,BM_JMSEL_ALT_TAC));;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_ALT_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 531) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1024),1024))
        [(word pc,LENGTH (p384_montjscalarmulbase_alt_tmc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_montjscalarmulbase_alt_tmc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1024),1032)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_montjscalarmulbase_alt_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_montjscalarmulbase_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 1024),1024)])`,
  REWRITE_TAC[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_ALT_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_ALT_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_ALT_EXEC]
    P384_MONTJSCALARMULBASE_ALT_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 1024);;

(* Bridge equation relating the IBT mc to the trimmed mc, for ADD_IBT_RULE
   on these relocatable (pc- and table-parametrized) mcs. *)

let P384_MONTJSCALARMULBASE_ALT_MC_BRIDGE = prove
 (`!pc tables. p384_montjscalarmulbase_alt_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p384_montjscalarmulbase_alt_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_montjscalarmulbase_alt_mc;
              p384_montjscalarmulbase_alt_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &531:int = &pc + &535`]);;

let LENGTH_P384_MONTJSCALARMULBASE_ALT_MC = prove
 (`!pc tables. LENGTH (p384_montjscalarmulbase_alt_mc pc tables) = 0x58b2`,
  REWRITE_TAC[P384_MONTJSCALARMULBASE_ALT_MC_BRIDGE; LENGTH_APPEND; LENGTH;
              fst P384_MONTJSCALARMULBASE_ALT_EXEC] THEN ARITH_TAC);;

let P384_MONTJSCALARMULBASE_ALT_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 535) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1024),1024))
        [(word pc,LENGTH (p384_montjscalarmulbase_alt_mc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_montjscalarmulbase_alt_mc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1024),1032)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_montjscalarmulbase_alt_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_montjscalarmulbase_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 1024),1024)])`,
  REWRITE_TAC[LENGTH_P384_MONTJSCALARMULBASE_ALT_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_MONTJSCALARMULBASE_ALT_MC_BRIDGE)
    (REWRITE_RULE[fst P384_MONTJSCALARMULBASE_ALT_EXEC]
      P384_MONTJSCALARMULBASE_ALT_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

(* The Windows entry prepends an ABI dispatcher to the standard ABI body:
   it saves rdi, rsi and xmm6-xmm12, calls the standard code and restores
   them. *)

let p384_montjscalarmulbase_alt_windows_mc,_ =
  define_assert_relocs_from_elf
    "p384_montjscalarmulbase_alt_windows_mc"
    "x86/p384/p384_montjscalarmulbase_alt.obj"
    (fun b ADDR -> p384_montjscalarmulbase_alt_body
       [0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
        0x57;                    (* PUSH (% rdi) *)
        0x56;                    (* PUSH (% rsi) *)
        0x48; 0x83; 0xec; 0x78;  (* SUB (% rsp) (Imm8 (word 120)) *)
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
        0x48; 0x89; 0xcf;        (* MOV (% rdi) (% rcx) *)
        0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
        0xe8; 0x2e; 0x00; 0x00; 0x00;
                                 (* CALL (Imm32 (word 46)) *)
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
        0x48; 0x83; 0xc4; 0x78;  (* ADD (% rsp) (Imm8 (word 120)) *)
        0x5e;                    (* POP (% rsi) *)
        0x5f;                    (* POP (% rdi) *)
        0xc3]                    (* RET *)
       b ADDR);;

let p384_montjscalarmulbase_alt_windows_tmc =
  define_trimmed "p384_montjscalarmulbase_alt_windows_tmc"
                 p384_montjscalarmulbase_alt_windows_mc;;

let WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC =
  X86_MK_EXEC_RULE p384_montjscalarmulbase_alt_windows_tmc;;

(* The standard ABI subroutine with the SIMD part of its frame made precise,
   as needed for the Windows wrapper, which must preserve xmm6-xmm12. *)

let BM_STD_CALL_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 531) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1024),1024))
        [(word pc,LENGTH (p384_montjscalarmulbase_alt_tmc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_montjscalarmulbase_alt_tmc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1024),1032)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_montjscalarmulbase_alt_tmc pc tables) /\
              read RIP s = word pc /\
              read (memory :> bytes(word tables,46176)) s =
              num_of_bytelist p384_montjscalarmulbase_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
          MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
          MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                     ZMM8; ZMM9; ZMM10; ZMM11; ZMM12] ,,
          MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 1024),1024)])`,
  REWRITE_TAC[fst P384_MONTJSCALARMULBASE_ALT_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_ALT_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_ALT_EXEC]
    P384_MONTJSCALARMULBASE_ALT_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 1024);;

let P384_MONTJSCALARMULBASE_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 633) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1168),1168))
        [(word pc,LENGTH (p384_montjscalarmulbase_alt_windows_tmc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_montjscalarmulbase_alt_windows_tmc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1168),1176)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_montjscalarmulbase_alt_windows_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_montjscalarmulbase_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :>
                     bytes(word_sub stackpointer (word 1168),1168)])`,
  REWRITE_TAC[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC] THEN
  REPLICATE_TAC 5 GEN_TAC THEN WORD_FORALL_OFFSET_TAC 1168 THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  ENSURES_PRESERVED_TAC "init_xmm6" `ZMM6 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm7" `ZMM7 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm8" `ZMM8 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm9" `ZMM9 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm10" `ZMM10 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm11" `ZMM11 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm12" `ZMM12 :> bottomhalf :> bottomhalf` THEN
  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM [YMM6; YMM7; YMM8; YMM9; YMM10; YMM11; YMM12]) THEN
  GHOST_INTRO_TAC `init_ymm6:int256` `read YMM6` THEN
  GHOST_INTRO_TAC `init_ymm7:int256` `read YMM7` THEN
  GHOST_INTRO_TAC `init_ymm8:int256` `read YMM8` THEN
  GHOST_INTRO_TAC `init_ymm9:int256` `read YMM9` THEN
  GHOST_INTRO_TAC `init_ymm10:int256` `read YMM10` THEN
  GHOST_INTRO_TAC `init_ymm11:int256` `read YMM11` THEN
  GHOST_INTRO_TAC `init_ymm12:int256` `read YMM12` THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC (1--13) THEN
  X86_SUBROUTINE_SIM_TAC
    (p384_montjscalarmulbase_alt_windows_tmc,
     WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC,
     0x66,p384_montjscalarmulbase_alt_tmc,BM_STD_CALL_CORRECT)
    [`read RDI s`; `read RSI s`;
     `read (memory :> bytes (read RSI s,8 * 6)) s`; `tables:num`;
     `pc + 0x66`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
    14 THEN
  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s14`;
    `ymm7_epilog = read YMM7 s14`;
    `ymm8_epilog = read YMM8 s14`;
    `ymm9_epilog = read YMM9 s14`;
    `ymm10_epilog = read YMM10 s14`;
    `ymm11_epilog = read YMM11 s14`;
    `ymm12_epilog = read YMM12 s14`] THEN
  X86_STEPS_TAC WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC (15--25) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let P384_MONTJSCALARMULBASE_ALT_WINDOWS_MC_BRIDGE = prove
 (`!pc tables. p384_montjscalarmulbase_alt_windows_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p384_montjscalarmulbase_alt_windows_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_montjscalarmulbase_alt_windows_mc;
              p384_montjscalarmulbase_alt_windows_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &633:int = &pc + &637`]);;

let LENGTH_P384_MONTJSCALARMULBASE_ALT_WINDOWS_MC = prove
 (`!pc tables.
     LENGTH (p384_montjscalarmulbase_alt_windows_mc pc tables) = 0x5918`,
  REWRITE_TAC[P384_MONTJSCALARMULBASE_ALT_WINDOWS_MC_BRIDGE; LENGTH_APPEND;
              LENGTH; fst WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC] THEN
  ARITH_TAC);;

let P384_MONTJSCALARMULBASE_ALT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 637) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1168),1168))
        [(word pc,LENGTH (p384_montjscalarmulbase_alt_windows_mc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_montjscalarmulbase_alt_windows_mc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1168),1176)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_montjscalarmulbase_alt_windows_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_montjscalarmulbase_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,6) s = n)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              represents_p384 (group_pow p384_group G_384 n)
                   (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :>
                     bytes(word_sub stackpointer (word 1168),1168)])`,
  REWRITE_TAC[LENGTH_P384_MONTJSCALARMULBASE_ALT_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_MONTJSCALARMULBASE_ALT_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC]
      P384_MONTJSCALARMULBASE_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the comb main code (generic part,    *)
(* part, used for p384_montjscalarmulbase_alt and p384_montjscalarmulbase).          *)
(* ------------------------------------------------------------------------- *)

(* A routine call in the safety proof, at the routine entry after the call  *)
(* instruction; th_name labels the callee safety theorem.                   *)

let BM_SAFE_CALL_TAC (tmc',execth,routines_mc) allowed th_name n =
  REMOVE_THEN th_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (tmc',execth,0xb8b,routines_mc,safety_th)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `read RDX s`;
       `read RCX s`; `read R8 s`; `read R9 s`;
       `pc + 0xb8b`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]
      n THENL
     [EXISTS_E2_TAC(ref allowed); LABEL_TAC th_name safety_th]);;

(* The RIP after the jne closing the loop, counted down in r13 from 7:      *)
(* back to the loop head unless i + 1 = 7 (as in the old basemul proof).    *)

let BM_LOOP_PC_TAC k =
  let tm = subst [k,`k:num`]
    `~(val (word_sub (word (k - i)) (word 1):int64) = 0) <=> i + 1 < k` in
  fun i ->
    let tm' = subst [i,`i:num`] tm in
    SUBGOAL_THEN tm' SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1] THEN
      W(fun (asl,w) ->
        let t = lhand(rand(lhand w)) in
        SUBGOAL_THEN (mk_eq(t,rand(rand t))) SUBST1_TAC) THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN REFL_TAC];;

let BM_COUNTER_TAC =
  IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];;

let bm_safe_inv =
 `\i s. read RSP s = word_add stackpointer (word 504) /\
        read R12 s = word tables /\
        read R13 s = word(7 - i) /\
        read (memory :> bytes64 (word_add stackpointer (word 944))) s = res`;;

let bm_f_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
    APPEND (f_ev_post scalar res tables pc stackpointer)
     (APPEND
       (ENUMERATEL 7 (\i. f_ev_body scalar res tables pc stackpointer i))
       (f_ev_pre scalar res tables pc stackpointer))
    :(uarch_event)list`;;

let bm_body_allowed =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `i:num`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

let bm_post_allowed =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

(* The whole safety proof, for code (tmc', EXEC, routines blob), table      *)
(* bytes-loaded lemma bldth and the callee safety theorems jdth, jmth.      *)

let BM_SAFE_TAC (tmc',execth,routines_mc) bldth jdth jmth =
  let call = BM_SAFE_CALL_TAC (tmc',execth,routines_mc) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC jdth "H_JD_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC jmth "H_JM_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC bm_f_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; ALL; fst execth] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; bldth] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `7` `pc + 0x21a` `pc + 0x7fb` bm_safe_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Before the loop ***)

    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC execth (1--100) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
       lhand(concl th) = `read R12 s100`)) THEN
    IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body: the 9 routine calls, the scalar word, the jne ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC execth (1--43) THEN
    call bm_body_allowed "H_JD_SAFE" 44 THEN
    MAP_EVERY (fun c ->
      let b = 45 + 49 * (c - 1) in
      X86_STEPS_TAC execth (b--(b+47)) THEN
      call bm_body_allowed "H_JM_SAFE" (b+48)) (1--7) THEN
    X86_STEPS_TAC execth (388--394) THEN
    call bm_body_allowed "H_JM_SAFE" 395 THEN
    X86_STEPS_TAC execth (396--418) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [BM_LOOP_PC_TAC `7` `i:num`; ALL_TAC] THEN
    CONJ_TAC THENL [BM_COUNTER_TAC; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** After the loop ***)

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC execth (1--31) THEN
    call bm_post_allowed "H_JM_SAFE" 32 THEN
    X86_STEPS_TAC execth (33--153) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC];;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the two local routines (the            *)
(* routines blob), generic part, as in p384_jscalarmulbase_alt. Each         *)
(* routine is simulated instruction by instruction from its entry to         *)
(* its return, the calls of the local field operations being simulated       *)
(* with their safety theorems. No address and no branch depends on bf        *)
(* or neg: the scan loads every table entry and bf only enters the           *)
(* masks.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The variables allowed in the event traces passed to the callees.        *)

let cb_safe_allowed = ref
  [`p3:int64`; `p1:int64`; `p2:int64`; `out:int64`; `win:int64`;
   `pc:num`; `stackpointer:int64`; `returnaddress:int64`];;

(* Simulate a call of the local routine at blob offset off at step n, with *)
(* the callee safety theorem in the assumption assump_name.                *)

let CB_SAFE_CALL_TAC mc exec off subtmc args assump_name n =
  REMOVE_THEN assump_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (mc,exec,off,subtmc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off);
        `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]) n
    THENL [EXISTS_E2_TAC cb_safe_allowed; LABEL_TAC assump_name safety_th]);;

(* The number n of the current state sn, from its RIP assumption.          *)

let cb_safe_state_num (asl,w) =
  let th = snd(find (fun (_,th) ->
    can (term_match [] `read RIP s = a`) (concl th)) asl) in
  let sv = rand(lhand(concl th)) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

(* Step from the current state until RIP = stop, simulating a call with the *)
(* tactic paired with the callee entry address whenever RIP reaches it.    *)

let CB_SAFE_RUN_TAC exec calls stop =
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = cb_safe_state_num (asl,w) in
    let tac = match List.filter (fun (r',_) -> r' = r) calls with
        (_,t)::_ -> t (n+1)
      | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop) (asl,w) in
  loop;;

(* The whole proof for a routine with a frame of the given size below the  *)
(* return address. The f_events of the statement takes the entry stack    *)
(* pointer; it is expressed through f_ev_body of the frame bottom, which   *)
(* is the stack pointer variable after WORD_FORALL_OFFSET_TAC.             *)

let CB_SAFE_ROUTINE_TAC exec callees calls frame =
  MAP_EVERY (fun (th,nm) -> ASSUME_CALLEE_SAFETY_TAILED_TAC th nm) callees THEN
  CONCRETIZE_F_EVENTS_TAC
   (subst [mk_small_numeral frame,`n:num`]
     `\(p3:int64) (p1:int64) (p2:int64) (win:int64) (pc:num)
       (stackpointer:int64) (returnaddress:int64).
        f_ev_body p3 p1 p2 win pc (word_sub stackpointer (word n))
          returnaddress :(uarch_event)list`) THEN
  META_EXISTS_TAC THEN
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  CB_SAFE_RUN_TAC exec calls `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* Constant-time and memory safety of the two local routines of
   p384_montjscalarmulbase_alt. *)

(* The local copies of the field operations, sharpened in the same way as
   the correctness theorems used for the calls. *)

let MCB_LOCAL_MONTMUL_P384_ALT_SAFE = time
  (X86_SIMD_SHARPEN_RULE BIGNUM_MONTMUL_P384_ALT_NOIBT_SUBROUTINE_SAFE)
  (X86_PROMOTE_RETURN_STACK_TAC bignum_montmul_p384_alt_tmc
     BIGNUM_MONTMUL_P384_ALT_SAFE `[RBX; RBP; R12; R13; R14; R15]` 48 THEN
   DISCHARGE_SAFETY_PROPERTY_TAC);;

let MCB_LOCAL_MONTSQR_P384_ALT_SAFE = time
  (X86_SIMD_SHARPEN_RULE BIGNUM_MONTSQR_P384_ALT_NOIBT_SUBROUTINE_SAFE)
  (X86_PROMOTE_RETURN_STACK_TAC bignum_montsqr_p384_alt_tmc
     BIGNUM_MONTSQR_P384_ALT_SAFE `[RBX; RBP; R12; R13; R14; R15]` 48 THEN
   DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The calls: bignum_montmul_p384_alt at blob offset 0x4422 and
   bignum_montsqr_p384_alt at 0x4913. *)

let MCB_ALT_SAFE_CALLS =
  let mc = p384_montjscalarmulbase_alt_routines_mc
  and ex = P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC
  and entry off =
    mk_comb(`word:num->int64`,
      mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off)) in
  [entry 0x4422,
   CB_SAFE_CALL_TAC mc ex 0x4422 bignum_montmul_p384_alt_tmc
     [`read RDI s`; `read RSI s`; `read RDX s`] "H_MUL_SAFE";
   entry 0x4913,
   CB_SAFE_CALL_TAC mc ex 0x4913 bignum_montsqr_p384_alt_tmc
     [`read RDI s`; `read RSI s`] "H_SQR_SAFE"];;

let MCB_ALT_SAFE_CALLEES =
  [MCB_LOCAL_MONTMUL_P384_ALT_SAFE,"H_MUL_SAFE";
   MCB_LOCAL_MONTSQR_P384_ALT_SAFE,"H_SQR_SAFE"];;

(* The statements. *)

let p384_montjscalarmulbase_alt_jmixaddsel_safe_goal =
 `exists f_events.
    forall e p3 p1 p2 win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 448),456))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc);
          (p1,144); (p2,96); (p3,144); (win,6144)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc);
          (p2,96); (win,6144)] /\
     ALL (nonoverlapping (p2,96))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc); (win,6144)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
               read RIP s = word(pc + 0x1a5f) /\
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
                    (word_sub stackpointer (word 448),456)]
                   [(p3,144); (p2,96);
                    (word_sub stackpointer (word 448),448)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144); memory :> bytes(p2,96);
                      memory :> bytes(word_sub stackpointer (word 448),448)])`;;

let p384_montjscalarmulbase_alt_jdoublesel_safe_goal =
 `exists f_events.
    forall e p3 p1 out win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 496),504))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc);
          (p1,144); (out,96); (p3,144); (win,3072)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc);
          (out,96); (win,3072)] /\
     ALL (nonoverlapping (out,96))
         [(word pc,LENGTH p384_montjscalarmulbase_alt_routines_mc);
          (p1,144); (win,3072)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_alt_routines_mc /\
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
                    (word_sub stackpointer (word 496),504)]
                   [(p3,144); (out,96);
                    (word_sub stackpointer (word 496),496)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144); memory :> bytes(out,96);
                      memory :> bytes(word_sub stackpointer (word 496),496)])`;;

let P384_MONTJSCALARMULBASE_ALT_JDOUBLESEL_SAFE = time prove
 (p384_montjscalarmulbase_alt_jdoublesel_safe_goal,
  CB_SAFE_ROUTINE_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC
    MCB_ALT_SAFE_CALLEES MCB_ALT_SAFE_CALLS 496);;

let P384_MONTJSCALARMULBASE_ALT_JMIXADDSEL_SAFE = time prove
 (p384_montjscalarmulbase_alt_jmixaddsel_safe_goal,
  CB_SAFE_ROUTINE_TAC P384_MONTJSCALARMULBASE_ALT_ROUTINES_EXEC
    MCB_ALT_SAFE_CALLEES MCB_ALT_SAFE_CALLS 448);;

let full_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`46176`]
    ~keep_maychanges:true
    (assoc "p384_montjscalarmulbase_alt" subroutine_signatures)
    P384_MONTJSCALARMULBASE_ALT_CORRECT
    P384_MONTJSCALARMULBASE_ALT_EXEC;;

let P384_MONTJSCALARMULBASE_ALT_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           riprel32_within_bounds tables (pc + 531) /\
           ALL (nonoverlapping (stackpointer,976))
           [word pc,22702; word tables,46176; res,144; scalar,48] /\
           ALL (nonoverlapping (res,144)) [word pc,22702; word tables,46176]
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_alt_tmc pc tables) /\
                    read RIP s = word (pc + 17) /\
                    bytes_loaded s (word tables)
                    p384_montjscalarmulbase_alt_table_data /\
                    read RSP s = word_add stackpointer (word 504) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s.
                    read RIP s = word (pc + 2937) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                         [scalar,48; res,144; stackpointer,976;
                          word tables,46176]
                         [res,144; stackpointer,976]))
               (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                MAYCHANGE
                [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9;
                 ZMM10; ZMM11; ZMM12] ,,
                MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
                MAYCHANGE
                [memory :> bytes (res,144);
                 memory :> bytes (stackpointer,976)])`,
  ASSERT_CONCL_TAC full_spec THEN
  BM_SAFE_TAC
   (p384_montjscalarmulbase_alt_tmc',P384_MONTJSCALARMULBASE_ALT_EXEC,
    p384_montjscalarmulbase_alt_routines_mc)
   P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA
   P384_MONTJSCALARMULBASE_ALT_JDOUBLESEL_SAFE
   P384_MONTJSCALARMULBASE_ALT_JMIXADDSEL_SAFE);;

let P384_MONTJSCALARMULBASE_ALT_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 531) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1024),1024))
        [word pc,LENGTH (p384_montjscalarmulbase_alt_tmc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_montjscalarmulbase_alt_tmc pc tables);
         word tables,46176; word_sub stackpointer (word 1024),1032]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_montjscalarmulbase_alt_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_montjscalarmulbase_alt_table_data /\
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
                        (word_sub stackpointer (word 1024))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 1024),1032;
                         word tables,46176]
                        [res,144; word_sub stackpointer (word 1024),1024]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 1024),1024)])`,
  REWRITE_TAC[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_ALT_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_ALT_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_ALT_EXEC]
    P384_MONTJSCALARMULBASE_ALT_SAFE)
   `[RBX; RBP; R12; R13; R14; R15]` 1024 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P384_MONTJSCALARMULBASE_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 535) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1024),1024))
        [word pc,LENGTH (p384_montjscalarmulbase_alt_mc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_montjscalarmulbase_alt_mc pc tables);
         word tables,46176; word_sub stackpointer (word 1024),1032]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_montjscalarmulbase_alt_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_montjscalarmulbase_alt_table_data /\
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
                        (word_sub stackpointer (word 1024))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 1024),1032;
                         word tables,46176]
                        [res,144; word_sub stackpointer (word 1024),1024]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 1024),1024)])`,
  REWRITE_TAC[LENGTH_P384_MONTJSCALARMULBASE_ALT_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_MONTJSCALARMULBASE_ALT_MC_BRIDGE)
    (REWRITE_RULE[fst P384_MONTJSCALARMULBASE_ALT_EXEC]
      P384_MONTJSCALARMULBASE_ALT_NOIBT_SUBROUTINE_SAFE)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

(* The safety counterpart of BM_STD_CALL_CORRECT, with the same precise
   SIMD frame for use in the Windows wrapper. *)

let BM_STD_CALL_SAFE = time prove
 (subst
   [`MAYCHANGE [RIP] ,,
     MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
     MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                ZMM8; ZMM9; ZMM10; ZMM11; ZMM12] ,,
     MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events]`,
    `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI`]
   (concl P384_MONTJSCALARMULBASE_ALT_NOIBT_SUBROUTINE_SAFE),
  REWRITE_TAC[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_ALT_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_ALT_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_ALT_EXEC]
    P384_MONTJSCALARMULBASE_ALT_SAFE)
   `[RBX; RBP; R12; R13; R14; R15]` 1024 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P384_MONTJSCALARMULBASE_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 633) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1168),1168))
        [word pc,LENGTH (p384_montjscalarmulbase_alt_windows_tmc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_montjscalarmulbase_alt_windows_tmc pc tables);
         word tables,46176; word_sub stackpointer (word 1168),1176]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_montjscalarmulbase_alt_windows_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_montjscalarmulbase_alt_table_data /\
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
                        (word_sub stackpointer (word 1168))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 1168),1176;
                         word tables,46176]
                        [res,144; word_sub stackpointer (word 1168),1168]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 1168),1168)])`,
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_ALT_EXEC] BM_STD_CALL_SAFE)
   "H_CALLEE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REWRITE_TAC[P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC] THEN
  REPLICATE_TAC 4 GEN_TAC THEN WORD_FORALL_OFFSET_TAC 1168 THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  ENSURES_PRESERVED_TAC "init_xmm6" `ZMM6 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm7" `ZMM7 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm8" `ZMM8 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm9" `ZMM9 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm10" `ZMM10 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm11" `ZMM11 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm12" `ZMM12 :> bottomhalf :> bottomhalf` THEN
  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM [YMM6; YMM7; YMM8; YMM9; YMM10; YMM11; YMM12]) THEN
  GHOST_INTRO_TAC `init_ymm6:int256` `read YMM6` THEN
  GHOST_INTRO_TAC `init_ymm7:int256` `read YMM7` THEN
  GHOST_INTRO_TAC `init_ymm8:int256` `read YMM8` THEN
  GHOST_INTRO_TAC `init_ymm9:int256` `read YMM9` THEN
  GHOST_INTRO_TAC `init_ymm10:int256` `read YMM10` THEN
  GHOST_INTRO_TAC `init_ymm11:int256` `read YMM11` THEN
  GHOST_INTRO_TAC `init_ymm12:int256` `read YMM12` THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC (1--13) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (p384_montjscalarmulbase_alt_windows_tmc,
       WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC,
       0x66,p384_montjscalarmulbase_alt_tmc,subth)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `tables:num`;
       `pc + 0x66`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
      14) THENL
   [EXISTS_E2_TAC(ref [`tables:num`;`pc:num`;`stackpointer:int64`]);
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s14`;
    `ymm7_epilog = read YMM7 s14`;
    `ymm8_epilog = read YMM8 s14`;
    `ymm9_epilog = read YMM9 s14`;
    `ymm10_epilog = read YMM10 s14`;
    `ymm11_epilog = read YMM11 s14`;
    `ymm12_epilog = read YMM12 s14`] THEN
  X86_STEPS_TAC WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC (15--25) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_BLAST) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P384_MONTJSCALARMULBASE_ALT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 637) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1168),1168))
        [word pc,LENGTH (p384_montjscalarmulbase_alt_windows_mc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_montjscalarmulbase_alt_windows_mc pc tables);
         word tables,46176; word_sub stackpointer (word 1168),1176]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_montjscalarmulbase_alt_windows_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_montjscalarmulbase_alt_table_data /\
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
                        (word_sub stackpointer (word 1168))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 1168),1176;
                         word tables,46176]
                        [res,144; word_sub stackpointer (word 1168),1168]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 1168),1168)])`,
  REWRITE_TAC[LENGTH_P384_MONTJSCALARMULBASE_ALT_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_MONTJSCALARMULBASE_ALT_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P384_MONTJSCALARMULBASE_ALT_EXEC]
      P384_MONTJSCALARMULBASE_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE)));;
