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

needs "x86/proofs/bignum_montmul_p384.ml";;
needs "x86/proofs/bignum_montsqr_p384.ml";;
needs "x86/proofs/p384_montjdouble.ml";;
needs "x86/proofs/p384_montjmixadd.ml";;

(* The main code is the same as that of p384_montjscalarmulbase_alt apart
   from the call targets, and the table is the same, so the verification of
   the table and the digits, and the lemmas and tactics for the main proof
   and for the routine proofs, are shared with it. The local routines
   differ: an AVX2 table scan and the MULX field operations. *)

needs "x86/proofs/p384_montjscalarmulbase_alt.ml";;

(**** print_literal_relocs_from_elf "x86/p384/p384_montjscalarmulbase.o";;
 ****)

let p384_montjscalarmulbase_body : 'a. int list -> (int list -> 'a) ->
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
  0xe8; 0x8e; 0x18; 0x00; 0x00;
                           (* CALL (Imm32 (word 6286)) *)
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
  0xe8; 0xe5; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 6117)) *)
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
  0xe8; 0x3c; 0x17; 0x00; 0x00;
                           (* CALL (Imm32 (word 5948)) *)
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
  0xe8; 0x93; 0x16; 0x00; 0x00;
                           (* CALL (Imm32 (word 5779)) *)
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
  0xe8; 0xea; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5610)) *)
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
  0xe8; 0x41; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5441)) *)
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
  0xe8; 0x98; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5272)) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x7a; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5242)) *)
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
  0xe8; 0x09; 0x13; 0x00; 0x00;
                           (* CALL (Imm32 (word 4873)) *)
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
  0x48; 0x89; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,336))) (% rdi) *)
  0x48; 0x89; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,344))) (% rsi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0x2c; 0x2a; 0x00; 0x00;
                           (* CALL (Imm32 (word 10796)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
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
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x76; 0x30;  (* LEA (% rsi) (%% (rsi,48)) *)
  0xe8; 0x4f; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10575)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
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
  0xe8; 0x82; 0x22; 0x00; 0x00;
                           (* CALL (Imm32 (word 8834)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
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
  0xe8; 0x89; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9609)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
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
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x36;        (* LEA (% rsi) (%% (rsi,0)) *)
  0xe8; 0xe6; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8166)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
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
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0xe8; 0xa7; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9127)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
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
  0x4c; 0x2b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* SUB (% r8) (Memop Quadword (%% (rsp,288))) *)
  0x49; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,296))) *)
  0x49; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% r10) (Imm32 (word 4294967294)) *)
  0x4c; 0x1b; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,304))) *)
  0x49; 0xc7; 0xc3; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r11) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,312))) *)
  0x49; 0xc7; 0xc4; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r12) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xa4; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,320))) *)
  0x49; 0xc7; 0xc5; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r13) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xac; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,328))) *)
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
  0xe8; 0x31; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8241)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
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
  0xe8; 0xe6; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6630)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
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
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0xc7; 0xc2; 0x03; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Imm32 (word 3)) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,240))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,248))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,256))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,264))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x9c; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsp,272))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MULX4 (% rdx,% rax) (% rdx,Memop Quadword (%% (rsp,280))) *)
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
  0xe8; 0xc9; 0x19; 0x00; 0x00;
                           (* CALL (Imm32 (word 6601)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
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
  0xe8; 0x26; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5158)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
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
  0xe8; 0x31; 0x13; 0x00; 0x00;
                           (* CALL (Imm32 (word 4913)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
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
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x42; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4674)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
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
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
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
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0xe8; 0x3e; 0x13; 0x00; 0x00;
                           (* CALL (Imm32 (word 4926)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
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
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0x54; 0x12; 0x00; 0x00;
                           (* CALL (Imm32 (word 4692)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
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
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0xa6; 0x0c; 0x00; 0x00;
                           (* CALL (Imm32 (word 3238)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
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
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0xb3; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2995)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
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
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8d; 0x56; 0x60;  (* LEA (% rdx) (%% (rsi,96)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0xe8; 0xd2; 0x07; 0x00; 0x00;
                           (* CALL (Imm32 (word 2002)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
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
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0x04; 0x04; 0x00; 0x00;
                           (* CALL (Imm32 (word 1028)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x84; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,360))) *)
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
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0x0e; 0x03; 0x00; 0x00;
                           (* CALL (Imm32 (word 782)) *)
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
  0x48; 0x89; 0xd1;        (* MOV (% rcx) (% rdx) *)
  0x48; 0x8b; 0x11;        (* MOV (% rdx) (Memop Quadword (%% (rcx,0))) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0xc4; 0x62; 0xbb; 0xf6; 0x0e;
                           (* MULX4 (% r9,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% rbx) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x49; 0x01; 0xd9;        (* ADD (% r9) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% r11,% rbx) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% rbx) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x6e; 0x20;
                           (* MULX4 (% r13,% rbx) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x49; 0x11; 0xdc;        (* ADC (% r12) (% rbx) *)
  0xc4; 0x62; 0xe3; 0xf6; 0x76; 0x28;
                           (* MULX4 (% r14,% rbx) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x49; 0x11; 0xdd;        (* ADC (% r13) (% rbx) *)
  0x4d; 0x11; 0xfe;        (* ADC (% r14) (% r15) *)
  0x4c; 0x89; 0xc2;        (* MOV (% rdx) (% r8) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xc2;        (* ADD (% rdx) (% r8) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0xc0;
                           (* MULX4 (% rax,% rbx) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0xe2; 0xbb; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% r8) (% rdx,% rbx) *)
  0x4c; 0x11; 0xc0;        (* ADC (% rax) (% r8) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc1;        (* SUB (% r9) (% rax) *)
  0x49; 0x19; 0xda;        (* SBB (% r10) (% rbx) *)
  0x49; 0x19; 0xeb;        (* SBB (% r11) (% rbp) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xd6;        (* ADD (% r14) (% rdx) *)
  0x49; 0x83; 0xd7; 0x00;  (* ADC (% r15) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x51; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rcx,8))) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% r9) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADOX (% r15) (% r8) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x49; 0x11; 0xc6;        (* ADC (% r14) (% rax) *)
  0x49; 0x11; 0xdf;        (* ADC (% r15) (% rbx) *)
  0x4d; 0x11; 0xc0;        (* ADC (% r8) (% r8) *)
  0x4c; 0x89; 0xca;        (* MOV (% rdx) (% r9) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xca;        (* ADD (% rdx) (% r9) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0xc0;
                           (* MULX4 (% rax,% rbx) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0xe2; 0xb3; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% r9) (% rdx,% rbx) *)
  0x4c; 0x11; 0xc8;        (* ADC (% rax) (% r9) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc2;        (* SUB (% r10) (% rax) *)
  0x49; 0x19; 0xdb;        (* SBB (% r11) (% rbx) *)
  0x49; 0x19; 0xec;        (* SBB (% r12) (% rbp) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xd7;        (* ADD (% r15) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x51; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rcx,16))) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xc1;
                           (* ADOX (% r8) (% r9) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x49; 0x11; 0xc7;        (* ADC (% r15) (% rax) *)
  0x49; 0x11; 0xd8;        (* ADC (% r8) (% rbx) *)
  0x4d; 0x11; 0xc9;        (* ADC (% r9) (% r9) *)
  0x4c; 0x89; 0xd2;        (* MOV (% rdx) (% r10) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xd2;        (* ADD (% rdx) (% r10) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0xc0;
                           (* MULX4 (% rax,% rbx) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0xe2; 0xab; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% r10) (% rdx,% rbx) *)
  0x4c; 0x11; 0xd0;        (* ADC (% rax) (% r10) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc3;        (* SUB (% r11) (% rax) *)
  0x49; 0x19; 0xdc;        (* SBB (% r12) (% rbx) *)
  0x49; 0x19; 0xed;        (* SBB (% r13) (% rbp) *)
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdf; 0x00;  (* SBB (% r15) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xd0;        (* ADD (% r8) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x51; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rcx,24))) *)
  0x45; 0x31; 0xd2;        (* XOR (% r10d) (% r10d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xca;
                           (* ADOX (% r9) (% r10) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x49; 0x11; 0xc0;        (* ADC (% r8) (% rax) *)
  0x49; 0x11; 0xd9;        (* ADC (% r9) (% rbx) *)
  0x4d; 0x11; 0xd2;        (* ADC (% r10) (% r10) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xda;        (* ADD (% rdx) (% r11) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0xc0;
                           (* MULX4 (% rax,% rbx) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0xe2; 0xa3; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% r11) (% rdx,% rbx) *)
  0x4c; 0x11; 0xd8;        (* ADC (% rax) (% r11) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc4;        (* SUB (% r12) (% rax) *)
  0x49; 0x19; 0xdd;        (* SBB (% r13) (% rbx) *)
  0x49; 0x19; 0xee;        (* SBB (% r14) (% rbp) *)
  0x49; 0x83; 0xdf; 0x00;  (* SBB (% r15) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xd1;        (* ADD (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x51; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rcx,32))) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc3;
                           (* ADOX (% r8) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xc0;
                           (* ADCX (% r8) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xcb;
                           (* ADOX (% r9) (% rbx) *)
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xd3;
                           (* ADOX (% r10) (% r11) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x49; 0x11; 0xc1;        (* ADC (% r9) (% rax) *)
  0x49; 0x11; 0xda;        (* ADC (% r10) (% rbx) *)
  0x4d; 0x11; 0xdb;        (* ADC (% r11) (% r11) *)
  0x4c; 0x89; 0xe2;        (* MOV (% rdx) (% r12) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xe2;        (* ADD (% rdx) (% r12) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0xc0;
                           (* MULX4 (% rax,% rbx) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0xe2; 0x9b; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% r12) (% rdx,% rbx) *)
  0x4c; 0x11; 0xe0;        (* ADC (% rax) (% r12) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc5;        (* SUB (% r13) (% rax) *)
  0x49; 0x19; 0xde;        (* SBB (% r14) (% rbx) *)
  0x49; 0x19; 0xef;        (* SBB (% r15) (% rbp) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xd2;        (* ADD (% r10) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x51; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rcx,40))) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x10;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,16))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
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
  0xf3; 0x4d; 0x0f; 0x38; 0xf6; 0xdc;
                           (* ADOX (% r11) (% r12) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x49; 0x11; 0xc2;        (* ADC (% r10) (% rax) *)
  0x49; 0x11; 0xdb;        (* ADC (% r11) (% rbx) *)
  0x4d; 0x11; 0xe4;        (* ADC (% r12) (% r12) *)
  0x4c; 0x89; 0xea;        (* MOV (% rdx) (% r13) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xea;        (* ADD (% rdx) (% r13) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0xc0;
                           (* MULX4 (% rax,% rbx) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0xe2; 0x93; 0xf6; 0xdb;
                           (* MULX4 (% rbx,% r13) (% rdx,% rbx) *)
  0x4c; 0x11; 0xe8;        (* ADC (% rax) (% r13) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x11; 0xed;              (* ADC (% ebp) (% ebp) *)
  0x49; 0x29; 0xc6;        (* SUB (% r14) (% rax) *)
  0x49; 0x19; 0xdf;        (* SBB (% r15) (% rbx) *)
  0x49; 0x19; 0xe8;        (* SBB (% r8) (% rbp) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x48; 0x83; 0xda; 0x00;  (* SBB (% rdx) (Imm8 (word 0)) *)
  0x49; 0x01; 0xd3;        (* ADD (% r11) (% rdx) *)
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
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0x62; 0xb3; 0xf6; 0x56; 0x08;
                           (* MULX4 (% r10,% r9) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0xc4; 0x62; 0xa3; 0xf6; 0x66; 0x18;
                           (* MULX4 (% r12,% r11) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0xc4; 0x62; 0x93; 0xf6; 0x76; 0x28;
                           (* MULX4 (% r14,% r13) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0x83; 0xf6; 0x4e; 0x20;
                           (* MULX4 (% rcx,% r15) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd0;
                           (* ADCX (% r10) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADOX (% r11) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x08;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,8))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% r11) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe3;
                           (* ADOX (% r12) (% rbx) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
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
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x28;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xfd;
                           (* ADCX (% r15) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xcd;
                           (* ADOX (% rcx) (% rbp) *)
  0x48; 0x11; 0xe9;        (* ADC (% rcx) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x1e;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADCX (% r12) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xeb;
                           (* ADOX (% r13) (% rbx) *)
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x18;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADCX (% r13) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf3;
                           (* ADOX (% r14) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x5e; 0x20;
                           (* MULX4 (% rbx,% rax) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% r14) (% rax) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfb;
                           (* ADOX (% r15) (% rbx) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x56; 0x28;
                           (* MULX4 (% rdx,% rax) (% rdx,Memop Quadword (%% (rsi,40))) *)
  0x66; 0x4c; 0x0f; 0x38; 0xf6; 0xf8;
                           (* ADCX (% r15) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xca;
                           (* ADOX (% rcx) (% rdx) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0xc4; 0xe2; 0xe3; 0xf6; 0x6e; 0x20;
                           (* MULX4 (% rbp,% rbx) (% rdx,Memop Quadword (%% (rsi,32))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0x56; 0x18;
                           (* MULX4 (% rdx,% rax) (% rdx,Memop Quadword (%% (rsi,24))) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADCX (% rcx) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% rbx) (% rdx) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xd8;
                           (* ADCX (% rbx) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% rbp) (% rax) *)
  0x48; 0x11; 0xc5;        (* ADC (% rbp) (% rax) *)
  0x48; 0x31; 0xc0;        (* XOR (% rax) (% rax) *)
  0x48; 0x8b; 0x16;        (* MOV (% rdx) (Memop Quadword (%% (rsi,0))) *)
  0xc4; 0xe2; 0xbb; 0xf6; 0x06;
                           (* MULX4 (% rax,% r8) (% rdx,Memop Quadword (%% (rsi,0))) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% r9) (% r9) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADOX (% r9) (% rax) *)
  0x48; 0x8b; 0x56; 0x08;  (* MOV (% rdx) (Memop Quadword (%% (rsi,8))) *)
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
  0x48; 0x8b; 0x56; 0x10;  (* MOV (% rdx) (Memop Quadword (%% (rsi,16))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xe4;
                           (* ADCX (% r12) (% r12) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xe0;
                           (* ADOX (% r12) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% r13) (% r13) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xea;
                           (* ADOX (% r13) (% rdx) *)
  0x48; 0x8b; 0x56; 0x18;  (* MOV (% rdx) (Memop Quadword (%% (rsi,24))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xf6;
                           (* ADCX (% r14) (% r14) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADOX (% r14) (% rax) *)
  0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xff;
                           (* ADCX (% r15) (% r15) *)
  0xf3; 0x4c; 0x0f; 0x38; 0xf6; 0xfa;
                           (* ADOX (% r15) (% rdx) *)
  0x48; 0x8b; 0x56; 0x20;  (* MOV (% rdx) (Memop Quadword (%% (rsi,32))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xd2;
                           (* MULX4 (% rdx,% rax) (% rdx,% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xc9;
                           (* ADCX (% rcx) (% rcx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xc8;
                           (* ADOX (% rcx) (% rax) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xdb;
                           (* ADCX (% rbx) (% rbx) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xda;
                           (* ADOX (% rbx) (% rdx) *)
  0x48; 0x8b; 0x56; 0x28;  (* MOV (% rdx) (Memop Quadword (%% (rsi,40))) *)
  0xc4; 0xe2; 0xfb; 0xf6; 0xf2;
                           (* MULX4 (% rsi,% rax) (% rdx,% rdx) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xed;
                           (* ADCX (% rbp) (% rbp) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xe8;
                           (* ADOX (% rbp) (% rax) *)
  0xb8; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% eax) (Imm32 (word 0)) *)
  0x66; 0x48; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADCX (% rsi) (% rax) *)
  0xf3; 0x48; 0x0f; 0x38; 0xf6; 0xf0;
                           (* ADOX (% rsi) (% rax) *)
  0x48; 0x89; 0x1f;        (* MOV (Memop Quadword (%% (rdi,0))) (% rbx) *)
  0x4c; 0x89; 0xc2;        (* MOV (% rdx) (% r8) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xc2;        (* ADD (% rdx) (% r8) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xbb; 0xf6; 0xc0;
                           (* MULX4 (% rax,% r8) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0x62; 0xe3; 0xf6; 0xc3;
                           (* MULX4 (% r8,% rbx) (% rdx,% rbx) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x49; 0x11; 0xd0;        (* ADC (% r8) (% rdx) *)
  0xbb; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebx) (Imm32 (word 0)) *)
  0x48; 0x11; 0xdb;        (* ADC (% rbx) (% rbx) *)
  0x49; 0x29; 0xc1;        (* SUB (% r9) (% rax) *)
  0x4d; 0x19; 0xc2;        (* SBB (% r10) (% r8) *)
  0x49; 0x19; 0xdb;        (* SBB (% r11) (% rbx) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd0;        (* MOV (% r8) (% rdx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xca;        (* MOV (% rdx) (% r9) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xca;        (* ADD (% rdx) (% r9) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xb3; 0xf6; 0xc0;
                           (* MULX4 (% rax,% r9) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0x62; 0xe3; 0xf6; 0xcb;
                           (* MULX4 (% r9,% rbx) (% rdx,% rbx) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0xbb; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebx) (Imm32 (word 0)) *)
  0x48; 0x11; 0xdb;        (* ADC (% rbx) (% rbx) *)
  0x49; 0x29; 0xc2;        (* SUB (% r10) (% rax) *)
  0x4d; 0x19; 0xcb;        (* SBB (% r11) (% r9) *)
  0x49; 0x19; 0xdc;        (* SBB (% r12) (% rbx) *)
  0x49; 0x83; 0xdd; 0x00;  (* SBB (% r13) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd1;        (* MOV (% r9) (% rdx) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xd2;        (* MOV (% rdx) (% r10) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xd2;        (* ADD (% rdx) (% r10) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xab; 0xf6; 0xc0;
                           (* MULX4 (% rax,% r10) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0x62; 0xe3; 0xf6; 0xd3;
                           (* MULX4 (% r10,% rbx) (% rdx,% rbx) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0xbb; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebx) (Imm32 (word 0)) *)
  0x48; 0x11; 0xdb;        (* ADC (% rbx) (% rbx) *)
  0x49; 0x29; 0xc3;        (* SUB (% r11) (% rax) *)
  0x4d; 0x19; 0xd4;        (* SBB (% r12) (% r10) *)
  0x49; 0x19; 0xdd;        (* SBB (% r13) (% rbx) *)
  0x49; 0x83; 0xd8; 0x00;  (* SBB (% r8) (Imm8 (word 0)) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd2;        (* MOV (% r10) (% rdx) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xda;        (* ADD (% rdx) (% r11) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0xa3; 0xf6; 0xc0;
                           (* MULX4 (% rax,% r11) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0x62; 0xe3; 0xf6; 0xdb;
                           (* MULX4 (% r11,% rbx) (% rdx,% rbx) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0xbb; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebx) (Imm32 (word 0)) *)
  0x48; 0x11; 0xdb;        (* ADC (% rbx) (% rbx) *)
  0x49; 0x29; 0xc4;        (* SUB (% r12) (% rax) *)
  0x4d; 0x19; 0xdd;        (* SBB (% r13) (% r11) *)
  0x49; 0x19; 0xd8;        (* SBB (% r8) (% rbx) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd3;        (* MOV (% r11) (% rdx) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xe2;        (* MOV (% rdx) (% r12) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xe2;        (* ADD (% rdx) (% r12) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0x9b; 0xf6; 0xc0;
                           (* MULX4 (% rax,% r12) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0x62; 0xe3; 0xf6; 0xe3;
                           (* MULX4 (% r12,% rbx) (% rdx,% rbx) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0xbb; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebx) (Imm32 (word 0)) *)
  0x48; 0x11; 0xdb;        (* ADC (% rbx) (% rbx) *)
  0x49; 0x29; 0xc5;        (* SUB (% r13) (% rax) *)
  0x4d; 0x19; 0xe0;        (* SBB (% r8) (% r12) *)
  0x49; 0x19; 0xd9;        (* SBB (% r9) (% rbx) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd4;        (* MOV (% r12) (% rdx) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x4c; 0x89; 0xea;        (* MOV (% rdx) (% r13) *)
  0x48; 0xc1; 0xe2; 0x20;  (* SHL (% rdx) (Imm8 (word 32)) *)
  0x4c; 0x01; 0xea;        (* ADD (% rdx) (% r13) *)
  0x48; 0xb8; 0x01; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446744069414584321)) *)
  0xc4; 0xe2; 0x93; 0xf6; 0xc0;
                           (* MULX4 (% rax,% r13) (% rdx,% rax) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0xc4; 0x62; 0xe3; 0xf6; 0xeb;
                           (* MULX4 (% r13,% rbx) (% rdx,% rbx) *)
  0x48; 0x01; 0xd8;        (* ADD (% rax) (% rbx) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0xbb; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% ebx) (Imm32 (word 0)) *)
  0x48; 0x11; 0xdb;        (* ADC (% rbx) (% rbx) *)
  0x49; 0x29; 0xc0;        (* SUB (% r8) (% rax) *)
  0x4d; 0x19; 0xe9;        (* SBB (% r9) (% r13) *)
  0x49; 0x19; 0xda;        (* SBB (% r10) (% rbx) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x49; 0x83; 0xdc; 0x00;  (* SBB (% r12) (Imm8 (word 0)) *)
  0x49; 0x89; 0xd5;        (* MOV (% r13) (% rdx) *)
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

let p384_montjscalarmulbase_mc,
    (p384_montjscalarmulbase_table_data::_) =
  define_assert_relocs_from_elf "p384_montjscalarmulbase_mc"
    "x86/p384/p384_montjscalarmulbase.o"
    (fun b ADDR -> p384_montjscalarmulbase_body
       [0xf3; 0x0f; 0x1e; 0xfa]  (* ENDBR64 *)
       b ADDR);;

let p384_montjscalarmulbase_tmc =
  define_trimmed "p384_montjscalarmulbase_tmc" p384_montjscalarmulbase_mc;;

let P384_MONTJSCALARMULBASE_EXEC = X86_MK_EXEC_RULE p384_montjscalarmulbase_tmc;;

(* ------------------------------------------------------------------------- *)
(* The local routines (point operations with the table scan, field           *)
(* multiplication and squaring) as a relocation-free code blob: the          *)
(* object bytes from 0xb8f to the end of the code. Offsets in the blob:      *)
(* p384_montjdouble 0, p384_montjmixadd 0x105b, bignum_montmul_p384          *)
(* 0x25e3 and bignum_montsqr_p384 0x2a95.                                    *)
(* ------------------------------------------------------------------------- *)

let p384_montjscalarmulbase_routines_mc =
  let text,_,_ = load_elf_x86 (load_file "x86/p384/p384_montjscalarmulbase.o") in
  define_word_list "p384_montjscalarmulbase_routines_mc"
   (term_of_bytes (Bytes.sub text 0xb8f (0x3a47 - 0xb8f)));;

let P384_MONTJSCALARMULBASE_ROUTINES_EXEC =
  X86_MK_EXEC_RULE p384_montjscalarmulbase_routines_mc;;

(* The statements of the routine theorems. *)

let p384_montjscalarmulbase_jmixaddsel_goal =
 `!p3 p1 t1 p2 t2 win w bf neg pc stackpointer returnaddress.
     val bf <= 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 448),456))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc);
          (p1,144); (p2,96); (p3,144); (win,6144)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc);
          (p2,96); (win,6144)] /\
     ALL (nonoverlapping (p2,96))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc); (win,6144)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
               read RIP s = word(pc + 0x105b) /\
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
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144); memory :> bytes(p2,96);
                      memory :> bytes(word_sub stackpointer (word 448),448)])`;;

let p384_montjscalarmulbase_jdoublesel_goal =
 `!p3 p1 t1 out win w bf neg pc stackpointer returnaddress.
     val bf <= 32 /\
     ALL (nonoverlapping (word_sub stackpointer (word 496),504))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc);
          (p1,144); (out,96); (p3,144); (win,3072)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc);
          (out,96); (win,3072)] /\
     ALL (nonoverlapping (out,96))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc);
          (p1,144); (win,3072)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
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
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144); memory :> bytes(out,96);
                      memory :> bytes(word_sub stackpointer (word 496),496)])`;;

(* ========================================================================= *)
(* The local routines of p384_montjscalarmulbase (AVX2 scan): the scan       *)
(* groups, the local call and macro tactics and the routine theorems         *)
(* P384_MONTJSCALARMULBASE_JDOUBLESEL / _JMIXADDSEL. The scan                *)
(* definitions and lemmas and the entry and selection tactics are those      *)
(* of p384_jscalarmulbase (cb_..., CB_...); what is on the new blob or       *)
(* layout has an MCB_ / MJD_ / MJM_ name.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The scan state. Lane counter cb_cvec n (all 16 lanes n), the broadcast    *)
(* index bf in YMM15, and the accumulators YMM0..YMM2 holding chunk c of the *)
(* selected entry once the first n entries have been scanned.                *)
(* ------------------------------------------------------------------------- *)

let cb_cvec = new_definition
 `cb_cvec n = (word_duplicate (word n:int16)):int256`;;

let cb_chunk = new_definition
 `cb_chunk (w:num) k = (word((w DIV 2 EXP (8 * k)) MOD 2 EXP 256):int256)`;;

let cb_scan = new_definition
 `cb_scan (w:num) (bf:int64) n c =
    if 0 < val bf /\ val bf <= n then cb_chunk w (96 * (val bf - 1) + 32 * c)
    else word 0`;;

let CB_READ_BYTES256 = prove
 (`!win n w s k.
     read (memory :> bytes(win,n)) s = w /\ k + 32 <= n
     ==> read (memory :> bytes256 (word_add win (word k))) s = cb_chunk w k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cb_chunk] THEN
  REWRITE_TAC[bytes256; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `256 = 8 * 32`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let CB_WORD16_EQ = prove
 (`!bf:int64 n.
        val bf < 65536 /\ n < 65536
        ==> ((word n:int16) = word_zx bf <=> val bf = n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[EQ_SYM_EQ]);;

let CB_SCAN_STEP = prove
 (`!w bf n c.
     word_xor
      (word_xor
        (word_xor
          (word_xor (cb_scan w bf n c)
           (if val bf = n + 1 then cb_chunk w (96 * n + 32 * c)
            else word 0))
          (if val bf = n + 2 then cb_chunk w (96 * (n + 1) + 32 * c)
           else word 0))
        (if val bf = n + 3 then cb_chunk w (96 * (n + 2) + 32 * c)
         else word 0))
      (if val bf = n + 4 then cb_chunk w (96 * (n + 3) + 32 * c)
       else word 0) =
     cb_scan w bf (n + 4) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cb_scan] THEN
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

(* The 16 lanes of a compare result with a common condition, and the mask
   applied to a table word. *)

let CB_BCAST16 = prove
 (`!b. (word_join:int128->int128->int256)
        (word_join
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64))
        (word_join
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)) =
       if b then word_not(word 0) else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let CB_AND_MASK = prove
 (`!b x:int256.
     word_and (if b then word_not(word 0) else word 0) x =
     if b then x else word 0`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[WORD_AND_0] THEN CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* One AVX2 scan group: entries 4g..4g+3 of the window, 33 instructions.     *)
(* ------------------------------------------------------------------------- *)

let mcb_group_goal off len g winoff nw nb =
  let num n = mk_small_numeral n in
  subst [num off,`off:num`; num (off+len),`offe:num`;
         num (4*g),`n0:num`; num (4*g+1),`n1:num`;
         num (4*g+4),`n4:num`; num (4*g+5),`n5:num`;
         num winoff,`winoff:num`; num nw,`nw:num`; num nb,`nb:num`]
  `!pc sp win w bf.
     val (bf:int64) <= nb
     ==> ensures x86
      (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
           read RIP s = word(pc + off) /\
           read RSP s = sp /\
           read (memory :> bytes64 (word_add sp (word winoff))) s = win /\
           read (memory :> bytes(win,nw)) s = w /\
           read YMM13 s = cb_cvec 1 /\
           read YMM14 s = cb_cvec n1 /\
           read YMM15 s = word_duplicate (word_zx bf:int16) /\
           read YMM0 s = cb_scan w bf n0 0 /\
           read YMM1 s = cb_scan w bf n0 1 /\
           read YMM2 s = cb_scan w bf n0 2)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read YMM14 s = cb_cvec n5 /\
           read YMM0 s = cb_scan w bf n4 0 /\
           read YMM1 s = cb_scan w bf n4 1 /\
           read YMM2 s = cb_scan w bf n4 2)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM11; ZMM12; ZMM14] ,,
       MAYCHANGE [events])`;;

let CB_GROUP_READS_TAC g nw =
  let mk (j,c) =
    let k = 96 * (4 * g + j) + 32 * c in
    let th0 = SPECL [`win:int64`; mk_small_numeral nw; `w:num`;
                     `s0:x86state`; mk_small_numeral k] CB_READ_BYTES256 in
    let th1 = CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th0 in
    let th2 = REWRITE_RULE[] th1 in
    k,CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) th2 in
  let pairs = List.concat (map (fun j -> map (fun c -> (j,c)) [0;1;2]) [0;1;2;3]) in
  MAP_EVERY (fun p ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(win,n)) s0 = w`) (concl wth)
      then let k,ith = mk p in
           let th = MP ith wth in
           ASSUME_TAC th THEN
           (if k = 0 then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else ALL_TAC)
      else NO_TAC)) pairs;;

let CB_SCAN_STEP_INST g c =
  let th = SPECL [`w:num`; `bf:int64`; mk_small_numeral (4 * g);
                  mk_small_numeral c] CB_SCAN_STEP in
  CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) th;;

let MCB_GROUP_TAC g nw =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[cb_cvec] THEN
  ENSURES_INIT_TAC "s0" THEN
  CB_GROUP_READS_TAC g nw THEN
  X86_STEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--33) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[CB_BCAST16; CB_AND_MASK] THEN
  SUBGOAL_THEN `val(bf:int64) < 65536` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CB_WORD16_EQ; ARITH] THEN
  REWRITE_TAC[CB_SCAN_STEP_INST g 0; CB_SCAN_STEP_INST g 1;
              CB_SCAN_STEP_INST g 2];;

(* The 8 groups of the doubling (32-entry window at [rsp+408]) and the 16
   of the mixed addition (64-entry window at [rsp+360]): blob offset and
   byte length of each. *)

let mcb_jd_groups =
  [0x0079,191; 0x0156,204; 0x0371,204; 0x051c,204;
   0x060d,204; 0x06fe,204; 0x0a74,204; 0x0c0d,204];;

let mcb_jm_groups =
  [0x10dc,191; 0x11cd,204; 0x12c2,204; 0x13b1,204;
   0x151f,204; 0x1676,204; 0x1767,204; 0x1851,204;
   0x194d,204; 0x1a40,204; 0x1ba5,204; 0x1d24,204;
   0x1e21,204; 0x1f7a,204; 0x20f2,204; 0x21ef,204];;

let MCB_JD_GROUP =
  Array.of_list
   (map (fun (g,(off,len)) ->
      prove(mcb_group_goal off len g 408 3072 32, MCB_GROUP_TAC g 3072))
    (zip (0--7) mcb_jd_groups));;

let MCB_JM_GROUP =
  Array.of_list
   (map (fun (g,(off,len)) ->
      prove(mcb_group_goal off len g 360 6144 64, MCB_GROUP_TAC g 6144))
    (zip (0--15) mcb_jm_groups));;

(* Local calls and inline macros (the plain-comb macro tactics, whose texts
   are those of p384_montjdouble.ml / p384_montjmixadd.ml, on the new blob
   with the montj stack layouts, accumulating with CB_ACCSTEPS_TAC). *)

let MCB_LOCAL_MONTMUL_TAC =
  let th =
    X86_SIMD_SHARPEN_RULE BIGNUM_MONTMUL_P384_NOIBT_SUBROUTINE_CORRECT
    (X86_PROMOTE_RETURN_STACK_TAC bignum_montmul_p384_tmc
      BIGNUM_MONTMUL_P384_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 48) in
  X86_SUBROUTINE_SIM_TAC
   (p384_montjscalarmulbase_routines_mc,P384_MONTJSCALARMULBASE_ROUTINES_EXEC,
    0x25e3,bignum_montmul_p384_tmc,th)
  [`read RDI s`; `read RSI s`; `read RDX s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s`;
   `read(memory :> bytes(read RDX s,8 * 6)) s`;
   `pc + 0x25e3`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let MCB_LOCAL_MONTSQR_TAC =
  let th =
    X86_SIMD_SHARPEN_RULE BIGNUM_MONTSQR_P384_NOIBT_SUBROUTINE_CORRECT
    (X86_PROMOTE_RETURN_STACK_TAC bignum_montsqr_p384_tmc
      BIGNUM_MONTSQR_P384_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 48) in
  X86_SUBROUTINE_SIM_TAC
   (p384_montjscalarmulbase_routines_mc,P384_MONTJSCALARMULBASE_ROUTINES_EXEC,
    0x2a95,bignum_montsqr_p384_tmc,th)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s`;
   `pc + 0x2a95`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* --- the doubling's inline macros (from p384_montjdouble.ml) --- *)


let mjd_lvs =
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

(* ------------------------------------------------------------------------- *)
(* Instances of sub.                                                         *)
(* ------------------------------------------------------------------------- *)

let MJD_SUB_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_routines_mc 32 mjd_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x2eb8) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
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

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC [18;20;25;27;29;31] (13--32) THEN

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

(* ------------------------------------------------------------------------- *)
(* Instances of weakadd                                                      *)
(* ------------------------------------------------------------------------- *)

let MJD_WEAKADD_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_routines_mc 31 mjd_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x2eb8) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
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
  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--12) (1--12) THEN
  SUBGOAL_THEN `carry_s12 <=> 2 EXP 384 <= m + n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC [20;22;24;26;28;30] (13--31) THEN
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

(* ------------------------------------------------------------------------- *)
(* Instances of add.                                                         *)
(* ------------------------------------------------------------------------- *)

let MJD_ADD_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_routines_mc 40 mjd_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x2eb8) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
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

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--23) (1--23) THEN
  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC [29;31;33;35;37;39] (24--40) THEN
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

(* ------------------------------------------------------------------------- *)
(* Instance (12,9) of cmsub (the only one used in this code).                *)
(* ------------------------------------------------------------------------- *)

let MJD_CMSUBC9_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_routines_mc 81 mjd_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x2eb8) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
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
   [ASM_REWRITE_TAC[]; X86_SIM_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--81)] THEN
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

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--12) (1--12) THEN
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

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (13--46) (13--46) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s29; sum_s32; sum_s35; sum_s38; sum_s41; sum_s44; sum_s46]` THEN
  SUBGOAL_THEN `2 EXP 384 + 12 * m + 9 * n'= ca` MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n'"; "ca"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN
       SUBST_ALL_TAC th THEN ASSUME_TAC th THEN DISCH_TAC) THEN
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s46` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s46:int64` o concl))) THEN
  SUBGOAL_THEN `ca DIV 2 EXP 384 = val(q:int64)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC
    [49;50;51;53;54;55;56;59;60;61;62; 70;72;74;76;78;80]
    (47--81) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`val(q:int64)`; `384`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN `12 * m + 9 * n' < val(q:int64) * p_384 <=> ~carry_s62`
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
    ASM_CASES_TAC `carry_s62:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Instance of cmsub41_p384 (actually there is only one).                    *)
(* ------------------------------------------------------------------------- *)

let MJD_CMSUB41_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_routines_mc 57 mjd_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x2eb8) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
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
   [ASM_REWRITE_TAC[]; X86_SIM_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--57)] THEN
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

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (15--22) (1--22) THEN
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
      REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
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

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC
    [25;26;27;29;30;31;32;35;36;37;38; 46;48;50;52;54;56]
    (23--57) THEN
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
    `(&ca - &2 pow 384):int < &(val(q:int64)) * &p_384 <=> ~carry_s38`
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
    ASM_CASES_TAC `carry_s38:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Instance of cmsub38 (there is only one).                                  *)
(* ------------------------------------------------------------------------- *)

let MJD_CMSUB38_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_routines_mc 77 mjd_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x2eb8) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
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
   [ASM_REWRITE_TAC[]; X86_SIM_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--77)] THEN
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

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--12) (1--12) THEN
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

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC
   (21::(24--42)) (13--42) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s25; sum_s28; sum_s31; sum_s34; sum_s37; sum_s40; sum_s42]` THEN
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
      REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
      MAP_EVERY EXPAND_TAC ["m"; "ca"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN REAL_INTEGER_TAC];
    DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN
      SUBST_ALL_TAC th THEN ASSUME_TAC th THEN DISCH_TAC) THEN
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s42` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s42:int64` o concl))) THEN
  SUBGOAL_THEN `ca DIV 2 EXP 384 = val(q:int64)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The rest of the computation ***)

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC
   [45;46;47;49;50;51;52;55;56;57;58; 66;68;70;72;74;76]
   (43--77) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`val(q:int64)`; `384`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN

  (*** Comparison computation and then the rest is easy ***)

  SUBGOAL_THEN `3 * m + 8 * n' < val(q:int64) * p_384 <=> ~carry_s58`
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
    ASM_CASES_TAC `carry_s58:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REAL_INTEGER_TAC]);;


(* --- the mixed addition's inline sub (from p384_montjmixadd.ml) --- *)

let mjm_lvs =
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

(* ------------------------------------------------------------------------- *)
(* Instances of sub.                                                          *)
(* ------------------------------------------------------------------------- *)

let MJM_SUB_P384_TAC =
  X86_MACRO_SIM_ABBREV_TAC p384_montjscalarmulbase_routines_mc 32 mjm_lvs
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    nonoverlapping (word pc,0x2eb8) (word_add (read p3 t) (word n3),48)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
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

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC [18;20;25;27;29;31] (13--32) THEN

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


(* Put the scan registers into the canonical state for group 0. *)

let CB_FIX_YMM_TAC (reg,target,tac) (asl,w) =
  let n = cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let lt = list_mk_comb(`read:(x86state,int256)component->x86state->int256`,
                        [reg; sv]) in
  let th = find (fun th -> let c = concl th in is_eq c && lhs c = lt)
                (map snd asl) in
  let eqth = prove(mk_eq(rhs(concl th),target),tac) in
  (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
   ASSUME_TAC(TRANS th eqth)) (asl,w);;

let CB_SCAN_INIT_TAC =
  let cvtac = REWRITE_TAC[cb_cvec] THEN CONV_TAC WORD_REDUCE_CONV
  and bftac = AP_TERM_TAC THEN CONV_TAC WORD_BLAST
  and seltac = REWRITE_TAC[cb_scan; ARITH_RULE `~(0 < n /\ n <= 0)`] in
  MAP_EVERY CB_FIX_YMM_TAC
   [`YMM13`,`cb_cvec 1`,cvtac;
    `YMM14`,`cb_cvec 1`,cvtac;
    `YMM15`,`word_duplicate (word_zx (bf:int64):int16):int256`,bftac;
    `YMM0`,`cb_scan w bf 0 0`,seltac;
    `YMM1`,`cb_scan w bf 0 1`,seltac;
    `YMM2`,`cb_scan w bf 0 2`,seltac];;

let CB_DIGIT_LEMMA = prove
 (`!x a b. b <= a
           ==> ((x MOD 2 EXP a) DIV 2 EXP b) MOD 2 EXP (a - b) =
               (x DIV 2 EXP b) MOD 2 EXP (a - b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP a = 2 EXP b * 2 EXP (a - b)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM DIV_MOD; MOD_MOD_REFL]]);;

let CB_SCAN_ENTRY = prove
 (`!w bf n c. val(bf:int64) <= n /\ c < 3
     ==> cb_scan w bf n c =
         word(((if val bf = 0 then 0
                else (w DIV 2 EXP (768 * (val bf - 1))) MOD 2 EXP 768)
               DIV 2 EXP (256 * c)) MOD 2 EXP 256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cb_scan; cb_chunk] THEN
  ASM_CASES_TAC `val(bf:int64) = 0` THEN
  ASM_REWRITE_TAC[LT_REFL; DIV_0; MOD_0] THEN
  SUBGOAL_THEN `0 < val(bf:int64)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (96 * b + 32 * c) = 768 * b + 256 * c`] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SUBGOAL_THEN `2 EXP 768 = 2 EXP (256 * c) * 2 EXP (768 - 256 * c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let CB_SUBWORD_ENTRY = prove
 (`!x p q. p + 128 <= 256 /\ q + 64 <= 128
           ==> word_subword
                (word_subword (word x:int256) (p,128):int128) (q,64):int64 =
               word((x DIV 2 EXP (p + q)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_subword; VAL_WORD; DIMINDEX_256; DIMINDEX_128] THEN
  AP_TERM_TAC THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  ASM_SIMP_TAC[CB_MOD_DIV; ARITH_RULE `p + 128 <= 256 ==> p <= 256`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN (256 - p) 128 = 128` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CB_MOD_DIV; ARITH_RULE `q + 64 <= 128 ==> q <= 128`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV; GSYM EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let CB_WORD_OF_ENTRY = prove
 (`!E c p q. c < 3 /\ p + 128 <= 256 /\ q + 64 <= 128
             ==> word_subword
                  (word_subword (word((E DIV 2 EXP (256 * c)) MOD 2 EXP 256)
                                 :int256) (p,128):int128) (q,64):int64 =
                 word((E DIV 2 EXP (256 * c + p + q)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CB_SUBWORD_ENTRY] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[CB_MOD_DIV; ARITH_RULE
   `p + 128 <= 256 /\ q + 64 <= 128 ==> p + q <= 256`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV; GSYM EXP_ADD; ADD_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

(* Turn the 12 split facts about the stored entry at out into facts
   read(bytes64(out + 8 i)) = e_i with e_i abbreviating
   word((E DIV 2 EXP (64 * i)) MOD 2 EXP 64). *)

let CB_SEL_WORDS_TAC nb outv (asl,w) =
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
                      CB_SCAN_ENTRY in
      let cth = ARITH_RULE(mk_binop `(<):num->num->bool`
                           (mk_small_numeral c) `3`) in
      MP_TAC(MP ith (CONJ (ASSUME bound) cth))) [0;1;2] THEN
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
         MP_TAC(PART_MATCH (lhs o rand) CB_WORD_OF_ENTRY (lhs g))) THEN
       CONV_TAC(LAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN
       REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
       CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
       REFL_TAC) in
    let eth = MP gth (CONJ bth eabbr) in
    (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
     ASSUME_TAC(TRANS th eth) THEN
     ABBREV_TAC(mk_eq(ev,target))) (asl,w) in
  MAP_EVERY fix (0--11) (asl,w);;

let MCB_ACTIONS_TAC =
  MCB_GEN_ACTIONS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC
    MCB_LOCAL_MONTMUL_TAC MCB_LOCAL_MONTSQR_TAC;;

(* The body of the doubling between the entry (22 steps: frame, argument
   saves, vector setup, pushes, locals, pointer saves) and the exit (7 steps:
   add rsp and the pops), before the 33 of the selected entry's store. *)

let mcb_jd_body =
  [Cbsteps 3; Cbsqr("z2",0); Cbsteps 2; Cbgroup MCB_JD_GROUP.(0);
   Cbsteps 3; Cbsqr("y2",48); Cbsteps 2; Cbgroup MCB_JD_GROUP.(1);
   Cbmacro(MJD_WEAKADD_P384_TAC,["t1";"x_1";"z2"]);
   Cbmacro(MJD_SUB_P384_TAC,["t2";"x_1";"z2"]); Cbsteps 4; Cbmul("x2p",96);
   Cbsteps 2; Cbgroup MCB_JD_GROUP.(2);
   Cbmacro(MJD_ADD_P384_TAC,["t1";"y_1";"z_1"]); Cbsteps 3;
   Cbsqr("x4p",288); Cbsteps 2; Cbgroup MCB_JD_GROUP.(3); Cbsteps 4;
   Cbmul("xy2",144); Cbsteps 2; Cbgroup MCB_JD_GROUP.(4); Cbsteps 3;
   Cbsqr("t2",192); Cbsteps 2; Cbgroup MCB_JD_GROUP.(5);
   Cbmacro(MJD_CMSUBC9_P384_TAC,["d";"xy2";"x4p"]);
   Cbmacro(MJD_SUB_P384_TAC,["t1";"t2";"z2"]); Cbsteps 3; Cbsqr("y4",192);
   Cbsteps 2; Cbgroup MCB_JD_GROUP.(6); Cbsteps 1;
   Cbmacro(MJD_SUB_P384_TAC,["z_3";"t1";"y2"]); Cbsteps 4;
   Cbmul("dx2",240); Cbsteps 2; Cbgroup MCB_JD_GROUP.(7);
   Cbmacro(MJD_CMSUB41_P384_TAC,["x_3";"xy2";"d"]);
   Cbmacro(MJD_CMSUB38_P384_TAC,["y_3";"dx2";"y4"])];;

(* The body of the mixed addition between the entry (23 steps) and the
   87 steps of the z_1 = 0 multiplex, output and exit, before the 33 of the
   selected entry's store. *)

let mcb_jm_body =
  [Cbsteps 3; Cbsqr("zp2",0); Cbsteps 2; Cbgroup MCB_JM_GROUP.(0);
   Cbsteps 6; Cbmul("y2a",48); Cbsteps 2; Cbgroup MCB_JM_GROUP.(1);
   Cbsteps 5; Cbmul("x2a",96); Cbsteps 2; Cbgroup MCB_JM_GROUP.(2);
   Cbsteps 4; Cbmul("y2a",48); Cbsteps 2; Cbgroup MCB_JM_GROUP.(3);
   Cbsteps 1; Cbmacro(MJM_SUB_P384_TAC,["xd";"x2a";"x_1"]);
   Cbgroup MCB_JM_GROUP.(4); Cbsteps 1;
   Cbmacro(MJM_SUB_P384_TAC,["yd";"y2a";"y_1"]); Cbgroup MCB_JM_GROUP.(5);
   Cbsteps 3; Cbsqr("zz",144); Cbsteps 2; Cbgroup MCB_JM_GROUP.(6);
   Cbsteps 3; Cbsqr("ww",0); Cbsteps 2; Cbgroup MCB_JM_GROUP.(7);
   Cbsteps 5; Cbmul("zzx1",192); Cbsteps 2; Cbgroup MCB_JM_GROUP.(8);
   Cbsteps 4; Cbmul("zzx2",96); Cbsteps 2; Cbgroup MCB_JM_GROUP.(9);
   Cbmacro(MJM_SUB_P384_TAC,["resx";"ww";"zzx1"]);
   Cbgroup MCB_JM_GROUP.(10);
   Cbmacro(MJM_SUB_P384_TAC,["t1";"zzx2";"zzx1"]);
   Cbgroup MCB_JM_GROUP.(11); Cbsteps 5; Cbmul("resz",240); Cbsteps 2;
   Cbgroup MCB_JM_GROUP.(12);
   Cbmacro(MJM_SUB_P384_TAC,["resx";"resx";"zzx2"]);
   Cbgroup MCB_JM_GROUP.(13);
   Cbmacro(MJM_SUB_P384_TAC,["t2";"zzx1";"resx"]);
   Cbgroup MCB_JM_GROUP.(14); Cbsteps 5; Cbmul("t1",144); Cbsteps 2;
   Cbgroup MCB_JM_GROUP.(15); Cbsteps 4; Cbmul("t2",192); Cbsteps 2;
   Cbmacro(MJM_SUB_P384_TAC,["resy";"t2";"t1"])];;

let MCB_JDOUBLESEL_TAC selth =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `out:int64`;
    `win:int64`; `w:num`; `bf:int64`; `neg:int64`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 496 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst P384_MONTJSCALARMULBASE_ROUTINES_EXEC] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory;
              bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** Entry: frame, argument saves, scan setup, pushes, locals ***)

  X86_STEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--22) THEN
  CB_SCAN_INIT_TAC THEN

  (*** The doubling with the scan of the 32-entry window ***)

  MCB_ACTIONS_TAC mcb_jd_body THEN

  (*** Exit: locals, pops, stores of the selected entry ***)

  W(fun (asl,w) ->
    let k = cb_state_num (asl,w) in
    let blk0 = k + 7 in
    X86_STEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC ((k+1)--(blk0+4)) THEN
    MEMORY_SPLIT_TAC 0 THEN MEMORY_SPLIT_TAC 1 THEN
    ABBREV_TAC `E = if val(bf:int64) = 0 then 0
                    else (w DIV 2 EXP (768 * (val bf - 1))) MOD 2 EXP 768` THEN
    CB_SEL_WORDS_TAC 32 `out:int64` THEN

    (*** The conditional negation of y and the return ***)

    CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC
     (map (fun j -> blk0 + j) [8;10;12;15;17;18]) ((blk0+5)--(blk0+33)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MCB_JD_POINT_TAC ("s"^string_of_int(blk0+33)); CB_SEL_TAC selth]);;

let MCB_JMIXADDSEL_TAC selth =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
    `x2:num`; `y2:num`; `win:int64`; `w:num`; `bf:int64`; `neg:int64`;
    `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 448 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst P384_MONTJSCALARMULBASE_ROUTINES_EXEC] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory;
              bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** Entry: frame, argument saves, scan setup, pushes, locals ***)

  X86_STEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC (1--23) THEN
  CB_SCAN_INIT_TAC THEN

  (*** The mixed addition with the scan of the 64-entry window ***)

  MCB_ACTIONS_TAC mcb_jm_body THEN

  (*** The z_1 = 0 multiplex, the exit, the stores of the entry ***)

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
    X86_STEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC ((k+1)--(blk0+4)) THEN
    MEMORY_SPLIT_TAC 0 THEN MEMORY_SPLIT_TAC 1 THEN
    ABBREV_TAC `E = if val(bf:int64) = 0 then 0
                    else (w DIV 2 EXP (768 * (val bf - 1))) MOD 2 EXP 768` THEN
    CB_SEL_WORDS_TAC 64 `p2:int64` THEN
    CB_ACCSTEPS_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC
     (map (fun j -> blk0 + j) [8;10;12;15;17;18]) ((blk0+5)--(blk0+33)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MCB_JM_POINT_TAC (st(blk0+33)); CB_SEL_TAC selth]);;

(* ------------------------------------------------------------------------- *)
(* The routine theorems.                                                     *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_JDOUBLESEL = time prove
 (p384_montjscalarmulbase_jdoublesel_goal,
  MCB_JDOUBLESEL_TAC bm_comb_sel);;

let P384_MONTJSCALARMULBASE_JMIXADDSEL = time prove
 (p384_montjscalarmulbase_jmixaddsel_goal,
  MCB_JMIXADDSEL_TAC bm_comb_sel);;

(* ------------------------------------------------------------------------- *)
(* The table in memory, the same as for p384_montjscalarmulbase_alt. The        *)
(* generic driver works with the _alt name of the table data.               *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_TABLE_DATA = TRANS p384_montjscalarmulbase_table_data
  (SYM p384_montjscalarmulbase_alt_table_data);;

let P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA =
  GEN_REWRITE_RULE (LAND_CONV o RAND_CONV) [GSYM P384_MONTJSCALARMULBASE_TABLE_DATA]
    P384_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;;

(* ------------------------------------------------------------------------- *)
(* The main correctness theorem of p384_montjscalarmulbase.                      *)
(* ------------------------------------------------------------------------- *)

let p384_montjscalarmulbase_tmc' =
  SPECL [`pc:num`; `tables:num`] p384_montjscalarmulbase_tmc;;

let bm_nonalt_correct_goal = `!res scalar n tables pc stackpointer.
        riprel32_within_bounds tables (pc + 0x213) /\
        ALL (nonoverlapping (stackpointer,976))
            [(word pc,0x3a43); (word tables,46176); (res,144); (scalar,48)] /\
        ALL (nonoverlapping (res,144)) [(word pc,0x3a43); (word tables,46176)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_tmc pc tables) /\
                  read RIP s = word(pc + 0x11) /\
                  bytes_loaded s (word tables)
                    p384_montjscalarmulbase_table_data /\
                  read RSP s = word_add stackpointer (word 504) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,6) s = n)
             (\s. read RIP s = word (pc + 0xb79) /\
                  represents_p384 (group_pow p384_group G_384 n)
                       (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,976)])`;;

let BM_JDSEL_TAC,BM_JMSEL_TAC =
  bm_call_tacs
   (p384_montjscalarmulbase_tmc',P384_MONTJSCALARMULBASE_EXEC,
    p384_montjscalarmulbase_routines_mc,
    P384_MONTJSCALARMULBASE_JDOUBLESEL,P384_MONTJSCALARMULBASE_JMIXADDSEL);;

let P384_MONTJSCALARMULBASE_CORRECT = time prove
 (bm_nonalt_correct_goal,
  BM_DRIVER_TAC P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA
   (P384_MONTJSCALARMULBASE_EXEC,BM_JDSEL_TAC,BM_JMSEL_TAC));;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 531) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1024),1024))
        [(word pc,LENGTH (p384_montjscalarmulbase_tmc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_montjscalarmulbase_tmc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1024),1032)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_montjscalarmulbase_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_montjscalarmulbase_table_data /\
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
  REWRITE_TAC[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_EXEC]
    P384_MONTJSCALARMULBASE_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 1024);;

(* Bridge equation relating the IBT mc to the trimmed mc, for ADD_IBT_RULE
   on these relocatable (pc- and table-parametrized) mcs. *)

let P384_MONTJSCALARMULBASE_MC_BRIDGE = prove
 (`!pc tables. p384_montjscalarmulbase_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p384_montjscalarmulbase_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_montjscalarmulbase_mc;
              p384_montjscalarmulbase_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &531:int = &pc + &535`]);;

let LENGTH_P384_MONTJSCALARMULBASE_MC = prove
 (`!pc tables. LENGTH (p384_montjscalarmulbase_mc pc tables) = 0x3a47`,
  REWRITE_TAC[P384_MONTJSCALARMULBASE_MC_BRIDGE; LENGTH_APPEND; LENGTH;
              fst P384_MONTJSCALARMULBASE_EXEC] THEN ARITH_TAC);;

let P384_MONTJSCALARMULBASE_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 535) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1024),1024))
        [(word pc,LENGTH (p384_montjscalarmulbase_mc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_montjscalarmulbase_mc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1024),1032)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_montjscalarmulbase_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_montjscalarmulbase_table_data /\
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
  REWRITE_TAC[LENGTH_P384_MONTJSCALARMULBASE_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_MONTJSCALARMULBASE_MC_BRIDGE)
    (REWRITE_RULE[fst P384_MONTJSCALARMULBASE_EXEC]
      P384_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Correctness of Windows ABI version.                                       *)
(* ------------------------------------------------------------------------- *)

(* The Windows entry prepends an ABI dispatcher to the standard ABI body:
   it saves rdi, rsi and xmm6-xmm15, calls the standard code and restores
   them. *)

let p384_montjscalarmulbase_windows_mc,_ =
  define_assert_relocs_from_elf
    "p384_montjscalarmulbase_windows_mc"
    "x86/p384/p384_montjscalarmulbase.obj"
    (fun b ADDR -> p384_montjscalarmulbase_body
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

let p384_montjscalarmulbase_windows_tmc =
  define_trimmed "p384_montjscalarmulbase_windows_tmc"
                 p384_montjscalarmulbase_windows_mc;;

let WINDOWS_P384_MONTJSCALARMULBASE_EXEC =
  X86_MK_EXEC_RULE p384_montjscalarmulbase_windows_tmc;;

(* The standard ABI subroutine with the SIMD part of its frame made precise,
   as needed for the Windows wrapper, which must preserve xmm6-xmm15. *)

let BM_STD_CALL_CORRECT_NONALT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 531) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1024),1024))
        [(word pc,LENGTH (p384_montjscalarmulbase_tmc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_montjscalarmulbase_tmc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1024),1032)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_montjscalarmulbase_tmc pc tables) /\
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
                     ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
          MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 1024),1024)])`,
  REWRITE_TAC[fst P384_MONTJSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_EXEC]
    P384_MONTJSCALARMULBASE_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 1024);;

let P384_MONTJSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 687) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1216),1216))
        [(word pc,LENGTH (p384_montjscalarmulbase_windows_tmc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_montjscalarmulbase_windows_tmc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1216),1224)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_montjscalarmulbase_windows_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_montjscalarmulbase_table_data /\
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
                     bytes(word_sub stackpointer (word 1216),1216)])`,
  REWRITE_TAC[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              fst WINDOWS_P384_MONTJSCALARMULBASE_EXEC] THEN
  REPLICATE_TAC 5 GEN_TAC THEN WORD_FORALL_OFFSET_TAC 1216 THEN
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
  ENSURES_PRESERVED_TAC "init_xmm13" `ZMM13 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm14" `ZMM14 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm15" `ZMM15 :> bottomhalf :> bottomhalf` THEN
  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM [YMM6; YMM7; YMM8; YMM9; YMM10; YMM11; YMM12;
                         YMM13; YMM14; YMM15]) THEN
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
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC WINDOWS_P384_MONTJSCALARMULBASE_EXEC (1--16) THEN
  X86_SUBROUTINE_SIM_TAC
    (p384_montjscalarmulbase_windows_tmc,
     WINDOWS_P384_MONTJSCALARMULBASE_EXEC,
     0x9c,p384_montjscalarmulbase_tmc,BM_STD_CALL_CORRECT_NONALT)
    [`read RDI s`; `read RSI s`;
     `read (memory :> bytes (read RSI s,8 * 6)) s`; `tables:num`;
     `pc + 0x9c`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
    17 THEN
  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s17`;
    `ymm7_epilog = read YMM7 s17`;
    `ymm8_epilog = read YMM8 s17`;
    `ymm9_epilog = read YMM9 s17`;
    `ymm10_epilog = read YMM10 s17`;
    `ymm11_epilog = read YMM11 s17`;
    `ymm12_epilog = read YMM12 s17`;
    `ymm13_epilog = read YMM13 s17`;
    `ymm14_epilog = read YMM14 s17`;
    `ymm15_epilog = read YMM15 s17`] THEN
  X86_STEPS_TAC WINDOWS_P384_MONTJSCALARMULBASE_EXEC (18--31) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let P384_MONTJSCALARMULBASE_WINDOWS_MC_BRIDGE = prove
 (`!pc tables. p384_montjscalarmulbase_windows_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p384_montjscalarmulbase_windows_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_montjscalarmulbase_windows_mc;
              p384_montjscalarmulbase_windows_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &687:int = &pc + &691`]);;

let LENGTH_P384_MONTJSCALARMULBASE_WINDOWS_MC = prove
 (`!pc tables.
     LENGTH (p384_montjscalarmulbase_windows_mc pc tables) = 0x3ae3`,
  REWRITE_TAC[P384_MONTJSCALARMULBASE_WINDOWS_MC_BRIDGE; LENGTH_APPEND;
              LENGTH; fst WINDOWS_P384_MONTJSCALARMULBASE_EXEC] THEN
  ARITH_TAC);;

let P384_MONTJSCALARMULBASE_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 691) /\
    ALL (nonoverlapping (word_sub stackpointer (word 1216),1216))
        [(word pc,LENGTH (p384_montjscalarmulbase_windows_mc pc tables));
         (word tables,46176); (scalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,LENGTH (p384_montjscalarmulbase_windows_mc pc tables));
         (word tables,46176);
         (word_sub stackpointer (word 1216),1224)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_montjscalarmulbase_windows_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_montjscalarmulbase_table_data /\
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
                     bytes(word_sub stackpointer (word 1216),1216)])`,
  REWRITE_TAC[LENGTH_P384_MONTJSCALARMULBASE_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_MONTJSCALARMULBASE_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P384_MONTJSCALARMULBASE_EXEC]
      P384_MONTJSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

(* Constant-time and memory safety of the two local routines of
   p384_montjscalarmulbase. *)

(* The local copies of the field operations, sharpened in the same way as
   the correctness theorems used for the calls. *)

let MCB_LOCAL_MONTMUL_P384_SAFE = time
  (X86_SIMD_SHARPEN_RULE BIGNUM_MONTMUL_P384_NOIBT_SUBROUTINE_SAFE)
  (X86_PROMOTE_RETURN_STACK_TAC bignum_montmul_p384_tmc
     BIGNUM_MONTMUL_P384_SAFE `[RBX; RBP; R12; R13; R14; R15]` 48 THEN
   DISCHARGE_SAFETY_PROPERTY_TAC);;

let MCB_LOCAL_MONTSQR_P384_SAFE = time
  (X86_SIMD_SHARPEN_RULE BIGNUM_MONTSQR_P384_NOIBT_SUBROUTINE_SAFE)
  (X86_PROMOTE_RETURN_STACK_TAC bignum_montsqr_p384_tmc
     BIGNUM_MONTSQR_P384_SAFE `[RBX; RBP; R12; R13; R14; R15]` 48 THEN
   DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The calls: bignum_montmul_p384 at blob offset 0x25e3 and
   bignum_montsqr_p384 at 0x2a95. *)

let MCB_SAFE_CALLS =
  let mc = p384_montjscalarmulbase_routines_mc
  and ex = P384_MONTJSCALARMULBASE_ROUTINES_EXEC
  and entry off =
    mk_comb(`word:num->int64`,
      mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off)) in
  [entry 0x25e3,
   CB_SAFE_CALL_TAC mc ex 0x25e3 bignum_montmul_p384_tmc
     [`read RDI s`; `read RSI s`; `read RDX s`] "H_MUL_SAFE";
   entry 0x2a95,
   CB_SAFE_CALL_TAC mc ex 0x2a95 bignum_montsqr_p384_tmc
     [`read RDI s`; `read RSI s`] "H_SQR_SAFE"];;

let MCB_SAFE_CALLEES =
  [MCB_LOCAL_MONTMUL_P384_SAFE,"H_MUL_SAFE";
   MCB_LOCAL_MONTSQR_P384_SAFE,"H_SQR_SAFE"];;

(* The statements. *)

let p384_montjscalarmulbase_jmixaddsel_safe_goal =
 `exists f_events.
    forall e p3 p1 p2 win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 448),456))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc);
          (p1,144); (p2,96); (p3,144); (win,6144)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc);
          (p2,96); (win,6144)] /\
     ALL (nonoverlapping (p2,96))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc); (win,6144)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
               read RIP s = word(pc + 0x105b) /\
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
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144); memory :> bytes(p2,96);
                      memory :> bytes(word_sub stackpointer (word 448),448)])`;;

let p384_montjscalarmulbase_jdoublesel_safe_goal =
 `exists f_events.
    forall e p3 p1 out win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 496),504))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc);
          (p1,144); (out,96); (p3,144); (win,3072)] /\
     ALL (nonoverlapping (p3,144))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc);
          (out,96); (win,3072)] /\
     ALL (nonoverlapping (out,96))
         [(word pc,LENGTH p384_montjscalarmulbase_routines_mc);
          (p1,144); (win,3072)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) p384_montjscalarmulbase_routines_mc /\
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
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144); memory :> bytes(out,96);
                      memory :> bytes(word_sub stackpointer (word 496),496)])`;;

let P384_MONTJSCALARMULBASE_JDOUBLESEL_SAFE = time prove
 (p384_montjscalarmulbase_jdoublesel_safe_goal,
  CB_SAFE_ROUTINE_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC
    MCB_SAFE_CALLEES MCB_SAFE_CALLS 496);;

let P384_MONTJSCALARMULBASE_JMIXADDSEL_SAFE = time prove
 (p384_montjscalarmulbase_jmixaddsel_safe_goal,
  CB_SAFE_ROUTINE_TAC P384_MONTJSCALARMULBASE_ROUTINES_EXEC
    MCB_SAFE_CALLEES MCB_SAFE_CALLS 448);;

let full_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`46176`]
    ~keep_maychanges:true
    (assoc "p384_montjscalarmulbase" subroutine_signatures)
    P384_MONTJSCALARMULBASE_CORRECT
    P384_MONTJSCALARMULBASE_EXEC;;

let P384_MONTJSCALARMULBASE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           riprel32_within_bounds tables (pc + 531) /\
           ALL (nonoverlapping (stackpointer,976))
           [word pc,14915; word tables,46176; res,144; scalar,48] /\
           ALL (nonoverlapping (res,144)) [word pc,14915; word tables,46176]
           ==> ensures x86
               (\s.
                    bytes_loaded s (word pc)
                    (p384_montjscalarmulbase_tmc pc tables) /\
                    read RIP s = word (pc + 17) /\
                    bytes_loaded s (word tables)
                    p384_montjscalarmulbase_table_data /\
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
                 ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
                MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
                MAYCHANGE
                [memory :> bytes (res,144);
                 memory :> bytes (stackpointer,976)])`,
  ASSERT_CONCL_TAC full_spec THEN
  BM_SAFE_TAC
   (p384_montjscalarmulbase_tmc',P384_MONTJSCALARMULBASE_EXEC,
    p384_montjscalarmulbase_routines_mc)
   P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA
   P384_MONTJSCALARMULBASE_JDOUBLESEL_SAFE
   P384_MONTJSCALARMULBASE_JMIXADDSEL_SAFE);;

let P384_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 531) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1024),1024))
        [word pc,LENGTH (p384_montjscalarmulbase_tmc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_montjscalarmulbase_tmc pc tables);
         word tables,46176; word_sub stackpointer (word 1024),1032]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_montjscalarmulbase_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_montjscalarmulbase_table_data /\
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
  REWRITE_TAC[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_EXEC]
    P384_MONTJSCALARMULBASE_SAFE)
   `[RBX; RBP; R12; R13; R14; R15]` 1024 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P384_MONTJSCALARMULBASE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 535) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1024),1024))
        [word pc,LENGTH (p384_montjscalarmulbase_mc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_montjscalarmulbase_mc pc tables);
         word tables,46176; word_sub stackpointer (word 1024),1032]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_montjscalarmulbase_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_montjscalarmulbase_table_data /\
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
  REWRITE_TAC[LENGTH_P384_MONTJSCALARMULBASE_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_MONTJSCALARMULBASE_MC_BRIDGE)
    (REWRITE_RULE[fst P384_MONTJSCALARMULBASE_EXEC]
      P384_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_SAFE)));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof of Windows ABI version.             *)
(* ------------------------------------------------------------------------- *)

(* The safety counterpart of BM_STD_CALL_CORRECT_NONALT, with the same precise
   SIMD frame for use in the Windows wrapper. *)

let BM_STD_CALL_SAFE_NONALT = time prove
 (subst
   [`MAYCHANGE [RIP] ,,
     MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
     MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
     MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events]`,
    `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI`]
   (concl P384_MONTJSCALARMULBASE_NOIBT_SUBROUTINE_SAFE),
  REWRITE_TAC[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULBASE_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_EXEC]
    P384_MONTJSCALARMULBASE_SAFE)
   `[RBX; RBP; R12; R13; R14; R15]` 1024 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P384_MONTJSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 687) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1216),1216))
        [word pc,LENGTH (p384_montjscalarmulbase_windows_tmc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_montjscalarmulbase_windows_tmc pc tables);
         word tables,46176; word_sub stackpointer (word 1216),1224]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_montjscalarmulbase_windows_tmc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_montjscalarmulbase_table_data /\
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
                        (word_sub stackpointer (word 1216))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 1216),1224;
                         word tables,46176]
                        [res,144; word_sub stackpointer (word 1216),1216]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 1216),1216)])`,
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULBASE_EXEC] BM_STD_CALL_SAFE_NONALT)
   "H_CALLEE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REWRITE_TAC[P384_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              fst WINDOWS_P384_MONTJSCALARMULBASE_EXEC] THEN
  REPLICATE_TAC 4 GEN_TAC THEN WORD_FORALL_OFFSET_TAC 1216 THEN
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
  ENSURES_PRESERVED_TAC "init_xmm13" `ZMM13 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm14" `ZMM14 :> bottomhalf :> bottomhalf` THEN
  ENSURES_PRESERVED_TAC "init_xmm15" `ZMM15 :> bottomhalf :> bottomhalf` THEN
  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM [YMM6; YMM7; YMM8; YMM9; YMM10; YMM11; YMM12;
                         YMM13; YMM14; YMM15]) THEN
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
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC WINDOWS_P384_MONTJSCALARMULBASE_EXEC (1--16) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (p384_montjscalarmulbase_windows_tmc,
       WINDOWS_P384_MONTJSCALARMULBASE_EXEC,
       0x9c,p384_montjscalarmulbase_tmc,subth)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `tables:num`;
       `pc + 0x9c`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
      17) THENL
   [EXISTS_E2_TAC(ref [`tables:num`;`pc:num`;`stackpointer:int64`]);
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`ymm6_epilog = read YMM6 s17`;
    `ymm7_epilog = read YMM7 s17`;
    `ymm8_epilog = read YMM8 s17`;
    `ymm9_epilog = read YMM9 s17`;
    `ymm10_epilog = read YMM10 s17`;
    `ymm11_epilog = read YMM11 s17`;
    `ymm12_epilog = read YMM12 s17`;
    `ymm13_epilog = read YMM13 s17`;
    `ymm14_epilog = read YMM14 s17`;
    `ymm15_epilog = read YMM15 s17`] THEN
  X86_STEPS_TAC WINDOWS_P384_MONTJSCALARMULBASE_EXEC (18--31) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_BLAST) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P384_MONTJSCALARMULBASE_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar tables pc stackpointer returnaddress.
        riprel32_within_bounds tables (pc + 691) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1216),1216))
        [word pc,LENGTH (p384_montjscalarmulbase_windows_mc pc tables);
         word tables,46176; scalar,48] /\
        ALL (nonoverlapping (res,144))
        [word pc,LENGTH (p384_montjscalarmulbase_windows_mc pc tables);
         word tables,46176; word_sub stackpointer (word 1216),1224]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   (p384_montjscalarmulbase_windows_mc pc tables) /\
                 read RIP s = word pc /\
                 bytes_loaded s (word tables)
                   p384_montjscalarmulbase_table_data /\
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
                        (word_sub stackpointer (word 1216))
                        returnaddress /\
                      memaccess_inbounds e2
                        [scalar,48; res,144;
                         word_sub stackpointer (word 1216),1224;
                         word tables,46176]
                        [res,144; word_sub stackpointer (word 1216),1216]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,144);
              memory :> bytes (word_sub stackpointer (word 1216),1216)])`,
  REWRITE_TAC[LENGTH_P384_MONTJSCALARMULBASE_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_MONTJSCALARMULBASE_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P384_MONTJSCALARMULBASE_EXEC]
      P384_MONTJSCALARMULBASE_NOIBT_WINDOWS_SUBROUTINE_SAFE)));;
