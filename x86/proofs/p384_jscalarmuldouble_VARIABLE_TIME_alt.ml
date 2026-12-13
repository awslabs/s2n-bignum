(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Double scalar multiplication for NIST P-384, not constant-time: given a   *)
(* point P and scalars n and m, compute n * P + m * G for the standard       *)
(* generator G, using width-5 wNAF for n with a table of odd multiples of P  *)
(* built at runtime and width-7 wNAF for m with a static table of G. Points  *)
(* are in plain (non-Montgomery) Jacobian coordinates.                       *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;
needs "Library/isum.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "x86/proofs/bignum_inv_p384.ml";;
needs "x86/proofs/bignum_mul_p384_alt.ml";;
needs "x86/proofs/bignum_sqr_p384_alt.ml";;
needs "x86/proofs/consttime.ml";;
needs "common/p384_scalarmuldouble.ml";;
needs "x86/proofs/utils/p384_scalarmuldouble_common.ml";;

(* ------------------------------------------------------------------------- *)
(* Code.                                                                     *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_relocs_from_elf
        "x86/p384/p384_jscalarmuldouble_VARIABLE_TIME_alt.o";;
 ****)

let p384_jscalarmuldouble_VARIABLE_TIME_alt_body :
  'a. int list -> (int list -> 'a) -> (string * int -> 'a) -> 'a list =
  fun prefix b ADDR -> [b(prefix @ [
  0x41; 0x57;              (* PUSH (% r15) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x55;                    (* PUSH (% rbp) *)
  0x53;                    (* PUSH (% rbx) *)
  0x48; 0x81; 0xec; 0x10; 0x0f; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 3856)) *)
  0x49; 0x89; 0xfc;        (* MOV (% r12) (% rdi) *)
  0x48; 0x8d; 0x1d]); ADDR ("WHOLE_READONLY_data",(-4)); b[
                           (* LEA (% rbx) (Riprel (word_sx (iword (&WHOLE_READONLY_data - (&pc + &31))))) *)
  0x48; 0x8b; 0x01;        (* MOV (% rax) (Memop Quadword (%% (rcx,0))) *)
  0x48; 0x89; 0x84; 0x24; 0xb0; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2992))) (% rax) *)
  0x48; 0x8b; 0x41; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rcx,8))) *)
  0x48; 0x89; 0x84; 0x24; 0xb8; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3000))) (% rax) *)
  0x48; 0x8b; 0x41; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rcx,16))) *)
  0x48; 0x89; 0x84; 0x24; 0xc0; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3008))) (% rax) *)
  0x48; 0x8b; 0x41; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rcx,24))) *)
  0x48; 0x89; 0x84; 0x24; 0xc8; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3016))) (% rax) *)
  0x48; 0x8b; 0x41; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rcx,32))) *)
  0x48; 0x89; 0x84; 0x24; 0xd0; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3024))) (% rax) *)
  0x48; 0x8b; 0x41; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rcx,40))) *)
  0x48; 0x89; 0x84; 0x24; 0xd8; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3032))) (% rax) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x89; 0x84; 0x24; 0xe0; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,3040))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xa0; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2976))) (% rax) *)
  0x48; 0x8b; 0x42; 0x60;  (* MOV (% rax) (Memop Quadword (%% (rdx,96))) *)
  0x48; 0x0b; 0x42; 0x68;  (* OR (% rax) (Memop Quadword (%% (rdx,104))) *)
  0x48; 0x0b; 0x42; 0x70;  (* OR (% rax) (Memop Quadword (%% (rdx,112))) *)
  0x48; 0x0b; 0x42; 0x78;  (* OR (% rax) (Memop Quadword (%% (rdx,120))) *)
  0x48; 0x0b; 0x82; 0x80; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rdx,128))) *)
  0x48; 0x0b; 0x82; 0x88; 0x00; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rdx,136))) *)
  0x4c; 0x8b; 0x06;        (* MOV (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x70; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2928))) (% r8) *)
  0x4c; 0x8b; 0x46; 0x08;  (* MOV (% r8) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x78; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2936))) (% r8) *)
  0x4c; 0x8b; 0x46; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x80; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2944))) (% r8) *)
  0x4c; 0x8b; 0x46; 0x18;  (* MOV (% r8) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x88; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2952))) (% r8) *)
  0x4c; 0x8b; 0x46; 0x20;  (* MOV (% r8) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x90; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2960))) (% r8) *)
  0x4c; 0x8b; 0x46; 0x28;  (* MOV (% r8) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x98; 0x0b; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,2968))) (% r8) *)
  0x4c; 0x8b; 0x02;        (* MOV (% r8) (Memop Quadword (%% (rdx,0))) *)
  0x4c; 0x0f; 0x44; 0x03;  (* CMOVE (% r8) (Memop Quadword (%% (rbx,0))) *)
  0x4c; 0x89; 0x84; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,480))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x08;  (* MOV (% r8) (Memop Quadword (%% (rdx,8))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x08;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,8))) *)
  0x4c; 0x89; 0x84; 0x24; 0xe8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,488))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x10;  (* MOV (% r8) (Memop Quadword (%% (rdx,16))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x10;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,16))) *)
  0x4c; 0x89; 0x84; 0x24; 0xf0; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,496))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x18;  (* MOV (% r8) (Memop Quadword (%% (rdx,24))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x18;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,24))) *)
  0x4c; 0x89; 0x84; 0x24; 0xf8; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,504))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x20;  (* MOV (% r8) (Memop Quadword (%% (rdx,32))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x20;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,32))) *)
  0x4c; 0x89; 0x84; 0x24; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,512))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x28;  (* MOV (% r8) (Memop Quadword (%% (rdx,40))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x28;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,40))) *)
  0x4c; 0x89; 0x84; 0x24; 0x08; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,520))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x30;  (* MOV (% r8) (Memop Quadword (%% (rdx,48))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x30;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,48))) *)
  0x4c; 0x89; 0x84; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,528))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x38;  (* MOV (% r8) (Memop Quadword (%% (rdx,56))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x38;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,56))) *)
  0x4c; 0x89; 0x84; 0x24; 0x18; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,536))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x40;  (* MOV (% r8) (Memop Quadword (%% (rdx,64))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x40;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,64))) *)
  0x4c; 0x89; 0x84; 0x24; 0x20; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,544))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x48;  (* MOV (% r8) (Memop Quadword (%% (rdx,72))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x48;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,72))) *)
  0x4c; 0x89; 0x84; 0x24; 0x28; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,552))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x50;  (* MOV (% r8) (Memop Quadword (%% (rdx,80))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x50;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,80))) *)
  0x4c; 0x89; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,560))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x58;  (* MOV (% r8) (Memop Quadword (%% (rdx,88))) *)
  0x4c; 0x0f; 0x44; 0x43; 0x58;
                           (* CMOVE (% r8) (Memop Quadword (%% (rbx,88))) *)
  0x4c; 0x89; 0x84; 0x24; 0x38; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,568))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x60;  (* MOV (% r8) (Memop Quadword (%% (rdx,96))) *)
  0x49; 0xc7; 0xc1; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Imm32 (word 1)) *)
  0x4d; 0x0f; 0x44; 0xc1;  (* CMOVE (% r8) (% r9) *)
  0x4c; 0x89; 0x84; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,576))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x68;  (* MOV (% r8) (Memop Quadword (%% (rdx,104))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x48; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,584))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x70;  (* MOV (% r8) (Memop Quadword (%% (rdx,112))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x50; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,592))) (% r8) *)
  0x4c; 0x8b; 0x42; 0x78;  (* MOV (% r8) (Memop Quadword (%% (rdx,120))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x58; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,600))) (% r8) *)
  0x4c; 0x8b; 0x82; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rdx,128))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x60; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,608))) (% r8) *)
  0x4c; 0x8b; 0x82; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rdx,136))) *)
  0x4c; 0x0f; 0x44; 0xc0;  (* CMOVE (% r8) (% rax) *)
  0x4c; 0x89; 0x84; 0x24; 0x68; 0x02; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,616))) (% r8) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,3056)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x70; 0x0b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2928)) *)
  0xba; 0x05; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 5)) *)
  0xe8; 0xab; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2219)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x0d; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,3456)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2992)) *)
  0xba; 0x07; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 7)) *)
  0xe8; 0x91; 0x08; 0x00; 0x00;
                           (* CALL (Imm32 (word 2193)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,480)) *)
  0xe8; 0xec; 0x15; 0x00; 0x00;
                           (* CALL (Imm32 (word 5612)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,624)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,480)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0xce; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 3022)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,768)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,624)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0xb1; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2993)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,912)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,768)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x94; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2964)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1056)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,912)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x77; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2935)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1200)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1056)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x5a; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2906)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1344)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1200)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x3d; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2877)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x05; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1488)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1344)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0xe8; 0x20; 0x0b; 0x00; 0x00;
                           (* CALL (Imm32 (word 2848)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2400)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,576)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,720)) *)
  0xe8; 0x4b; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16203)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2448)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x60; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2400)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,864)) *)
  0xe8; 0x2e; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16174)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2496)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2448)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1008)) *)
  0xe8; 0x11; 0x3f; 0x00; 0x00;
                           (* CALL (Imm32 (word 16145)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2544)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2496)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1152)) *)
  0xe8; 0xf4; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 16116)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2592)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x09; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2544)) *)
  0x48; 0x8d; 0x94; 0x24; 0x10; 0x05; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1296)) *)
  0xe8; 0xd7; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 16087)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x50; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2640)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2592)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa0; 0x05; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1440)) *)
  0xe8; 0xba; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 16058)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2688)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2640)) *)
  0x48; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1584)) *)
  0xe8; 0x9d; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 16029)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x80; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2688)) *)
  0xe8; 0xd4; 0x24; 0x00; 0x00;
                           (* CALL (Imm32 (word 9428)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0x50; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2640)) *)
  0xe8; 0x6b; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 15979)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0x30; 0x06; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1584)) *)
  0xe8; 0x4e; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 15950)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0x31; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 15921)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2880)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0x14; 0x3e; 0x00; 0x00;
                           (* CALL (Imm32 (word 15892)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x00; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2304)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xd0; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1488)) *)
  0x48; 0x8d; 0x94; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2832)) *)
  0xe8; 0xf7; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15863)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x30; 0x09; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2352)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x00; 0x06; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1536)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2880)) *)
  0xe8; 0xda; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15834)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0x20; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2592)) *)
  0xe8; 0xbd; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15805)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0xa0; 0x05; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1440)) *)
  0xe8; 0xa0; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15776)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0x83; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15747)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2880)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0x66; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15718)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xa0; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2208)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x40; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1344)) *)
  0x48; 0x8d; 0x94; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2832)) *)
  0xe8; 0x49; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15689)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xd0; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2256)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x70; 0x05; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1392)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2880)) *)
  0xe8; 0x2c; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15660)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x09; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2544)) *)
  0xe8; 0x0f; 0x3d; 0x00; 0x00;
                           (* CALL (Imm32 (word 15631)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0x10; 0x05; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1296)) *)
  0xe8; 0xf2; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15602)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0xd5; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15573)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2880)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0xb8; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15544)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2112)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1200)) *)
  0x48; 0x8d; 0x94; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2832)) *)
  0xe8; 0x9b; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15515)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x70; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2160)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1248)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2880)) *)
  0xe8; 0x7e; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15486)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x09; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2496)) *)
  0xe8; 0x61; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15457)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0x80; 0x04; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1152)) *)
  0xe8; 0x44; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15428)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0x27; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15399)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2880)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0x0a; 0x3c; 0x00; 0x00;
                           (* CALL (Imm32 (word 15370)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2016)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x20; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1056)) *)
  0x48; 0x8d; 0x94; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2832)) *)
  0xe8; 0xed; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15341)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x10; 0x08; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2064)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x50; 0x04; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,1104)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2880)) *)
  0xe8; 0xd0; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15312)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x09; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2448)) *)
  0xe8; 0xb3; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15283)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,1008)) *)
  0xe8; 0x96; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15254)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0x79; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15225)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2880)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0x5c; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15196)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x80; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1920)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,912)) *)
  0x48; 0x8d; 0x94; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2832)) *)
  0xe8; 0x3f; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15167)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1968)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,960)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2880)) *)
  0xe8; 0x22; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15138)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x09; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2400)) *)
  0xe8; 0x05; 0x3b; 0x00; 0x00;
                           (* CALL (Imm32 (word 15109)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0x60; 0x03; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,864)) *)
  0xe8; 0xe8; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 15080)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0xcb; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 15051)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2880)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0xae; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 15022)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1824)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x00; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,768)) *)
  0x48; 0x8d; 0x94; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2832)) *)
  0xe8; 0x91; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14993)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x50; 0x07; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1872)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x30; 0x03; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,816)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2880)) *)
  0xe8; 0x74; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14964)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,576)) *)
  0xe8; 0x57; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14935)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0xd0; 0x02; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,720)) *)
  0xe8; 0x3a; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14906)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2784)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0x1d; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14877)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2880)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0x94; 0x24; 0xe0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2784)) *)
  0xe8; 0x00; 0x3a; 0x00; 0x00;
                           (* CALL (Imm32 (word 14848)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1728)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x70; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,624)) *)
  0x48; 0x8d; 0x94; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2832)) *)
  0xe8; 0xe3; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14819)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1776)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xa0; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,672)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2880)) *)
  0xe8; 0xc6; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14790)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2736)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2736)) *)
  0xe8; 0xa9; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14761)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,2880)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,2832)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb0; 0x0a; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2736)) *)
  0xe8; 0x8c; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14732)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1632)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xe0; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,480)) *)
  0x48; 0x8d; 0x94; 0x24; 0x10; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2832)) *)
  0xe8; 0x6f; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14703)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1680)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x10; 0x02; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,528)) *)
  0x48; 0x8d; 0x94; 0x24; 0x40; 0x0b; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,2880)) *)
  0xe8; 0x52; 0x39; 0x00; 0x00;
                           (* CALL (Imm32 (word 14674)) *)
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
  0x4c; 0x8d; 0xac; 0x24; 0xf0; 0x0b; 0x00; 0x00;
                           (* LEA (% r13) (%% (rsp,3056)) *)
  0x4c; 0x8d; 0xb4; 0x24; 0x80; 0x0d; 0x00; 0x00;
                           (* LEA (% r14) (%% (rsp,3456)) *)
  0xbd; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (% ebp) (Imm32 (word 384)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x88; 0x0e; 0x00; 0x00;
                           (* CALL (Imm32 (word 3720)) *)
  0x41; 0x0f; 0xb6; 0x74; 0x2d; 0x00;
                           (* MOVZX (% esi) (Memop Byte (%%% (r13,0,rbp))) *)
  0x85; 0xf6;              (* TEST (% esi) (% esi) *)
  0x74; 0x1a;              (* JE (Imm8 (word 26)) *)
  0x81; 0xf6; 0x80; 0x00; 0x00; 0x00;
                           (* XOR (% esi) (Imm32 (word 128)) *)
  0x48; 0x81; 0xee; 0x80; 0x00; 0x00; 0x00;
                           (* SUB (% rsi) (Imm32 (word 128)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x60; 0x06; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,1632)) *)
  0xe8; 0x66; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 358)) *)
  0x41; 0x0f; 0xb6; 0x34; 0x2e;
                           (* MOVZX (% esi) (Memop Byte (%%% (r14,0,rbp))) *)
  0x85; 0xf6;              (* TEST (% esi) (% esi) *)
  0x74; 0x15;              (* JE (Imm8 (word 21)) *)
  0x81; 0xf6; 0x80; 0x00; 0x00; 0x00;
                           (* XOR (% esi) (Imm32 (word 128)) *)
  0x48; 0x81; 0xee; 0x80; 0x00; 0x00; 0x00;
                           (* SUB (% rsi) (Imm32 (word 128)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0xe8; 0x48; 0x01; 0x00; 0x00;
                           (* CALL (Imm32 (word 328)) *)
  0x48; 0x83; 0xed; 0x01;  (* SUB (% rbp) (Imm8 (word 1)) *)
  0x73; 0xab;              (* JAE (Imm8 (word 171)) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x49; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (r12,0))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x49; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (r12,8))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x49; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (r12,16))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x49; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (r12,24))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x49; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (r12,32))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x49; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (r12,40))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x49; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (r12,48))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x38;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,56))) *)
  0x49; 0x89; 0x44; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (r12,56))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x49; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (r12,64))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x48;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,72))) *)
  0x49; 0x89; 0x44; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (r12,72))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x49; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (r12,80))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x49; 0x89; 0x44; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (r12,88))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x49; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (r12,96))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x49; 0x89; 0x44; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (r12,104))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x49; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (r12,112))) (% rax) *)
  0x48; 0x8b; 0x44; 0x24; 0x78;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,120))) *)
  0x49; 0x89; 0x44; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (r12,120))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x49; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (r12,128))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x49; 0x89; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (r12,136))) (% rax) *)
  0x48; 0x81; 0xc4; 0x10; 0x0f; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 3856)) *)
  0x5b;                    (* POP (% rbx) *)
  0x5d;                    (* POP (% rbp) *)
  0x41; 0x5c;              (* POP (% r12) *)
  0x41; 0x5d;              (* POP (% r13) *)
  0x41; 0x5e;              (* POP (% r14) *)
  0x41; 0x5f;              (* POP (% r15) *)
  0xc3;                    (* RET *)
  0x49; 0x89; 0xd0;        (* MOV (% r8) (% rdx) *)
  0x89; 0xd1;              (* MOV (% ecx) (% edx) *)
  0x41; 0xb9; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% r9d) (Imm32 (word 1)) *)
  0x49; 0xd3; 0xe1;        (* SHL (% r9) (% cl) *)
  0xff; 0xc9;              (* DEC (% ecx) *)
  0x41; 0xba; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (% r10d) (Imm32 (word 1)) *)
  0x49; 0xd3; 0xe2;        (* SHL (% r10) (% cl) *)
  0x49; 0xff; 0xc9;        (* DEC (% r9) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x21; 0xc8;        (* AND (% rax) (% r9) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x4c; 0x21; 0xd1;        (* AND (% rcx) (% r10) *)
  0x48; 0x8d; 0x14; 0x09;  (* LEA (% rdx) (%%% (rcx,0,rcx)) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x48; 0x01; 0xc2;        (* ADD (% rdx) (% rax) *)
  0x48; 0xd1; 0xe8;        (* SHR (% rax) (Imm8 (word 1)) *)
  0x48; 0x0f; 0x42; 0xc1;  (* CMOVB (% rax) (% rcx) *)
  0x49; 0x0f; 0x43; 0xd1;  (* CMOVAE (% rdx) (% r9) *)
  0x42; 0x88; 0x14; 0x1f;  (* MOV (Memop Byte (%%% (rdi,0,r11))) (% dl) *)
  0x4b; 0x8d; 0x0c; 0x03;  (* LEA (% rcx) (%%% (r11,0,r8)) *)
  0x48; 0x89; 0xca;        (* MOV (% rdx) (% rcx) *)
  0x48; 0xc1; 0xea; 0x06;  (* SHR (% rdx) (Imm8 (word 6)) *)
  0x48; 0x8b; 0x14; 0xd6;  (* MOV (% rdx) (Memop Quadword (%%% (rsi,3,rdx))) *)
  0x48; 0xd3; 0xea;        (* SHR (% rdx) (% cl) *)
  0x83; 0xe2; 0x01;        (* AND (% edx) (Imm8 (word 1)) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x48; 0x01; 0xd0;        (* ADD (% rax) (% rdx) *)
  0x49; 0xff; 0xc3;        (* INC (% r11) *)
  0x49; 0x81; 0xfb; 0x81; 0x01; 0x00; 0x00;
                           (* CMP (% r11) (Imm32 (word 385)) *)
  0x75; 0xb7;              (* JNE (Imm8 (word 183)) *)
  0xc3;                    (* RET *)
  0x48; 0x89; 0xf0;        (* MOV (% rax) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x0f; 0x48; 0xc6;  (* CMOVS (% rax) (% rsi) *)
  0x48; 0xd1; 0xe8;        (* SHR (% rax) (Imm8 (word 1)) *)
  0x48; 0x8d; 0x04; 0x40;  (* LEA (% rax) (%%% (rax,1,rax)) *)
  0x48; 0xc1; 0xe0; 0x05;  (* SHL (% rax) (Imm8 (word 5)) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x8b; 0x07;        (* MOV (% rax) (Memop Quadword (%% (rdi,0))) *)
  0x48; 0x89; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% rax) *)
  0x48; 0x8b; 0x47; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rdi,8))) *)
  0x48; 0x89; 0x84; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% rax) *)
  0x48; 0x8b; 0x47; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rdi,16))) *)
  0x48; 0x89; 0x84; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% rax) *)
  0x48; 0x8b; 0x47; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rdi,24))) *)
  0x48; 0x89; 0x84; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% rax) *)
  0x48; 0x8b; 0x47; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rdi,32))) *)
  0x48; 0x89; 0x84; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,328))) (% rax) *)
  0x48; 0x8b; 0x47; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rdi,40))) *)
  0x48; 0x89; 0x84; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,336))) (% rax) *)
  0x48; 0xb8; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 4294967295)) *)
  0x48; 0x2b; 0x47; 0x30;  (* SUB (% rax) (Memop Quadword (%% (rdi,48))) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x1b; 0x4f; 0x38;  (* SBB (% rcx) (Memop Quadword (%% (rdi,56))) *)
  0x48; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967294)) *)
  0x48; 0x1b; 0x57; 0x40;  (* SBB (% rdx) (Memop Quadword (%% (rdi,64))) *)
  0x49; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r8) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x47; 0x48;  (* SBB (% r8) (Memop Quadword (%% (rdi,72))) *)
  0x49; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r9) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x4f; 0x50;  (* SBB (% r9) (Memop Quadword (%% (rdi,80))) *)
  0x49; 0xc7; 0xc2; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0x57; 0x58;  (* SBB (% r10) (Memop Quadword (%% (rdi,88))) *)
  0x48; 0x85; 0xf6;        (* TEST (% rsi) (% rsi) *)
  0x48; 0x0f; 0x49; 0x47; 0x30;
                           (* CMOVNS (% rax) (Memop Quadword (%% (rdi,48))) *)
  0x48; 0x0f; 0x49; 0x4f; 0x38;
                           (* CMOVNS (% rcx) (Memop Quadword (%% (rdi,56))) *)
  0x48; 0x0f; 0x49; 0x57; 0x40;
                           (* CMOVNS (% rdx) (Memop Quadword (%% (rdi,64))) *)
  0x4c; 0x0f; 0x49; 0x47; 0x48;
                           (* CMOVNS (% r8) (Memop Quadword (%% (rdi,72))) *)
  0x4c; 0x0f; 0x49; 0x4f; 0x50;
                           (* CMOVNS (% r9) (Memop Quadword (%% (rdi,80))) *)
  0x4c; 0x0f; 0x49; 0x57; 0x58;
                           (* CMOVNS (% r10) (Memop Quadword (%% (rdi,88))) *)
  0x48; 0x89; 0x84; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,344))) (% rax) *)
  0x48; 0x89; 0x8c; 0x24; 0x60; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,352))) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0x68; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,360))) (% rdx) *)
  0x4c; 0x89; 0x84; 0x24; 0x70; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,368))) (% r8) *)
  0x4c; 0x89; 0x8c; 0x24; 0x78; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,376))) (% r9) *)
  0x4c; 0x89; 0x94; 0x24; 0x80; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,384))) (% r10) *)
  0x48; 0x8d; 0xbc; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,152)) *)
  0x48; 0x8d; 0x74; 0x24; 0x08;
                           (* LEA (% rsi) (%% (rsp,8)) *)
  0x48; 0x8d; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,296)) *)
  0xe8; 0x51; 0x14; 0x00; 0x00;
                           (* CALL (Imm32 (word 5201)) *)
  0x48; 0x8b; 0x84; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,248))) *)
  0x48; 0x0b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x0b; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x0b; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x0b; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x0b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* OR (% rax) (Memop Quadword (%% (rsp,288))) *)
  0x0f; 0x85; 0xc1; 0x00; 0x00; 0x00;
                           (* JNE (Imm32 (word 193)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,392)) *)
  0x48; 0x8d; 0x74; 0x24; 0x68;
                           (* LEA (% rsi) (%% (rsp,104)) *)
  0x48; 0x8d; 0x54; 0x24; 0x68;
                           (* LEA (% rdx) (%% (rsp,104)) *)
  0xe8; 0xe6; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13798)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,440)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,392)) *)
  0x48; 0x8d; 0x54; 0x24; 0x68;
                           (* LEA (% rdx) (%% (rsp,104)) *)
  0xe8; 0xcc; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13772)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,392)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,344)) *)
  0x48; 0x8d; 0x94; 0x24; 0xb8; 0x01; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,440)) *)
  0xe8; 0xaf; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13743)) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x33; 0x44; 0x24; 0x38;
                           (* XOR (% rax) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,400))) *)
  0x48; 0x33; 0x4c; 0x24; 0x40;
                           (* XOR (% rcx) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x8b; 0x94; 0x24; 0x98; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,408))) *)
  0x48; 0x33; 0x54; 0x24; 0x48;
                           (* XOR (% rdx) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x8b; 0x84; 0x24; 0xa0; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,416))) *)
  0x4c; 0x33; 0x44; 0x24; 0x50;
                           (* XOR (% r8) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xa8; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,424))) *)
  0x4c; 0x33; 0x4c; 0x24; 0x58;
                           (* XOR (% r9) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xb0; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,432))) *)
  0x4c; 0x33; 0x54; 0x24; 0x60;
                           (* XOR (% r10) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x09; 0xc8;        (* OR (% rax) (% rcx) *)
  0x4c; 0x09; 0xc2;        (* OR (% rdx) (% r8) *)
  0x4d; 0x09; 0xd1;        (* OR (% r9) (% r10) *)
  0x48; 0x09; 0xd0;        (* OR (% rax) (% rdx) *)
  0x4c; 0x09; 0xc8;        (* OR (% rax) (% r9) *)
  0x75; 0x14;              (* JNE (Imm8 (word 20)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x08;
                           (* LEA (% rdi) (%% (rsp,8)) *)
  0x48; 0x8d; 0x74; 0x24; 0x08;
                           (* LEA (% rsi) (%% (rsp,8)) *)
  0xe8; 0xfa; 0x0a; 0x00; 0x00;
                           (* CALL (Imm32 (word 2810)) *)
  0xe9; 0xf3; 0x00; 0x00; 0x00;
                           (* JMP (Imm32 (word 243)) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,152))) *)
  0x48; 0x89; 0x44; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,160))) *)
  0x48; 0x89; 0x44; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x89; 0x44; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,176))) *)
  0x48; 0x89; 0x44; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x89; 0x44; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x89; 0x44; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,208))) *)
  0x48; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,216))) *)
  0x48; 0x89; 0x44; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x89; 0x44; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x89; 0x44; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,240))) *)
  0x48; 0x89; 0x44; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,248))) *)
  0x48; 0x89; 0x44; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x89; 0x44; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,264))) *)
  0x48; 0x89; 0x44; 0x24; 0x78;
                           (* MOV (Memop Quadword (%% (rsp,120))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,272))) *)
  0x48; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x89; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x89; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rax) *)
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0x98; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 408)) *)
  0x48; 0x89; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,336))) (% rsi) *)
  0x48; 0x89; 0x94; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,344))) (% rdx) *)
  0x48; 0x89; 0xbc; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,400))) (% rdi) *)
  0x48; 0x8b; 0xb4; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0x13; 0x38; 0x00; 0x00;
                           (* CALL (Imm32 (word 14355)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8d; 0x56; 0x30;  (* LEA (% rdx) (%% (rsi,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x71; 0x60;  (* LEA (% rsi) (%% (rcx,96)) *)
  0xe8; 0xd8; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13272)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8d; 0x51; 0x30;  (* LEA (% rdx) (%% (rcx,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0xa6; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13222)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0x86; 0x37; 0x00; 0x00;
                           (* CALL (Imm32 (word 14214)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8d; 0x16;        (* LEA (% rdx) (%% (rsi,0)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x51; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13137)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8d; 0x11;        (* LEA (% rdx) (%% (rcx,0)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0x21; 0x33; 0x00; 0x00;
                           (* CALL (Imm32 (word 13089)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0xfe; 0x32; 0x00; 0x00;
                           (* CALL (Imm32 (word 13054)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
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
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0x2b; 0x32; 0x00; 0x00;
                           (* CALL (Imm32 (word 12843)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0x2b; 0x44; 0x24; 0x30;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x8b; 0x54; 0x24; 0x68;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,104))) *)
  0x48; 0x1b; 0x54; 0x24; 0x38;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,56))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x40;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x78;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,120))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x48;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x1b; 0x54; 0x24; 0x50;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x1b; 0x5c; 0x24; 0x58;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,88))) *)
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
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x7e; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13694)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,288)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0x5c; 0x35; 0x00; 0x00;
                           (* CALL (Imm32 (word 13660)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0x26; 0x31; 0x00; 0x00;
                           (* CALL (Imm32 (word 12582)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0xf9; 0x30; 0x00; 0x00;
                           (* CALL (Imm32 (word 12537)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x2b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x1b; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,304))) *)
  0x4c; 0x1b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,312))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,320))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,328))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xce;        (* SUB (% rsi) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x8c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,328))) (% r11) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x48; 0x2b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0x94; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,152))) *)
  0x48; 0x1b; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x1b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,184))) *)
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
  0x48; 0x8b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x2b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x48; 0x8b; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x1b; 0x94; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,304))) *)
  0x4c; 0x1b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,312))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,320))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,176))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,328))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0xb8; 0x00; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,184))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbe; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% esi) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0x31; 0xf6;        (* XOR (% rsi) (% rsi) *)
  0x48; 0x29; 0xce;        (* SUB (% rsi) (% rcx) *)
  0x48; 0x29; 0xf0;        (* SUB (% rax) (% rsi) *)
  0x48; 0x89; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xf1;        (* AND (% rcx) (% rsi) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x49; 0x19; 0xc8;        (* SBB (% r8) (% rcx) *)
  0x4c; 0x89; 0x84; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% r8) *)
  0x49; 0x83; 0xd9; 0x00;  (* SBB (% r9) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x8c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% r9) *)
  0x49; 0x83; 0xda; 0x00;  (* SBB (% r10) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% r10) *)
  0x49; 0x83; 0xdb; 0x00;  (* SBB (% r11) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x9c; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,328))) (% r11) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8d; 0x56; 0x60;  (* LEA (% rdx) (%% (rsi,96)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x93; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11923)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0xe8; 0x69; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11881)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x2b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,200))) *)
  0x48; 0x1b; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,296))) *)
  0x4c; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x1b; 0x84; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,304))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,312))) *)
  0x4c; 0x8b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x1b; 0x94; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,320))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,328))) *)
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
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8d; 0x51; 0x60;  (* LEA (% rdx) (%% (rcx,96)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x81; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11649)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0x57; 0x2d; 0x00; 0x00;
                           (* CALL (Imm32 (word 11607)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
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
  0x48; 0x8b; 0xbc; 0x24; 0x90; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,400))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x4c; 0x8b; 0x41; 0x60;  (* MOV (% r8) (Memop Quadword (%% (rcx,96))) *)
  0x4c; 0x8b; 0x49; 0x68;  (* MOV (% r9) (Memop Quadword (%% (rcx,104))) *)
  0x4c; 0x8b; 0x51; 0x70;  (* MOV (% r10) (Memop Quadword (%% (rcx,112))) *)
  0x4c; 0x8b; 0x59; 0x78;  (* MOV (% r11) (Memop Quadword (%% (rcx,120))) *)
  0x48; 0x8b; 0x99; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rcx,128))) *)
  0x48; 0x8b; 0xa9; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rcx,136))) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x89; 0xca;        (* MOV (% rdx) (% r9) *)
  0x4c; 0x09; 0xd0;        (* OR (% rax) (% r10) *)
  0x4c; 0x09; 0xda;        (* OR (% rdx) (% r11) *)
  0x48; 0x09; 0xd8;        (* OR (% rax) (% rbx) *)
  0x48; 0x09; 0xea;        (* OR (% rdx) (% rbp) *)
  0x48; 0x09; 0xd0;        (* OR (% rax) (% rdx) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x4c; 0x8b; 0x66; 0x60;  (* MOV (% r12) (Memop Quadword (%% (rsi,96))) *)
  0x4c; 0x8b; 0x6e; 0x68;  (* MOV (% r13) (Memop Quadword (%% (rsi,104))) *)
  0x4c; 0x8b; 0x76; 0x70;  (* MOV (% r14) (Memop Quadword (%% (rsi,112))) *)
  0x4c; 0x8b; 0x7e; 0x78;  (* MOV (% r15) (Memop Quadword (%% (rsi,120))) *)
  0x48; 0x8b; 0x96; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsi,128))) *)
  0x48; 0x8b; 0x8e; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsi,136))) *)
  0x4d; 0x0f; 0x44; 0xc4;  (* CMOVE (% r8) (% r12) *)
  0x4d; 0x0f; 0x44; 0xcd;  (* CMOVE (% r9) (% r13) *)
  0x4d; 0x0f; 0x44; 0xd6;  (* CMOVE (% r10) (% r14) *)
  0x4d; 0x0f; 0x44; 0xdf;  (* CMOVE (% r11) (% r15) *)
  0x48; 0x0f; 0x44; 0xda;  (* CMOVE (% rbx) (% rdx) *)
  0x48; 0x0f; 0x44; 0xe9;  (* CMOVE (% rbp) (% rcx) *)
  0x4d; 0x09; 0xec;        (* OR (% r12) (% r13) *)
  0x4d; 0x09; 0xfe;        (* OR (% r14) (% r15) *)
  0x48; 0x09; 0xca;        (* OR (% rdx) (% rcx) *)
  0x4d; 0x09; 0xf4;        (* OR (% r12) (% r14) *)
  0x4c; 0x09; 0xe2;        (* OR (% rdx) (% r12) *)
  0x48; 0xf7; 0xda;        (* NEG (% rdx) *)
  0x48; 0x19; 0xd2;        (* SBB (% rdx) (% rdx) *)
  0x48; 0x39; 0xd0;        (* CMP (% rax) (% rdx) *)
  0x4c; 0x0f; 0x44; 0x04; 0x24;
                           (* CMOVE (% r8) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x0f; 0x44; 0x4c; 0x24; 0x08;
                           (* CMOVE (% r9) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x0f; 0x44; 0x54; 0x24; 0x10;
                           (* CMOVE (% r10) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x0f; 0x44; 0x5c; 0x24; 0x18;
                           (* CMOVE (% r11) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x0f; 0x44; 0x5c; 0x24; 0x20;
                           (* CMOVE (% rbx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x0f; 0x44; 0x6c; 0x24; 0x28;
                           (* CMOVE (% rbp) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r11) *)
  0x48; 0x89; 0x5c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rbx) *)
  0x48; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rbp) *)
  0x48; 0x8b; 0x8c; 0x24; 0x58; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,344))) *)
  0x48; 0x8b; 0xb4; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,336))) *)
  0x4c; 0x8b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,288))) *)
  0x4c; 0x0f; 0x42; 0x06;  (* CMOVB (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x0f; 0x47; 0x01;  (* CMOVA (% r8) (Memop Quadword (%% (rcx,0))) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,296))) *)
  0x4c; 0x0f; 0x42; 0x4e; 0x08;
                           (* CMOVB (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x0f; 0x47; 0x49; 0x08;
                           (* CMOVA (% r9) (Memop Quadword (%% (rcx,8))) *)
  0x4c; 0x8b; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,304))) *)
  0x4c; 0x0f; 0x42; 0x56; 0x10;
                           (* CMOVB (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x0f; 0x47; 0x51; 0x10;
                           (* CMOVA (% r10) (Memop Quadword (%% (rcx,16))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,312))) *)
  0x4c; 0x0f; 0x42; 0x5e; 0x18;
                           (* CMOVB (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x0f; 0x47; 0x59; 0x18;
                           (* CMOVA (% r11) (Memop Quadword (%% (rcx,24))) *)
  0x48; 0x8b; 0x9c; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,320))) *)
  0x48; 0x0f; 0x42; 0x5e; 0x20;
                           (* CMOVB (% rbx) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x0f; 0x47; 0x59; 0x20;
                           (* CMOVA (% rbx) (Memop Quadword (%% (rcx,32))) *)
  0x48; 0x8b; 0xac; 0x24; 0x48; 0x01; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,328))) *)
  0x48; 0x0f; 0x42; 0x6e; 0x28;
                           (* CMOVB (% rbp) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x0f; 0x47; 0x69; 0x28;
                           (* CMOVA (% rbp) (Memop Quadword (%% (rcx,40))) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x0f; 0x42; 0x66; 0x30;
                           (* CMOVB (% r12) (Memop Quadword (%% (rsi,48))) *)
  0x4c; 0x0f; 0x47; 0x61; 0x30;
                           (* CMOVA (% r12) (Memop Quadword (%% (rcx,48))) *)
  0x4c; 0x8b; 0xac; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x0f; 0x42; 0x6e; 0x38;
                           (* CMOVB (% r13) (Memop Quadword (%% (rsi,56))) *)
  0x4c; 0x0f; 0x47; 0x69; 0x38;
                           (* CMOVA (% r13) (Memop Quadword (%% (rcx,56))) *)
  0x4c; 0x8b; 0xb4; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% r14) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x0f; 0x42; 0x76; 0x40;
                           (* CMOVB (% r14) (Memop Quadword (%% (rsi,64))) *)
  0x4c; 0x0f; 0x47; 0x71; 0x40;
                           (* CMOVA (% r14) (Memop Quadword (%% (rcx,64))) *)
  0x4c; 0x8b; 0xbc; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% r15) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x0f; 0x42; 0x7e; 0x48;
                           (* CMOVB (% r15) (Memop Quadword (%% (rsi,72))) *)
  0x4c; 0x0f; 0x47; 0x79; 0x48;
                           (* CMOVA (% r15) (Memop Quadword (%% (rcx,72))) *)
  0x48; 0x8b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,224))) *)
  0x48; 0x0f; 0x42; 0x56; 0x50;
                           (* CMOVB (% rdx) (Memop Quadword (%% (rsi,80))) *)
  0x48; 0x0f; 0x47; 0x51; 0x50;
                           (* CMOVA (% rdx) (Memop Quadword (%% (rcx,80))) *)
  0x48; 0x8b; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x48; 0x0f; 0x42; 0x46; 0x58;
                           (* CMOVB (% rax) (Memop Quadword (%% (rsi,88))) *)
  0x48; 0x0f; 0x47; 0x41; 0x58;
                           (* CMOVA (% rax) (Memop Quadword (%% (rcx,88))) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x48; 0x89; 0x5f; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% rbx) *)
  0x48; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% rbp) *)
  0x4c; 0x8b; 0x04; 0x24;  (* MOV (% r8) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x08;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x10;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x18;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,24))) *)
  0x48; 0x8b; 0x5c; 0x24; 0x20;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,32))) *)
  0x48; 0x8b; 0x6c; 0x24; 0x28;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x89; 0x67; 0x30;  (* MOV (Memop Quadword (%% (rdi,48))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x38;  (* MOV (Memop Quadword (%% (rdi,56))) (% r13) *)
  0x4c; 0x89; 0x77; 0x40;  (* MOV (Memop Quadword (%% (rdi,64))) (% r14) *)
  0x4c; 0x89; 0x7f; 0x48;  (* MOV (Memop Quadword (%% (rdi,72))) (% r15) *)
  0x48; 0x89; 0x57; 0x50;  (* MOV (Memop Quadword (%% (rdi,80))) (% rdx) *)
  0x48; 0x89; 0x47; 0x58;  (* MOV (Memop Quadword (%% (rdi,88))) (% rax) *)
  0x4c; 0x89; 0x47; 0x60;  (* MOV (Memop Quadword (%% (rdi,96))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x68;  (* MOV (Memop Quadword (%% (rdi,104))) (% r9) *)
  0x4c; 0x89; 0x57; 0x70;  (* MOV (Memop Quadword (%% (rdi,112))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x78;  (* MOV (Memop Quadword (%% (rdi,120))) (% r11) *)
  0x48; 0x89; 0x9f; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,128))) (% rbx) *)
  0x48; 0x89; 0xaf; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rdi,136))) (% rbp) *)
  0x48; 0x81; 0xc4; 0x98; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 408)) *)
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
  0x48; 0x81; 0xec; 0x98; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 408)) *)
  0x48; 0x89; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,336))) (% rdi) *)
  0x48; 0x89; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,392))) (% rsi) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0x22; 0x2e; 0x00; 0x00;
                           (* CALL (Imm32 (word 11810)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,392))) *)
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
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x19; 0xd1;        (* SBB (% rcx) (% rdx) *)
  0x48; 0x89; 0x4c; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rcx) *)
  0x49; 0x19; 0xd8;        (* SBB (% r8) (% rbx) *)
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
  0xe8; 0x45; 0x2c; 0x00; 0x00;
                           (* CALL (Imm32 (word 11333)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x8d; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,144)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0x1d; 0x28; 0x00; 0x00;
                           (* CALL (Imm32 (word 10269)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x8d; 0x94; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,192)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0x36;        (* LEA (% rsi) (%% (rsi,0)) *)
  0xe8; 0xfd; 0x27; 0x00; 0x00;
                           (* CALL (Imm32 (word 10237)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0xec; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11244)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0xd5; 0x2b; 0x00; 0x00;
                           (* CALL (Imm32 (word 11221)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,392))) *)
  0x49; 0xb9; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Imm64 (word 4294967295)) *)
  0x4c; 0x2b; 0x8c; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* SUB (% r9) (Memop Quadword (%% (rsp,240))) *)
  0x49; 0xba; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r10) (Imm64 (word 18446744069414584320)) *)
  0x4c; 0x1b; 0x94; 0x24; 0xf8; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,248))) *)
  0x49; 0xc7; 0xc3; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% r11) (Imm32 (word 4294967294)) *)
  0x4c; 0x1b; 0x9c; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,256))) *)
  0x49; 0xc7; 0xc4; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r12) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xa4; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* SBB (% r12) (Memop Quadword (%% (rsp,264))) *)
  0x49; 0xc7; 0xc5; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r13) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xac; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* SBB (% r13) (Memop Quadword (%% (rsp,272))) *)
  0x49; 0xc7; 0xc6; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% r14) (Imm32 (word 4294967295)) *)
  0x4c; 0x1b; 0xb4; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* SBB (% r14) (Memop Quadword (%% (rsp,280))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x2b; 0x04; 0x24;  (* SUB (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x54; 0x24; 0x38;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x1b; 0x54; 0x24; 0x08;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x1b; 0x44; 0x24; 0x10;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x48;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x1b; 0x4c; 0x24; 0x18;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x50;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x1b; 0x54; 0x24; 0x20;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x58;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x1b; 0x5c; 0x24; 0x28;
                           (* SBB (% r11) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x19; 0xc9;        (* SBB (% rcx) (% rcx) *)
  0xbb; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% ebx) (Imm32 (word 4294967295)) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
  0x48; 0x31; 0xdb;        (* XOR (% rbx) (% rbx) *)
  0x48; 0x29; 0xcb;        (* SUB (% rbx) (% rcx) *)
  0x48; 0x29; 0xd8;        (* SUB (% rax) (% rbx) *)
  0x48; 0x89; 0x44; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rax) *)
  0x48; 0x19; 0xca;        (* SBB (% rdx) (% rcx) *)
  0x48; 0x89; 0x54; 0x24; 0x38;
                           (* MOV (Memop Quadword (%% (rsp,56))) (% rdx) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x48; 0x21; 0xd9;        (* AND (% rcx) (% rbx) *)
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
  0x48; 0x8d; 0xbc; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,288)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,192)) *)
  0xe8; 0x51; 0x29; 0x00; 0x00;
                           (* CALL (Imm32 (word 10577)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,240)) *)
  0xe8; 0x29; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9513)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x88; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,392))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x50; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,336))) *)
  0x48; 0x8b; 0x44; 0x24; 0x30;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x2b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* SUB (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x48; 0x8b; 0x54; 0x24; 0x38;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,56))) *)
  0x48; 0x1b; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* SBB (% rdx) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x1b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* SBB (% r8) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0x4c; 0x24; 0x48;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x1b; 0x8c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* SBB (% r9) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x8b; 0x54; 0x24; 0x50;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x1b; 0x94; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* SBB (% r10) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x8b; 0x5c; 0x24; 0x58;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,88))) *)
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
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc1;        (* ADD (% r9) (% rax) *)
  0x49; 0x11; 0xd2;        (* ADC (% r10) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x44; 0x24; 0x70;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,112))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x44; 0x24; 0x78;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,120))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x48; 0xf7; 0xe1;        (* MUL2 (% rdx,% rax) (% rcx) *)
  0x48; 0x29; 0xda;        (* SUB (% rdx) (% rbx) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0x19; 0xdb;        (* SBB (% rbx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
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
  0x48; 0x81; 0xc4; 0x98; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 408)) *)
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
  0xe8; 0xb5; 0x25; 0x00; 0x00;
                           (* CALL (Imm32 (word 9653)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8d; 0x51; 0x30;  (* LEA (% rdx) (%% (rcx,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x76; 0x60;  (* LEA (% rsi) (%% (rsi,96)) *)
  0xe8; 0x7a; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8570)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8d; 0x11;        (* LEA (% rdx) (%% (rcx,0)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x51; 0x21; 0x00; 0x00;
                           (* CALL (Imm32 (word 8529)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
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
  0x48; 0x8d; 0x54; 0x24; 0x30;
                           (* LEA (% rdx) (%% (rsp,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x30;
                           (* LEA (% rdi) (%% (rsp,48)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x8c; 0x20; 0x00; 0x00;
                           (* CALL (Imm32 (word 8332)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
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
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0xe9; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9193)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8d; 0xbc; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,192)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0xc7; 0x23; 0x00; 0x00;
                           (* CALL (Imm32 (word 9159)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8d; 0x16;        (* LEA (% rdx) (%% (rsi,0)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x92; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8082)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8d; 0x54; 0x24; 0x60;
                           (* LEA (% rdx) (%% (rsp,96)) *)
  0x48; 0x8d; 0x3c; 0x24;  (* LEA (% rdi) (%% (rsp,0)) *)
  0x48; 0x8d; 0x34; 0x24;  (* LEA (% rsi) (%% (rsp,0)) *)
  0xe8; 0x70; 0x1f; 0x00; 0x00;
                           (* CALL (Imm32 (word 8048)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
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
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8d; 0x56; 0x60;  (* LEA (% rdx) (%% (rsi,96)) *)
  0x48; 0x8d; 0xbc; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,144)) *)
  0x48; 0x8d; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* LEA (% rsi) (%% (rsp,144)) *)
  0xe8; 0xe0; 0x1d; 0x00; 0x00;
                           (* CALL (Imm32 (word 7648)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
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
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8d; 0x56; 0x30;  (* LEA (% rdx) (%% (rsi,48)) *)
  0x48; 0x8d; 0x7c; 0x24; 0x60;
                           (* LEA (% rdi) (%% (rsp,96)) *)
  0x48; 0x8d; 0x74; 0x24; 0x60;
                           (* LEA (% rsi) (%% (rsp,96)) *)
  0xe8; 0x4a; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7242)) *)
  0x48; 0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,288))) *)
  0x48; 0x8b; 0x8c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,296))) *)
  0x48; 0x8d; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdx) (%% (rsp,240)) *)
  0x48; 0x8d; 0xbc; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* LEA (% rdi) (%% (rsp,240)) *)
  0x48; 0x8d; 0x74; 0x24; 0x30;
                           (* LEA (% rsi) (%% (rsp,48)) *)
  0xe8; 0x20; 0x1c; 0x00; 0x00;
                           (* CALL (Imm32 (word 7200)) *)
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
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x81; 0xec; 0x50; 0x01; 0x00; 0x00;
                           (* SUB (% rsp) (Imm32 (word 336)) *)
  0x48; 0x89; 0xbc; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,320))) (% rdi) *)
  0xb8; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% eax) (Imm32 (word 4294967295)) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x89; 0xc3;        (* MOV (% rbx) (% rax) *)
  0x48; 0xf7; 0xd3;        (* NOT (% rbx) *)
  0x48; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8d; 0x4d; 0xfe;  (* LEA (% rcx) (%% (rbp,18446744073709551614)) *)
  0x48; 0x89; 0x4c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rcx) *)
  0x48; 0x8d; 0x55; 0xff;  (* LEA (% rdx) (%% (rbp,18446744073709551615)) *)
  0x48; 0x89; 0x54; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rdx) *)
  0x48; 0x89; 0x54; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rdx) *)
  0x48; 0x89; 0x54; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rdx) *)
  0x48; 0x89; 0x6c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rbp) *)
  0x4c; 0x8b; 0x06;        (* MOV (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x49; 0x29; 0xc0;        (* SUB (% r8) (% rax) *)
  0x4c; 0x8b; 0x4e; 0x08;  (* MOV (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x49; 0x19; 0xd9;        (* SBB (% r9) (% rbx) *)
  0x4c; 0x8b; 0x56; 0x10;  (* MOV (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x4c; 0x8b; 0x5e; 0x18;  (* MOV (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x49; 0x19; 0xd3;        (* SBB (% r11) (% rdx) *)
  0x4c; 0x8b; 0x66; 0x20;  (* MOV (% r12) (Memop Quadword (%% (rsi,32))) *)
  0x49; 0x19; 0xd4;        (* SBB (% r12) (% rdx) *)
  0x4c; 0x8b; 0x6e; 0x28;  (* MOV (% r13) (Memop Quadword (%% (rsi,40))) *)
  0x49; 0x19; 0xd5;        (* SBB (% r13) (% rdx) *)
  0x4c; 0x0f; 0x42; 0x06;  (* CMOVB (% r8) (Memop Quadword (%% (rsi,0))) *)
  0x4c; 0x0f; 0x42; 0x4e; 0x08;
                           (* CMOVB (% r9) (Memop Quadword (%% (rsi,8))) *)
  0x4c; 0x0f; 0x42; 0x56; 0x10;
                           (* CMOVB (% r10) (Memop Quadword (%% (rsi,16))) *)
  0x4c; 0x0f; 0x42; 0x5e; 0x18;
                           (* CMOVB (% r11) (Memop Quadword (%% (rsi,24))) *)
  0x4c; 0x0f; 0x42; 0x66; 0x20;
                           (* CMOVB (% r12) (Memop Quadword (%% (rsi,32))) *)
  0x4c; 0x0f; 0x42; 0x6e; 0x28;
                           (* CMOVB (% r13) (Memop Quadword (%% (rsi,40))) *)
  0x4c; 0x89; 0x44; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% r8) *)
  0x4c; 0x89; 0x4c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% r9) *)
  0x4c; 0x89; 0x54; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% r10) *)
  0x4c; 0x89; 0x5c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% r11) *)
  0x4c; 0x89; 0x64; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% r12) *)
  0x4c; 0x89; 0x6c; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% r13) *)
  0x48; 0x89; 0x6c; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% rbp) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x48; 0x89; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% rax) *)
  0xb9; 0x00; 0x08; 0x00; 0x00;
                           (* MOV (% ecx) (Imm32 (word 2048)) *)
  0x48; 0x89; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rax) *)
  0x48; 0x89; 0x8c; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rcx) *)
  0x48; 0x89; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% rax) *)
  0x48; 0x89; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% rax) *)
  0x48; 0xc7; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00; 0x0f; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,272))) (Imm32 (word 15)) *)
  0x48; 0xc7; 0x84; 0x24; 0x18; 0x01; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (Imm32 (word 1)) *)
  0xe9; 0xaf; 0x07; 0x00; 0x00;
                           (* JMP (Imm32 (word 1967)) *)
  0x4d; 0x89; 0xc1;        (* MOV (% r9) (% r8) *)
  0x49; 0xc1; 0xf9; 0x3f;  (* SAR (% r9) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xc8;        (* XOR (% r8) (% r9) *)
  0x4d; 0x29; 0xc8;        (* SUB (% r8) (% r9) *)
  0x4d; 0x89; 0xd3;        (* MOV (% r11) (% r10) *)
  0x49; 0xc1; 0xfb; 0x3f;  (* SAR (% r11) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xda;        (* XOR (% r10) (% r11) *)
  0x4d; 0x29; 0xda;        (* SUB (% r10) (% r11) *)
  0x4d; 0x89; 0xe5;        (* MOV (% r13) (% r12) *)
  0x49; 0xc1; 0xfd; 0x3f;  (* SAR (% r13) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xec;        (* XOR (% r12) (% r13) *)
  0x4d; 0x29; 0xec;        (* SUB (% r12) (% r13) *)
  0x4d; 0x89; 0xf7;        (* MOV (% r15) (% r14) *)
  0x49; 0xc1; 0xff; 0x3f;  (* SAR (% r15) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xfe;        (* XOR (% r14) (% r15) *)
  0x4d; 0x29; 0xfe;        (* SUB (% r14) (% r15) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x21; 0xc8;        (* AND (% rax) (% r9) *)
  0x4c; 0x89; 0xd7;        (* MOV (% rdi) (% r10) *)
  0x4c; 0x21; 0xdf;        (* AND (% rdi) (% r11) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x89; 0xbc; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,256))) (% rdi) *)
  0x4c; 0x89; 0xe0;        (* MOV (% rax) (% r12) *)
  0x4c; 0x21; 0xe8;        (* AND (% rax) (% r13) *)
  0x4c; 0x89; 0xf6;        (* MOV (% rsi) (% r14) *)
  0x4c; 0x21; 0xfe;        (* AND (% rsi) (% r15) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x89; 0xb4; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,264))) (% rsi) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x40;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,64))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x48;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xdf; 0x3b;
                           (* SHRD (% rdi) (% rbx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x3c; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rdi) *)
  0x31; 0xff;              (* XOR (% edi) (% edi) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,8))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x48;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,72))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xee; 0x3b;
                           (* SHRD (% rsi) (% rbp) (Imm8 (word 59)) *)
  0x48; 0x89; 0x74; 0x24; 0x40;
                           (* MOV (Memop Quadword (%% (rsp,64))) (% rsi) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xcb; 0x3b;
                           (* SHRD (% rbx) (% rcx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,16))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x50;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,80))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xfd; 0x3b;
                           (* SHRD (% rbp) (% rdi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x6c; 0x24; 0x48;
                           (* MOV (Memop Quadword (%% (rsp,72))) (% rbp) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x0f; 0xac; 0xf1; 0x3b;
                           (* SHRD (% rcx) (% rsi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x4c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rcx) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,24))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x58;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,88))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xdf; 0x3b;
                           (* SHRD (% rdi) (% rbx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x7c; 0x24; 0x50;
                           (* MOV (Memop Quadword (%% (rsp,80))) (% rdi) *)
  0x31; 0xff;              (* XOR (% edi) (% edi) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xee; 0x3b;
                           (* SHRD (% rsi) (% rbp) (Imm8 (word 59)) *)
  0x48; 0x89; 0x74; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% rsi) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,32))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x60;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,96))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xcb; 0x3b;
                           (* SHRD (% rbx) (% rcx) (Imm8 (word 59)) *)
  0x48; 0x89; 0x5c; 0x24; 0x58;
                           (* MOV (Memop Quadword (%% (rsp,88))) (% rbx) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x48; 0x8b; 0x5c; 0x24; 0x30;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,48))) *)
  0x4c; 0x31; 0xcb;        (* XOR (% rbx) (% r9) *)
  0x4c; 0x21; 0xc3;        (* AND (% rbx) (% r8) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x48; 0x8b; 0x54; 0x24; 0x70;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x31; 0xda;        (* XOR (% rdx) (% r11) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x48; 0x29; 0xd3;        (* SUB (% rbx) (% rdx) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc7;        (* ADD (% rdi) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x0f; 0xac; 0xfd; 0x3b;
                           (* SHRD (% rbp) (% rdi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x6c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rbp) *)
  0x48; 0x0f; 0xac; 0xdf; 0x3b;
                           (* SHRD (% rdi) (% rbx) (Imm8 (word 59)) *)
  0x48; 0xc1; 0xfb; 0x3b;  (* SAR (% rbx) (Imm8 (word 59)) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,40))) *)
  0x48; 0x89; 0x7c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rdi) *)
  0x48; 0x8b; 0x7c; 0x24; 0x30;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,48))) *)
  0x48; 0x89; 0x5c; 0x24; 0x30;
                           (* MOV (Memop Quadword (%% (rsp,48))) (% rbx) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x4c; 0x31; 0xef;        (* XOR (% rdi) (% r13) *)
  0x4c; 0x21; 0xe7;        (* AND (% rdi) (% r12) *)
  0x48; 0xf7; 0xdf;        (* NEG (% rdi) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x8b; 0x44; 0x24; 0x68;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,104))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x48; 0x8b; 0x54; 0x24; 0x70;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,112))) *)
  0x4c; 0x31; 0xfa;        (* XOR (% rdx) (% r15) *)
  0x4c; 0x21; 0xf2;        (* AND (% rdx) (% r14) *)
  0x48; 0x29; 0xd7;        (* SUB (% rdi) (% rdx) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd7;        (* ADC (% rdi) (% rdx) *)
  0x48; 0x0f; 0xac; 0xf1; 0x3b;
                           (* SHRD (% rcx) (% rsi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x4c; 0x24; 0x60;
                           (* MOV (Memop Quadword (%% (rsp,96))) (% rcx) *)
  0x48; 0x0f; 0xac; 0xfe; 0x3b;
                           (* SHRD (% rsi) (% rdi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x74; 0x24; 0x68;
                           (* MOV (Memop Quadword (%% (rsp,104))) (% rsi) *)
  0x48; 0xc1; 0xff; 0x3b;  (* SAR (% rdi) (Imm8 (word 59)) *)
  0x48; 0x89; 0x7c; 0x24; 0x70;
                           (* MOV (Memop Quadword (%% (rsp,112))) (% rdi) *)
  0x48; 0x8b; 0x9c; 0x24; 0x00; 0x01; 0x00; 0x00;
                           (* MOV (% rbx) (Memop Quadword (%% (rsp,256))) *)
  0x48; 0x8b; 0xac; 0x24; 0x08; 0x01; 0x00; 0x00;
                           (* MOV (% rbp) (Memop Quadword (%% (rsp,264))) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x9c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% rbx) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x89; 0xac; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% rbp) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% rcx) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x89; 0xb4; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% rsi) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x9c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% rbx) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x89; 0xac; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% rbp) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x8c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% rcx) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x48; 0x89; 0xb4; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% rsi) *)
  0x31; 0xc9;              (* XOR (% ecx) (% ecx) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x31; 0xf6;              (* XOR (% esi) (% esi) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x89; 0x9c; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% rbx) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x48; 0x11; 0xd6;        (* ADC (% rsi) (% rdx) *)
  0x48; 0x89; 0xac; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% rbp) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x4c; 0x89; 0xcb;        (* MOV (% rbx) (% r9) *)
  0x4c; 0x21; 0xc3;        (* AND (% rbx) (% r8) *)
  0x48; 0xf7; 0xdb;        (* NEG (% rbx) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xd3;        (* ADC (% rbx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x48; 0x29; 0xd3;        (* SUB (% rbx) (% rdx) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x48; 0x11; 0xda;        (* ADC (% rdx) (% rbx) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x89; 0x8c; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% rcx) *)
  0x48; 0x89; 0x94; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% rdx) *)
  0x4c; 0x31; 0xe8;        (* XOR (% rax) (% r13) *)
  0x4c; 0x89; 0xe9;        (* MOV (% rcx) (% r13) *)
  0x4c; 0x21; 0xe1;        (* AND (% rcx) (% r12) *)
  0x48; 0xf7; 0xd9;        (* NEG (% rcx) *)
  0x49; 0xf7; 0xe4;        (* MUL2 (% rdx,% rax) (% r12) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xd1;        (* ADC (% rcx) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x31; 0xf8;        (* XOR (% rax) (% r15) *)
  0x4c; 0x89; 0xfa;        (* MOV (% rdx) (% r15) *)
  0x4c; 0x21; 0xf2;        (* AND (% rdx) (% r14) *)
  0x48; 0x29; 0xd1;        (* SUB (% rcx) (% rdx) *)
  0x49; 0xf7; 0xe6;        (* MUL2 (% rdx,% rax) (% r14) *)
  0x48; 0x01; 0xc6;        (* ADD (% rsi) (% rax) *)
  0x48; 0x11; 0xca;        (* ADC (% rdx) (% rcx) *)
  0x48; 0x89; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% rsi) *)
  0x48; 0x89; 0x94; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,240))) (% rdx) *)
  0x49; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xe0;
                           (* MOV (% r8) (Imm64 (word 16140901064495857664)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x4c; 0x03; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x49; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r9) (Imm32 (word 536870911)) *)
  0x48; 0x8d; 0x40; 0xff;  (* LEA (% rax) (%% (rax,18446744073709551615)) *)
  0x4c; 0x13; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x49; 0xba; 0x00; 0x00; 0x00; 0xe0; 0xff; 0xff; 0xff; 0xdf;
                           (* MOV (% r10) (Imm64 (word 16140901063958986752)) *)
  0x4c; 0x13; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,160))) *)
  0x49; 0x11; 0xc4;        (* ADC (% r12) (% rax) *)
  0x4c; 0x8b; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,168))) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0x49; 0xbe; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r14) (Imm64 (word 2305843009213693951)) *)
  0x4c; 0x13; 0xb4; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,176))) *)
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
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x49; 0x01; 0xde;        (* ADD (% r14) (% rbx) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0xbb; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967295)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x21; 0xc1;        (* AND (% rcx) (% rax) *)
  0x48; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967294)) *)
  0x48; 0x21; 0xc2;        (* AND (% rdx) (% rax) *)
  0x49; 0x29; 0xd9;        (* SUB (% r9) (% rbx) *)
  0x4c; 0x89; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r9) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x4c; 0x89; 0x94; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r10) *)
  0x49; 0x19; 0xd3;        (* SBB (% r11) (% rdx) *)
  0x4c; 0x89; 0x9c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r11) *)
  0x49; 0x19; 0xc4;        (* SBB (% r12) (% rax) *)
  0x4c; 0x89; 0xa4; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r12) *)
  0x49; 0x19; 0xc5;        (* SBB (% r13) (% rax) *)
  0x4c; 0x89; 0xac; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r13) *)
  0x49; 0x19; 0xc6;        (* SBB (% r14) (% rax) *)
  0x4c; 0x89; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r14) *)
  0x49; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xe0;
                           (* MOV (% r8) (Imm64 (word 16140901064495857664)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x4c; 0x03; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,192))) *)
  0x49; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r9) (Imm32 (word 536870911)) *)
  0x48; 0x8d; 0x40; 0xff;  (* LEA (% rax) (%% (rax,18446744073709551615)) *)
  0x4c; 0x13; 0x8c; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,200))) *)
  0x49; 0xba; 0x00; 0x00; 0x00; 0xe0; 0xff; 0xff; 0xff; 0xdf;
                           (* MOV (% r10) (Imm64 (word 16140901063958986752)) *)
  0x4c; 0x13; 0x94; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,216))) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,224))) *)
  0x49; 0x11; 0xc4;        (* ADC (% r12) (% rax) *)
  0x4c; 0x8b; 0xac; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,232))) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0x49; 0xbe; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r14) (Imm64 (word 2305843009213693951)) *)
  0x4c; 0x13; 0xb4; 0x24; 0xf0; 0x00; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,240))) *)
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
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x49; 0x01; 0xde;        (* ADD (% r14) (% rbx) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0xbb; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967295)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x21; 0xc1;        (* AND (% rcx) (% rax) *)
  0x48; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967294)) *)
  0x48; 0x21; 0xc2;        (* AND (% rdx) (% rax) *)
  0x49; 0x29; 0xd9;        (* SUB (% r9) (% rbx) *)
  0x4c; 0x89; 0x8c; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,192))) (% r9) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x4c; 0x89; 0x94; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,200))) (% r10) *)
  0x49; 0x19; 0xd3;        (* SBB (% r11) (% rdx) *)
  0x4c; 0x89; 0x9c; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,208))) (% r11) *)
  0x49; 0x19; 0xc4;        (* SBB (% r12) (% rax) *)
  0x4c; 0x89; 0xa4; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,216))) (% r12) *)
  0x49; 0x19; 0xc5;        (* SBB (% r13) (% rax) *)
  0x4c; 0x89; 0xac; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,224))) (% r13) *)
  0x49; 0x19; 0xc6;        (* SBB (% r14) (% rax) *)
  0x4c; 0x89; 0xb4; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,232))) (% r14) *)
  0x48; 0x8b; 0xb4; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (% rsi) (Memop Quadword (%% (rsp,280))) *)
  0x48; 0x8b; 0x14; 0x24;  (* MOV (% rdx) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x40;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,64))) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x48; 0x81; 0xe3; 0xff; 0xff; 0x0f; 0x00;
                           (* AND (% rbx) (Imm32 (word 1048575)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0xfe; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446741874686296064)) *)
  0x48; 0x09; 0xc3;        (* OR (% rbx) (% rax) *)
  0x48; 0x81; 0xe1; 0xff; 0xff; 0x0f; 0x00;
                           (* AND (% rcx) (Imm32 (word 1048575)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xc0;
                           (* MOV (% rax) (Imm64 (word 13835058055282163712)) *)
  0x48; 0x09; 0xc1;        (* OR (% rcx) (% rax) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967294)) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0xba; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 2)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x85; 0xf6;        (* TEST (% rsi) (% rsi) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0xf7; 0xc1; 0x01; 0x00; 0x00; 0x00;
                           (* TEST (% rcx) (Imm32 (word 1)) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0xb8; 0x00; 0x00; 0x10; 0x00;
                           (* MOV (% eax) (Imm32 (word 1048576)) *)
  0x48; 0x8d; 0x14; 0x03;  (* LEA (% rdx) (%%% (rbx,0,rax)) *)
  0x48; 0x8d; 0x3c; 0x01;  (* LEA (% rdi) (%%% (rcx,0,rax)) *)
  0x48; 0xc1; 0xe2; 0x16;  (* SHL (% rdx) (Imm8 (word 22)) *)
  0x48; 0xc1; 0xe7; 0x16;  (* SHL (% rdi) (Imm8 (word 22)) *)
  0x48; 0xc1; 0xfa; 0x2b;  (* SAR (% rdx) (Imm8 (word 43)) *)
  0x48; 0xc1; 0xff; 0x2b;  (* SAR (% rdi) (Imm8 (word 43)) *)
  0x48; 0xb8; 0x00; 0x00; 0x10; 0x00; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 2199024304128)) *)
  0x48; 0x8d; 0x1c; 0x03;  (* LEA (% rbx) (%%% (rbx,0,rax)) *)
  0x48; 0x8d; 0x0c; 0x01;  (* LEA (% rcx) (%%% (rcx,0,rax)) *)
  0x48; 0xc1; 0xfb; 0x2a;  (* SAR (% rbx) (Imm8 (word 42)) *)
  0x48; 0xc1; 0xf9; 0x2a;  (* SAR (% rcx) (Imm8 (word 42)) *)
  0x48; 0x89; 0x94; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,288))) (% rdx) *)
  0x48; 0x89; 0x9c; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,296))) (% rbx) *)
  0x48; 0x89; 0xbc; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,304))) (% rdi) *)
  0x48; 0x89; 0x8c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,312))) (% rcx) *)
  0x4c; 0x8b; 0x24; 0x24;  (* MOV (% r12) (Memop Quadword (%% (rsp,0))) *)
  0x49; 0x0f; 0xaf; 0xfc;  (* IMUL (% rdi) (% r12) *)
  0x4c; 0x0f; 0xaf; 0xe2;  (* IMUL (% r12) (% rdx) *)
  0x4c; 0x8b; 0x6c; 0x24; 0x40;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,64))) *)
  0x49; 0x0f; 0xaf; 0xdd;  (* IMUL (% rbx) (% r13) *)
  0x4c; 0x0f; 0xaf; 0xe9;  (* IMUL (% r13) (% rcx) *)
  0x49; 0x01; 0xdc;        (* ADD (% r12) (% rbx) *)
  0x49; 0x01; 0xfd;        (* ADD (% r13) (% rdi) *)
  0x49; 0xc1; 0xfc; 0x14;  (* SAR (% r12) (Imm8 (word 20)) *)
  0x49; 0xc1; 0xfd; 0x14;  (* SAR (% r13) (Imm8 (word 20)) *)
  0x4c; 0x89; 0xe3;        (* MOV (% rbx) (% r12) *)
  0x48; 0x81; 0xe3; 0xff; 0xff; 0x0f; 0x00;
                           (* AND (% rbx) (Imm32 (word 1048575)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0xfe; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446741874686296064)) *)
  0x48; 0x09; 0xc3;        (* OR (% rbx) (% rax) *)
  0x4c; 0x89; 0xe9;        (* MOV (% rcx) (% r13) *)
  0x48; 0x81; 0xe1; 0xff; 0xff; 0x0f; 0x00;
                           (* AND (% rcx) (Imm32 (word 1048575)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xc0;
                           (* MOV (% rax) (Imm64 (word 13835058055282163712)) *)
  0x48; 0x09; 0xc1;        (* OR (% rcx) (% rax) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967294)) *)
  0xba; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 2)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x85; 0xf6;        (* TEST (% rsi) (% rsi) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0xf7; 0xc1; 0x01; 0x00; 0x00; 0x00;
                           (* TEST (% rcx) (Imm32 (word 1)) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0xb8; 0x00; 0x00; 0x10; 0x00;
                           (* MOV (% eax) (Imm32 (word 1048576)) *)
  0x4c; 0x8d; 0x04; 0x03;  (* LEA (% r8) (%%% (rbx,0,rax)) *)
  0x4c; 0x8d; 0x14; 0x01;  (* LEA (% r10) (%%% (rcx,0,rax)) *)
  0x49; 0xc1; 0xe0; 0x16;  (* SHL (% r8) (Imm8 (word 22)) *)
  0x49; 0xc1; 0xe2; 0x16;  (* SHL (% r10) (Imm8 (word 22)) *)
  0x49; 0xc1; 0xf8; 0x2b;  (* SAR (% r8) (Imm8 (word 43)) *)
  0x49; 0xc1; 0xfa; 0x2b;  (* SAR (% r10) (Imm8 (word 43)) *)
  0x48; 0xb8; 0x00; 0x00; 0x10; 0x00; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 2199024304128)) *)
  0x4c; 0x8d; 0x3c; 0x03;  (* LEA (% r15) (%%% (rbx,0,rax)) *)
  0x4c; 0x8d; 0x1c; 0x01;  (* LEA (% r11) (%%% (rcx,0,rax)) *)
  0x49; 0xc1; 0xff; 0x2a;  (* SAR (% r15) (Imm8 (word 42)) *)
  0x49; 0xc1; 0xfb; 0x2a;  (* SAR (% r11) (Imm8 (word 42)) *)
  0x4c; 0x89; 0xeb;        (* MOV (% rbx) (% r13) *)
  0x4c; 0x89; 0xe1;        (* MOV (% rcx) (% r12) *)
  0x4d; 0x0f; 0xaf; 0xe0;  (* IMUL (% r12) (% r8) *)
  0x49; 0x0f; 0xaf; 0xdf;  (* IMUL (% rbx) (% r15) *)
  0x49; 0x01; 0xdc;        (* ADD (% r12) (% rbx) *)
  0x4d; 0x0f; 0xaf; 0xeb;  (* IMUL (% r13) (% r11) *)
  0x49; 0x0f; 0xaf; 0xca;  (* IMUL (% rcx) (% r10) *)
  0x49; 0x01; 0xcd;        (* ADD (% r13) (% rcx) *)
  0x49; 0xc1; 0xfc; 0x14;  (* SAR (% r12) (Imm8 (word 20)) *)
  0x49; 0xc1; 0xfd; 0x14;  (* SAR (% r13) (Imm8 (word 20)) *)
  0x4c; 0x89; 0xe3;        (* MOV (% rbx) (% r12) *)
  0x48; 0x81; 0xe3; 0xff; 0xff; 0x0f; 0x00;
                           (* AND (% rbx) (Imm32 (word 1048575)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0xfe; 0xff; 0xff;
                           (* MOV (% rax) (Imm64 (word 18446741874686296064)) *)
  0x48; 0x09; 0xc3;        (* OR (% rbx) (% rax) *)
  0x4c; 0x89; 0xe9;        (* MOV (% rcx) (% r13) *)
  0x48; 0x81; 0xe1; 0xff; 0xff; 0x0f; 0x00;
                           (* AND (% rcx) (Imm32 (word 1048575)) *)
  0x48; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xc0;
                           (* MOV (% rax) (Imm64 (word 13835058055282163712)) *)
  0x48; 0x09; 0xc1;        (* OR (% rcx) (% rax) *)
  0x48; 0x8b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,288))) *)
  0x49; 0x0f; 0xaf; 0xc0;  (* IMUL (% rax) (% r8) *)
  0x48; 0x8b; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,304))) *)
  0x49; 0x0f; 0xaf; 0xd7;  (* IMUL (% rdx) (% r15) *)
  0x4c; 0x0f; 0xaf; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* IMUL (% r8) (Memop Quadword (%% (rsp,296))) *)
  0x4c; 0x0f; 0xaf; 0xbc; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* IMUL (% r15) (Memop Quadword (%% (rsp,312))) *)
  0x4d; 0x01; 0xc7;        (* ADD (% r15) (% r8) *)
  0x4c; 0x8d; 0x0c; 0x10;  (* LEA (% r9) (%%% (rax,0,rdx)) *)
  0x48; 0x8b; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,288))) *)
  0x49; 0x0f; 0xaf; 0xc2;  (* IMUL (% rax) (% r10) *)
  0x48; 0x8b; 0x94; 0x24; 0x30; 0x01; 0x00; 0x00;
                           (* MOV (% rdx) (Memop Quadword (%% (rsp,304))) *)
  0x49; 0x0f; 0xaf; 0xd3;  (* IMUL (% rdx) (% r11) *)
  0x4c; 0x0f; 0xaf; 0x94; 0x24; 0x28; 0x01; 0x00; 0x00;
                           (* IMUL (% r10) (Memop Quadword (%% (rsp,296))) *)
  0x4c; 0x0f; 0xaf; 0x9c; 0x24; 0x38; 0x01; 0x00; 0x00;
                           (* IMUL (% r11) (Memop Quadword (%% (rsp,312))) *)
  0x4d; 0x01; 0xd3;        (* ADD (% r11) (% r10) *)
  0x4c; 0x8d; 0x2c; 0x10;  (* LEA (% r13) (%%% (rax,0,rdx)) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rax) (Imm32 (word 4294967294)) *)
  0xba; 0x02; 0x00; 0x00; 0x00;
                           (* MOV (% edx) (Imm32 (word 2)) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x85; 0xf6;        (* TEST (% rsi) (% rsi) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0xf7; 0xc1; 0x01; 0x00; 0x00; 0x00;
                           (* TEST (% rcx) (Imm32 (word 1)) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x4c; 0x0f; 0x48; 0xc5;  (* CMOVS (% r8) (% rbp) *)
  0x48; 0x89; 0xdf;        (* MOV (% rdi) (% rbx) *)
  0x48; 0x85; 0xd1;        (* TEST (% rcx) (% rdx) *)
  0x4c; 0x0f; 0x44; 0xc5;  (* CMOVE (% r8) (% rbp) *)
  0x48; 0x0f; 0x44; 0xfd;  (* CMOVE (% rdi) (% rbp) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0x4c; 0x31; 0xc7;        (* XOR (% rdi) (% r8) *)
  0x4c; 0x31; 0xc6;        (* XOR (% rsi) (% r8) *)
  0x49; 0x0f; 0xba; 0xe0; 0x3f;
                           (* BT (% r8) (Imm8 (word 63)) *)
  0x48; 0x0f; 0x42; 0xd9;  (* CMOVB (% rbx) (% rcx) *)
  0x49; 0x89; 0xc0;        (* MOV (% r8) (% rax) *)
  0x48; 0x29; 0xc6;        (* SUB (% rsi) (% rax) *)
  0x48; 0x8d; 0x0c; 0x39;  (* LEA (% rcx) (%%% (rcx,0,rdi)) *)
  0x48; 0xd1; 0xf9;        (* SAR (% rcx) (Imm8 (word 1)) *)
  0xb8; 0x00; 0x00; 0x10; 0x00;
                           (* MOV (% eax) (Imm32 (word 1048576)) *)
  0x4c; 0x8d; 0x04; 0x03;  (* LEA (% r8) (%%% (rbx,0,rax)) *)
  0x4c; 0x8d; 0x24; 0x01;  (* LEA (% r12) (%%% (rcx,0,rax)) *)
  0x49; 0xc1; 0xe0; 0x15;  (* SHL (% r8) (Imm8 (word 21)) *)
  0x49; 0xc1; 0xe4; 0x15;  (* SHL (% r12) (Imm8 (word 21)) *)
  0x49; 0xc1; 0xf8; 0x2b;  (* SAR (% r8) (Imm8 (word 43)) *)
  0x49; 0xc1; 0xfc; 0x2b;  (* SAR (% r12) (Imm8 (word 43)) *)
  0x48; 0xb8; 0x00; 0x00; 0x10; 0x00; 0x00; 0x02; 0x00; 0x00;
                           (* MOV (% rax) (Imm64 (word 2199024304128)) *)
  0x4c; 0x8d; 0x14; 0x03;  (* LEA (% r10) (%%% (rbx,0,rax)) *)
  0x4c; 0x8d; 0x34; 0x01;  (* LEA (% r14) (%%% (rcx,0,rax)) *)
  0x49; 0xc1; 0xfa; 0x2b;  (* SAR (% r10) (Imm8 (word 43)) *)
  0x49; 0xc1; 0xfe; 0x2b;  (* SAR (% r14) (Imm8 (word 43)) *)
  0x4c; 0x89; 0xc8;        (* MOV (% rax) (% r9) *)
  0x49; 0x0f; 0xaf; 0xc0;  (* IMUL (% rax) (% r8) *)
  0x4c; 0x89; 0xea;        (* MOV (% rdx) (% r13) *)
  0x49; 0x0f; 0xaf; 0xd2;  (* IMUL (% rdx) (% r10) *)
  0x4d; 0x0f; 0xaf; 0xc7;  (* IMUL (% r8) (% r15) *)
  0x4d; 0x0f; 0xaf; 0xd3;  (* IMUL (% r10) (% r11) *)
  0x4d; 0x01; 0xc2;        (* ADD (% r10) (% r8) *)
  0x4c; 0x8d; 0x04; 0x10;  (* LEA (% r8) (%%% (rax,0,rdx)) *)
  0x4c; 0x89; 0xc8;        (* MOV (% rax) (% r9) *)
  0x49; 0x0f; 0xaf; 0xc4;  (* IMUL (% rax) (% r12) *)
  0x4c; 0x89; 0xea;        (* MOV (% rdx) (% r13) *)
  0x49; 0x0f; 0xaf; 0xd6;  (* IMUL (% rdx) (% r14) *)
  0x4d; 0x0f; 0xaf; 0xe7;  (* IMUL (% r12) (% r15) *)
  0x4d; 0x0f; 0xaf; 0xf3;  (* IMUL (% r14) (% r11) *)
  0x4d; 0x01; 0xe6;        (* ADD (% r14) (% r12) *)
  0x4c; 0x8d; 0x24; 0x10;  (* LEA (% r12) (%%% (rax,0,rdx)) *)
  0x48; 0x89; 0xb4; 0x24; 0x18; 0x01; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,280))) (% rsi) *)
  0x48; 0xff; 0x8c; 0x24; 0x10; 0x01; 0x00; 0x00;
                           (* DEC (Memop Quadword (%% (rsp,272))) *)
  0x0f; 0x85; 0x19; 0xeb; 0xff; 0xff;
                           (* JNE (Imm32 (word 4294961945)) *)
  0x48; 0x8b; 0x04; 0x24;  (* MOV (% rax) (Memop Quadword (%% (rsp,0))) *)
  0x48; 0x8b; 0x4c; 0x24; 0x40;
                           (* MOV (% rcx) (Memop Quadword (%% (rsp,64))) *)
  0x49; 0x0f; 0xaf; 0xc0;  (* IMUL (% rax) (% r8) *)
  0x49; 0x0f; 0xaf; 0xca;  (* IMUL (% rcx) (% r10) *)
  0x48; 0x01; 0xc8;        (* ADD (% rax) (% rcx) *)
  0x48; 0xc1; 0xf8; 0x3f;  (* SAR (% rax) (Imm8 (word 63)) *)
  0x4d; 0x89; 0xc1;        (* MOV (% r9) (% r8) *)
  0x49; 0xc1; 0xf9; 0x3f;  (* SAR (% r9) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xc8;        (* XOR (% r8) (% r9) *)
  0x4d; 0x29; 0xc8;        (* SUB (% r8) (% r9) *)
  0x49; 0x31; 0xc1;        (* XOR (% r9) (% rax) *)
  0x4d; 0x89; 0xd3;        (* MOV (% r11) (% r10) *)
  0x49; 0xc1; 0xfb; 0x3f;  (* SAR (% r11) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xda;        (* XOR (% r10) (% r11) *)
  0x4d; 0x29; 0xda;        (* SUB (% r10) (% r11) *)
  0x49; 0x31; 0xc3;        (* XOR (% r11) (% rax) *)
  0x4d; 0x89; 0xe5;        (* MOV (% r13) (% r12) *)
  0x49; 0xc1; 0xfd; 0x3f;  (* SAR (% r13) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xec;        (* XOR (% r12) (% r13) *)
  0x4d; 0x29; 0xec;        (* SUB (% r12) (% r13) *)
  0x49; 0x31; 0xc5;        (* XOR (% r13) (% rax) *)
  0x4d; 0x89; 0xf7;        (* MOV (% r15) (% r14) *)
  0x49; 0xc1; 0xff; 0x3f;  (* SAR (% r15) (Imm8 (word 63)) *)
  0x4d; 0x31; 0xfe;        (* XOR (% r14) (% r15) *)
  0x4d; 0x29; 0xfe;        (* SUB (% r14) (% r15) *)
  0x49; 0x31; 0xc7;        (* XOR (% r15) (% rax) *)
  0x4c; 0x89; 0xc0;        (* MOV (% rax) (% r8) *)
  0x4c; 0x21; 0xc8;        (* AND (% rax) (% r9) *)
  0x4d; 0x89; 0xd4;        (* MOV (% r12) (% r10) *)
  0x4d; 0x21; 0xdc;        (* AND (% r12) (% r11) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,192))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc4;        (* ADD (% r12) (% rax) *)
  0x4c; 0x89; 0xa4; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r12) *)
  0x49; 0x11; 0xd5;        (* ADC (% r13) (% rdx) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x48; 0x8b; 0x84; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xc8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,200))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc5;        (* ADD (% r13) (% rax) *)
  0x4c; 0x89; 0xac; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r13) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x84; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,208))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x4c; 0x89; 0xb4; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r14) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x48; 0x8b; 0x84; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xd8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,216))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x4c; 0x89; 0xbc; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r15) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x45; 0x31; 0xff;        (* XOR (% r15d) (% r15d) *)
  0x48; 0x8b; 0x84; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe0; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,224))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc6;        (* ADD (% r14) (% rax) *)
  0x4c; 0x89; 0xb4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r14) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,168))) *)
  0x4c; 0x31; 0xc8;        (* XOR (% rax) (% r9) *)
  0x4d; 0x21; 0xc1;        (* AND (% r9) (% r8) *)
  0x49; 0xf7; 0xd9;        (* NEG (% r9) *)
  0x49; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% r8) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x48; 0x8b; 0x84; 0x24; 0xe8; 0x00; 0x00; 0x00;
                           (* MOV (% rax) (Memop Quadword (%% (rsp,232))) *)
  0x4c; 0x31; 0xd8;        (* XOR (% rax) (% r11) *)
  0x4c; 0x89; 0xda;        (* MOV (% rdx) (% r11) *)
  0x4c; 0x21; 0xd2;        (* AND (% rdx) (% r10) *)
  0x49; 0x29; 0xd1;        (* SUB (% r9) (% rdx) *)
  0x49; 0xf7; 0xe2;        (* MUL2 (% rdx,% rax) (% r10) *)
  0x49; 0x01; 0xc7;        (* ADD (% r15) (% rax) *)
  0x4c; 0x89; 0xbc; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r15) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x4c; 0x89; 0x8c; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,176))) (% r9) *)
  0x49; 0xb8; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0xe0;
                           (* MOV (% r8) (Imm64 (word 16140901064495857664)) *)
  0x31; 0xc0;              (* XOR (% eax) (% eax) *)
  0x4c; 0x03; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* ADD (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x49; 0xc7; 0xc1; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r9) (Imm32 (word 536870911)) *)
  0x48; 0x8d; 0x40; 0xff;  (* LEA (% rax) (%% (rax,18446744073709551615)) *)
  0x4c; 0x13; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* ADC (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x49; 0xba; 0x00; 0x00; 0x00; 0xe0; 0xff; 0xff; 0xff; 0xdf;
                           (* MOV (% r10) (Imm64 (word 16140901063958986752)) *)
  0x4c; 0x13; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* ADC (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x49; 0x11; 0xc3;        (* ADC (% r11) (% rax) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,160))) *)
  0x49; 0x11; 0xc4;        (* ADC (% r12) (% rax) *)
  0x4c; 0x8b; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,168))) *)
  0x49; 0x11; 0xc5;        (* ADC (% r13) (% rax) *)
  0x49; 0xbe; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0xff; 0x1f;
                           (* MOV (% r14) (Imm64 (word 2305843009213693951)) *)
  0x4c; 0x13; 0xb4; 0x24; 0xb0; 0x00; 0x00; 0x00;
                           (* ADC (% r14) (Memop Quadword (%% (rsp,176))) *)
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
  0x49; 0x83; 0xde; 0x00;  (* SBB (% r14) (Imm8 (word 0)) *)
  0x48; 0x19; 0xc0;        (* SBB (% rax) (% rax) *)
  0x49; 0x01; 0xde;        (* ADD (% r14) (% rbx) *)
  0x48; 0x83; 0xd0; 0x00;  (* ADC (% rax) (Imm8 (word 0)) *)
  0x48; 0xf7; 0xd8;        (* NEG (% rax) *)
  0x48; 0xbb; 0xff; 0xff; 0xff; 0xff; 0x00; 0x00; 0x00; 0x00;
                           (* MOV (% rbx) (Imm64 (word 4294967295)) *)
  0x48; 0x21; 0xc3;        (* AND (% rbx) (% rax) *)
  0x48; 0xb9; 0x00; 0x00; 0x00; 0x00; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% rcx) (Imm64 (word 18446744069414584320)) *)
  0x48; 0x21; 0xc1;        (* AND (% rcx) (% rax) *)
  0x48; 0xc7; 0xc2; 0xfe; 0xff; 0xff; 0xff;
                           (* MOV (% rdx) (Imm32 (word 4294967294)) *)
  0x48; 0x21; 0xc2;        (* AND (% rdx) (% rax) *)
  0x49; 0x29; 0xd9;        (* SUB (% r9) (% rbx) *)
  0x4c; 0x89; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,128))) (% r9) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x4c; 0x89; 0x94; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,136))) (% r10) *)
  0x49; 0x19; 0xd3;        (* SBB (% r11) (% rdx) *)
  0x4c; 0x89; 0x9c; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,144))) (% r11) *)
  0x49; 0x19; 0xc4;        (* SBB (% r12) (% rax) *)
  0x4c; 0x89; 0xa4; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,152))) (% r12) *)
  0x49; 0x19; 0xc5;        (* SBB (% r13) (% rax) *)
  0x4c; 0x89; 0xac; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,160))) (% r13) *)
  0x49; 0x19; 0xc6;        (* SBB (% r14) (% rax) *)
  0x4c; 0x89; 0xb4; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (Memop Quadword (%% (rsp,168))) (% r14) *)
  0xb8; 0xff; 0xff; 0xff; 0xff;
                           (* MOV (% eax) (Imm32 (word 4294967295)) *)
  0x48; 0x89; 0xc3;        (* MOV (% rbx) (% rax) *)
  0x48; 0xf7; 0xd3;        (* NOT (% rbx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x8d; 0x4d; 0xfe;  (* LEA (% rcx) (%% (rbp,18446744073709551614)) *)
  0x48; 0x8d; 0x55; 0xff;  (* LEA (% rdx) (%% (rbp,18446744073709551615)) *)
  0x4c; 0x8b; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* MOV (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x49; 0x29; 0xc0;        (* SUB (% r8) (% rax) *)
  0x4c; 0x8b; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* MOV (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x49; 0x19; 0xd9;        (* SBB (% r9) (% rbx) *)
  0x4c; 0x8b; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* MOV (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x49; 0x19; 0xca;        (* SBB (% r10) (% rcx) *)
  0x4c; 0x8b; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* MOV (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x49; 0x19; 0xd3;        (* SBB (% r11) (% rdx) *)
  0x4c; 0x8b; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* MOV (% r12) (Memop Quadword (%% (rsp,160))) *)
  0x49; 0x19; 0xd4;        (* SBB (% r12) (% rdx) *)
  0x4c; 0x8b; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* MOV (% r13) (Memop Quadword (%% (rsp,168))) *)
  0x49; 0x19; 0xd5;        (* SBB (% r13) (% rdx) *)
  0x4c; 0x0f; 0x42; 0x84; 0x24; 0x80; 0x00; 0x00; 0x00;
                           (* CMOVB (% r8) (Memop Quadword (%% (rsp,128))) *)
  0x4c; 0x0f; 0x42; 0x8c; 0x24; 0x88; 0x00; 0x00; 0x00;
                           (* CMOVB (% r9) (Memop Quadword (%% (rsp,136))) *)
  0x4c; 0x0f; 0x42; 0x94; 0x24; 0x90; 0x00; 0x00; 0x00;
                           (* CMOVB (% r10) (Memop Quadword (%% (rsp,144))) *)
  0x4c; 0x0f; 0x42; 0x9c; 0x24; 0x98; 0x00; 0x00; 0x00;
                           (* CMOVB (% r11) (Memop Quadword (%% (rsp,152))) *)
  0x4c; 0x0f; 0x42; 0xa4; 0x24; 0xa0; 0x00; 0x00; 0x00;
                           (* CMOVB (% r12) (Memop Quadword (%% (rsp,160))) *)
  0x4c; 0x0f; 0x42; 0xac; 0x24; 0xa8; 0x00; 0x00; 0x00;
                           (* CMOVB (% r13) (Memop Quadword (%% (rsp,168))) *)
  0x48; 0x8b; 0xbc; 0x24; 0x40; 0x01; 0x00; 0x00;
                           (* MOV (% rdi) (Memop Quadword (%% (rsp,320))) *)
  0x4c; 0x89; 0x07;        (* MOV (Memop Quadword (%% (rdi,0))) (% r8) *)
  0x4c; 0x89; 0x4f; 0x08;  (* MOV (Memop Quadword (%% (rdi,8))) (% r9) *)
  0x4c; 0x89; 0x57; 0x10;  (* MOV (Memop Quadword (%% (rdi,16))) (% r10) *)
  0x4c; 0x89; 0x5f; 0x18;  (* MOV (Memop Quadword (%% (rdi,24))) (% r11) *)
  0x4c; 0x89; 0x67; 0x20;  (* MOV (Memop Quadword (%% (rdi,32))) (% r12) *)
  0x4c; 0x89; 0x6f; 0x28;  (* MOV (Memop Quadword (%% (rdi,40))) (% r13) *)
  0x48; 0x81; 0xc4; 0x50; 0x01; 0x00; 0x00;
                           (* ADD (% rsp) (Imm32 (word 336)) *)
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
  0xc3;                    (* RET *)
  0x53;                    (* PUSH (% rbx) *)
  0x55;                    (* PUSH (% rbp) *)
  0x41; 0x54;              (* PUSH (% r12) *)
  0x41; 0x55;              (* PUSH (% r13) *)
  0x41; 0x56;              (* PUSH (% r14) *)
  0x41; 0x57;              (* PUSH (% r15) *)
  0x48; 0x83; 0xec; 0x30;  (* SUB (% rsp) (Imm8 (word 48)) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0x89; 0x04; 0x24;  (* MOV (Memop Quadword (%% (rsp,0))) (% rax) *)
  0x48; 0x89; 0xd3;        (* MOV (% rbx) (% rdx) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x45; 0x31; 0xf6;        (* XOR (% r14d) (% r14d) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x66; 0x08;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0x01; 0xc0;        (* ADD (% rax) (% rax) *)
  0x48; 0x11; 0xd2;        (* ADC (% rdx) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x49; 0x83; 0xd6; 0x00;  (* ADC (% r14) (Imm8 (word 0)) *)
  0x48; 0x89; 0x5c; 0x24; 0x08;
                           (* MOV (Memop Quadword (%% (rsp,8))) (% rbx) *)
  0x31; 0xdb;              (* XOR (% ebx) (% ebx) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x66; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x01; 0xc0;        (* ADD (% rax) (% rax) *)
  0x48; 0x11; 0xd2;        (* ADC (% rdx) (% rdx) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc5;        (* ADD (% rbp) (% rax) *)
  0x49; 0x11; 0xd6;        (* ADC (% r14) (% rdx) *)
  0x48; 0x83; 0xd3; 0x00;  (* ADC (% rbx) (Imm8 (word 0)) *)
  0x48; 0x89; 0x6c; 0x24; 0x10;
                           (* MOV (Memop Quadword (%% (rsp,16))) (% rbp) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x66; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,24))) *)
  0x31; 0xed;              (* XOR (% ebp) (% ebp) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x49; 0x89; 0xd7;        (* MOV (% r15) (% rdx) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x66; 0x10;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc9;        (* ADD (% rcx) (% rcx) *)
  0x4d; 0x11; 0xff;        (* ADC (% r15) (% r15) *)
  0x48; 0x11; 0xed;        (* ADC (% rbp) (% rbp) *)
  0x49; 0x01; 0xce;        (* ADD (% r14) (% rcx) *)
  0x4c; 0x11; 0xfb;        (* ADC (% rbx) (% r15) *)
  0x48; 0x83; 0xd5; 0x00;  (* ADC (% rbp) (Imm8 (word 0)) *)
  0x4c; 0x89; 0x74; 0x24; 0x18;
                           (* MOV (Memop Quadword (%% (rsp,24))) (% r14) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x66; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,32))) *)
  0x45; 0x31; 0xc0;        (* XOR (% r8d) (% r8d) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x49; 0x89; 0xd7;        (* MOV (% r15) (% rdx) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x66; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc9;        (* ADD (% rcx) (% rcx) *)
  0x4d; 0x11; 0xff;        (* ADC (% r15) (% r15) *)
  0x4d; 0x11; 0xc0;        (* ADC (% r8) (% r8) *)
  0x48; 0x01; 0xcb;        (* ADD (% rbx) (% rcx) *)
  0x4c; 0x11; 0xfd;        (* ADC (% rbp) (% r15) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x48; 0x01; 0xc3;        (* ADD (% rbx) (% rax) *)
  0x48; 0x11; 0xd5;        (* ADC (% rbp) (% rdx) *)
  0x49; 0x83; 0xd0; 0x00;  (* ADC (% r8) (Imm8 (word 0)) *)
  0x48; 0x89; 0x5c; 0x24; 0x20;
                           (* MOV (Memop Quadword (%% (rsp,32))) (% rbx) *)
  0x48; 0x8b; 0x06;        (* MOV (% rax) (Memop Quadword (%% (rsi,0))) *)
  0x48; 0xf7; 0x66; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,40))) *)
  0x45; 0x31; 0xc9;        (* XOR (% r9d) (% r9d) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x49; 0x89; 0xd7;        (* MOV (% r15) (% rdx) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x66; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x66; 0x18;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc9;        (* ADD (% rcx) (% rcx) *)
  0x4d; 0x11; 0xff;        (* ADC (% r15) (% r15) *)
  0x4d; 0x11; 0xc9;        (* ADC (% r9) (% r9) *)
  0x48; 0x01; 0xcd;        (* ADD (% rbp) (% rcx) *)
  0x4d; 0x11; 0xf8;        (* ADC (% r8) (% r15) *)
  0x49; 0x83; 0xd1; 0x00;  (* ADC (% r9) (Imm8 (word 0)) *)
  0x48; 0x89; 0x6c; 0x24; 0x28;
                           (* MOV (Memop Quadword (%% (rsp,40))) (% rbp) *)
  0x48; 0x8b; 0x46; 0x08;  (* MOV (% rax) (Memop Quadword (%% (rsi,8))) *)
  0x48; 0xf7; 0x66; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,40))) *)
  0x45; 0x31; 0xd2;        (* XOR (% r10d) (% r10d) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x49; 0x89; 0xd7;        (* MOV (% r15) (% rdx) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x66; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc9;        (* ADD (% rcx) (% rcx) *)
  0x4d; 0x11; 0xff;        (* ADC (% r15) (% r15) *)
  0x4d; 0x11; 0xd2;        (* ADC (% r10) (% r10) *)
  0x49; 0x01; 0xc8;        (* ADD (% r8) (% rcx) *)
  0x4d; 0x11; 0xf9;        (* ADC (% r9) (% r15) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x49; 0x01; 0xc0;        (* ADD (% r8) (% rax) *)
  0x49; 0x11; 0xd1;        (* ADC (% r9) (% rdx) *)
  0x49; 0x83; 0xd2; 0x00;  (* ADC (% r10) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x10;  (* MOV (% rax) (Memop Quadword (%% (rsi,16))) *)
  0x48; 0xf7; 0x66; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,40))) *)
  0x45; 0x31; 0xdb;        (* XOR (% r11d) (% r11d) *)
  0x48; 0x89; 0xc1;        (* MOV (% rcx) (% rax) *)
  0x49; 0x89; 0xd7;        (* MOV (% r15) (% rdx) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x66; 0x20;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0x01; 0xc1;        (* ADD (% rcx) (% rax) *)
  0x49; 0x11; 0xd7;        (* ADC (% r15) (% rdx) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x48; 0x01; 0xc9;        (* ADD (% rcx) (% rcx) *)
  0x4d; 0x11; 0xff;        (* ADC (% r15) (% r15) *)
  0x4d; 0x11; 0xdb;        (* ADC (% r11) (% r11) *)
  0x49; 0x01; 0xc9;        (* ADD (% r9) (% rcx) *)
  0x4d; 0x11; 0xfa;        (* ADC (% r10) (% r15) *)
  0x49; 0x83; 0xd3; 0x00;  (* ADC (% r11) (Imm8 (word 0)) *)
  0x45; 0x31; 0xe4;        (* XOR (% r12d) (% r12d) *)
  0x48; 0x8b; 0x46; 0x18;  (* MOV (% rax) (Memop Quadword (%% (rsi,24))) *)
  0x48; 0xf7; 0x66; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x01; 0xc0;        (* ADD (% rax) (% rax) *)
  0x48; 0x11; 0xd2;        (* ADC (% rdx) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
  0x49; 0x01; 0xc2;        (* ADD (% r10) (% rax) *)
  0x49; 0x11; 0xd3;        (* ADC (% r11) (% rdx) *)
  0x49; 0x83; 0xd4; 0x00;  (* ADC (% r12) (Imm8 (word 0)) *)
  0x45; 0x31; 0xed;        (* XOR (% r13d) (% r13d) *)
  0x48; 0x8b; 0x46; 0x20;  (* MOV (% rax) (Memop Quadword (%% (rsi,32))) *)
  0x48; 0xf7; 0x66; 0x28;  (* MUL2 (% rdx,% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0x01; 0xc0;        (* ADD (% rax) (% rax) *)
  0x48; 0x11; 0xd2;        (* ADC (% rdx) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x49; 0x01; 0xc3;        (* ADD (% r11) (% rax) *)
  0x49; 0x11; 0xd4;        (* ADC (% r12) (% rdx) *)
  0x49; 0x83; 0xd5; 0x00;  (* ADC (% r13) (Imm8 (word 0)) *)
  0x48; 0x8b; 0x46; 0x28;  (* MOV (% rax) (Memop Quadword (%% (rsi,40))) *)
  0x48; 0xf7; 0xe0;        (* MUL2 (% rdx,% rax) (% rax) *)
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
]];;

let p384_jscalarmuldouble_VARIABLE_TIME_alt_mc,
    (p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data::_) =
  define_assert_relocs_from_elf "p384_jscalarmuldouble_VARIABLE_TIME_alt_mc"
    "x86/p384/p384_jscalarmuldouble_VARIABLE_TIME_alt.o"
    (fun b ADDR -> p384_jscalarmuldouble_VARIABLE_TIME_alt_body
       [0xf3; 0x0f; 0x1e; 0xfa]  (* ENDBR64 *)
       b ADDR);;

let p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc =
  define_trimmed "p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc"
    p384_jscalarmuldouble_VARIABLE_TIME_alt_mc;;

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC =
  X86_MK_EXEC_RULE p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc;;

(* ========================================================================= *)
(* The local point operations of p384_jscalarmuldouble_VARIABLE_TIME_alt     *)
(* with their field multiplications and squarings as calls of the local      *)
(* copies: the routines blob, verbatim copies of the definitions and lemmas  *)
(* of the library point-operation proofs that their proofs use, and the      *)
(* correctness theorems of the local routines.                               *)
(* ========================================================================= *)

let p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc =
  let text,_,_ =
    load_elf_x86
     (load_file "x86/p384/p384_jscalarmuldouble_VARIABLE_TIME_alt.o") in
  define_word_list "p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc"
   (term_of_bytes (Bytes.sub text 0xe60 (0x4a25 - 0xe60)));;

let dmcja_r =
  mk_dmc_routines p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc;;

(* Definitions and lemmas copied verbatim from the library proofs. *)

(* --- from p384_jdouble.ml --- *)

let unilemma0 = prove
 (`x = a MOD p_384 ==> x < p_384 /\ &x = &a rem &p_384`,
  REWRITE_TAC[INT_OF_NUM_REM; p_384] THEN ARITH_TAC);;

let unilemma1 = prove
 (`&x = a rem &p_384 ==> x < p_384 /\ &x = a rem &p_384`,
  SIMP_TAC[GSYM INT_OF_NUM_LT; INT_LT_REM_EQ; p_384] THEN INT_ARITH_TAC);;

let weaklemma = prove
 (`(&x == e) (mod &p_384)
   ==> (!y. (&x * y) rem &p_384 = (e * y) rem &p_384) /\
       (!y. (y * &x) rem &p_384 = (y * e) rem &p_384)`,
  REWRITE_TAC[GSYM INT_REM_EQ] THEN DISCH_TAC THEN
  CONJ_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN
  ASM_REWRITE_TAC[]);;

let weierstrass_of_jacobian_p384_double = prove
 (`!P1 P2 x1 y1 z1 x3 y3 z3.
        jacobian_double_unexceptional nistp384
         (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384) =
        (x3 rem &p_384,y3 rem &p_384,z3 rem &p_384)
       ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384) = P1
            ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                  (x3 rem &p_384,y3 rem &p_384,z3 rem &p_384) =
                group_mul p384_group P1 P1`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[nistp384; P384_GROUP] THEN
  MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384] THEN
  ASM_REWRITE_TAC[jacobian_point; INTEGER_MOD_RING_CHAR;
                  INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p_384; b_384] THEN CONV_TAC INT_REDUCE_CONV);;

(* --- from p384_jmixadd.ml --- *)

let weierstrass_of_affine_p384 = prove
 (`weierstrass_of_jacobian (integer_mod_ring p_384)
                           (x rem &p_384,y rem &p_384,&1 rem &p_384) =
   SOME(x rem &p_384,y rem &p_384)`,
  MP_TAC(ISPEC `integer_mod_ring p_384` RING_INV_1) THEN
  REWRITE_TAC[weierstrass_of_jacobian; ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[GSYM p_384; option_INJ; PAIR_EQ; INT_MUL_RID; INT_REM_REM]);;

let weierstrass_of_jacobian_p384_add = prove
 (`!P1 P2 x1 y1 z1 x2 y2 z2 x3 y3 z3.
        ~(weierstrass_of_jacobian (integer_mod_ring p_384)
           (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384) =
          weierstrass_of_jacobian (integer_mod_ring p_384)
           (x2 rem &p_384,y2 rem &p_384,z2 rem &p_384)) /\
        jacobian_add_unexceptional nistp384
         (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384)
         (x2 rem &p_384,y2 rem &p_384,z2 rem &p_384) =
        (x3 rem &p_384,y3 rem &p_384,z3 rem &p_384)
        ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                (x1 rem &p_384,y1 rem &p_384,z1 rem &p_384) = P1 /\
            weierstrass_of_jacobian (integer_mod_ring p_384)
                (x2 rem &p_384,y2 rem &p_384,z2 rem &p_384) = P2
            ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                  (x3 rem &p_384,y3 rem &p_384,z3 rem &p_384) =
                group_mul p384_group P1 P2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[nistp384; P384_GROUP] THEN
  MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [ALL_TAC;
    W(MP_TAC o PART_MATCH (rand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o
      rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384] THEN
  ASM_REWRITE_TAC[jacobian_point; INTEGER_MOD_RING_CHAR;
                  INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p_384; b_384] THEN CONV_TAC INT_REDUCE_CONV);;

(* ========================================================================= *)
(* The call-based local point operations of                                  *)
(* p384_jscalarmuldouble_VARIABLE_TIME_alt (field multiplications and        *)
(* squarings as calls of the local mul / sqr copies): correctness theorems   *)
(* on the routines blob.                                                     *)
(* ========================================================================= *)

(* The calls of the local bignum_mul_p384_alt (blob offset 0x3448) and
   bignum_sqr_p384_alt (0x3851), with their frame-sharpened subroutine
   theorems. *)

let DMUL_MUL_SHARP =
  X86_SIMD_SHARPEN_RULE BIGNUM_MUL_P384_ALT_NOIBT_SUBROUTINE_CORRECT
   (X86_PROMOTE_RETURN_STACK_TAC bignum_mul_p384_alt_tmc
     BIGNUM_MUL_P384_ALT_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 96);;

let DMCJA_MUL_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dmcja_r.dmc_mc,dmcja_r.dmc_exec,0x3448,bignum_mul_p384_alt_tmc,
    DMUL_MUL_SHARP)
  [`read RDI s`; `read RSI s`; `read RDX s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s`;
   `read(memory :> bytes(read RDX s,8 * 6)) s`;
   `pc + 0x3448`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let DMCJA_SQR_TAC =
  let th =
    X86_SIMD_SHARPEN_RULE BIGNUM_SQR_P384_ALT_NOIBT_SUBROUTINE_CORRECT
    (X86_PROMOTE_RETURN_STACK_TAC bignum_sqr_p384_alt_tmc
      BIGNUM_SQR_P384_ALT_CORRECT `[RBX; RBP; R12; R13; R14; R15]` 96) in
  X86_SUBROUTINE_SIM_TAC
   (dmcja_r.dmc_mc,dmcja_r.dmc_exec,0x3851,bignum_sqr_p384_alt_tmc,th)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s`;
   `pc + 0x3851`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let DMCJA_ACTIONS_TAC =
  DMC_ACTIONS_TAC dmcja_r.dmc_exec 104 DMCJA_MUL_TAC DMCJA_SQR_TAC;;

(* ------------------------------------------------------------------------- *)
(* p384_jadd_alt: 456 instructions; entry 11 steps, then the actions, then   *)
(* 120 steps (multiplex, stores, exit).                                      *)
(* ------------------------------------------------------------------------- *)

let dmcja_add_lvs =
 ["x_1",[`RSI`;`0`];
  "y_1",[`RSI`;`48`];
  "z_1",[`RSI`;`96`];
  "x_2",[`RCX`;`0`];
  "y_2",[`RCX`;`48`];
  "z_2",[`RCX`;`96`];
  "z_2_alt",[`RSI`;`96`];
  "x_3",[`RDI`;`0`];
  "y_3",[`RDI`;`48`];
  "z_3",[`RDI`;`96`];
  "z2sq",[`RSP`;`0`];
  "xd",[`RSP`;`0`];
  "resz",[`RSP`;`0`];
  "y1a",[`RSP`;`48`];
  "y2a",[`RSP`;`96`];
  "yd",[`RSP`;`96`];
  "z1sq",[`RSP`;`144`];
  "zz",[`RSP`;`144`];
  "zzx2",[`RSP`;`144`];
  "x1a",[`RSP`;`192`];
  "zzx1",[`RSP`;`192`];
  "t2",[`RSP`;`192`];
  "resy",[`RSP`;`192`];
  "x2a",[`RSP`;`240`];
  "t1",[`RSP`;`240`];
  "ww",[`RSP`;`288`];
  "resx",[`RSP`;`288`]];;

let DMCJA_ADD_SUB_P384_TAC = DMC_SUB_P384_TAC dmcja_r dmcja_add_lvs;;

let dmcja_add_body =
  [Dmcsteps 3; Dmcsqr("z2sq",0); Dmcsteps 8; Dmcmul("y1a",48); Dmcsteps 8;
   Dmcmul("y2a",96); Dmcsteps 6; Dmcsqr("z1sq",144); Dmcsteps 7;
   Dmcmul("x1a",192); Dmcsteps 7; Dmcmul("x2a",240); Dmcsteps 6;
   Dmcmul("y1a",48); Dmcsteps 2;
   Dmcmacro(DMCJA_ADD_SUB_P384_TAC,["xd";"x2a";"x1a"]); Dmcsteps 4;
   Dmcmul("y2a",96); Dmcsteps 2;
   Dmcmacro(DMCJA_ADD_SUB_P384_TAC,["yd";"y2a";"y1a"]); Dmcsteps 3;
   Dmcsqr("zz",144); Dmcsteps 5; Dmcsqr("ww",288); Dmcsteps 6;
   Dmcmul("zzx1",192); Dmcsteps 6; Dmcmul("zzx2",144); Dmcsteps 2;
   Dmcmacro(DMCJA_ADD_SUB_P384_TAC,["resx";"ww";"zzx1"]);
   Dmcmacro(DMCJA_ADD_SUB_P384_TAC,["t1";"zzx2";"zzx1"]);
   Dmcmacro(DMCJA_ADD_SUB_P384_TAC,["resx";"resx";"zzx2"]); Dmcsteps 5;
   Dmcmul("xd",0); Dmcsteps 6; Dmcmul("t1",240); Dmcsteps 2;
   Dmcmacro(DMCJA_ADD_SUB_P384_TAC,["t2";"zzx1";"resx"]); Dmcsteps 5;
   Dmcmul("resz",0); Dmcsteps 6; Dmcmul("t2",192); Dmcsteps 2;
   Dmcmacro(DMCJA_ADD_SUB_P384_TAC,["resy";"t2";"t1"])];;

let DMCJA_ADD_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  REWRITE_TAC[WORD_BITWISE_RULE
    `word_or (word_or (word_or x0 x2) x4)
             (word_or (word_or x1 x3) x5) =
     word_or x0 (word_or x1 (word_or x2 (word_or x3 (word_or x4 x5)))) /\
     word_or (word_or x4 x5)
             (word_or (word_or x0 x1) (word_or x2 x3)) =
     word_or x0 (word_or x1 (word_or x2 (word_or x3 (word_or x4 x5))))`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[represents_plain_p384; tripled] THEN
  REWRITE_TAC[modular_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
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
  MP_TAC(GEN_ALL(SPEC `[x0:int64;x1;x2;x3;x4;x5]`
    BIGNUM_OF_WORDLIST_EQ_0)) THEN
  ASM_REWRITE_TAC[ALL; GSYM INT_OF_NUM_EQ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY ASM_CASES_TAC [`&z1:int = &0`; `&z2:int = &0`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 384`)] THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["P1"; "P2"] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_REM_ZERO;
                    GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P384_GROUP; weierstrass_add] THEN
    REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P1" THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P384_GROUP; weierstrass_add];
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P2" THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P384_GROUP; weierstrass_add];
    ALL_TAC] THEN

  SUBGOAL_THEN `~(&z1 rem &p_384 = &0) /\ ~(&z2 rem &p_384 = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM CONTRAPOS_THM] THEN ANTS_TAC THENL
   [EXPAND_TAC "P2" THEN REWRITE_TAC[weierstrass_of_jacobian] THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; OPTION_DISTINCT;
                    GSYM INT_OF_NUM_REM];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl))) THEN
  REWRITE_TAC[IMP_IMP] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_add THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; nistp384;
                  INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

let DMCJA_ADD_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
    `x2:num`; `y2:num`; `z2:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 560 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst dmcja_r.dmc_exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory;
              bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC dmcja_r.dmc_exec (1--11) THEN
  DMCJA_ACTIONS_TAC dmcja_add_body THEN
  W(fun (asl,w) ->
    let k = dmc_state_num (asl,w) in
    let sv = mk_var("s"^string_of_int k,`:x86state`) in
    let rd a = subst [a,`a:int64`; sv,`s:x86state`]
                 `read (memory :> bytes(a,8 * 6)) s` in
    BIGNUM_LDIGITIZE_TAC "x1_" (rd `p1:int64`) THEN
    BIGNUM_LDIGITIZE_TAC "y1_" (rd `word_add p1 (word 48):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "z1_" (rd `word_add p1 (word 96):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "x2_" (rd `p2:int64`) THEN
    BIGNUM_LDIGITIZE_TAC "y2_" (rd `word_add p2 (word 48):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "z2_" (rd `word_add p2 (word 96):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resx_"
     (rd `word_add stackpointer (word 392):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resy_"
     (rd `word_add stackpointer (word 296):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resz_"
     (rd `word_add stackpointer (word 104):int64`) THEN
    X86_STEPS_TAC dmcja_r.dmc_exec ((k+1)--(k+120)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMCJA_ADD_POINT_TAC ("s"^string_of_int(k+120)));;

(* ------------------------------------------------------------------------- *)
(* p384_jdouble_alt: 477 instructions; entry 9 steps, then the actions, then *)
(* 8 steps (multiplex, stores, exit).                                        *)
(* ------------------------------------------------------------------------- *)

let dmcja_double_lvs =
 ["x_1",[`RSI`; `0`];
  "y_1",[`RSI`; `48`];
  "z_1",[`RSI`; `96`];
  "x_3",[`RDI`; `0`];
  "y_3",[`RDI`; `48`];
  "z_3",[`RDI`; `96`];
  "z2",[`RSP`; `0`];
  "t1b",[`RSP`; `48`];
  "t2b",[`RSP`; `48`];
  "t1c",[`RSP`; `48`];
  "t1a",[`RSP`; `96`];
  "x2p",[`RSP`; `96`];
  "dx2",[`RSP`; `96`];
  "t2a",[`RSP`; `144`];
  "xy2",[`RSP`; `144`];
  "y2",[`RSP`; `192`];
  "x4p",[`RSP`; `240`];
  "d",[`RSP`; `240`];
  "y4",[`RSP`; `288`]];;

let DMCJA_DOUBLE_ADD_P384_TAC =
  DMC_DOUBLE_ADD_P384_TAC dmcja_r dmcja_double_lvs
and DMCJA_DOUBLE_SUB_P384_TAC =
  DMC_DOUBLE_SUB_P384_TAC dmcja_r dmcja_double_lvs
and DMCJA_DOUBLE_WEAKADD_P384_TAC =
  DMC_DOUBLE_WEAKADD_P384_TAC dmcja_r dmcja_double_lvs
and DMCJA_DOUBLE_CMSUB38_P384_TAC =
  DMC_DOUBLE_CMSUB38_P384_TAC dmcja_r dmcja_double_lvs
and DMCJA_DOUBLE_CMSUB41_P384_TAC =
  DMC_DOUBLE_CMSUB41_P384_TAC dmcja_r dmcja_double_lvs
and DMCJA_DOUBLE_CMSUBC9_P384_TAC =
  DMC_DOUBLE_CMSUBC9_P384_TAC dmcja_r dmcja_double_lvs;;

let dmcja_double_body =
  [Dmcsteps 3; Dmcsqr("z2",0); Dmcsteps 1;
   Dmcmacro(DMCJA_DOUBLE_ADD_P384_TAC,["t1b";"y_1";"z_1"]);
   Dmcmacro(DMCJA_DOUBLE_WEAKADD_P384_TAC,["t1a";"x_1";"z2"]);
   Dmcmacro(DMCJA_DOUBLE_SUB_P384_TAC,["t2a";"x_1";"z2"]); Dmcsteps 3;
   Dmcsqr("y2",192); Dmcsteps 5; Dmcmul("x2p",96); Dmcsteps 5;
   Dmcmul("xy2",144); Dmcsteps 4; Dmcsqr("x4p",240); Dmcsteps 4;
   Dmcsqr("t2b",48); Dmcsteps 1;
   Dmcmacro(DMCJA_DOUBLE_CMSUBC9_P384_TAC,["d";"xy2";"x4p"]);
   Dmcmacro(DMCJA_DOUBLE_SUB_P384_TAC,["t1c";"t2b";"z2"]); Dmcsteps 3;
   Dmcsqr("y4",288); Dmcsteps 5; Dmcmul("dx2",96); Dmcsteps 2;
   Dmcmacro(DMCJA_DOUBLE_SUB_P384_TAC,["z_3";"t1c";"y2"]);
   Dmcmacro(DMCJA_DOUBLE_CMSUB41_P384_TAC,["x_3";"xy2";"d"]);
   Dmcmacro(DMCJA_DOUBLE_CMSUB38_P384_TAC,["y_3";"dx2";"y4"])];;

let DMCJA_DOUBLE_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  X_GEN_TAC `P:(int#int)option` THEN
  REWRITE_TAC[represents_plain_p384; tripled] THEN
  REWRITE_TAC[modular_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if can (term_match [] `(&x:int == e) (mod &p_384)`) (concl th)
    then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP weaklemma th])
    else NO_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_SUB_REM; GSYM INT_ADD_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_MUL_REM]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; INT_REM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_double THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_double_unexceptional; nistp384;
                  INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

let DMCJA_DOUBLE_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 560 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst dmcja_r.dmc_exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory;
              bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC dmcja_r.dmc_exec (1--9) THEN
  DMCJA_ACTIONS_TAC dmcja_double_body THEN
  W(fun (asl,w) ->
    let k = dmc_state_num (asl,w) in
    X86_STEPS_TAC dmcja_r.dmc_exec ((k+1)--(k+8)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMCJA_DOUBLE_POINT_TAC ("s"^string_of_int(k+8)));;

(* ------------------------------------------------------------------------- *)
(* The extra lemmas for the case P1 = P2 of the strong mixed addition.       *)
(* ------------------------------------------------------------------------- *)

(*** If a Jacobian triple and an affine pair represent the same point, ***)
(*** then z1 <> 0 and x1 == x2 * z1^2                                  ***)

let mixstrong_samelemma = prove
 (`!P x1 y1 z1 x2 y2.
        represents_plain_p384 P (x1,y1,z1) /\
        represents2_plain_p384 P (x2,y2)
        ==> ~(z1 = 0) /\
            (&x1:int == &x2 * &z1 pow 2) (mod &p_384)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents_plain_p384; represents2_plain_p384; tripled; paired;
              modular_decode] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o last o CONJUNCTS) (SUBST1_TAC o SYM o last o CONJUNCTS)) THEN
  REWRITE_TAC[GSYM weierstrass_of_affine_p384] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384] THEN
    REWRITE_TAC[jacobian_point; IN_INTEGER_MOD_RING_CARRIER] THEN
    REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
    REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `&1 rem &p_384 = &1` ASSUME_TAC THENL
   [REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[jacobian_eq; INTEGER_MOD_RING_CLAUSES; INT_POW_ONE;
                  INT_MUL_RID; INT_REM_REM; INT_OF_NUM_EQ; ARITH_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[MULT_CLAUSES; INT_REM_ZERO]);;

(*** The specific chain of field operations computing resz. By the end ***)
(*** of the simulation the equations for zp2 = sqr(z1) and x2a =       ***)
(*** mul(zp2,x2) have been substituted into the one for xd.            ***)

let mixstrong_reszlemma = prove
 (`!x1 x2 z1 xd resz.
        (&x1:int == &x2 * &z1 pow 2) (mod &p_384) /\
        &xd = (&((z1 EXP 2 MOD p_384 * x2) MOD p_384) - &x1) rem &p_384 /\
        &resz = &(xd * z1) rem &p_384
        ==> (&resz:int == &0) (mod &p_384)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_CONG_LREM] THEN INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The extra part of the strong specification. At the final state of the     *)
(* main proof, this proves                                                   *)
(*                                                                           *)
(*   P1 = P2                                                                 *)
(*   ==> represents_plain_p384 P1 (x1,y1,z1) /\                              *)
(*       represents2_plain_p384 P2 (x2,y2)                                   *)
(*       ==> (z coordinate of the output) = 0                                *)
(*                                                                           *)
(* The output z coordinate is resz = mul(xd,z1), where xd = x2a - x1 and     *)
(* x2a = mul(sqr(z1),x2), and z1 <> 0 so the final multiplexing selects      *)
(* resz. When P1 = P2, x1 == x2 * z1^2, so xd == 0 and resz == 0             *)
(* (mod p_384), and resz < p_384. The results of the multiplications and     *)
(* squarings are unconditional equations x = a MOD p_384, which are first    *)
(* turned into x < p_384 /\ &x = &a rem &p_384 so that they are not used to  *)
(* rewrite the goal. The simulation has already substituted them into one    *)
(* another, so the fact about xd is in terms of z1 and x2 themselves.        *)
(* ------------------------------------------------------------------------- *)

let MIXSTRONG_SAMEPOINT_TAC =
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP unilemma0)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP mixstrong_samelemma th) THEN MP_TAC th) THEN
  REWRITE_TAC[represents_plain_p384; represents2_plain_p384;
              tripled; paired] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC `[z1_0:int64;z1_1;z1_2;z1_3;z1_4;z1_5]`
   BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_384:int` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INT_SUB_RZERO; INT_ABS_NUM; INT_OF_NUM_LT] THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC mixstrong_reszlemma THEN
    MAP_EVERY EXISTS_TAC [`x1:num`; `x2:num`; `z1:num`; `xd:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* p384_jmixadd_alt: 391 instructions; entry 10 steps, then the actions,     *)
(* then 86 steps (multiplex, stores, exit).                                  *)
(* ------------------------------------------------------------------------- *)

let dmcja_mixadd_lvs =
 ["x_1",[`RSI`;`0`];
  "y_1",[`RSI`;`48`];
  "z_1",[`RSI`;`96`];
  "x_2",[`RCX`;`0`];
  "y_2",[`RCX`;`48`];
  "x_3",[`RDI`;`0`];
  "y_3",[`RDI`;`48`];
  "z_3",[`RDI`;`96`];
  "zp2",[`RSP`;`0`];
  "zz",[`RSP`;`0`];
  "zzx2",[`RSP`;`0`];
  "y2a",[`RSP`;`48`];
  "yd",[`RSP`;`48`];
  "x2a",[`RSP`;`96`];
  "t1",[`RSP`;`96`];
  "xd",[`RSP`;`144`];
  "resz",[`RSP`;`144`];
  "ww",[`RSP`;`192`];
  "resx",[`RSP`;`192`];
  "zzx1",[`RSP`;`240`];
  "t2",[`RSP`;`240`];
  "resy",[`RSP`;`240`]];;

let DMCJA_MIXADD_SUB_P384_TAC = DMC_SUB_P384_TAC dmcja_r dmcja_mixadd_lvs;;

let dmcja_mixadd_body =
  [Dmcsteps 3; Dmcsqr("zp2",0); Dmcsteps 8; Dmcmul("y2a",48); Dmcsteps 7;
   Dmcmul("x2a",96); Dmcsteps 3;
   Dmcmacro(DMCJA_MIXADD_SUB_P384_TAC,["xd";"x2a";"x_1"]); Dmcsteps 4;
   Dmcmul("y2a",48); Dmcsteps 3;
   Dmcmacro(DMCJA_MIXADD_SUB_P384_TAC,["yd";"y2a";"y_1"]); Dmcsteps 3;
   Dmcsqr("zz",0); Dmcsteps 5; Dmcsqr("ww",192); Dmcsteps 7;
   Dmcmul("zzx1",240); Dmcsteps 6; Dmcmul("zzx2",0); Dmcsteps 2;
   Dmcmacro(DMCJA_MIXADD_SUB_P384_TAC,["resx";"ww";"zzx1"]);
   Dmcmacro(DMCJA_MIXADD_SUB_P384_TAC,["t1";"zzx2";"zzx1"]); Dmcsteps 5;
   Dmcmul("resz",144); Dmcsteps 2;
   Dmcmacro(DMCJA_MIXADD_SUB_P384_TAC,["resx";"resx";"zzx2"]);
   Dmcmacro(DMCJA_MIXADD_SUB_P384_TAC,["t2";"zzx1";"resx"]); Dmcsteps 5;
   Dmcmul("t1",96); Dmcsteps 6; Dmcmul("t2",240); Dmcsteps 2;
   Dmcmacro(DMCJA_MIXADD_SUB_P384_TAC,["resy";"t2";"t1"])];;

let DMCJA_MIXADD_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  REWRITE_TAC[WORD_BITWISE_RULE
    `word_or (word_or (word_or x0 x2) x4)
             (word_or (word_or x1 x3) x5) =
     word_or x0 (word_or x1 (word_or x2 (word_or x3 (word_or x4 x5))))`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[TAUT
   `(a /\ b ==> (~q ==> r) /\ (q ==> s)) <=>
    (a /\ b /\ ~q ==> r) /\ (q ==> a /\ b ==> s)`] THEN
  CONJ_TAC THENL [ALL_TAC; MIXSTRONG_SAMEPOINT_TAC] THEN

  (*** The case ~(P1 = P2), exactly as in P384_JMIXADD_ALT_CORRECT ***)

  REWRITE_TAC[represents_plain_p384; represents2_plain_p384;
              tripled; paired] THEN
  REWRITE_TAC[modular_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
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
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[weierstrass_of_affine_p384] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "P1" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P384_GROUP; weierstrass_add];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&z1 rem &p_384 = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GSYM
    weierstrass_of_affine_p384]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p384_add THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; nistp384;
                  INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM p_384] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

let DMCJA_MIXADD_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
    `x2:num`; `y2:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 512 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst dmcja_r.dmc_exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory;
              bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC dmcja_r.dmc_exec (1--10) THEN
  DMCJA_ACTIONS_TAC dmcja_mixadd_body THEN
  W(fun (asl,w) ->
    let k = dmc_state_num (asl,w) in
    let sv = mk_var("s"^string_of_int k,`:x86state`) in
    let rd a = subst [a,`a:int64`; sv,`s:x86state`]
                 `read (memory :> bytes(a,8 * 6)) s` in
    BIGNUM_LDIGITIZE_TAC "z1_" (rd `word_add p1 (word 96):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "x2_" (rd `p2:int64`) THEN
    BIGNUM_LDIGITIZE_TAC "y2_" (rd `word_add p2 (word 48):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resx_"
     (rd `word_add stackpointer (word 296):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resy_"
     (rd `word_add stackpointer (word 344):int64`) THEN
    BIGNUM_LDIGITIZE_TAC "resz_"
     (rd `word_add stackpointer (word 248):int64`) THEN
    X86_STEPS_TAC dmcja_r.dmc_exec ((k+1)--(k+86)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMCJA_MIXADD_POINT_TAC ("s"^string_of_int(k+86)));;

let DMUL_LOCAL_JADD_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 560),560))
            [(word pc,
              LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc);
             (p1,144); (p2,144)] /\
        ALL (nonoverlapping (p3,144))
            [(word pc,
              LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc);
             (word_sub stackpointer (word 560),568)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  bignum_triple_from_memory (p1,6) s = t1 /\
                  bignum_triple_from_memory (p2,6) s = t2)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P1 P2. represents_plain_p384 P1 t1 /\
                          represents_plain_p384 P2 t2 /\
                          (P1 = P2 ==> P2 = NONE)
                          ==> represents_plain_p384 (group_mul p384_group P1 P2)
                               (bignum_triple_from_memory(p3,6) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(word_sub stackpointer (word 560),560)])`,
  DMCJA_ADD_TAC);;

let DMUL_LOCAL_JDOUBLE_CORRECT = time prove
 (`!p3 p1 t1 pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 560),560))
            [(word pc,
              LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc);
             (p1,144)] /\
        ALL (nonoverlapping (p3,144))
            [(word pc,
              LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc);
             (word_sub stackpointer (word 560),568)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc /\
                  read RIP s = word(pc + 0xa01) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [p3; p1] s /\
                  bignum_triple_from_memory (p1,6) s = t1)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. represents_plain_p384 P t1
                      ==> represents_plain_p384 (group_mul p384_group P P)
                            (bignum_triple_from_memory(p3,6) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(word_sub stackpointer (word 560),560)])`,
  DMCJA_DOUBLE_TAC);;

let DMUL_LOCAL_JMIXADD_STRONG_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 512),512))
            [(word pc,
              LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc);
             (p1,144); (p2,96)] /\
        ALL (nonoverlapping (p3,144))
            [(word pc,
              LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc);
             (word_sub stackpointer (word 512),520)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc /\
                  read RIP s = word(pc + 0x1266) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  bignum_triple_from_memory (p1,6) s = t1 /\
                  bignum_pair_from_memory (p2,6) s = t2)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P1 P2. represents_plain_p384 P1 t1 /\
                          represents2_plain_p384 P2 t2
                          ==> (~(P1 = P2)
                               ==> represents_plain_p384
                                    (group_mul p384_group P1 P2)
                                    (bignum_triple_from_memory(p3,6) s)) /\
                              (P1 = P2
                               ==> bignum_from_memory
                                     (word_add p3 (word 96),6) s = 0))
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(word_sub stackpointer (word 512),512)])`,
  DMCJA_MIXADD_TAC);;

(* ========================================================================= *)
(* The local wNAF recoding and checked mixed addition subroutines, with the  *)
(* simulation tactics for all the local subroutines.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The local wNAF recoding subroutine. Its functional correctness and memory *)
(* safety are proved together, since the memory safety of the table lookups  *)
(* in the main loop depends on the digits; the plain correctness form        *)
(* follows. It is a leaf subroutine: the only stack access is the read of    *)
(* the return address.                                                       *)
(* ------------------------------------------------------------------------- *)

let DMUL_LOCAL_RECODE_MEMSAFE = prove
 (`!out sc w k pc tables stackpointer returnaddress e.
        2 <= w /\ w <= 8 /\ k < 2 EXP 384 /\
        nonoverlapping (out,385) (word pc,0x4a21) /\
        nonoverlapping (out,385) (sc,56) /\
        nonoverlapping (out,385) (stackpointer,8)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
                  read RIP s = word(pc + 0xaed) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read RDI s = out /\ read RSI s = sc /\ read RDX s = word w /\
                  bignum_from_memory (sc,7) s = k /\
                  read events s = e)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  read (memory :> bytes(out,385)) s = wnaf_bytes w k 385 /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [sc,56; out,385; stackpointer,8]
                                          [out,385])
             (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; R8; R9; R10; R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(out,385)])`,
  DMC_RECODE_MEMSAFE_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC 0xaed);;

let DMUL_LOCAL_RECODE_CORRECT = prove
 (`!out sc w k pc tables stackpointer returnaddress.
        2 <= w /\ w <= 8 /\ k < 2 EXP 384 /\
        nonoverlapping (out,385) (word pc,0x4a21) /\
        nonoverlapping (out,385) (sc,56) /\
        nonoverlapping (out,385) (stackpointer,8)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
                  read RIP s = word(pc + 0xaed) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read RDI s = out /\ read RSI s = sc /\ read RDX s = word w /\
                  bignum_from_memory (sc,7) s = k)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  read (memory :> bytes(out,385)) s = wnaf_bytes w k 385)
             (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; R8; R9; R10; R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(out,385)])`,
  DMC_RECODE_CORRECT_TAC DMUL_LOCAL_RECODE_MEMSAFE);;

(* ------------------------------------------------------------------------- *)
(* The subroutine theorem for the byte-identical local copy of the field     *)
(* inversion, with a frame listing only the registers that it modifies (no   *)
(* SIMD registers), as needed for the Windows ABI version.                   *)
(* ------------------------------------------------------------------------- *)

let DMUL_INV_SHARP =
  X86_SIMD_SHARPEN_RULE BIGNUM_INV_P384_NOIBT_SUBROUTINE_CORRECT
   (X86_PROMOTE_RETURN_STACK_TAC bignum_inv_p384_tmc BIGNUM_INV_P384_CORRECT
     `[RBX; RBP; R12; R13; R14; R15]` 384);;

(* ------------------------------------------------------------------------- *)
(* Simulation tactics for the local copies of the point and field            *)
(* operations: the point operations with their field multiplications and     *)
(* squarings as calls are simulated by their theorems on the routines blob,  *)
(* the other copies are byte-identical to the standalone functions minus     *)
(* their leading endbr64.                                                    *)
(* ------------------------------------------------------------------------- *)

let dm_tmc' =
  SPECL [`pc:num`; `tables:num`] p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc;;

let LOCAL_JADD_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory]
       DMUL_LOCAL_JADD_CORRECT) in
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0xe5c,dmcja_r.dmc_mc,th)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s,
    read(memory :> bytes(word_add (read RSI s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read RSI s) (word 96),8 * 6)) s`;
   `read RDX s`;
   `read(memory :> bytes(read RDX s,8 * 6)) s,
    read(memory :> bytes(word_add (read RDX s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read RDX s) (word 96),8 * 6)) s`;
   `pc + 0xe5c`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_JDOUBLE_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory]
       DMUL_LOCAL_JDOUBLE_CORRECT) in
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0xe5c,dmcja_r.dmc_mc,th)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s,
    read(memory :> bytes(word_add (read RSI s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read RSI s) (word 96),8 * 6)) s`;
   `pc + 0xe5c`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_JMIXADD_STRONG_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory]
       DMUL_LOCAL_JMIXADD_STRONG_CORRECT) in
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0xe5c,dmcja_r.dmc_mc,th)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s,
    read(memory :> bytes(word_add (read RSI s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read RSI s) (word 96),8 * 6)) s`;
   `read RDX s`;
   `read(memory :> bytes(read RDX s,8 * 6)) s,
    read(memory :> bytes(word_add (read RDX s) (word 48),8 * 6)) s`;
   `pc + 0xe5c`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_INV_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x28f0,bignum_inv_p384_tmc,DMUL_INV_SHARP)
  [`read RDI s`; `read RSI s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s`;
   `pc + 0x28f0`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_MUL_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x42a4,bignum_mul_p384_alt_tmc,DMUL_MUL_SHARP)
  [`read RDI s`; `read RSI s`; `read RDX s`;
   `read(memory :> bytes(read RSI s,8 * 6)) s`;
   `read(memory :> bytes(read RDX s,8 * 6)) s`;
   `pc + 0x42a4`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* Simulation of the local recoding and checked addition subroutines, and of
   the code segments proved separately, by their theorems stated for the same
   machine code at the appropriate offsets. *)

let DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 =
  X86_SUBROUTINE_SIM_TAC (dm_tmc',execth,0,dm_tmc',subth) ilist0;;

let LOCAL_RECODE_TAC wtm ktm =
  let th = REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] DMUL_LOCAL_RECODE_CORRECT in
  DMUL_LOCAL_SIM_TAC (P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,th)
   [`read RDI s`; `read RSI s`; wtm; ktm; `pc:num`; `tables:num`;
    `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* ------------------------------------------------------------------------- *)
(* The local checked mixed addition subroutine. Stack convention as in the   *)
(* main correctness theorem: the region is (stackpointer,1056), the main     *)
(* code has RSP = stackpointer + 576, which is where the accumulator is, so  *)
(* after the call RSP = stackpointer + 568 with the return address there.    *)
(* ------------------------------------------------------------------------- *)

let DMUL_LOCAL_ADDCHK_CORRECT = prove
 (`!tab d idx tx ty x y z pc tables stackpointer returnaddress.
        idx < 32 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,1056) (word pc,0x4a21) /\
        nonoverlapping (stackpointer,1056) (word_add tab (word(96 * idx)),96)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
                  read RIP s = word(pc + 0xb5f) /\
                  read RSP s = word_add stackpointer (word 568) /\
                  read (memory :>
                        bytes64(word_add stackpointer (word 568))) s =
                  returnaddress /\
                  read RDI s = tab /\ read RSI s = iword d /\
                  bignum_from_memory (word_add tab (word(96 * idx)),6) s = tx /\
                  bignum_from_memory
                    (word_add tab (word(96 * idx + 48)),6) s = ty /\
                  bignum_triple_from_memory
                    (word_add stackpointer (word 576),6) s = (x,y,z))
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 576) /\
                  !Q E. Q IN group_carrier p384_group /\
                        represents_plain_p384 Q (x,y,z) /\
                        E IN group_carrier p384_group /\
                        represents2_plain_p384 E (tx,ty)
                        ==> represents_plain_p384
                              (group_mul p384_group Q
                                 (if d < &0 then group_inv p384_group E else E))
                              (bignum_triple_from_memory
                                 (word_add stackpointer (word 576),6) s))
             (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9;
                         R10; R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(stackpointer,1056)])`,
  DMC_ADDCHK_CORRECT_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC 568
   dmul_plain_representation
   (LOCAL_JMIXADD_STRONG_TAC,LOCAL_MUL_TAC,LOCAL_JDOUBLE_TAC));;

let LOCAL_ADDCHK_TAC dtm idxtm txtm tytm =
  let th =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
     (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
       (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ]
         DMUL_LOCAL_ADDCHK_CORRECT)) in
  DMUL_LOCAL_SIM_TAC (P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,th)
   [`read RDI s`; dtm; idxtm; txtm; tytm;
    `read(memory :> bytes(word_add (read RSP s) (word 8),8 * 6)) s`;
    `read(memory :> bytes(word_add (read RSP s) (word 56),8 * 6)) s`;
    `read(memory :> bytes(word_add (read RSP s) (word 104),8 * 6)) s`;
    `pc:num`; `tables:num`; `stackpointer:int64`;
    `read (memory :> bytes64(read RSP s)) s`];;

(* ========================================================================= *)
(* The main loop.                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Small lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let DMUL_ZX_IWORD_BYTE = prove
 (`!d. word_zx(iword d:int64):byte = iword d`,
  GEN_TAC THEN
  REWRITE_TAC[word_zx; WORD_IWORD; IWORD_EQ; DIMINDEX_8] THEN
  MP_TAC(ISPEC `d:int` (INST_TYPE [`:64`,`:N`] VAL_IWORD_CONG)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(m:int) divides n ==> (a == b) (mod n) ==> (a == b) (mod m)`) THEN
  REWRITE_TAC[GSYM(NUM_REDUCE_CONV `8 + 56`); INT_POW_ADD] THEN
  CONV_TAC INTEGER_RULE);;

(* The digit tests and sign extensions, in the forms produced by the
   simulation of movzx esi, BYTE PTR [...]; test esi, esi and of
   xor esi, 0x80; sub rsi, 0x80. *)

let DMUL_X86_DIGIT_EQ_0 = prove
 (`!d. abs d < &128
       ==> (val(word_zx(word_zx(word_zx(word_zx(iword d:int64):byte):int32)
                :int64):int32) = 0 <=> d = &0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_BLAST
   `!x:byte. val(word_zx(word_zx(word_zx x:int32):int64):int32) = val x`] THEN
  REWRITE_TAC[DMUL_ZX_IWORD_BYTE; VAL_EQ_0; GSYM IVAL_EQ_0] THEN
  MATCH_MP_TAC(INT_ARITH `x:int = d ==> (x = &0 <=> d = &0)`) THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let DMUL_X86_DIGIT_SX = prove
 (`!d. abs d < &128
       ==> word_sub
            (word_zx(word_xor
               (word_zx(word_zx(word_zx(word_zx(iword d:int64):byte):int32)
                 :int64):int32)
               (word 128)):int64)
            (word 128) = iword d`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_BLAST
   `!x:byte. word_sub
              (word_zx(word_xor (word_zx(word_zx(word_zx x:int32):int64):int32)
                                (word 128)):int64)
              (word 128) = word_sx x`] THEN
  ASM_SIMP_TAC[DMUL_SX_ZX_IWORD]);;

(* The address of a digit byte, in the form produced by the simulation. *)

let DMUL_X86_BYTE_ADDR = prove
 (`!a b i. i < 2 EXP 64
           ==> word_add (word_add a (word b)) (word i):int64 =
               word_add a (word(b + 1 * val(word i:int64)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64; MULT_CLAUSES] THEN
  CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the loop body.                                                *)
(* ------------------------------------------------------------------------- *)

let DMUL_ABBREV_ACC_TAC n names =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  EVERY (map2 (fun nm off ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [s,`s:x86state`; mk_small_numeral off,`off:num`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 6)) s`)))
   names [576;624;672]);;

(* At state n, before the movzx of digit i of the scalar k recoded with width
   w from the digit array at stackpointer + base: load it, test it and
   rewrite the condition of the je at state n + 3. *)

let DMUL_DIGIT_LOAD_TAC base w k n =
  let s k = mk_var("s"^string_of_int k,`:x86state`) in
  let bth = prove(vsubst [w,`w:num`; k,`k:num`] `abs(wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  MP_TAC(SPECL [mk_comb(`word_add stackpointer:int64->int64`,
                        mk_comb(`word:num->int64`,base));
                w; k; `385`; `i:num`; s n] DMUL_READ_WNAF_BYTE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`stackpointer:int64`; base; `i:num`] DMUL_X86_BYTE_ADDR) THEN
  ANTS_TAC THENL [UNDISCH_TAC `i < 385` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> DISCH_THEN(ASSUME_TAC o REWRITE_RULE[th])) THEN
  X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC ((n+1)--(n+3)) THEN
  RIP_REWRITE_TAC (n+3) [MATCH_MP DMUL_X86_DIGIT_EQ_0 bth];;

(* At state n, before xor esi, 0x80; sub rsi, 0x80 for a nonzero digit:
   step them and simplify the signed digit in RSI. *)

let DMUL_DIGIT_SX_TAC w k n =
  let s = mk_var("s"^string_of_int (n+2),`:x86state`) in
  let bth = prove(vsubst [w,`w:num`; k,`k:num`] `abs(wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC ((n+1)--(n+2)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[MATCH_MP DMUL_X86_DIGIT_SX bth] o
    check (can (term_match [] (vsubst [s,`s:x86state`] `read RSI s = a`)) o
           concl));;

let DMUL_LOOP_GHOST_TAC =
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [bignum_triple_from_memory] THEN
  CONV_TAC(RATOR_CONV(LAND_CONV(ONCE_DEPTH_CONV NUM_MULT_CONV))) THEN
  CONV_TAC(RATOR_CONV(LAND_CONV
   (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
  GHOST_INTRO_TAC `atv:num`
   `read (memory :> bytes(word_add stackpointer (word 2208),768))` THEN
  GHOST_INTRO_TAC `Xa:num`
   `bignum_from_memory (word_add stackpointer (word 576),6)` THEN
  GHOST_INTRO_TAC `Ya:num`
   `bignum_from_memory (word_add stackpointer (word 624),6)` THEN
  GHOST_INTRO_TAC `Za:num`
   `bignum_from_memory (word_add stackpointer (word 672),6)` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0";;

(* The G part of the loop body from state n (at skipq): the digit of m. *)

let DMUL_GPART_TAC n =
  let s k = mk_var("s"^string_of_int k,`:x86state`) in
  DMUL_DIGIT_LOAD_TAC `4032` `7` `m:num` n THEN
  ASM_CASES_TAC `wnaf_digit 7 m i = &0` THENL
   [RIP_REWRITE_TAC (n+3) [ASSUME `wnaf_digit 7 m i = &0`] THEN
    X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [n+4] THEN
    DMUL_LOOP_FINAL_TAC THEN DMUL_BODY_MATH_TAC;
    RIP_REWRITE_TAC (n+3) [ASSUME `~(wnaf_digit 7 m i = &0)`] THEN
    MP_TAC(SPECL [`7`; `m:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `idx2:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    DMUL_DIGIT_SX_TAC `7` `m:num` (n+3) THEN
    X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [n+6;n+7] THEN
    MP_TAC(SPECL [`word tables:int64`; `3072`; `gtv:num`; `idx2:num`;
                  s(n+7)] DMUL_READ_TABLE_ENTRY) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [UNDISCH_TAC `idx2 < 32` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
      NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    LOCAL_ADDCHK_TAC `wnaf_digit 7 m i` `idx2:num`
      `(gtv DIV 2 EXP (768 * idx2)) MOD 2 EXP 384`
      `(gtv DIV 2 EXP (768 * idx2 + 384)) MOD 2 EXP 384` (n+8) THEN
    DMUL_ABBREV_ACC_TAC (n+8) ["X4a";"Y4a";"Z4a"] THEN
    DMUL_FOLD_ADD_TAC DMUL_PLAIN_INV_ADDG
     [ASSUME `idx2 < 32`;
      ASSUME `wnaf_digit 7 m i = &(2 * idx2 + 1) \/
              wnaf_digit 7 m i = --(&(2 * idx2 + 1))`;
      ASSUME `dmul_plain_tabok G_384 32 gtv`] THEN
    X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [n+9] THEN
    DMUL_LOOP_FINAL_TAC THEN DMUL_BODY_MATH_TAC];;

(* The P part for a nonzero digit of nq, from the je at state 7 to the
   return from the checked addition at state 12. *)

let DMUL_QPART_NONZERO_TAC =
  RIP_REWRITE_TAC 7 [ASSUME `~(wnaf_digit 5 nq i = &0)`] THEN
  MP_TAC(SPECL [`5`; `nq:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx1:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `idx1 < 32` ASSUME_TAC THENL
   [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
  DMUL_DIGIT_SX_TAC `5` `nq:num` 7 THEN
  X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (10--11) THEN
  MP_TAC(SPECL [`word_add stackpointer (word 2208):int64`; `768`; `atv:num`;
                `idx1:num`; `s11:x86state`] DMUL_READ_TABLE_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  LOCAL_ADDCHK_TAC `wnaf_digit 5 nq i` `idx1:num`
    `(atv DIV 2 EXP (768 * idx1)) MOD 2 EXP 384`
    `(atv DIV 2 EXP (768 * idx1 + 384)) MOD 2 EXP 384` 12 THEN
  DMUL_ABBREV_ACC_TAC 12 ["X3a";"Y3a";"Z3a"] THEN
  DMUL_FOLD_ADD_TAC DMUL_PLAIN_INV_ADDQ
   [ASSUME `idx1 < 8`;
    ASSUME `wnaf_digit 5 nq i = &(2 * idx1 + 1) \/
            wnaf_digit 5 nq i = --(&(2 * idx1 + 1))`];;

(* ------------------------------------------------------------------------- *)
(* The main loop: 385 iterations of double, then add the P and G digits.     *)
(* ------------------------------------------------------------------------- *)

let dmul_loopinv = `\i s.
  (read RSP s = word_add stackpointer (word 576) /\
   read RBX s = word tables /\
   read RBP s = word_sub (word i) (word 1) /\
   read R13 s = word_add stackpointer (word 3632) /\
   read R14 s = word_add stackpointer (word 4032) /\
   read (memory :> bytes(word tables,3072)) s = gtv /\
   read (memory :> bytes(word_add stackpointer (word 3632),385)) s =
     wnaf_bytes 5 nq 385 /\
   read (memory :> bytes(word_add stackpointer (word 4032),385)) s =
     wnaf_bytes 7 m 385 /\
   !Q. R Q
       ==> Q IN group_carrier p384_group /\
           dmul_plain_tabok Q 8
            (read (memory :>
                   bytes(word_add stackpointer (word 2208),768)) s) /\
           represents_plain_p384
            (group_mul p384_group
               (group_zpow p384_group Q (wnaf_top 5 nq i))
               (group_zpow p384_group G_384 (wnaf_top 7 m i)))
            (bignum_triple_from_memory
               (word_add stackpointer (word 576),6) s)) /\
  (read CF s <=> i = 0)`;;

let DMUL_MAINLOOP_CORRECT = prove
 (`!(R:(int#int)option->bool) nq m gtv tables pc stackpointer.
     nonoverlapping (stackpointer,4432) (word pc,0x4a21) /\
     nonoverlapping (stackpointer,4432) (word tables,3072) /\
     nq < 2 EXP 384 /\ m < 2 EXP 384 /\ dmul_plain_tabok G_384 32 gtv
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                 (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
               read RIP s = word(pc + 0x9c8) /\
               read RSP s = word_add stackpointer (word 576) /\
               read RBX s = word tables /\
               read RBP s = word 384 /\
               read R13 s = word_add stackpointer (word 3632) /\
               read R14 s = word_add stackpointer (word 4032) /\
               read (memory :> bytes(word tables,3072)) s = gtv /\
               read (memory :> bytes(word_add stackpointer (word 3632),385)) s =
                 wnaf_bytes 5 nq 385 /\
               read (memory :> bytes(word_add stackpointer (word 4032),385)) s =
                 wnaf_bytes 7 m 385 /\
               read (memory :> bytes(word_add stackpointer (word 576),144)) s =
                 0 /\
               !Q. R Q
                   ==> Q IN group_carrier p384_group /\
                       dmul_plain_tabok Q 8
                        (read (memory :> bytes
                           (word_add stackpointer (word 2208),768)) s))
          (\s. read RIP s = word(pc + 0xa1d) /\
               read RSP s = word_add stackpointer (word 576) /\
               !Q. R Q
                   ==> represents_plain_p384
                        (group_mul p384_group (group_pow p384_group Q nq)
                                              (group_pow p384_group G_384 m))
                        (bignum_triple_from_memory
                           (word_add stackpointer (word 576),6) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBP] ,,
           MAYCHANGE [memory :> bytes(stackpointer,4432)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_WHILE_PDOWN_TAC `385` `pc + 0x9c8` `pc + 0xa1b` dmul_loopinv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WNAF_TOP_385; GROUP_ZPOW_0] THEN
    CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
    X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID; DMUL_PLAIN_REPRESENTS_ZERO];

    (*** Loop body: double, then the P digit, then the G digit ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
    DMUL_LOOP_GHOST_TAC THEN
    X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--3) THEN
    LOCAL_JDOUBLE_TAC 4 THEN
    DMUL_ABBREV_ACC_TAC 4 ["X2a";"Y2a";"Z2a"] THEN
    DMUL_FOLD_DOUBLE_TAC DMUL_PLAIN_INV_DOUBLE THEN
    DMUL_DIGIT_LOAD_TAC `3632` `5` `nq:num` 4 THEN
    ASM_CASES_TAC `wnaf_digit 5 nq i = &0` THENL
     [RIP_REWRITE_TAC 7 [ASSUME `wnaf_digit 5 nq i = &0`] THEN
      DMUL_GPART_TAC 7;
      DMUL_QPART_NONZERO_TAC THEN DMUL_GPART_TAC 12];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN DMUL_LOOP_GHOST_TAC THEN
    X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [1] THEN
    DMUL_LOOP_FINAL_TAC;

    (*** Exit ***)

    DMUL_LOOP_GHOST_TAC THEN
    X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [1] THEN
    DMUL_LOOP_FINAL_TAC THEN
    X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
    ASM_SIMP_TAC[WNAF_TOP_0; ARITH; GROUP_ZPOW_POW]]);;

(* ========================================================================= *)
(* The construction of the table of odd multiples 1, 3, ..., 15 of the       *)
(* point, its batch inversion and its conversion to affine form, from pc +   *)
(* 0x25c to pc + 0x952.                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The symbolic simulation of the table construction.                        *)
(* ------------------------------------------------------------------------- *)

let DMUL_ABBREV_READS_TAC n names offs =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  EVERY (map2 (fun nm off ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [s,`s:x86state`; mk_small_numeral off,`off:num`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 6)) s`)))
   names offs);;

let dmul_ptable_muls =
  let blk k =
    let sk = string_of_int k and sk1 = string_of_int (k-1) in
    [("iz"^sk,3360); ("ip"^sk1,3312); ("iza"^sk,3408); ("izb"^sk,3456);
     ("ax"^sk,2208 + 96 * k); ("ay"^sk,2256 + 96 * k)] in
  List.concat (map blk [7;6;5;4;3;2;1]) @
  [("iza0",3408); ("izb0",3456); ("ax0",2208); ("ay0",2256)];;

let DMUL_PTABLE_SIM_TAC =
  let EXEC = P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC in
  X86_STEPS_TAC EXEC (1--3) THEN LOCAL_JDOUBLE_TAC 4 THEN
  DMUL_ABBREV_READS_TAC 4 ["dqx";"dqy";"dqz"] [720;768;816] THEN
  EVERY (map (fun k ->
    let sk = string_of_int k in
    X86_STEPS_TAC EXEC ((5*k)--(5*k+3)) THEN LOCAL_JADD_TAC (5*k+4) THEN
    DMUL_ABBREV_READS_TAC (5*k+4) ["jx"^sk;"jy"^sk;"jz"^sk]
      [1056+144*k;1104+144*k;1152+144*k]) (1--7)) THEN
  EVERY (map (fun j ->
    let nm = "pz"^string_of_int j in
    X86_STEPS_TAC EXEC ((40+5*j)--(43+5*j)) THEN
    LOCAL_MUL_TAC (44+5*j) THEN
    DMUL_ABBREV_READS_TAC (44+5*j) [nm] [2976+48*j] THEN
    DMUL_PLAIN_MUL_RESULT_TAC nm)
   (0--6)) THEN
  X86_STEPS_TAC EXEC (75--77) THEN LOCAL_INV_TAC 78 THEN
  DMUL_ABBREV_READS_TAC 78 ["ip7"] [3312] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `ip7:num`)) THEN
  EVERY (map2 (fun i (nm,off) ->
    X86_STEPS_TAC EXEC ((79+5*i)--(82+5*i)) THEN
    LOCAL_MUL_TAC (83+5*i) THEN
    DMUL_ABBREV_READS_TAC (83+5*i) [nm] [off] THEN
    DMUL_PLAIN_MUL_RESULT_TAC nm)
   (0--45) dmul_ptable_muls);;

let DMUL_PTABLE_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q:(int#int)option` THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[ARITH_RULE `96 * 8 = 768`]
   (SPECL [`word_add stackpointer (word 2208):int64`; `8`]
     DMUL_PLAIN_TABOK_MEMORY)) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCARD_ASSUMPTIONS_TAC
   (fun th -> exists (fun v -> type_of v = `:x86state`) (frees(concl th)));;

(* ------------------------------------------------------------------------- *)
(* The table construction segment.                                           *)
(* ------------------------------------------------------------------------- *)

let DMUL_PTABLE_CORRECT = time prove
 (`!x y z pc tables stackpointer.
     nonoverlapping (stackpointer,4432) (word pc,0x4a21)
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                 (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
               read RIP s = word(pc + 0x25c) /\
               read RSP s = word_add stackpointer (word 576) /\
               bignum_triple_from_memory
                 (word_add stackpointer (word 1056),6) s = (x,y,z))
          (\s. read RIP s = word(pc + 0x952) /\
               read RSP s = word_add stackpointer (word 576) /\
               !Q. Q IN group_carrier p384_group /\
                   ~(Q = group_id p384_group) /\
                   represents_plain_p384 Q (x,y,z)
                   ==> dmul_plain_tabok Q 8
                        (read (memory :> bytes
                           (word_add stackpointer (word 2208),768)) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,3504)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  DMUL_PTABLE_SIM_TAC THEN DMUL_PTABLE_FINAL_TAC THEN
  DMUL_PLAIN_PTABLE_MATH_TAC);;

(* ========================================================================= *)
(* The main correctness theorem, from pc + 0x11 (after the register saves    *)
(* and stack allocation) to pc + 0xadb.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The G table and other small lemmas.                                       *)
(* ------------------------------------------------------------------------- *)

let DMUL_BYTES_LOADED_DATA =
  DMUL_BYTES_LOADED_RULE p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data;;

let DMUL_GTABLE_THM =
  DMUL_GTABLE_RULE dmul_plain_representation
    p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data;;

let DMUL_GTABLE_TABOK =
  DMUL_GTABLE_TABOK_RULE dmul_plain_representation DMUL_GTABLE_THM;;

let DMUL_GTABLE_ENTRY0 =
  DMUL_GTABLE_ENTRY0_RULE dmul_plain_representation DMUL_GTABLE_THM;;

(* ------------------------------------------------------------------------- *)
(* Tactics for the segments.                                                 *)
(* ------------------------------------------------------------------------- *)

let DMUL_PTABLE_CORRECT' =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
     (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
       (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ]
         DMUL_PTABLE_CORRECT)));;

let DMUL_ACC_ADDR_FIX = CONJ
  (WORD_RULE `word_add (word_add stackpointer (word 576))
                       (word(8 * 6)):int64 =
              word_add stackpointer (word 624)`)
  (WORD_RULE `word_add (word_add stackpointer (word 576))
                       (word(16 * 6)):int64 =
              word_add stackpointer (word 672)`);;

(* After the main loop (state s_n): copy the accumulator to the output. *)

let DMUL_OUTPUT_TAC n =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[DMUL_ACC_ADDR_FIX] o
    check (fun th -> is_forall(concl th) && free_in s (concl th))) THEN
  ABBREV_TAC(vsubst [s,`s:x86state`]
   `rx = read (memory :>
               bytes(word_add stackpointer (word 576),8 * 6)) s`) THEN
  ABBREV_TAC(vsubst [s,`s:x86state`]
   `ry = read (memory :>
               bytes(word_add stackpointer (word 624),8 * 6)) s`) THEN
  ABBREV_TAC(vsubst [s,`s:x86state`]
   `rz = read (memory :>
               bytes(word_add stackpointer (word 672),8 * 6)) s`) THEN
  BIGNUM_LDIGITIZE_TAC "rx_" (vsubst [s,`s:x86state`]
    `read (memory :> bytes(word_add stackpointer (word 576),8 * 6)) s`) THEN
  BIGNUM_LDIGITIZE_TAC "ry_" (vsubst [s,`s:x86state`]
    `read (memory :> bytes(word_add stackpointer (word 624),8 * 6)) s`) THEN
  BIGNUM_LDIGITIZE_TAC "rz_" (vsubst [s,`s:x86state`]
    `read (memory :> bytes(word_add stackpointer (word 672),8 * 6)) s`) THEN
  X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC
   ((n+1)--(n+36)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* The rest of the proof after the test of the z coordinate of the point
   (state s23), in the two cases. If z = 0 (zcase = true) the code uses the
   generator G_384 in place of the point, from the first G table entry with
   z coordinate 1, and scalar 0. *)

let DMUL_MAIN_BRANCH_TAC zcase =
  let EXEC = P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC in
  let nq = if zcase then `0` else `n:num` in
  let jx,jy,jz =
    if zcase then `gx:num`,`gy:num`,`1`
    else `x:num`,`y:num`,`z:num` in
  let rd off = vsubst [mk_small_numeral off,`off:num`]
    `read (memory :> bytes(word_add stackpointer (word off),8 * 6)) s106` in
  let rtm =
    if zcase then `\Q:(int#int)option. Q = G_384`
    else `\Q:(int#int)option.
             Q IN group_carrier p384_group /\
             represents_plain_p384 Q (x,y,z)` in
  let rlemma,rhyp =
    if zcase then DMUL_PLAIN_R_ZERO,`represents2_plain_p384 G_384 (gx,gy)`
    else DMUL_PLAIN_R_NONZERO,`~(z = 0)` in
  (if zcase then
     SUBGOAL_THEN
      `word_or (word_or (word_or (word_or (word_or z_0 z_1) z_2) z_3) z_4)
               z_5:int64 = word 0`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
      [REWRITE_TAC[GSYM VAL_EQ_0; DMUL_OR6_EQ_0] THEN ASM_REWRITE_TAC[];
       ALL_TAC]
   else ALL_TAC) THEN
  X86_STEPS_TAC EXEC (24--100) THEN
  SUBGOAL_THEN
   (vsubst [nq,`k:num`]
     `read (memory :> bytes(word_add stackpointer (word 3504),8 * 7)) s100 = k`)
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_WORDLIST7_0] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  LOCAL_RECODE_TAC `5` nq 101 THEN
  X86_STEPS_TAC EXEC (102--105) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 3568),8 * 7)) s105 = m`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_WORDLIST7_0];
    ALL_TAC] THEN
  LOCAL_RECODE_TAC `7` `m:num` 106 THEN
  SUBGOAL_THEN
   (list_mk_conj [mk_eq(rd 1056,jx); mk_eq(rd 1104,jy); mk_eq(rd 1152,jz)])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_PLAIN_ONE];
    ALL_TAC] THEN
  DMUL_LOCAL_SIM_TAC (EXEC,DMUL_PTABLE_CORRECT')
   [jx; jy; jz; `pc:num`; `tables:num`; `stackpointer:int64`] 107 THEN
  ABBREV_TAC
   `atv =
    read (memory :> bytes(word_add stackpointer (word 2208),768)) s107` THEN
  X86_STEPS_TAC EXEC (108--129) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 576),144)) s129 = 0`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `144 = 8 * 18`] THEN
    CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th ->
      ASSUME_TAC(MATCH_MP rlemma (CONJ (ASSUME rhyp) th))) o
    check (fun th -> is_forall(concl th) && free_in `atv:num` (concl th))) THEN
  DMUL_LOCAL_SIM_TAC (EXEC,DMUL_MAINLOOP_CORRECT)
   [rtm; nq; `m:num`;
    `num_of_bytelist p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data`;
    `tables:num`; `pc:num`; `stackpointer:int64`] 130 THEN
  DMUL_OUTPUT_TAC 130 THEN
  (if zcase then
     MATCH_MP_TAC DMUL_PLAIN_FINAL_ZERO THEN CONJ_TAC THENL
      [REFL_TAC;
       FIRST_ASSUM(MATCH_ACCEPT_TAC o check (fun th ->
         is_forall(concl th) && free_in `rx:num` (concl th)))]
   else ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main correctness theorem.                                             *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_CORRECT = time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer.
     riprel32_within_bounds tables (pc + 0x1b) /\
     ALL (nonoverlapping (stackpointer,4432))
         [(word pc,0x4a21); (word tables,3072); (res,144); (scalar,48);
          (point,144); (bscalar,48)] /\
     nonoverlapping (res,144) (word pc,0x4a21)
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                 (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
               read RIP s = word(pc + 0x11) /\
               bytes_loaded s (word tables)
                 p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data /\
               read RSP s = word_add stackpointer (word 576) /\
               C_ARGUMENTS [res; scalar; point; bscalar] s /\
               bignum_from_memory (scalar,6) s = n /\
               bignum_triple_from_memory (point,6) s = xyz /\
               bignum_from_memory (bscalar,6) s = m)
          (\s. read RIP s = word(pc + 0xadb) /\
               !P. P IN group_carrier p384_group /\ represents_plain_p384 P xyz
                   ==> represents_plain_p384
                        (group_mul p384_group (group_pow p384_group P n)
                                              (group_pow p384_group G_384 m))
                        (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,4432)])`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `n:num`; `x:num`; `y:num`; `z:num`; `m:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; DMUL_BYTES_LOADED_DATA] THEN
  BIGNUM_TERMRANGE_TAC `6` `n:num` THEN BIGNUM_TERMRANGE_TAC `6` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 384 /\ m < 2 EXP 384` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `384 = 64 * 6`]; ALL_TAC] THEN
  REWRITE_TAC[bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** The G table facts and digitization of the inputs ***)

  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DMUL_GTABLE_TABOK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DMUL_GTABLE_ENTRY0) THEN
  ABBREV_TAC `gx = read (memory :> bytes(word tables,8 * 6)) s0` THEN
  ABBREV_TAC
   `gy = read (memory :> bytes(word_add (word tables) (word 48),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes(point,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes(word_add point (word 48),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_add point (word 96),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gx_" `read (memory :> bytes(word tables,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gy_"
   `read (memory :> bytes(word_add (word tables) (word 48),8 * 6)) s0` THEN

  (*** The setup up to the test of the z coordinate ***)

  X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--2) THEN
  UNDISCH_TAC
   `read RBX s2 =
    word (val (word (pc + 27):int64) +
          val (word_sx (iword (&tables - (&pc + &27)):int32):int64))` THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (3--23) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read ZF s23 <=> a`) o concl)) THEN
  REWRITE_TAC[DMUL_OR6_EQ_0; ASSUME
   `bignum_of_wordlist [z_0; z_1; z_2; z_3; z_4; z_5] = z`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = 0` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV(REWRITE_CONV[th])) o
      check (can (term_match [] `read ZF s23 <=> a`) o concl)) THEN
    ASSUME_TAC th) THENL
   [DMUL_MAIN_BRANCH_TAC true; DMUL_MAIN_BRANCH_TAC false]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the standard ABI version.                                  *)
(* ------------------------------------------------------------------------- *)

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_NOIBT_SUBROUTINE_CORRECT =
 time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x1b) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4480),4480))
        [(word pc,
          LENGTH (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables));
         (word tables,3072); (scalar,48); (point,144); (bscalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,
          LENGTH (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables));
         (word_sub stackpointer (word 4480),4488)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,6) s = n /\
              bignum_triple_from_memory (point,6) s = xyz /\
              bignum_from_memory (bscalar,6) s = m)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              !P. P IN group_carrier p384_group /\
                  represents_plain_p384 P xyz
                  ==> represents_plain_p384
                       (group_mul p384_group (group_pow p384_group P n)
                                             (group_pow p384_group G_384 m))
                       (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 4480),4480)])`,
  REWRITE_TAC[DMUL_BYTES_LOADED_DATA;
              fst P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC
   (REWRITE_RULE[DMUL_BYTES_LOADED_DATA;
                 fst P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC]
    P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 4480);;

(* Bridge equation relating the IBT mc to the trimmed mc, for ADD_IBT_RULE
   on these relocatable (pc- and table-parametrized) mcs. *)

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_MC_BRIDGE = prove
 (`!pc tables. p384_jscalarmuldouble_VARIABLE_TIME_alt_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
            (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_jscalarmuldouble_VARIABLE_TIME_alt_mc;
              p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &27:int = &pc + &31`]);;

let LENGTH_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_MC = prove
 (`!pc tables.
     LENGTH (p384_jscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) = 0x4a25`,
  REWRITE_TAC[P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_MC_BRIDGE; LENGTH_APPEND;
              LENGTH; fst P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC] THEN
  ARITH_TAC);;

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_SUBROUTINE_CORRECT = time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x1f) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4480),4480))
        [(word pc,
          LENGTH (p384_jscalarmuldouble_VARIABLE_TIME_alt_mc pc tables));
         (word tables,3072); (scalar,48); (point,144); (bscalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,
          LENGTH (p384_jscalarmuldouble_VARIABLE_TIME_alt_mc pc tables));
         (word_sub stackpointer (word 4480),4488)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,6) s = n /\
              bignum_triple_from_memory (point,6) s = xyz /\
              bignum_from_memory (bscalar,6) s = m)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              !P. P IN group_carrier p384_group /\
                  represents_plain_p384 P xyz
                  ==> represents_plain_p384
                       (group_mul p384_group (group_pow p384_group P n)
                                             (group_pow p384_group G_384 m))
                       (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 4480),4480)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_MC_BRIDGE)
    (REWRITE_RULE[fst P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC]
      P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_NOIBT_SUBROUTINE_CORRECT)));;

(* ------------------------------------------------------------------------- *)
(* Correctness of the Windows ABI version.                                   *)
(* ------------------------------------------------------------------------- *)

(* The Windows entry prepends an ABI dispatcher to the standard ABI body: it
   saves rdi and rsi, moves the arguments and calls the standard code. *)

let p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc,_ =
  define_assert_relocs_from_elf
    "p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc"
    "x86/p384/p384_jscalarmuldouble_VARIABLE_TIME_alt.obj"
    (fun b ADDR -> p384_jscalarmuldouble_VARIABLE_TIME_alt_body
       [0xf3; 0x0f; 0x1e; 0xfa;  (* ENDBR64 *)
        0x57;                    (* PUSH (% rdi) *)
        0x56;                    (* PUSH (% rsi) *)
        0x48; 0x89; 0xcf;        (* MOV (% rdi) (% rcx) *)
        0x48; 0x89; 0xd6;        (* MOV (% rsi) (% rdx) *)
        0x4c; 0x89; 0xc2;        (* MOV (% rdx) (% r8) *)
        0x4c; 0x89; 0xc9;        (* MOV (% rcx) (% r9) *)
        0xe8; 0x03; 0x00; 0x00; 0x00;
                                 (* CALL (Imm32 (word 3)) *)
        0x5e;                    (* POP (% rsi) *)
        0x5f;                    (* POP (% rdi) *)
        0xc3]                    (* RET *)
       b ADDR);;

let p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc =
  define_trimmed "p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc"
    p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc;;

let WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC =
  X86_MK_EXEC_RULE p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc;;

(* The standard ABI subroutine with the SIMD part of its frame made precise,
   as needed for the Windows wrapper. *)

let DMUL_STD_CALL_CORRECT =
  X86_SIMD_SHARPEN_RULE
   P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_NOIBT_SUBROUTINE_CORRECT
   (REWRITE_TAC[DMUL_BYTES_LOADED_DATA;
                fst P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC] THEN
    X86_ADD_RETURN_STACK_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC
     (REWRITE_RULE[DMUL_BYTES_LOADED_DATA;
                   fst P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC]
      P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_CORRECT)
     `[RBX; RBP; R12; R13; R14; R15]` 4480);;

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT =
 time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x31) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4504),4504))
        [(word pc,
          LENGTH
           (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc pc tables));
         (word tables,3072); (scalar,48); (point,144); (bscalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,
          LENGTH
           (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc pc tables));
         (word_sub stackpointer (word 4504),4512)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc
                   pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,6) s = n /\
              bignum_triple_from_memory (point,6) s = xyz /\
              bignum_from_memory (bscalar,6) s = m)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              !P. P IN group_carrier p384_group /\
                  represents_plain_p384 P xyz
                  ==> represents_plain_p384
                       (group_mul p384_group (group_pow p384_group P n)
                                             (group_pow p384_group G_384 m))
                       (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 4504),4504)])`,
  let subth =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
     (REWRITE_RULE[bignum_triple_from_memory; DMUL_BYTES_LOADED_DATA]
        DMUL_STD_CALL_CORRECT) in
  REWRITE_TAC[DMUL_BYTES_LOADED_DATA;
              fst WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC] THEN
  REPLICATE_TAC 9 GEN_TAC THEN WORD_FORALL_OFFSET_TAC 4504 THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  REWRITE_TAC[bignum_triple_from_memory; WORD_RULE
    `word(8 * 6) = word 48 /\ word(16 * 6) = word 96`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  UNDISCH_THEN `read RSP s0 = word_add stackpointer (word 4504)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  RULE_ASSUM_TAC
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  X86_STEPS_TAC WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--7) THEN
  X86_SUBROUTINE_SIM_TAC
   (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc,
    WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x16,p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc,subth)
   [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`;
    `read(memory :> bytes(read RSI s,8 * 6)) s`;
    `read(memory :> bytes(read RDX s,8 * 6)) s,
     read(memory :> bytes(word_add (read RDX s) (word 48),8 * 6)) s,
     read(memory :> bytes(word_add (read RDX s) (word 96),8 * 6)) s`;
    `read(memory :> bytes(read RCX s,8 * 6)) s`;
    `tables:num`; `pc + 0x16`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 8 THEN
  X86_STEPS_TAC WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (9--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_WINDOWS_MC_BRIDGE = prove
 (`!pc tables.
     p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc pc tables =
     APPEND [word 0xf3:byte; word 0x0f; word 0x1e; word 0xfa]
      (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc (pc + 4) tables)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc;
              p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc; APPEND] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&pc + &4) + &49:int = &pc + &53`]);;

let LENGTH_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_WINDOWS_MC = prove
 (`!pc tables.
     LENGTH (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc pc tables) =
     0x4a3b`,
  REWRITE_TAC[P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_WINDOWS_MC_BRIDGE;
              LENGTH_APPEND; LENGTH;
              fst WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC] THEN
  ARITH_TAC);;

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_WINDOWS_SUBROUTINE_CORRECT =
 time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x35) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4504),4504))
        [(word pc,
          LENGTH
           (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc pc tables));
         (word tables,3072); (scalar,48); (point,144); (bscalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,
          LENGTH
           (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc pc tables));
         (word_sub stackpointer (word 4504),4512)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc
                   pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,6) s = n /\
              bignum_triple_from_memory (point,6) s = xyz /\
              bignum_from_memory (bscalar,6) s = m)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              !P. P IN group_carrier p384_group /\
                  represents_plain_p384 P xyz
                  ==> represents_plain_p384
                       (group_mul p384_group (group_pow p384_group P n)
                                             (group_pow p384_group G_384 m))
                       (bignum_triple_from_memory(res,6) s))
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 4504),4504)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC]
      P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_NOIBT_WINDOWS_SUBROUTINE_CORRECT)));;

(* ========================================================================= *)
(* Memory safety. The function is not constant-time, so as for the           *)
(* VARIABLE_TIME rejection sampling functions only memory safety is proved,  *)
(* with postconditions exists e2. read events s = APPEND e2 e /\             *)
(* memaccess_inbounds e2 R W, and the callee theorems are used in that form. *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The field operations and the local point operations.                      *)
(* ------------------------------------------------------------------------- *)

let DMUL_INV_MS = DMUL_MEMSAFE_OF_SAFE
  (X86_SIMD_SHARPEN_RULE BIGNUM_INV_P384_NOIBT_SUBROUTINE_SAFE
    (X86_PROMOTE_RETURN_STACK_TAC bignum_inv_p384_tmc BIGNUM_INV_P384_SAFE
       `[RBX; RBP; R12; R13; R14; R15]` 384 THEN
     DISCHARGE_SAFETY_PROPERTY_TAC));;

let DMUL_MUL_MS = DMUL_MEMSAFE_OF_SAFE
  (X86_SIMD_SHARPEN_RULE BIGNUM_MUL_P384_ALT_NOIBT_SUBROUTINE_SAFE
    (X86_PROMOTE_RETURN_STACK_TAC bignum_mul_p384_alt_tmc
       BIGNUM_MUL_P384_ALT_SAFE `[RBX; RBP; R12; R13; R14; R15]` 96 THEN
     DISCHARGE_SAFETY_PROPERTY_TAC));;

let DMUL_SQR_MS = DMUL_MEMSAFE_OF_SAFE
  (X86_SIMD_SHARPEN_RULE BIGNUM_SQR_P384_ALT_NOIBT_SUBROUTINE_SAFE
    (X86_PROMOTE_RETURN_STACK_TAC bignum_sqr_p384_alt_tmc
       BIGNUM_SQR_P384_ALT_SAFE `[RBX; RBP; R12; R13; R14; R15]` 96 THEN
     DISCHARGE_SAFETY_PROPERTY_TAC));;

let DMCJA_MS_CALLS =
  [0x3448,bignum_mul_p384_alt_tmc,
   [`read RDI s`; `read RSI s`; `read RDX s`],DMUL_MUL_MS;
   0x3851,bignum_sqr_p384_alt_tmc,
   [`read RDI s`; `read RSI s`],DMUL_SQR_MS];;

let DMUL_LOCAL_JADD_MEMSAFE = time prove
 (`!e p3 p1 p2 pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 560),560))
        [word pc,LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc;
         p1,144; p2,144] /\
        ALL (nonoverlapping (p3,144))
        [word pc,LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc;
         word_sub stackpointer (word 560),568]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [p3; p1; p2] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      memaccess_inbounds e2
                      [p1,144; p2,144; p3,144;
                       word_sub stackpointer (word 560),568]
                      [p3,144; word_sub stackpointer (word 560),560]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE [RIP] ,,
             MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
             MAYCHANGE
             [memory :> bytes (p3,144);
              memory :> bytes (word_sub stackpointer (word 560),560)])`,
  DMC_MS_ROUTINE_TAC dmcja_r DMCJA_MS_CALLS 560);;

let DMUL_LOCAL_JDOUBLE_MEMSAFE = time prove
 (`!e p3 p1 pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 560),560))
        [word pc,LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc;
         p1,144] /\
        ALL (nonoverlapping (p3,144))
        [word pc,LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc;
         word_sub stackpointer (word 560),568]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc /\
                 read RIP s = word(pc + 0xa01) /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [p3; p1] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      memaccess_inbounds e2
                      [p1,144; p3,144; word_sub stackpointer (word 560),568]
                      [p3,144; word_sub stackpointer (word 560),560]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE [RIP] ,,
             MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
             MAYCHANGE
             [memory :> bytes (p3,144);
              memory :> bytes (word_sub stackpointer (word 560),560)])`,
  DMC_MS_ROUTINE_TAC dmcja_r DMCJA_MS_CALLS 560);;

let DMUL_LOCAL_JMIXADD_MEMSAFE = time prove
 (`!e p3 p1 p2 pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 512),512))
        [word pc,LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc;
         p1,144; p2,96] /\
        ALL (nonoverlapping (p3,144))
        [word pc,LENGTH p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc;
         word_sub stackpointer (word 512),520]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc)
                   p384_jscalarmuldouble_VARIABLE_TIME_alt_routines_mc /\
                 read RIP s = word(pc + 0x1266) /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [p3; p1; p2] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      memaccess_inbounds e2
                      [p1,144; p2,96; p3,144;
                       word_sub stackpointer (word 512),520]
                      [p3,144; word_sub stackpointer (word 512),512]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE [RIP] ,,
             MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
             MAYCHANGE
             [memory :> bytes (p3,144);
              memory :> bytes (word_sub stackpointer (word 512),512)])`,
  DMC_MS_ROUTINE_TAC dmcja_r DMCJA_MS_CALLS 512);;

(* ------------------------------------------------------------------------- *)
(* Simulation of the local subroutines, instantiating the initial trace of   *)
(* the subroutine theorem with the current one.                              *)
(* ------------------------------------------------------------------------- *)

let LOCAL_JADD_MS_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0xe5c,dmcja_r.dmc_mc,DMUL_LOCAL_JADD_MEMSAFE)
  [`read events s`; `read RDI s`; `read RSI s`; `read RDX s`;
   `pc + 0xe5c`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_JDOUBLE_MS_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0xe5c,dmcja_r.dmc_mc,DMUL_LOCAL_JDOUBLE_MEMSAFE)
  [`read events s`; `read RDI s`; `read RSI s`;
   `pc + 0xe5c`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_JMIXADD_MS_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0xe5c,dmcja_r.dmc_mc,DMUL_LOCAL_JMIXADD_MEMSAFE)
  [`read events s`; `read RDI s`; `read RSI s`; `read RDX s`;
   `pc + 0xe5c`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_INV_MS_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x28f0,bignum_inv_p384_tmc,DMUL_INV_MS)
  [`read events s`; `read RDI s`; `read RSI s`;
   `pc + 0x28f0`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let LOCAL_MUL_MS_TAC =
  X86_SUBROUTINE_SIM_TAC
   (dm_tmc',P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x42a4,bignum_mul_p384_alt_tmc,DMUL_MUL_MS)
  [`read events s`; `read RDI s`; `read RSI s`; `read RDX s`;
   `pc + 0x42a4`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* The local subroutine theorems stated directly here are instantiated
   with `read events s`, whose addresses must first be normalized in the
   same way as those of the instantiated precondition. *)

let DMUL_NORMALIZE_EVENTS_TAC n =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = vsubst [s,`s:x86state`] `read events s = e` in
  FIRST_X_ASSUM(ASSUME_TAC o
    CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) o
    check (can (term_match [] pat) o concl));;

let DMUL_LOCAL_MS_SIM_TAC (execth,subth) ilist0 n =
  DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN
  DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 n;;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the local checked mixed addition subroutine. The table   *)
(* index is |d| >> 1 without any masking, so this uses the oddness and bound *)
(* of the digit d.                                                           *)
(* ------------------------------------------------------------------------- *)

let DMUL_LOCAL_ADDCHK_MEMSAFE = prove
 (`!tab d idx pc tables stackpointer returnaddress e.
        idx < 32 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,1056) (word pc,0x4a21) /\
        nonoverlapping (stackpointer,1056) (word_add tab (word(96 * idx)),96)
        ==> ensures x86
             (\s. bytes_loaded s (word pc)
                    (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
                  read RIP s = word(pc + 0xb5f) /\
                  read RSP s = word_add stackpointer (word 568) /\
                  read (memory :>
                        bytes64(word_add stackpointer (word 568))) s =
                  returnaddress /\
                  read RDI s = tab /\ read RSI s = iword d /\
                  read events s = e)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 576) /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2
                      [word_add tab (word(96 * idx)),96; stackpointer,1056]
                      [stackpointer,1056])
             (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9;
                         R10; R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(stackpointer,1056)])`,
  DMC_ADDCHK_MEMSAFE_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC 568
   (LOCAL_JMIXADD_MS_TAC,LOCAL_MUL_MS_TAC,LOCAL_JDOUBLE_MS_TAC));;

let LOCAL_ADDCHK_MS_TAC dtm idxtm =
  DMUL_LOCAL_MS_SIM_TAC
   (P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,DMUL_LOCAL_ADDCHK_MEMSAFE)
   [`read RDI s`; dtm; idxtm; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read (memory :> bytes64(read RSP s)) s`; `read events s`];;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the table construction segment.                          *)
(* ------------------------------------------------------------------------- *)

let DMUL_PTABLE_MS_SIM_TAC =
  let EXEC = P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC in
  X86_STEPS_TAC EXEC (1--3) THEN LOCAL_JDOUBLE_MS_TAC 4 THEN
  EVERY (map (fun k ->
    X86_STEPS_TAC EXEC ((5*k)--(5*k+3)) THEN LOCAL_JADD_MS_TAC (5*k+4))
   (1--7)) THEN
  EVERY (map (fun j ->
    X86_STEPS_TAC EXEC ((40+5*j)--(43+5*j)) THEN LOCAL_MUL_MS_TAC (44+5*j))
   (0--6)) THEN
  X86_STEPS_TAC EXEC (75--77) THEN LOCAL_INV_MS_TAC 78 THEN
  EVERY (map (fun i ->
    X86_STEPS_TAC EXEC ((79+5*i)--(82+5*i)) THEN LOCAL_MUL_MS_TAC (83+5*i))
   (0--45));;

let DMUL_PTABLE_MEMSAFE = time prove
 (`!pc tables stackpointer e.
     nonoverlapping (stackpointer,4432) (word pc,0x4a21)
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                 (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
               read RIP s = word(pc + 0x25c) /\
               read RSP s = word_add stackpointer (word 576) /\
               read events s = e)
          (\s. read RIP s = word(pc + 0x952) /\
               read RSP s = word_add stackpointer (word 576) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [stackpointer,3504] [stackpointer,3504])
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,3504)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  DMUL_PTABLE_MS_SIM_TAC THEN DMUL_MS_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the main loop. The digit bytes are known from the        *)
(* recoding, which bounds the table indices.                                 *)
(* ------------------------------------------------------------------------- *)

let DMUL_MS_GPART_TAC n =
  let EXEC = P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC in
  DMUL_DIGIT_LOAD_TAC `4032` `7` `m:num` n THEN
  ASM_CASES_TAC `wnaf_digit 7 m i = &0` THENL
   [RIP_REWRITE_TAC (n+3) [ASSUME `wnaf_digit 7 m i = &0`] THEN
    X86_STEPS_TAC EXEC [n+4] THEN DMUL_MS_LOOP_FINAL_TAC;
    RIP_REWRITE_TAC (n+3) [ASSUME `~(wnaf_digit 7 m i = &0)`] THEN
    MP_TAC(SPECL [`7`; `m:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `idx2:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    DMUL_DIGIT_SX_TAC `7` `m:num` (n+3) THEN
    X86_STEPS_TAC EXEC [n+6;n+7] THEN
    LOCAL_ADDCHK_MS_TAC `wnaf_digit 7 m i` `idx2:num` (n+8) THEN
    X86_STEPS_TAC EXEC [n+9] THEN DMUL_MS_LOOP_FINAL_TAC];;

let DMUL_MS_QPART_TAC =
  RIP_REWRITE_TAC 7 [ASSUME `~(wnaf_digit 5 nq i = &0)`] THEN
  MP_TAC(SPECL [`5`; `nq:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx1:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `idx1 < 32` ASSUME_TAC THENL
   [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
  DMUL_DIGIT_SX_TAC `5` `nq:num` 7 THEN
  X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (10--11) THEN
  LOCAL_ADDCHK_MS_TAC `wnaf_digit 5 nq i` `idx1:num` 12;;

let dmul_ms_loopinv = `\i s.
  (read RSP s = word_add stackpointer (word 576) /\
   read RBX s = word tables /\
   read RBP s = word_sub (word i) (word 1) /\
   read R13 s = word_add stackpointer (word 3632) /\
   read R14 s = word_add stackpointer (word 4032) /\
   read (memory :> bytes(word_add stackpointer (word 3632),385)) s =
     wnaf_bytes 5 nq 385 /\
   read (memory :> bytes(word_add stackpointer (word 4032),385)) s =
     wnaf_bytes 7 m 385 /\
   (exists ea. read events s = APPEND ea e /\
               memaccess_inbounds ea [word tables,3072; stackpointer,4432]
                                     [stackpointer,4432])) /\
  (read CF s <=> i = 0)`;;

let DMUL_MAINLOOP_MEMSAFE = time prove
 (`!nq m pc tables stackpointer e.
     nonoverlapping (stackpointer,4432) (word pc,0x4a21) /\
     nonoverlapping (stackpointer,4432) (word tables,3072)
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                 (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
               read RIP s = word(pc + 0x9c8) /\
               read RSP s = word_add stackpointer (word 576) /\
               read RBX s = word tables /\
               read RBP s = word 384 /\
               read R13 s = word_add stackpointer (word 3632) /\
               read R14 s = word_add stackpointer (word 4032) /\
               read (memory :> bytes(word_add stackpointer (word 3632),385)) s =
                 wnaf_bytes 5 nq 385 /\
               read (memory :> bytes(word_add stackpointer (word 4032),385)) s =
                 wnaf_bytes 7 m 385 /\
               read events s = e)
          (\s. read RIP s = word(pc + 0xa1d) /\
               read RSP s = word_add stackpointer (word 576) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [word tables,3072; stackpointer,4432]
                                       [stackpointer,4432])
          (MAYCHANGE [RSP] ,, MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBP] ,,
           MAYCHANGE [memory :> bytes(stackpointer,4432)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_WHILE_PDOWN_TAC `385` `pc + 0x9c8` `pc + 0xa1b` dmul_ms_loopinv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN DMUL_MEMSAFE_CONJ_TAC THEN CONV_TAC WORD_REDUCE_CONV;

    (*** Loop body: double, then the P digit, then the G digit ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--3) THEN
    LOCAL_JDOUBLE_MS_TAC 4 THEN
    DMUL_DIGIT_LOAD_TAC `3632` `5` `nq:num` 4 THEN
    ASM_CASES_TAC `wnaf_digit 5 nq i = &0` THENL
     [RIP_REWRITE_TAC 7 [ASSUME `wnaf_digit 5 nq i = &0`] THEN
      DMUL_MS_GPART_TAC 7;
      DMUL_MS_QPART_TAC THEN DMUL_MS_GPART_TAC 12];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit ***)

    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main memory safety theorem.                                           *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECODE_MS_TAC wtm ktm =
  let th = REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] DMUL_LOCAL_RECODE_MEMSAFE in
  DMUL_LOCAL_MS_SIM_TAC (P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,th)
   [`read RDI s`; `read RSI s`; wtm; ktm; `pc:num`; `tables:num`;
    `read RSP s`; `read (memory :> bytes64(read RSP s)) s`;
    `read events s`];;

let DMUL_MS_MAIN_BRANCH_TAC zcase =
  let EXEC = P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC in
  let nq = if zcase then `0` else `n:num` in
  (if zcase then
     SUBGOAL_THEN
      `word_or (word_or (word_or (word_or (word_or z_0 z_1) z_2) z_3) z_4)
               z_5:int64 = word 0`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
      [REWRITE_TAC[GSYM VAL_EQ_0; DMUL_OR6_EQ_0] THEN ASM_REWRITE_TAC[];
       ALL_TAC]
   else ALL_TAC) THEN
  X86_STEPS_TAC EXEC (24--100) THEN
  SUBGOAL_THEN
   (vsubst [nq,`k:num`]
     `read (memory :> bytes(word_add stackpointer (word 3504),8 * 7)) s100 = k`)
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_WORDLIST7_0] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  LOCAL_RECODE_MS_TAC `5` nq 101 THEN
  X86_STEPS_TAC EXEC (102--105) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 3568),8 * 7)) s105 = m`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_WORDLIST7_0];
    ALL_TAC] THEN
  LOCAL_RECODE_MS_TAC `7` `m:num` 106 THEN
  DMUL_LOCAL_MS_SIM_TAC (EXEC,DMUL_PTABLE_MEMSAFE)
   [`pc:num`; `tables:num`; `stackpointer:int64`; `read events s`] 107 THEN
  X86_STEPS_TAC EXEC (108--129) THEN
  DMUL_LOCAL_MS_SIM_TAC (EXEC,DMUL_MAINLOOP_MEMSAFE)
   [nq; `m:num`; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read events s`] 130 THEN
  X86_STEPS_TAC EXEC (131--166) THEN
  DMUL_MS_FINAL_TAC;;

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_MEMSAFE = time prove
 (`!e res scalar point bscalar tables pc stackpointer.
     riprel32_within_bounds tables (pc + 0x1b) /\
     ALL (nonoverlapping (stackpointer,4432))
         [(word pc,0x4a21); (word tables,3072); (res,144); (scalar,48);
          (point,144); (bscalar,48)] /\
     nonoverlapping (res,144) (word pc,0x4a21)
     ==> ensures x86
          (\s. bytes_loaded s (word pc)
                 (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
               read RIP s = word(pc + 0x11) /\
               bytes_loaded s (word tables)
                 p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data /\
               read RSP s = word_add stackpointer (word 576) /\
               C_ARGUMENTS [res; scalar; point; bscalar] s /\
               read events s = e)
          (\s. read RIP s = word(pc + 0xadb) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [scalar,48; point,144; bscalar,48; res,144;
                    stackpointer,4432; word tables,3072]
                   [res,144; stackpointer,4432])
          (MAYCHANGE [RIP] ,,
           MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
           MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,4432)])`,
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; DMUL_BYTES_LOADED_DATA] THEN
  GHOST_INTRO_TAC `n:num` `bignum_from_memory (scalar,6)` THEN
  GHOST_INTRO_TAC `m:num` `bignum_from_memory (bscalar,6)` THEN
  GHOST_INTRO_TAC `z:num` `bignum_from_memory (word_add point (word 96),6)` THEN
  BIGNUM_TERMRANGE_TAC `6` `n:num` THEN BIGNUM_TERMRANGE_TAC `6` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 384 /\ m < 2 EXP 384` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `384 = 64 * 6`]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_add point (word 96),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 6)) s0` THEN
  X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--2) THEN
  UNDISCH_TAC
   `read RBX s2 =
    word (val (word (pc + 27):int64) +
          val (word_sx (iword (&tables - (&pc + &27)):int32):int64))` THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (3--23) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read ZF s23 <=> a`) o concl)) THEN
  REWRITE_TAC[DMUL_OR6_EQ_0; ASSUME
   `bignum_of_wordlist [z_0; z_1; z_2; z_3; z_4; z_5] = z`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = 0` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV(REWRITE_CONV[th])) o
      check (can (term_match [] `read ZF s23 <=> a`) o concl)) THEN
    ASSUME_TAC th) THENL
   [DMUL_MS_MAIN_BRANCH_TAC true; DMUL_MS_MAIN_BRANCH_TAC false]);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the standard ABI version. X86_ADD_RETURN_STACK_TAC       *)
(* treats a theorem without f_events like a functional correctness theorem,  *)
(* identifying the initial traces of the core and the wrapper, which fails   *)
(* because of the stores of the register saves. So we instantiate the core   *)
(* theorem with the trace after the saves by hand.                           *)
(* ------------------------------------------------------------------------- *)

let DMUL_SPEC_EVENTS_TAC n th0 rest =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = vsubst [s,`s:x86state`] `read events s = e:(uarch_event)list` in
  FIRST_ASSUM(fun th ->
    if can (term_match [s] pat) (concl th)
    then MP_TAC(SPECL (rand(concl th)::rest) th0)
    else NO_TAC);;

let DMUL_NOIBT_SAFE_TAC =
  REWRITE_TAC[DMUL_BYTES_LOADED_DATA;
              fst P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4480 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; PAIRWISE; ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--7) THEN
  DMUL_SPEC_EVENTS_TAC 7
   (REWRITE_RULE[DMUL_BYTES_LOADED_DATA;
                 fst P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC]
      P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_MEMSAFE)
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `tables:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  ASM_REWRITE_TAC[] THEN
  TRY(ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY DISJ2_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC]) THEN
  X86_BIGSTEP_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC "s8" THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  X86_STEPS_TAC P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (9--16) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DMUL_DISCHARGE_MEMSAFE_TAC;;

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_NOIBT_SUBROUTINE_SAFE = time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x1b) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4480),4480))
        [(word pc,
          LENGTH (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables));
         (word tables,3072); (scalar,48); (point,144); (bscalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,
          LENGTH (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables));
         (word_sub stackpointer (word 4480),4488)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,48; point,144; bscalar,48; res,144;
                   word_sub stackpointer (word 4480),4488; word tables,3072]
                  [res,144; word_sub stackpointer (word 4480),4480])
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 4480),4480)])`,
  DMUL_NOIBT_SAFE_TAC);;

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_SUBROUTINE_SAFE = time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x1f) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4480),4480))
        [(word pc,
          LENGTH (p384_jscalarmuldouble_VARIABLE_TIME_alt_mc pc tables));
         (word tables,3072); (scalar,48); (point,144); (bscalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,
          LENGTH (p384_jscalarmuldouble_VARIABLE_TIME_alt_mc pc tables));
         (word_sub stackpointer (word 4480),4488)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,48; point,144; bscalar,48; res,144;
                   word_sub stackpointer (word 4480),4488; word tables,3072]
                  [res,144; word_sub stackpointer (word 4480),4480])
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 4480),4480)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_MC_BRIDGE)
    (REWRITE_RULE[fst P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC]
      P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_NOIBT_SUBROUTINE_SAFE)));;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the Windows ABI version.                                 *)
(* ------------------------------------------------------------------------- *)

let DMUL_STD_CALL_SAFE =
  X86_SIMD_SHARPEN_RULE
   P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_NOIBT_SUBROUTINE_SAFE
   DMUL_NOIBT_SAFE_TAC;;

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE =
 time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x31) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4504),4504))
        [(word pc,
          LENGTH
           (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc pc tables));
         (word tables,3072); (scalar,48); (point,144); (bscalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,
          LENGTH
           (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc pc tables));
         (word_sub stackpointer (word 4504),4512)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc
                   pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,48; point,144; bscalar,48; res,144;
                   word_sub stackpointer (word 4504),4512; word tables,3072]
                  [res,144; word_sub stackpointer (word 4504),4504])
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 4504),4504)])`,
  let subth = REWRITE_RULE[DMUL_BYTES_LOADED_DATA] DMUL_STD_CALL_SAFE in
  REWRITE_TAC[DMUL_BYTES_LOADED_DATA;
              fst WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC] THEN
  REPLICATE_TAC 7 GEN_TAC THEN WORD_FORALL_OFFSET_TAC 4504 THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  UNDISCH_THEN `read RSP s0 = word_add stackpointer (word 4504)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  RULE_ASSUM_TAC
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  X86_STEPS_TAC WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--7) THEN
  X86_SUBROUTINE_SIM_TAC
   (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_tmc,
    WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x16,p384_jscalarmuldouble_VARIABLE_TIME_alt_tmc,subth)
   [`read events s`; `read RDI s`; `read RSI s`; `read RDX s`;
    `read RCX s`; `tables:num`; `pc + 0x16`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 8 THEN
  X86_STEPS_TAC WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (9--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DMUL_DISCHARGE_MEMSAFE_TAC);;

let P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_WINDOWS_SUBROUTINE_SAFE =
 time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
    riprel32_within_bounds tables (pc + 0x35) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4504),4504))
        [(word pc,
          LENGTH
           (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc pc tables));
         (word tables,3072); (scalar,48); (point,144); (bscalar,48)] /\
    ALL (nonoverlapping (res,144))
        [(word pc,
          LENGTH
           (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc pc tables));
         (word_sub stackpointer (word 4504),4512)]
    ==> ensures x86
         (\s. bytes_loaded s (word pc)
                (p384_jscalarmuldouble_VARIABLE_TIME_alt_windows_mc
                   pc tables) /\
              read RIP s = word pc /\
              bytes_loaded s (word tables)
                p384_jscalarmuldouble_VARIABLE_TIME_alt_table_data /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              WINDOWS_C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,48; point,144; bscalar,48; res,144;
                   word_sub stackpointer (word 4504),4512; word tables,3072]
                  [res,144; word_sub stackpointer (word 4504),4504])
         (MAYCHANGE [RSP] ,,
          WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(res,144);
                     memory :> bytes(word_sub stackpointer (word 4504),4504)])`,
  REWRITE_TAC[LENGTH_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_WINDOWS_MC] THEN
  MATCH_ACCEPT_TAC(ADD_IBT_RULE
    ~bridge:(Some P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_WINDOWS_MC_BRIDGE)
    (REWRITE_RULE[fst WINDOWS_P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC]
      P384_JSCALARMULDOUBLE_VARIABLE_TIME_ALT_NOIBT_WINDOWS_SUBROUTINE_SAFE)));;
