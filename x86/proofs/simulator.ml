(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ------------------------------------------------------------------------- *)
(* Encoding the registers and flags as an 80-element list of numbers.        *)
(* ------------------------------------------------------------------------- *)

(*** Runtime configuration is documented centrally in common/cosim.ml.
 *** This campaign runs until a failure or its configured limit.
 ***)

needs "common/cosim.ml";;
needs "common/sematest.ml";;
needs "x86/proofs/base.ml";;

(*** Two layouts of the register file, chosen by the executor (see below):
 *** with AVX-512 it passes the whole ZMM registers and the opmask registers
 *** (regfile_zmm, 312 words, simulated in the ZMM view, OPERAND_CLAUSES_ZMM)
 *** and otherwise just the YMM registers (regfile, 112 words, in the
 *** default YMM view).
 ***)

let x86_cosim_zmm = ref false;;

let regfile = new_definition
 `regfile s =
   [val(read RAX s); val(read RCX s); val(read RDX s); val(read RBX s);
    bitval(read CF s) +  4 * bitval(read PF s) + 16 * bitval(read AF s) +
    64 * bitval(read ZF s) + 128 * bitval(read SF s) +
    1024 * bitval(read DF s) + 2048 * bitval(read OF s);
    val(read RBP s); val(read RSI s); val(read RDI s); val(read R8 s);
    val(read R9 s); val(read R10 s); val(read R11 s); val(read R12 s);
    val(read R13 s); val(read R14 s); val(read R15 s);
    val(word_subword (read YMM0 s) (0,64):int64);
    val(word_subword (read YMM0 s) (64,64):int64);
    val(word_subword (read YMM0 s) (128,64):int64);
    val(word_subword (read YMM0 s) (192,64):int64);
    val(word_subword (read YMM1 s) (0,64):int64);
    val(word_subword (read YMM1 s) (64,64):int64);
    val(word_subword (read YMM1 s) (128,64):int64);
    val(word_subword (read YMM1 s) (192,64):int64);
    val(word_subword (read YMM2 s) (0,64):int64);
    val(word_subword (read YMM2 s) (64,64):int64);
    val(word_subword (read YMM2 s) (128,64):int64);
    val(word_subword (read YMM2 s) (192,64):int64);
    val(word_subword (read YMM3 s) (0,64):int64);
    val(word_subword (read YMM3 s) (64,64):int64);
    val(word_subword (read YMM3 s) (128,64):int64);
    val(word_subword (read YMM3 s) (192,64):int64);
    val(word_subword (read YMM4 s) (0,64):int64);
    val(word_subword (read YMM4 s) (64,64):int64);
    val(word_subword (read YMM4 s) (128,64):int64);
    val(word_subword (read YMM4 s) (192,64):int64);
    val(word_subword (read YMM5 s) (0,64):int64);
    val(word_subword (read YMM5 s) (64,64):int64);
    val(word_subword (read YMM5 s) (128,64):int64);
    val(word_subword (read YMM5 s) (192,64):int64);
    val(word_subword (read YMM6 s) (0,64):int64);
    val(word_subword (read YMM6 s) (64,64):int64);
    val(word_subword (read YMM6 s) (128,64):int64);
    val(word_subword (read YMM6 s) (192,64):int64);
    val(word_subword (read YMM7 s) (0,64):int64);
    val(word_subword (read YMM7 s) (64,64):int64);
    val(word_subword (read YMM7 s) (128,64):int64);
    val(word_subword (read YMM7 s) (192,64):int64);
    val(word_subword (read YMM8 s) (0,64):int64);
    val(word_subword (read YMM8 s) (64,64):int64);
    val(word_subword (read YMM8 s) (128,64):int64);
    val(word_subword (read YMM8 s) (192,64):int64);
    val(word_subword (read YMM9 s) (0,64):int64);
    val(word_subword (read YMM9 s) (64,64):int64);
    val(word_subword (read YMM9 s) (128,64):int64);
    val(word_subword (read YMM9 s) (192,64):int64);
    val(word_subword (read YMM10 s) (0,64):int64);
    val(word_subword (read YMM10 s) (64,64):int64);
    val(word_subword (read YMM10 s) (128,64):int64);
    val(word_subword (read YMM10 s) (192,64):int64);
    val(word_subword (read YMM11 s) (0,64):int64);
    val(word_subword (read YMM11 s) (64,64):int64);
    val(word_subword (read YMM11 s) (128,64):int64);
    val(word_subword (read YMM11 s) (192,64):int64);
    val(word_subword (read YMM12 s) (0,64):int64);
    val(word_subword (read YMM12 s) (64,64):int64);
    val(word_subword (read YMM12 s) (128,64):int64);
    val(word_subword (read YMM12 s) (192,64):int64);
    val(word_subword (read YMM13 s) (0,64):int64);
    val(word_subword (read YMM13 s) (64,64):int64);
    val(word_subword (read YMM13 s) (128,64):int64);
    val(word_subword (read YMM13 s) (192,64):int64);
    val(word_subword (read YMM14 s) (0,64):int64);
    val(word_subword (read YMM14 s) (64,64):int64);
    val(word_subword (read YMM14 s) (128,64):int64);
    val(word_subword (read YMM14 s) (192,64):int64);
    val(word_subword (read YMM15 s) (0,64):int64);
    val(word_subword (read YMM15 s) (64,64):int64);
    val(word_subword (read YMM15 s) (128,64):int64);
    val(word_subword (read YMM15 s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(read RSP s)) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(read RSP s)) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(read RSP s)) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(read RSP s)) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 32))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 32))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 32))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 32))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 64))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 64))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 64))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 64))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 96))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 96))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 96))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 96))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 128))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 128))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 128))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 128))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 160))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 160))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 160))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 160))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 192))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 192))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 192))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 192))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 224))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 224))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 224))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 224))) s) (192,64):int64)
    ]`;;

let regfile_zmm = new_definition
 `regfile_zmm s =
   [val(read RAX s); val(read RCX s); val(read RDX s); val(read RBX s);
    bitval(read CF s) +  4 * bitval(read PF s) + 16 * bitval(read AF s) +
    64 * bitval(read ZF s) + 128 * bitval(read SF s) +
    1024 * bitval(read DF s) + 2048 * bitval(read OF s);
    val(read RBP s); val(read RSI s); val(read RDI s); val(read R8 s);
    val(read R9 s); val(read R10 s); val(read R11 s); val(read R12 s);
    val(read R13 s); val(read R14 s); val(read R15 s);
    val(word_subword (read ZMM0 s) (0,64):int64);
    val(word_subword (read ZMM0 s) (64,64):int64);
    val(word_subword (read ZMM0 s) (128,64):int64);
    val(word_subword (read ZMM0 s) (192,64):int64);
    val(word_subword (read ZMM0 s) (256,64):int64);
    val(word_subword (read ZMM0 s) (320,64):int64);
    val(word_subword (read ZMM0 s) (384,64):int64);
    val(word_subword (read ZMM0 s) (448,64):int64);
    val(word_subword (read ZMM1 s) (0,64):int64);
    val(word_subword (read ZMM1 s) (64,64):int64);
    val(word_subword (read ZMM1 s) (128,64):int64);
    val(word_subword (read ZMM1 s) (192,64):int64);
    val(word_subword (read ZMM1 s) (256,64):int64);
    val(word_subword (read ZMM1 s) (320,64):int64);
    val(word_subword (read ZMM1 s) (384,64):int64);
    val(word_subword (read ZMM1 s) (448,64):int64);
    val(word_subword (read ZMM2 s) (0,64):int64);
    val(word_subword (read ZMM2 s) (64,64):int64);
    val(word_subword (read ZMM2 s) (128,64):int64);
    val(word_subword (read ZMM2 s) (192,64):int64);
    val(word_subword (read ZMM2 s) (256,64):int64);
    val(word_subword (read ZMM2 s) (320,64):int64);
    val(word_subword (read ZMM2 s) (384,64):int64);
    val(word_subword (read ZMM2 s) (448,64):int64);
    val(word_subword (read ZMM3 s) (0,64):int64);
    val(word_subword (read ZMM3 s) (64,64):int64);
    val(word_subword (read ZMM3 s) (128,64):int64);
    val(word_subword (read ZMM3 s) (192,64):int64);
    val(word_subword (read ZMM3 s) (256,64):int64);
    val(word_subword (read ZMM3 s) (320,64):int64);
    val(word_subword (read ZMM3 s) (384,64):int64);
    val(word_subword (read ZMM3 s) (448,64):int64);
    val(word_subword (read ZMM4 s) (0,64):int64);
    val(word_subword (read ZMM4 s) (64,64):int64);
    val(word_subword (read ZMM4 s) (128,64):int64);
    val(word_subword (read ZMM4 s) (192,64):int64);
    val(word_subword (read ZMM4 s) (256,64):int64);
    val(word_subword (read ZMM4 s) (320,64):int64);
    val(word_subword (read ZMM4 s) (384,64):int64);
    val(word_subword (read ZMM4 s) (448,64):int64);
    val(word_subword (read ZMM5 s) (0,64):int64);
    val(word_subword (read ZMM5 s) (64,64):int64);
    val(word_subword (read ZMM5 s) (128,64):int64);
    val(word_subword (read ZMM5 s) (192,64):int64);
    val(word_subword (read ZMM5 s) (256,64):int64);
    val(word_subword (read ZMM5 s) (320,64):int64);
    val(word_subword (read ZMM5 s) (384,64):int64);
    val(word_subword (read ZMM5 s) (448,64):int64);
    val(word_subword (read ZMM6 s) (0,64):int64);
    val(word_subword (read ZMM6 s) (64,64):int64);
    val(word_subword (read ZMM6 s) (128,64):int64);
    val(word_subword (read ZMM6 s) (192,64):int64);
    val(word_subword (read ZMM6 s) (256,64):int64);
    val(word_subword (read ZMM6 s) (320,64):int64);
    val(word_subword (read ZMM6 s) (384,64):int64);
    val(word_subword (read ZMM6 s) (448,64):int64);
    val(word_subword (read ZMM7 s) (0,64):int64);
    val(word_subword (read ZMM7 s) (64,64):int64);
    val(word_subword (read ZMM7 s) (128,64):int64);
    val(word_subword (read ZMM7 s) (192,64):int64);
    val(word_subword (read ZMM7 s) (256,64):int64);
    val(word_subword (read ZMM7 s) (320,64):int64);
    val(word_subword (read ZMM7 s) (384,64):int64);
    val(word_subword (read ZMM7 s) (448,64):int64);
    val(word_subword (read ZMM8 s) (0,64):int64);
    val(word_subword (read ZMM8 s) (64,64):int64);
    val(word_subword (read ZMM8 s) (128,64):int64);
    val(word_subword (read ZMM8 s) (192,64):int64);
    val(word_subword (read ZMM8 s) (256,64):int64);
    val(word_subword (read ZMM8 s) (320,64):int64);
    val(word_subword (read ZMM8 s) (384,64):int64);
    val(word_subword (read ZMM8 s) (448,64):int64);
    val(word_subword (read ZMM9 s) (0,64):int64);
    val(word_subword (read ZMM9 s) (64,64):int64);
    val(word_subword (read ZMM9 s) (128,64):int64);
    val(word_subword (read ZMM9 s) (192,64):int64);
    val(word_subword (read ZMM9 s) (256,64):int64);
    val(word_subword (read ZMM9 s) (320,64):int64);
    val(word_subword (read ZMM9 s) (384,64):int64);
    val(word_subword (read ZMM9 s) (448,64):int64);
    val(word_subword (read ZMM10 s) (0,64):int64);
    val(word_subword (read ZMM10 s) (64,64):int64);
    val(word_subword (read ZMM10 s) (128,64):int64);
    val(word_subword (read ZMM10 s) (192,64):int64);
    val(word_subword (read ZMM10 s) (256,64):int64);
    val(word_subword (read ZMM10 s) (320,64):int64);
    val(word_subword (read ZMM10 s) (384,64):int64);
    val(word_subword (read ZMM10 s) (448,64):int64);
    val(word_subword (read ZMM11 s) (0,64):int64);
    val(word_subword (read ZMM11 s) (64,64):int64);
    val(word_subword (read ZMM11 s) (128,64):int64);
    val(word_subword (read ZMM11 s) (192,64):int64);
    val(word_subword (read ZMM11 s) (256,64):int64);
    val(word_subword (read ZMM11 s) (320,64):int64);
    val(word_subword (read ZMM11 s) (384,64):int64);
    val(word_subword (read ZMM11 s) (448,64):int64);
    val(word_subword (read ZMM12 s) (0,64):int64);
    val(word_subword (read ZMM12 s) (64,64):int64);
    val(word_subword (read ZMM12 s) (128,64):int64);
    val(word_subword (read ZMM12 s) (192,64):int64);
    val(word_subword (read ZMM12 s) (256,64):int64);
    val(word_subword (read ZMM12 s) (320,64):int64);
    val(word_subword (read ZMM12 s) (384,64):int64);
    val(word_subword (read ZMM12 s) (448,64):int64);
    val(word_subword (read ZMM13 s) (0,64):int64);
    val(word_subword (read ZMM13 s) (64,64):int64);
    val(word_subword (read ZMM13 s) (128,64):int64);
    val(word_subword (read ZMM13 s) (192,64):int64);
    val(word_subword (read ZMM13 s) (256,64):int64);
    val(word_subword (read ZMM13 s) (320,64):int64);
    val(word_subword (read ZMM13 s) (384,64):int64);
    val(word_subword (read ZMM13 s) (448,64):int64);
    val(word_subword (read ZMM14 s) (0,64):int64);
    val(word_subword (read ZMM14 s) (64,64):int64);
    val(word_subword (read ZMM14 s) (128,64):int64);
    val(word_subword (read ZMM14 s) (192,64):int64);
    val(word_subword (read ZMM14 s) (256,64):int64);
    val(word_subword (read ZMM14 s) (320,64):int64);
    val(word_subword (read ZMM14 s) (384,64):int64);
    val(word_subword (read ZMM14 s) (448,64):int64);
    val(word_subword (read ZMM15 s) (0,64):int64);
    val(word_subword (read ZMM15 s) (64,64):int64);
    val(word_subword (read ZMM15 s) (128,64):int64);
    val(word_subword (read ZMM15 s) (192,64):int64);
    val(word_subword (read ZMM15 s) (256,64):int64);
    val(word_subword (read ZMM15 s) (320,64):int64);
    val(word_subword (read ZMM15 s) (384,64):int64);
    val(word_subword (read ZMM15 s) (448,64):int64);
    val(word_subword (read ZMM16 s) (0,64):int64);
    val(word_subword (read ZMM16 s) (64,64):int64);
    val(word_subword (read ZMM16 s) (128,64):int64);
    val(word_subword (read ZMM16 s) (192,64):int64);
    val(word_subword (read ZMM16 s) (256,64):int64);
    val(word_subword (read ZMM16 s) (320,64):int64);
    val(word_subword (read ZMM16 s) (384,64):int64);
    val(word_subword (read ZMM16 s) (448,64):int64);
    val(word_subword (read ZMM17 s) (0,64):int64);
    val(word_subword (read ZMM17 s) (64,64):int64);
    val(word_subword (read ZMM17 s) (128,64):int64);
    val(word_subword (read ZMM17 s) (192,64):int64);
    val(word_subword (read ZMM17 s) (256,64):int64);
    val(word_subword (read ZMM17 s) (320,64):int64);
    val(word_subword (read ZMM17 s) (384,64):int64);
    val(word_subword (read ZMM17 s) (448,64):int64);
    val(word_subword (read ZMM18 s) (0,64):int64);
    val(word_subword (read ZMM18 s) (64,64):int64);
    val(word_subword (read ZMM18 s) (128,64):int64);
    val(word_subword (read ZMM18 s) (192,64):int64);
    val(word_subword (read ZMM18 s) (256,64):int64);
    val(word_subword (read ZMM18 s) (320,64):int64);
    val(word_subword (read ZMM18 s) (384,64):int64);
    val(word_subword (read ZMM18 s) (448,64):int64);
    val(word_subword (read ZMM19 s) (0,64):int64);
    val(word_subword (read ZMM19 s) (64,64):int64);
    val(word_subword (read ZMM19 s) (128,64):int64);
    val(word_subword (read ZMM19 s) (192,64):int64);
    val(word_subword (read ZMM19 s) (256,64):int64);
    val(word_subword (read ZMM19 s) (320,64):int64);
    val(word_subword (read ZMM19 s) (384,64):int64);
    val(word_subword (read ZMM19 s) (448,64):int64);
    val(word_subword (read ZMM20 s) (0,64):int64);
    val(word_subword (read ZMM20 s) (64,64):int64);
    val(word_subword (read ZMM20 s) (128,64):int64);
    val(word_subword (read ZMM20 s) (192,64):int64);
    val(word_subword (read ZMM20 s) (256,64):int64);
    val(word_subword (read ZMM20 s) (320,64):int64);
    val(word_subword (read ZMM20 s) (384,64):int64);
    val(word_subword (read ZMM20 s) (448,64):int64);
    val(word_subword (read ZMM21 s) (0,64):int64);
    val(word_subword (read ZMM21 s) (64,64):int64);
    val(word_subword (read ZMM21 s) (128,64):int64);
    val(word_subword (read ZMM21 s) (192,64):int64);
    val(word_subword (read ZMM21 s) (256,64):int64);
    val(word_subword (read ZMM21 s) (320,64):int64);
    val(word_subword (read ZMM21 s) (384,64):int64);
    val(word_subword (read ZMM21 s) (448,64):int64);
    val(word_subword (read ZMM22 s) (0,64):int64);
    val(word_subword (read ZMM22 s) (64,64):int64);
    val(word_subword (read ZMM22 s) (128,64):int64);
    val(word_subword (read ZMM22 s) (192,64):int64);
    val(word_subword (read ZMM22 s) (256,64):int64);
    val(word_subword (read ZMM22 s) (320,64):int64);
    val(word_subword (read ZMM22 s) (384,64):int64);
    val(word_subword (read ZMM22 s) (448,64):int64);
    val(word_subword (read ZMM23 s) (0,64):int64);
    val(word_subword (read ZMM23 s) (64,64):int64);
    val(word_subword (read ZMM23 s) (128,64):int64);
    val(word_subword (read ZMM23 s) (192,64):int64);
    val(word_subword (read ZMM23 s) (256,64):int64);
    val(word_subword (read ZMM23 s) (320,64):int64);
    val(word_subword (read ZMM23 s) (384,64):int64);
    val(word_subword (read ZMM23 s) (448,64):int64);
    val(word_subword (read ZMM24 s) (0,64):int64);
    val(word_subword (read ZMM24 s) (64,64):int64);
    val(word_subword (read ZMM24 s) (128,64):int64);
    val(word_subword (read ZMM24 s) (192,64):int64);
    val(word_subword (read ZMM24 s) (256,64):int64);
    val(word_subword (read ZMM24 s) (320,64):int64);
    val(word_subword (read ZMM24 s) (384,64):int64);
    val(word_subword (read ZMM24 s) (448,64):int64);
    val(word_subword (read ZMM25 s) (0,64):int64);
    val(word_subword (read ZMM25 s) (64,64):int64);
    val(word_subword (read ZMM25 s) (128,64):int64);
    val(word_subword (read ZMM25 s) (192,64):int64);
    val(word_subword (read ZMM25 s) (256,64):int64);
    val(word_subword (read ZMM25 s) (320,64):int64);
    val(word_subword (read ZMM25 s) (384,64):int64);
    val(word_subword (read ZMM25 s) (448,64):int64);
    val(word_subword (read ZMM26 s) (0,64):int64);
    val(word_subword (read ZMM26 s) (64,64):int64);
    val(word_subword (read ZMM26 s) (128,64):int64);
    val(word_subword (read ZMM26 s) (192,64):int64);
    val(word_subword (read ZMM26 s) (256,64):int64);
    val(word_subword (read ZMM26 s) (320,64):int64);
    val(word_subword (read ZMM26 s) (384,64):int64);
    val(word_subword (read ZMM26 s) (448,64):int64);
    val(word_subword (read ZMM27 s) (0,64):int64);
    val(word_subword (read ZMM27 s) (64,64):int64);
    val(word_subword (read ZMM27 s) (128,64):int64);
    val(word_subword (read ZMM27 s) (192,64):int64);
    val(word_subword (read ZMM27 s) (256,64):int64);
    val(word_subword (read ZMM27 s) (320,64):int64);
    val(word_subword (read ZMM27 s) (384,64):int64);
    val(word_subword (read ZMM27 s) (448,64):int64);
    val(word_subword (read ZMM28 s) (0,64):int64);
    val(word_subword (read ZMM28 s) (64,64):int64);
    val(word_subword (read ZMM28 s) (128,64):int64);
    val(word_subword (read ZMM28 s) (192,64):int64);
    val(word_subword (read ZMM28 s) (256,64):int64);
    val(word_subword (read ZMM28 s) (320,64):int64);
    val(word_subword (read ZMM28 s) (384,64):int64);
    val(word_subword (read ZMM28 s) (448,64):int64);
    val(word_subword (read ZMM29 s) (0,64):int64);
    val(word_subword (read ZMM29 s) (64,64):int64);
    val(word_subword (read ZMM29 s) (128,64):int64);
    val(word_subword (read ZMM29 s) (192,64):int64);
    val(word_subword (read ZMM29 s) (256,64):int64);
    val(word_subword (read ZMM29 s) (320,64):int64);
    val(word_subword (read ZMM29 s) (384,64):int64);
    val(word_subword (read ZMM29 s) (448,64):int64);
    val(word_subword (read ZMM30 s) (0,64):int64);
    val(word_subword (read ZMM30 s) (64,64):int64);
    val(word_subword (read ZMM30 s) (128,64):int64);
    val(word_subword (read ZMM30 s) (192,64):int64);
    val(word_subword (read ZMM30 s) (256,64):int64);
    val(word_subword (read ZMM30 s) (320,64):int64);
    val(word_subword (read ZMM30 s) (384,64):int64);
    val(word_subword (read ZMM30 s) (448,64):int64);
    val(word_subword (read ZMM31 s) (0,64):int64);
    val(word_subword (read ZMM31 s) (64,64):int64);
    val(word_subword (read ZMM31 s) (128,64):int64);
    val(word_subword (read ZMM31 s) (192,64):int64);
    val(word_subword (read ZMM31 s) (256,64):int64);
    val(word_subword (read ZMM31 s) (320,64):int64);
    val(word_subword (read ZMM31 s) (384,64):int64);
    val(word_subword (read ZMM31 s) (448,64):int64);
    val(read K0 s:int64);
    val(read K1 s:int64);
    val(read K2 s:int64);
    val(read K3 s:int64);
    val(read K4 s:int64);
    val(read K5 s:int64);
    val(read K6 s:int64);
    val(read K7 s:int64);
    val(word_subword (read (memory :> bytes256(read RSP s)) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(read RSP s)) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(read RSP s)) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(read RSP s)) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 32))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 32))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 32))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 32))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 64))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 64))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 64))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 64))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 96))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 96))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 96))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 96))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 128))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 128))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 128))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 128))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 160))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 160))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 160))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 160))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 192))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 192))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 192))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 192))) s) (192,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 224))) s) (0,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 224))) s) (64,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 224))) s) (128,64):int64);
    val(word_subword (read (memory :> bytes256(word_add (read RSP s) (word 224))) s) (192,64):int64)
    ]`;;

let FLAGENCODING_11 = prove
 (`bitval b0 + 4 * bitval b1 + 16 * bitval b2 +
   64 * bitval b3 + 128 * bitval b4 + 1024 * bitval b5 + 2048 * bitval b6 = n <=>
   n < 4096 /\
   (b0 <=> ODD n) /\
   ~ODD(n DIV 2) /\
   (b1 <=> ODD(n DIV 4)) /\
   ~ODD(n DIV 8) /\
   (b2 <=> ODD(n DIV 16)) /\
   ~ODD(n DIV 32) /\
   (b3 <=> ODD(n DIV 64)) /\
   (b4 <=> ODD(n DIV 128)) /\
   ~ODD(n DIV 256) /\
   ~ODD(n DIV 512) /\
   (b5 <=> ODD(n DIV 1024)) /\
   (b6 <=> ODD(n DIV 2048))`,
  REWRITE_TAC[bitval] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  (EQ_TAC THENL [DISCH_THEN(SUBST1_TAC o SYM) THEN ARITH_TAC; ALL_TAC]) THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP MOD_LT) THEN
  REWRITE_TAC[ARITH_RULE
   `4096 = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2`] THEN
  REWRITE_TAC[MOD_MULT_MOD] THEN REWRITE_TAC[DIV_DIV] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[MOD_2_CASES; GSYM NOT_ODD] THEN ARITH_TAC);;

let YMMENCODING_REGROUP = prove
 (`(!(y:256 word) (y0:int64) (y1:int64) (y2:int64) (y3:int64).
    word_subword y (0,64) = y0 /\
    word_subword y (64,64) = y1 /\
    word_subword y (128,64) = y2 /\
    word_subword y (192,64) = y3 <=>
    y = word_join (word_join y3 y2:128 word) (word_join y1 y0:128 word)) /\
   (!(y:256 word) (y0:int64) (y1:int64) (y2:int64) (y3:int64) P.
    word_subword y (0,64) = y0 /\
    word_subword y (64,64) = y1 /\
    word_subword y (128,64) = y2 /\
    word_subword y (192,64) = y3 /\
    P <=>
    y = word_join (word_join y3 y2:128 word) (word_join y1 y0:128 word) /\ P)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[WORD_EQ_BITS_ALT] THEN
  REWRITE_TAC[DIMINDEX_64; DIMINDEX_256] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BIT_WORD_CONV) THEN
  REWRITE_TAC[CONJ_ASSOC]);;

let ZMMENCODING_REGROUP = prove
 (`(!(z:512 word) (z0:int64) (z1:int64) (z2:int64) (z3:int64)
       (z4:int64) (z5:int64) (z6:int64) (z7:int64).
    word_subword z (0,64) = z0 /\
    word_subword z (64,64) = z1 /\
    word_subword z (128,64) = z2 /\
    word_subword z (192,64) = z3 /\
    word_subword z (256,64) = z4 /\
    word_subword z (320,64) = z5 /\
    word_subword z (384,64) = z6 /\
    word_subword z (448,64) = z7 <=>
    z = word_join
         (word_join (word_join z7 z6:128 word) (word_join z5 z4:128 word):256 word)
         (word_join (word_join z3 z2:128 word) (word_join z1 z0:128 word):256 word)) /\
   (!(z:512 word) (z0:int64) (z1:int64) (z2:int64) (z3:int64)
       (z4:int64) (z5:int64) (z6:int64) (z7:int64) P.
    word_subword z (0,64) = z0 /\
    word_subword z (64,64) = z1 /\
    word_subword z (128,64) = z2 /\
    word_subword z (192,64) = z3 /\
    word_subword z (256,64) = z4 /\
    word_subword z (320,64) = z5 /\
    word_subword z (384,64) = z6 /\
    word_subword z (448,64) = z7 /\
    P <=>
    z = word_join
         (word_join (word_join z7 z6:128 word) (word_join z5 z4:128 word):256 word)
         (word_join (word_join z3 z2:128 word) (word_join z1 z0:128 word):256 word) /\ P)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[WORD_EQ_BITS_ALT] THEN
  REWRITE_TAC[DIMINDEX_64; DIMINDEX_128; DIMINDEX_256; DIMINDEX_512] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BIT_WORD_CONV) THEN
  REWRITE_TAC[CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Explicit execution for x86_movsb (not needed for usual proofs)            *)
(* ------------------------------------------------------------------------- *)

let X86_REVERT_STRINGCOPY = prove
 (`read (memory :> bytes (b,n)) s' =
   read (memory :> bytes (b,n))
   (write (memory :> bytes (b,n))
          (x86_stringcopy df a b n
            (read (memory :> bytes (a,n)) s)
            (read (memory :> bytes (b,n)) s))
          t)
   ==> n < 2 EXP 64
       ==> read (memory :> bytes (b,n)) s' =
           read (memory :> bytes (b,n)) (x86_movsb df a b n s)`,
  MESON_TAC[x86_stringcopy; READ_WRITE_X86_STRINGCOPY]);;

let X86_MOVSB_CLAUSES = prove
 (`x86_movsb d a b 0 s = s /\
   x86_movsb false a b (SUC n) s =
   write (memory :> bytes8 (word_add b (word n)))
         (read (memory :> bytes8 (word_add a (word n)))
               (x86_movsb false a b n s))
         (x86_movsb false a b n s) /\
   x86_movsb true a b (SUC n) s =
   x86_movsb true a b n
      (write (memory :> bytes8 (word_add b (word n)))
             (read (memory :> bytes8 (word_add a (word n))) s)
             s)`,
  REWRITE_TAC[x86_movsb; I_THM; o_THM; x86_movsb1]);;

let X86_MOVSB_CONV =
  let true_tm = `T` and false_tm = `F` and zero_tm = `0`
  and [conv0;conv1;conv2] =
    map (fun th -> GEN_REWRITE_CONV I [th]) (CONJUNCTS X86_MOVSB_CLAUSES)
  and simprule =
    CONV_RULE(RAND_CONV(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV)) in
  let rec conv tm =
    if lhand tm = zero_tm then conv0 tm
    else if lhand(funpow 3 rator tm) = false_tm then
      let th0 =  (LAND_CONV num_CONV THENC conv1 THENC
                  ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) tm in
      let tm' = rand(rand(concl th0)) in
      let th1 = conv tm' in
      let th2 = CONV_RULE (RAND_CONV
                  (COMB2_CONV  (RAND_CONV(RAND_CONV(K th1))) (K th1))) th0 in
      simprule th2
   else
      let th0 = (LAND_CONV num_CONV THENC conv2 THENC
                 ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) tm in
      let th1 = CONV_RULE(RAND_CONV conv) th0 in
      simprule th1 in
  fun tm ->
    (match tm with
      Comb(Comb(Comb(Comb(Comb(Const("x86_movsb",_),df),a),b),n),s)
      when (df = false_tm || df = true_tm) && is_numeral n -> conv tm
    | _ -> failwith "X86_MOVSB_CONV");;

(* ------------------------------------------------------------------------- *)
(* Explicit execution for x86_movsq, with each quadword move as byte moves   *)
(* reading the state before it, and the values written by STOSQ as bytes.   *)
(* ------------------------------------------------------------------------- *)

let X86_REVERT_QSTRINGCOPY = prove
 (`read (memory :> bytes (b,k)) s' =
   read (memory :> bytes (b,k))
   (write (memory :> bytes (b,k))
          (x86_qstringcopy df a b n
            (read (memory :> bytes (a,k)) s)
            (read (memory :> bytes (b,k)) s))
          t)
   ==> k = 8 * n /\ k <= 2 EXP 64
       ==> read (memory :> bytes (b,k)) s' =
           read (memory :> bytes (b,k)) (x86_movsq df a b n s)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_MESON_TAC[x86_qstringcopy; READ_WRITE_X86_QSTRINGCOPY]);;

let X86_MOVSQ_CLAUSES = prove
 (`x86_movsq d a b 0 s = s /\
   x86_movsq false a b (SUC n) s =
   x86_movsq1 a b n (x86_movsq false a b n s) /\
   x86_movsq true a b (SUC n) s =
   x86_movsq true a b n (x86_movsq1 a b n s)`,
  REWRITE_TAC[x86_movsq; I_THM; o_THM]);;

let X86_MOVSQ1_CONV =
  let pth0 = prove
   (`write (memory :> bytes(b,0)) y t = t`,
    REWRITE_TAC[WRITE_COMPONENT_COMPOSE; WRITE_BYTES; LT; ETA_AX] THEN
    REWRITE_TAC[REWRITE_RULE[strongly_valid_component; valid_component]
      (STRONGLY_VALID_COMPONENT_CONV `strongly_valid_component memory`)])
  and pth1 = prove
   (`!a b k s t.
       write (memory :> bytes(b,SUC k)) (read (memory :> bytes(a,SUC k)) s) t =
       write (memory :> bytes8 b) (read (memory :> bytes8 a) s)
         (write (memory :> bytes(word_add b (word 1),k))
                (read (memory :> bytes(word_add a (word 1),k)) s) t)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `SUC k = 1 + k`] THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; WRITE_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[REWRITE_RULE[valid_component]
      (VALID_COMPONENT_CONV `valid_component memory`)] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`b:int64`; `1`; `k:num`; `read (bytes(a:int64,1)) (read memory s)`;
      `read (bytes(word_add a (word 1):int64,k)) (read memory s)`;
      `read memory (t:x86state)`] WRITE_BYTES_COMBINE) THEN
    REWRITE_TAC[READ_BYTES_MOD_LEN; GSYM READ_BYTES_COMBINE] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WRITE_BYTES_1; READ_BYTES_1; WORD_VAL; BYTES8_ELEMENT;
                READ_ELEMENT]) in
  let sizeconv = RAND_CONV(RAND_CONV(RAND_CONV num_CONV)) in
  let rec conv tm =
    let k = dest_small_numeral(rand(rand(rand(lhand(rator tm))))) in
    if k = 0 then GEN_REWRITE_CONV I [pth0] tm else
    (RATOR_CONV(RATOR_CONV(RAND_CONV sizeconv)) THENC
     RATOR_CONV(RAND_CONV(RATOR_CONV(RAND_CONV sizeconv))) THENC
     GEN_REWRITE_CONV I [pth1] THENC RAND_CONV conv) tm in
  GEN_REWRITE_CONV I [x86_movsq1] THENC NUM_REDUCE_CONV THENC conv THENC
  DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV;;

let X86_MOVSQ_CONV =
  let true_tm = `T` and false_tm = `F` and zero_tm = `0`
  and [conv0;conv1;conv2] =
    map (fun th -> GEN_REWRITE_CONV I [th]) (CONJUNCTS X86_MOVSQ_CLAUSES)
  and simprule =
    CONV_RULE(RAND_CONV(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV)) in
  let rec conv tm =
    if lhand tm = zero_tm then conv0 tm
    else if lhand(funpow 3 rator tm) = false_tm then
      let th0 = (LAND_CONV num_CONV THENC conv1) tm in
      let th1 = conv (rand(rand(concl th0))) in
      let th2 = CONV_RULE (RAND_CONV(RAND_CONV(K th1))) th0 in
      simprule (CONV_RULE (RAND_CONV X86_MOVSQ1_CONV) th2)
    else
      let th0 = (LAND_CONV num_CONV THENC conv2 THENC
                 RAND_CONV X86_MOVSQ1_CONV) tm in
      simprule (CONV_RULE (RAND_CONV conv) (simprule th0)) in
  fun tm ->
    (match tm with
      Comb(Comb(Comb(Comb(Comb(Const("x86_movsq",_),df),a),b),n),s)
      when (df = false_tm || df = true_tm) && is_numeral n -> conv tm
    | _ -> failwith "X86_MOVSQ_CONV");;

let READ_WRITE_MEMORY_BYTES = prove
 (`!a k y t.
        k <= 2 EXP 64
        ==> read (memory :> bytes(a:int64,k))
                 (write (memory :> bytes(a,k)) y (t:x86state)) =
            y MOD 2 EXP (8 * k)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; WRITE_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[REWRITE_RULE[valid_component]
    (VALID_COMPONENT_CONV `valid_component memory`)] THEN
  SIMP_TAC[READ_WRITE_BYTES; DIMINDEX_64]);;

let X86_STOSQ_BYTES = prove
 (`!a k s n.
        read (memory :> bytes(a,k)) s = n
        ==> !i. i < k
                ==> read (memory :> bytes8 (word_add a (word i))) s =
                    word((n DIV 2 EXP (8 * i)) MOD 2 EXP 8)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < k ==> MIN (k - i) 1 = 1`] THEN
  REWRITE_TAC[READ_BYTES_1; BYTES8_ELEMENT; READ_ELEMENT; WORD_VAL]);;

let X86_NSUM_LT_CONV =
  REWRITE_CONV[NUMSEG_LT] THENC NUM_REDUCE_CONV THENC
  REWRITE_CONV[NSUM_CLAUSES] THENC TRY_CONV EXPAND_NSUM_CONV THENC
  WORD_REDUCE_CONV THENC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* Random numbers with random bit density, random state for simulating.      *)
(* ------------------------------------------------------------------------- *)

let random_boold d = Random.int 64 < d;;

let randomnd n density =
    funpow n (fun n ->
      (if random_boold density then num_1 else num_0) +/ num_2 */ n) num_0;;

let random64() = randomnd 64 (Random.int 65);;

let random_regstate_ymm () =
  let d = Random.int 65 in
  map (fun _ -> randomnd 64 d) (0--3) @
  [num(Random.int 4096 land 0b110011010101)] @
  map (fun _ -> randomnd 64 d) (5--79) @
  map (fun _ -> randomnd 64 d) (80--111);;

let random_regstate_zmm () =
  let d = Random.int 65 in
  let dk = Random.int 65 in
  map (fun _ -> randomnd 64 d) (0--3) @          (* RAX..RBX          words 0-3     *)
  [num(Random.int 4096 land 0b110011010101)] @    (* flags             word  4       *)
  map (fun _ -> randomnd 64 d) (5--15) @         (* RBP..R15          words 5-15    *)
  map (fun _ -> randomnd 64 d) (16--271) @       (* ZMM0..ZMM31       words 16-271  *)
  map (fun _ -> randomnd 64 dk) (272--279) @     (* K0..K7            words 272-279 *)
  map (fun _ -> randomnd 64 d) (280--311);;      (* stack buffer      words 280-311 *)

(* ------------------------------------------------------------------------- *)
(* Generate random instance of instruction class itself.                     *)
(* ------------------------------------------------------------------------- *)

let random_instruction iclasses =
  el (Random.int (length iclasses)) iclasses;;

let random_regstate () =
  if !x86_cosim_zmm then random_regstate_zmm() else random_regstate_ymm();;

(* ------------------------------------------------------------------------- *)
(* The iclasses to simulate.                                                 *)
(* x86-insns.ml is generated by 'make x86-insns.ml'; simulator_forms.ml has  *)
(* one encoding of each instruction form that the decoder accepts, apart     *)
(* from entries that the hand-written lists below already have, and more     *)
(* encodings of them with other prefixes, REX or VEX.W.                      *)
(* ------------------------------------------------------------------------- *)

loadt "x86/x86-insns.ml";;
loadt "x86/proofs/simulator_forms.ml";;

let iclasses_base =
  iclasses_regreg @ iclasses_forms_reg @ iclasses_encodings_reg @

(*** The elements here were added manually for additional checks. ***)

[[0x41; 0x90];              (* XCHG (% r8d) (% eax) *)
 [0x49; 0x90];              (* XCHG (% r8) (% rax) *)
 [0x48; 0x93];              (* XCHG (% rbx) (% rax) *)
 [0x96];                    (* XCHG (% esi) (% eax) *)
 [0x66; 0x0f; 0x38; 0xf6; 0xc1]; (* ADCX (% eax) (% ecx) *)
 [0x0f; 0xbc; 0xc1];        (* BSF (% eax) (% ecx) *)
 [0x0f; 0xbd; 0xc1];        (* BSR (% eax) (% ecx) *)
 [0x48; 0x0f; 0xa3; 0xc8];  (* BT (% rax) (% rcx) *)
 [0x66; 0x41; 0x29; 0xd1];  (* SUB (% r9w) (% dx) *)
 [0x66; 0x39; 0xd1];        (* CMP (% cx) (% dx) *)
 [0x66; 0x3d; 0x01; 0x0d];  (* CMP (% ax) (Imm16 (word 3329)) *)
 [0x66; 0x81; 0xf9; 0x01; 0x0d]; (* CMP (% cx) (Imm16 (word 3329)) *)
 [0x66; 0x83; 0xfe; 0x80];  (* CMP (% si) (Imm8 (word 128)) *)
 [0x00; 0xd1];              (* ADD (% cl) (% dl) *)
 [0x28; 0xd1];              (* SUB (% cl) (% dl) *)
 [0x48; 0x0f; 0xb7; 0xc2];  (* MOVZX (% rax) (% dx) *)
 [0x0f; 0xb7; 0xc2];        (* MOVZX (% eax) (% dx) *)
 [0x48; 0x0f; 0xb6; 0xc2];  (* MOVZX (% rax) (% dl) *)
 [0x0f; 0xb6; 0xc2];        (* MOVZX (% eax) (% dl) *)
 [0x0f; 0xb6; 0xc6];        (* MOVZX (% eax) (% dh) *)
 [0x48; 0x0f; 0xbf; 0xc2];  (* MOVSX (% rax) (% dx) *)
 [0x0f; 0xbf; 0xc2];        (* MOVSX (% eax) (% dx) *)
 [0x48; 0x0f; 0xbe; 0xc2];  (* MOVSX (% rax) (% dl) *)
 [0x0f; 0xbe; 0xc2];        (* MOVSX (% eax) (% dl) *)
 [0x0f; 0xbe; 0xc6];        (* MOVSX (% eax) (% dh) *)
 [0x48; 0x63; 0xc2];        (* MOVSX (% rax) (% edx) *)
 [0x63; 0xc2];              (* MOVSX (% eax) (% edx) *)
 [0x48; 0x0f; 0xb7; 0xc9];  (* MOVZX (% rcx) (% cx) *)
 [0x0f; 0xb7; 0xc9];        (* MOVZX (% ecx) (% cx) *)
 [0x48; 0x0f; 0xb6; 0xc9];  (* MOVZX (% rcx) (% cl) *)
 [0x0f; 0xb6; 0xc9];        (* MOVZX (% ecx) (% cl) *)
 [0x0f; 0xb6; 0xcd];        (* MOVZX (% ecx) (% ch) *)
 [0x48; 0x0f; 0xbf; 0xc9];  (* MOVSX (% rcx) (% cx) *)
 [0x0f; 0xbf; 0xc9];        (* MOVSX (% ecx) (% cx) *)
 [0x48; 0x0f; 0xbe; 0xc9];  (* MOVSX (% rcx) (% cl) *)
 [0x0f; 0xbe; 0xc9];        (* MOVSX (% ecx) (% cl) *)
 [0x0f; 0xbe; 0xcd];        (* MOVSX (% ecx) (% ch) *)
 [0x48; 0x63; 0xc9];        (* MOVSX (% rcx) (% ecx) *)
 [0x63; 0xc9];              (* MOVSX (% ecx) (% ecx) *)
 [0x48; 0x0f; 0xb7; 0xf7];  (* MOVZX (% rsi) (% di) *)
 [0x0f; 0xb7; 0xf7];        (* MOVZX (% esi) (% di) *)
 [0x48; 0x0f; 0xb6; 0xf7];  (* MOVZX (% rsi) (% dil) *)
 [0x40; 0x0f; 0xb6; 0xf7];  (* MOVZX (% esi) (% dil) *)
 [0x0f; 0xb6; 0xf6];        (* MOVZX (% esi) (% dh) *)
 [0x48; 0x0f; 0xbf; 0xf7];  (* MOVSX (% rsi) (% di) *)
 [0x0f; 0xbf; 0xf7];        (* MOVSX (% esi) (% di) *)
 [0x48; 0x0f; 0xbe; 0xf7];  (* MOVSX (% rsi) (% dil) *)
 [0x40; 0x0f; 0xbe; 0xf7];  (* MOVSX (% esi) (% dil) *)
 [0x0f; 0xbe; 0xf7];        (* MOVSX (% esi) (% bh) *)
 [0x48; 0x63; 0xf7];        (* MOVSX (% rsi) (% edi) *)
 [0x63; 0xf7];              (* MOVSX (% esi) (% edi) *)
 [0x4c; 0x0f; 0xb7; 0xfa];  (* MOVZX (% r15) (% dx) *)
 [0x44; 0x0f; 0xb7; 0xfa];  (* MOVZX (% r15d) (% dx) *)
 [0x4c; 0x0f; 0xb6; 0xfa];  (* MOVZX (% r15) (% dl) *)
 [0x44; 0x0f; 0xb6; 0xfa];  (* MOVZX (% r15d) (% dl) *)
 [0x4c; 0x0f; 0xbf; 0xfa];  (* MOVSX (% r15) (% dx) *)
 [0x44; 0x0f; 0xbf; 0xfa];  (* MOVSX (% r15d) (% dx) *)
 [0x4c; 0x0f; 0xbe; 0xfa];  (* MOVSX (% r15) (% dl) *)
 [0x44; 0x0f; 0xbe; 0xfa];  (* MOVSX (% r15d) (% dl) *)
 [0x4c; 0x63; 0xfa];        (* MOVSX (% r15) (% edx) *)
 [0x44; 0x63; 0xfa];        (* MOVSX (% r15d) (% edx) *)
 [0x66; 0x0f; 0x6e; 0xc0]; (* MOVD xmm0, eax *)
 [0x66; 0x0f; 0x6e; 0xc8]; (* MOVD xmm1, eax *)
 [0x66; 0x0f; 0x6e; 0xd1]; (* MOVD xmm2, ecx *)
 [0x66; 0x0f; 0x6e; 0xda]; (* MOVD xmm3, edx *)
 [0x66; 0x0f; 0x6e; 0xe3]; (* MOVD xmm4, ebx *)
 [0x66; 0x0f; 0x6e; 0xee]; (* MOVD xmm5, esi *)
 [0x66; 0x0f; 0x6e; 0xf7]; (* MOVD xmm6, edi *)
 [0x66; 0x44; 0x0f; 0x6e; 0xc0]; (* MOVD xmm8, eax *)
 [0x66; 0x44; 0x0f; 0x6e; 0xc8]; (* MOVD xmm9, eax *)
 [0x66; 0x44; 0x0f; 0x6e; 0xd1]; (* MOVD xmm10, ecx *)
 [0x66; 0x44; 0x0f; 0x6e; 0xda]; (* MOVD xmm11, edx *)
 [0x66; 0x44; 0x0f; 0x6e; 0xe3]; (* MOVD xmm12, ebx *)
 [0x66; 0x44; 0x0f; 0x6e; 0xee]; (* MOVD xmm13, esi *)
 [0x66; 0x44; 0x0f; 0x6e; 0xf7]; (* MOVD xmm14, edi *)
 [0x66; 0x45; 0x0f; 0x6e; 0xf8]; (* MOVD xmm15, r8d *)
 [0x66; 0x0f; 0x7e; 0xc0]; (* MOVD eax, xmm0 *)
 [0x66; 0x0f; 0x7e; 0xc8]; (* MOVD eax, xmm1 *)
 [0x66; 0x0f; 0x7e; 0xd1]; (* MOVD ecx, xmm2 *)
 [0x66; 0x0f; 0x7e; 0xda]; (* MOVD edx, xmm3 *)
 [0x66; 0x0f; 0x7e; 0xe3]; (* MOVD ebx, xmm4 *)
 [0x66; 0x0f; 0x7e; 0xee]; (* MOVD esi, xmm5 *)
 [0x66; 0x0f; 0x7e; 0xf7]; (* MOVD edi, xmm6 *)
 [0x66; 0x44; 0x0f; 0x7e; 0xc0]; (* MOVD eax, xmm8 *)
 [0x66; 0x44; 0x0f; 0x7e; 0xc8]; (* MOVD eax, xmm9 *)
 [0x66; 0x44; 0x0f; 0x7e; 0xd1]; (* MOVD ecx, xmm10 *)
 [0x66; 0x44; 0x0f; 0x7e; 0xda]; (* MOVD edx, xmm11 *)
 [0x66; 0x44; 0x0f; 0x7e; 0xe3]; (* MOVD ebx, xmm12 *)
 [0x66; 0x44; 0x0f; 0x7e; 0xee]; (* MOVD esi, xmm13 *)
 [0x66; 0x44; 0x0f; 0x7e; 0xf7]; (* MOVD edi, xmm14 *)
 [0x66; 0x45; 0x0f; 0x7e; 0xf8]; (* MOVD r8d, xmm15 *)
 [0xf3; 0x48; 0x0f; 0xb8; 0xc3]; (* POPCNT (% rax) (% rbx) *)
 [0xf3; 0x49; 0x0f; 0xb8; 0xef]; (* POPCNT (% rbp) (% r15) *)
 [0xf3; 0x0f; 0xb8; 0xd9];  (* POPCNT (% ebx) (% ecx) *)
 [0xf3; 0x41; 0x0f; 0xb8; 0xf2]; (* POPCNT (% esi) (% r10d) *)
 [0x66; 0x48; 0x0f; 0x6e; 0xc0]; (* MOVQ (%_% xmm0) (% rax) *)
 [0x66; 0x49; 0x0f; 0x6e; 0xcf]; (* MOVQ (%_% xmm1) (% r15) *)
 [0x66; 0x4c; 0x0f; 0x6e; 0xcb]; (* MOVQ (%_% xmm9) (% rbx) *)
 [0x66; 0x4d; 0x0f; 0x6e; 0xc9]; (* MOVQ (%_% xmm9) (% r9) *)
 [0x66; 0x48; 0x0f; 0x7e; 0xd1]; (* MOVQ (% rcx) (%_% xmm2) *)
 [0x66; 0x49; 0x0f; 0x7e; 0xe3]; (* MOVQ (% r11) (%_% xmm4) *)
 [0x66; 0x4c; 0x0f; 0x7e; 0xd2]; (* MOVQ (% rdx) (%_% xmm10) *)
 [0x66; 0x4d; 0x0f; 0x7e; 0xf4]; (* MOVQ (% r12) (%_% xmm14) *)
 [0x66; 0x41; 0x0f; 0xd6; 0xc7]; (* MOVQ (%_% xmm15) (%_% xmm0) [nonstandard encoding] *)
 [0xc5; 0xe9; 0xeb; 0xcb];       (* VPOR (%_% xmm1) (%_% xmm2) (%_% xmm3) *)
 [0xc5; 0xd5; 0xeb; 0xe6];       (* VPOR (%_% ymm4) (%_% ymm5) (%_% ymm6) *)
 [0xc4; 0xc1; 0x39; 0xeb; 0xf9]; (* VPOR (%_% xmm7) (%_% xmm8) (%_% xmm9) *)
 [0xc4; 0x41; 0x25; 0xeb; 0xd4]; (* VPOR (%_% ymm10) (%_% ymm11) (%_% ymm12) *)
 [0xc4; 0x41; 0x09; 0xeb; 0xef]; (* VPOR (%_% xmm13) (%_% xmm14) (%_% xmm15) *)
 [0xc4; 0xc1; 0x3d; 0xeb; 0xc7]; (* VPOR (%_% ymm0) (%_% ymm8) (%_% ymm15) *)
 [0xc5; 0xd9; 0xeb; 0xe4];       (* VPOR (%_% xmm4) (%_% xmm4) (%_% xmm4) *)
 [0xc5; 0xcd; 0xeb; 0xf6];       (* VPOR (%_% ymm6) (%_% ymm6) (%_% ymm6) *)
 [0xc5; 0xe9; 0xef; 0xcb];  (* VPXOR (%_% xmm1) (%_% xmm2) (%_% xmm3) *)
 [0xc5; 0xed; 0xef; 0xcb];  (* VPXOR (%_% ymm1) (%_% ymm2) (%_% ymm3) *)
 [0xc4; 0x41; 0x31; 0xef; 0xd0]; (* VPXOR (%_% xmm10) (%_% xmm9) (%_% xmm8) *)
 [0xc4; 0x41; 0x35; 0xef; 0xd0]; (* VPXOR (%_% ymm10) (%_% ymm9) (%_% ymm8) *)
 [0xc4; 0x41; 0x09; 0xef; 0xef]; (* VPXOR (%_% xmm13) (%_% xmm14) (%_% xmm15) *)
 [0xc4; 0x41; 0x0d; 0xef; 0xef]; (* VPXOR (%_% ymm13) (%_% ymm14) (%_% ymm15) *)
 [0x48; 0x87; 0xfe]; (* XCHG (% rsi) (%rdi) *)
 [0x87; 0xfe]; (* XCHG (% esi) (%edi) *)
 [0x66; 0x87; 0xfe]; (* XCHG (% si) (%di) *)
 [0x66; 0x87; 0xfe]; (* XCHG (% si) (%di) *)
 [0x40; 0x86; 0xfe]; (* XCHG (% sil) (%dil) *)
 (* TODO: remove these tests once the AES-XTS program is integrated *)
 [0x66; 0x0f; 0x38; 0xdc; 0xc1]; (*AESENC (%_% xmm0) (%_% xmm1) *)
 [0x66; 0x0f; 0x38; 0xdc; 0xda]; (*AESENC (%_% xmm3) (%_% xmm2) *)
 [0x66; 0x0f; 0x38; 0xdc; 0xdb]; (*AESENC (%_% xmm3) (%_% xmm3) *)
 [0x66; 0x0f; 0x38; 0xdd; 0xe5]; (*AESENCLAST (%_% xmm4) (%_% xmm5) *)
 [0x66; 0x0f; 0x38; 0xdd; 0xfe]; (*AESENCLAST (%_% xmm7) (%_% xmm6) *)
 [0x66; 0x0f; 0x38; 0xdd; 0xff]; (*AESENCLAST (%_% xmm7) (%_% xmm7) *)
 [0x66; 0x45; 0x0f; 0x38; 0xde; 0xc1]; (*AESDEC (%_% xmm8) (%_% xmm9) *)
 [0x66; 0x45; 0x0f; 0x38; 0xde; 0xda]; (*AESDEC (%_% xmm11) (%_% xmm10) *)
 [0x66; 0x41; 0x0f; 0x38; 0xde; 0xfb]; (*AESDEC (%_% xmm7) (%_% xmm11) *)
 [0x66; 0x45; 0x0f; 0x38; 0xdf; 0xe5]; (*AESDECLAST (%_% xmm12) (%_% xmm13) *)
 [0x66; 0x45; 0x0f; 0x38; 0xdf; 0xfe]; (*AESDECLAST (%_% xmm15) (%_% xmm14) *)
 [0x66; 0x44; 0x0f; 0x38; 0xdf; 0xff]; (*AESDECLAST (%_% xmm15) (%_% xmm7) *)
 [0x66; 0x0f; 0x3a; 0xdf; 0xc8; 0x01]; (*AESKEYGENASSIST (%_% xmm1) (%_% xmm0) (Imm8 (word 1)) *)
 [0x66; 0x0f; 0x3a; 0xdf; 0xf8; 0xff]; (*AESKEYGENASSIST (%_% xmm15) (%_% xmm0) (Imm8 (word 255)) *)
 [0x66; 0x0f; 0x3a; 0xdf; 0xdc; 0x19]; (*AESKEYGENASSIST (%_% xmm3) (%_% xmm12) (Imm8 (word 25)) *)
 [0x66; 0x0f; 0x3a; 0x0e; 0xd6; 0x00]; (* PBLENDW (%_% xmm2) (%_% xmm6) (Imm8 (word 0)) *)
 [0x66; 0x0f; 0x3a; 0x0e; 0xc7; 0x12]; (* PBLENDW (%_% xmm0) (%_% xmm7) (Imm8 (word 18)) *)
 [0x66; 0x41; 0x0f; 0x3a; 0x0e; 0xc8; 0x38]; (* PBLENDW (%_% xmm1) (%_% xmm8) (Imm8 (word 56)) *)
 [0x66; 0x44; 0x0f; 0x3a; 0x0e; 0xcc; 0x49]; (* PBLENDW (%_% xmm9) (%_% xmm4) (Imm8 (word 73)) *)
 [0x66; 0x44; 0x0f; 0x3a; 0x0e; 0xfb; 0xab]; (* PBLENDW (%_% xmm15) (%_% xmm3) (Imm8 (word 171)) *)
 [0x66; 0x41; 0x0f; 0x3a; 0x0e; 0xee; 0xfe]; (* PBLENDW (%_% xmm5) (%_% xmm14) (Imm8 (word 254)) *)
 [0x66; 0x0f; 0x3a; 0x22; 0xf8; 0x03]; (* PINSRD (%_% xmm7) (% eax) (Imm8 (word 3)) *)
 [0x66; 0x48; 0x0f; 0x3a; 0x22; 0xc0; 0x91];  (* PINSRQ (%_% xmm0) (% rax) (Imm8 (word 145)) *)
 [0x66; 0x44; 0x0f; 0x3a; 0x22; 0xc1; 0x17]; (* PINSRD (%_% xmm8) (% ecx) (Imm8 (word 23)) *)
 [0x66; 0x4c; 0x0f; 0x3a; 0x22; 0xca; 0x76]; (* PINSRQ (%_% xmm9) (% rdx) (Imm8 (word 118)) *)
 [0x66; 0x41; 0x0f; 0x3a; 0x22; 0xd0; 0x19]; (* PINSRD (%_% xmm2) (% r8d) (Imm8 (word 25)) *)
 [0x66; 0x49; 0x0f; 0x3a; 0x22; 0xdf; 0xff]; (* PINSRQ (%_% xmm3) (% r15) (Imm8 (word 255)) *)
 [0x66; 0x45; 0x0f; 0x3a; 0x22; 0xe2; 0x14]; (* PINSRD (%_% xmm12) (% r10d) (Imm8 (word 20)) *)
 [0x66; 0x4d; 0x0f; 0x3a; 0x22; 0xff; 0x42]; (* PINSRQ (%_% xmm15) (% r15) (Imm8 (word 66)) *)
 [0x66; 0x0f; 0x38; 0x00; 0xd4]; (* PSHUFB (%_% xmm2) (%_% xmm4) *)
 [0x66; 0x0f; 0x38; 0x00; 0xf8]; (* PSHUFB (%_% xmm7) (%_% xmm0) *)
 [0x66; 0x41; 0x0f; 0x38; 0x00; 0xd8]; (* PSHUFB (%_% xmm3) (%_% xmm8) *)
 [0x66; 0x45; 0x0f; 0x38; 0x00; 0xc9]; (* PSHUFB (%_% xmm9) (%_% xmm9) *)
 [0x66; 0x44; 0x0f; 0x38; 0x00; 0xf8]; (* PSHUFB (%_% xmm15) (%_% xmm0) *)
 [0x66; 0x0f; 0x70; 0xc9; 0x55]; (*PSHUFD (%_% xmm1) (%_% xmm1) (Imm8 (word 85)) *)
 [0x66; 0x44; 0x0f; 0x70; 0xca; 0x5f]; (*PSHUFD (%_% xmm9) (%_% xmm2) (Imm8 (word 95)) *)
 [0xc5; 0xf9; 0x70; 0xc1; 0x4e]; (* VPSHUFD (%_% xmm0) (%_% xmm1) (Imm8 (word 78)) *)
 [0xc5; 0xf9; 0x70; 0xda; 0x4e]; (* VPSHUFD (%_% xmm3) (%_% xmm2) (Imm8 (word 78)) *)
 [0xc5; 0x79; 0x70; 0xe1; 0x4e]; (* VPSHUFD (%_% xmm12) (%_% xmm1) (Imm8 (word 78)) *)
 [0xc4; 0xc1; 0x79; 0x70; 0xea; 0x4e]; (* VPSHUFD (%_% xmm5) (%_% xmm10) (Imm8 (word 78)) *)
 [0xc5; 0xfd; 0x70; 0xc1; 0x1b]; (* VPSHUFD (%_% ymm0) (%_% ymm1) (Imm8 (word 27)) -- 256-bit lane form *)
 [0xc5; 0x7d; 0x70; 0xd2; 0xe4]; (* VPSHUFD (%_% ymm10) (%_% ymm2) (Imm8 (word 228)) *)
 [0x66; 0x0f; 0xef; 0xd3]; (*PXOR (%_% xmm2) (%_% xmm3) *)
 [0x66; 0x41; 0x0f; 0xef; 0xff]; (*PXOR (%_% xmm7) (%_% xmm15) *)
 [0x66; 0x0f; 0xdb; 0xd3]; (*PAND (%_% xmm2) (%_% xmm3) *)
 [0x66; 0x41; 0x0f; 0xdb; 0xff]; (*PAND (%_% xmm7) (%_% xmm15) *)
 [0x66; 0x0f; 0xfe; 0xd3]; (*PADDD (%_% xmm2) (%_% xmm3) *)
 [0x66; 0x41; 0x0f; 0xfe; 0xff]; (*PADDD (%_% xmm7) (%_% xmm15) *)
 [0x66; 0x0f; 0xd4; 0xd3]; (*PADDQ (%_% xmm2) (%_% xmm3) *)
 [0x66; 0x41; 0x0f; 0xd4; 0xff]; (*PADDQ (%_% xmm7) (%_% xmm15) *)
 [0x66; 0x0f; 0x72; 0xe1; 0x1f]; (*PSRAD (%_% xmm1) (Imm8 (word 31)) *)
 [0x66; 0x41; 0x0f; 0x72; 0xe4; 0x38]; (*PSRAD (%_% xmm12) (Imm8 (word 56)) *)
 [0x66; 0x41; 0x0f; 0x71; 0xd7; 0x00]; (* PSRLW (%_% xmm15) (Imm8 (word 0)) *)
 [0x66; 0x41; 0x0f; 0x71; 0xd6; 0x01]; (* PSRLW (%_% xmm14) (Imm8 (word 1)) *)
 [0x66; 0x41; 0x0f; 0x71; 0xd5; 0x02]; (* PSRLW (%_% xmm13) (Imm8 (word 2)) *)
 [0x66; 0x41; 0x0f; 0x71; 0xd1; 0x0e]; (* PSRLW (%_% xmm9) (Imm8 (word 14)) *)
 [0x66; 0x41; 0x0f; 0x71; 0xd0; 0x0f]; (* PSRLW (%_% xmm8) (Imm8 (word 15)) *)
 [0x66; 0x0f; 0x71; 0xd7; 0x10]; (* PSRLW (%_% xmm7) (Imm8 (word 16)) *)
 [0x66; 0x0f; 0x71; 0xd6; 0x11]; (* PSRLW (%_% xmm6) (Imm8 (word 17)) *)
 [0x66; 0x0f; 0x3a; 0x44; 0xd1; 0x00]; (* PCLMULQDQ (%_% xmm2) (%_% xmm1) (Imm8 (word 0)) *)
 [0x66; 0x0f; 0x3a; 0x44; 0xd9; 0x11]; (* PCLMULQDQ (%_% xmm3) (%_% xmm1) (Imm8 (word 17)) *)
 [0x66; 0x0f; 0x3a; 0x44; 0xe1; 0x10]; (* PCLMULQDQ (%_% xmm4) (%_% xmm1) (Imm8 (word 16)) *)
 [0x66; 0x0f; 0x3a; 0x44; 0xc1; 0x01]; (* PCLMULQDQ (%_% xmm0) (%_% xmm1) (Imm8 (word 1)) *)
 [0x66; 0x45; 0x0f; 0x3a; 0x44; 0xd0; 0x11]; (* PCLMULQDQ (%_% xmm10) (%_% xmm8) (Imm8 (word 17)) *)
 [0x66; 0x0f; 0x73; 0xfc; 0x08]; (* PSLLDQ (%_% xmm4) (Imm8 (word 8)) *)
 [0x66; 0x0f; 0x73; 0xf9; 0x01]; (* PSLLDQ (%_% xmm1) (Imm8 (word 1)) *)
 [0x66; 0x41; 0x0f; 0x73; 0xfc; 0x0f]; (* PSLLDQ (%_% xmm12) (Imm8 (word 15)) *)
 [0x66; 0x0f; 0x73; 0xdd; 0x08]; (* PSRLDQ (%_% xmm5) (Imm8 (word 8)) *)
 [0x66; 0x0f; 0x73; 0xda; 0x04]; (* PSRLDQ (%_% xmm2) (Imm8 (word 4)) *)
 [0x66; 0x41; 0x0f; 0x73; 0xdd; 0x02]; (* PSRLDQ (%_% xmm13) (Imm8 (word 2)) *)
 [0x66; 0x45; 0x0f; 0x66; 0xfe]; (*PCMPGTD (%_% xmm15) (%_% xmm14) *)
 [0x66; 0x0f; 0x66; 0xcb]; (*PCMPGTD (%_% xmm1) (%_% xmm3) *)
 [0x66; 0x0f; 0x65; 0xca]; (* PCMPGTW (%_% xmm1) (%_% xmm2) *)
 [0x66; 0x44; 0x0f; 0x65; 0xfa]; (* PCMPGTW (%_% xmm15) (%_% xmm2) *)
 [0x66; 0x41; 0x0f; 0x65; 0xf8]; (* PCMPGTW (%_% xmm7) (%_% xmm8) *)
 [0x66; 0x45; 0x0f; 0x65; 0xc9]; (* PCMPGTW (%_% xmm9) (%_% xmm9) *)
 [0xc4; 0xe2; 0xf2; 0xf5; 0xc3]; (* PEXT (% rax) (% rcx) (% rbx) *)
 [0xc4; 0xe2; 0x4a; 0xf5; 0xef]; (* PEXT (% ebp) (% esi) (% edi) *)
 [0xc4; 0x62; 0xfa; 0xf5; 0xc3]; (* PEXT (% r8) (% rax) (% rbx) *)
 [0xc4; 0x62; 0x52; 0xf5; 0xe0]; (* PEXT (% r12d) (% ebp) (% eax) *)
 [0xc4; 0x42; 0x8a; 0xf5; 0xfd]; (* PEXT (% r15) (% r14) (% r13) *)
 [0xc4; 0x42; 0x22; 0xf5; 0xe2]; (* PEXT (% r12d) (% r11d) (% r10d) *)
 [0x66; 0x0f; 0xd7; 0xc0]; (* PMOVMSKB (% eax) (%_% xmm0) *)
 [0x66; 0x41; 0x0f; 0xd7; 0xd8]; (* PMOVMSKB (% ebx) (%_% xmm8) *)
 [0x66; 0x41; 0x0f; 0xd7; 0xcc]; (* PMOVMSKB (% ecx) (%_% xmm12) *)
 [0x66; 0x44; 0x0f; 0xd7; 0xc1]; (* PMOVMSKB (% r8d) (%_% xmm1) *)
 [0x66; 0x45; 0x0f; 0xd7; 0xd1]; (* PMOVMSKB (% r10d) (%_% xmm9) *)
 [0x66; 0x45; 0x0f; 0xd7; 0xf3]; (* PMOVMSKB (% r14d) (%_% xmm11) *)
 [0x66; 0x90]; (* NOP *)
 [0x0f; 0x1f; 0x4f; 0x00]; (* NOP_N (Memop Doubleword (%% (rdi,0))) *)
 [0x66; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00]; (* NOP_N (Memop Word (%%%% (rax,0,rax))) *)
 [0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00]; (* NOP_N (Memop Word (%%%% (rax,0,rax))) *)
 [0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00]; (* NOP_N (Memop Word (%%%% (rax,0,rax))) *)
 [0xc5; 0xf9; 0x6e; 0xc0];  (* VMOVD (%_% xmm0) (% eax) *)
 [0xc5; 0xf9; 0x6e; 0xcb];  (* VMOVD (%_% xmm1) (% ebx) *)
 [0xc5; 0x79; 0x7e; 0xf1];  (* VMOVD (% ecx) (%_% xmm14) *)
 [0xc5; 0x79; 0x7e; 0xfa];  (* VMOVD (% edx) (%_% xmm15) *)
 [0xc4; 0xc1; 0xf9; 0x6e; 0xd0]; (* VMOVQ (%_% xmm2) (% r8) *)
 [0xc4; 0xc1; 0xf9; 0x6e; 0xd9]; (* VMOVQ (%_% xmm3) (% r9) *)
 [0xc4; 0x41; 0xf9; 0x7e; 0xe6]; (* VMOVQ (% r14) (%_% xmm12) *)
 [0xc4; 0x41; 0xf9; 0x7e; 0xef]; (* VMOVQ (% r15) (%_% xmm13) *)
 [0xc5; 0xfa; 0x7e; 0xca]; (* VMOVQ (%_% xmm2) (%_% xmm1) *)
 [0xc5; 0xf9; 0x6f; 0xca]; (* VMOVDQA xmm1, xmm2 *)
 [0xc5; 0xf9; 0x6f; 0xd3]; (* VMOVDQA xmm2, xmm3 *)
 [0xc5; 0xf9; 0x6f; 0xdc]; (* VMOVDQA xmm3, xmm4 *)
 [0xc5; 0xf9; 0x7f; 0xd1]; (* VMOVDQA xmm1, xmm2 *)
 [0xc5; 0xf9; 0x7f; 0xda]; (* VMOVDQA xmm2, xmm3 *)
 [0xc5; 0xfd; 0x6f; 0xca]; (* VMOVDQA ymm1, ymm2 *)
 [0xc5; 0xfd; 0x6f; 0xd3]; (* VMOVDQA ymm2, ymm3 *)
 [0xc5; 0xfd; 0x6f; 0xdc]; (* VMOVDQA ymm3, ymm4 *)
 [0xc5; 0xfd; 0x7f; 0xd1]; (* VMOVDQA ymm1, ymm2 *)
 [0xc5; 0xfd; 0x7f; 0xda]; (* VMOVDQA ymm2, ymm3 *)
 [0xc5; 0xfa; 0x6f; 0xca];       (* VMOVDQU (%_% xmm1) (%_% xmm2)   *)
 [0xc4; 0x41; 0x7e; 0x6f; 0xfe]; (* VMOVDQU (%_% ymm15) (%_% ymm14) *)
 [0xc5; 0xfa; 0x6f; 0xff];       (* VMOVDQU (%_% xmm7) (%_% xmm7)   *)
 [0xc4; 0x41; 0x7e; 0x6f; 0xc0]; (* VMOVDQU (%_% ymm8) (%_% ymm8)   *)
 [0xc5; 0x7a; 0x7f; 0xe8];       (* VMOVDQU (%_% xmm0) (%_% xmm13)  *)
 [0xc5; 0x7e; 0x7f; 0xff];       (* VMOVDQU (%_% ymm7) (%_% ymm15)  *)
 [0xc4; 0x41; 0x79; 0x6f; 0xc1]; (* VMOVDQA xmm8, xmm9 *)
 [0xc4; 0x41; 0x7d; 0x6f; 0xca]; (* VMOVDQA ymm8, ymm10 *)
 [0xc5; 0xfe; 0x12; 0xc1]; (* VMOVSLDUP ymm0, ymm1 *)
 [0xc5; 0xfe; 0x12; 0xca]; (* VMOVSLDUP ymm1, ymm2 *)
 [0xc5; 0xfe; 0x12; 0xd3]; (* VMOVSLDUP ymm2, ymm3 *)
 [0xc5; 0xfe; 0x12; 0xdc]; (* VMOVSLDUP ymm3, ymm4 *)
 [0xc4; 0x41; 0x7e; 0x12; 0xc1]; (* VMOVSLDUP ymm8, ymm9 *)
 [0xc4; 0x41; 0x7e; 0x12; 0xd3]; (* VMOVSLDUP ymm10, ymm11 *)
 [0xc4; 0x41; 0x7e; 0x12; 0xe5]; (* VMOVSLDUP ymm12, ymm13 *)
 [0xc4; 0x41; 0x7e; 0x12; 0xf7]; (* VMOVSLDUP ymm14, ymm15 *)
 [0xc5; 0xfa; 0x12; 0xc1]; (* VMOVSLDUP xmm0, xmm1 *)
 [0xc5; 0xfa; 0x12; 0xca]; (* VMOVSLDUP xmm1, xmm2 *)
 [0xc5; 0xfa; 0x12; 0xd3]; (* VMOVSLDUP xmm2, xmm3 *)
 [0xc5; 0xfa; 0x12; 0xdc]; (* VMOVSLDUP xmm3, xmm4 *)
 [0xc4; 0x41; 0x7a; 0x12; 0xc1]; (* VMOVSLDUP xmm8, xmm9 *)
 [0xc4; 0x41; 0x7a; 0x12; 0xd3]; (* VMOVSLDUP xmm10, xmm11 *)
 [0xc4; 0x41; 0x7a; 0x12; 0xe5]; (* VMOVSLDUP xmm12, xmm13 *)
 [0xc4; 0x41; 0x7a; 0x12; 0xf7]; (* VMOVSLDUP xmm14, xmm15 *)
 [0xc5; 0xfe; 0x16; 0xc1]; (* VMOVSHDUP ymm0, ymm1 *)
 [0xc5; 0xfe; 0x16; 0xca]; (* VMOVSHDUP ymm1, ymm2 *)
 [0xc5; 0xfe; 0x16; 0xd3]; (* VMOVSHDUP ymm2, ymm3 *)
 [0xc5; 0xfe; 0x16; 0xdc]; (* VMOVSHDUP ymm3, ymm4 *)
 [0xc4; 0x41; 0x7e; 0x16; 0xc1]; (* VMOVSHDUP ymm8, ymm9 *)
 [0xc4; 0x41; 0x7e; 0x16; 0xd3]; (* VMOVSHDUP ymm10, ymm11 *)
 [0xc4; 0x41; 0x7e; 0x16; 0xe5]; (* VMOVSHDUP ymm12, ymm13 *)
 [0xc4; 0x41; 0x7e; 0x16; 0xf7]; (* VMOVSHDUP ymm14, ymm15 *)
 [0xc5; 0xfd; 0xfe; 0xc1]; (* VPADDD ymm0, ymm0, ymm1 *)
 [0xc5; 0xf5; 0xfe; 0xca]; (* VPADDD ymm1, ymm1, ymm2 *)
 [0xc5; 0xed; 0xfe; 0xd3]; (* VPADDD ymm2, ymm2, ymm3 *)
 [0xc5; 0xe5; 0xfe; 0xdc]; (* VPADDD ymm3, ymm3, ymm4 *)
 [0xc5; 0xe9; 0xfe; 0xcb]; (* VPADDD (%_% xmm1) (%_% xmm2) (%_% xmm3) *)
 [0xc5; 0xf9; 0xfe; 0xff]; (* VPADDD (%_% xmm7) (%_% xmm0) (%_% xmm7) *)
 [0xc4; 0x41; 0x7d; 0xfe; 0xc1]; (* VPADDD ymm8, ymm8, ymm9 *)
 [0xc4; 0x41; 0x6d; 0xfe; 0xd3]; (* VPADDD ymm10, ymm10, ymm11 *)
 [0xc4; 0x41; 0x5d; 0xfe; 0xe5]; (* VPADDD ymm12, ymm12, ymm13 *)
 [0xc4; 0x41; 0x4d; 0xfe; 0xf7]; (* VPADDD ymm14, ymm14, ymm15 *)
 [0xc4; 0x41; 0x19; 0xfe; 0xdd]; (* VPADDD (%_% xmm11) (%_% xmm12) (%_% xmm13) *)
 [0xc4; 0x41; 0x11; 0xfe; 0xfc]; (* VPADDD (%_% xmm15) (%_% xmm13) (%_% xmm12) *)
 [0xC5; 0xFD; 0xFC; 0xC1];        (* VPADDB ymm0, ymm0, ymm1 *)
 [0xC5; 0xE5; 0xFC; 0xDC];        (* VPADDB ymm3, ymm3, ymm4 *)
 [0xC4; 0x41; 0x3D; 0xFC; 0xC1];  (* VPADDB ymm8, ymm8, ymm9 *)
 [0xC4; 0x41; 0x0D; 0xFC; 0xF7];  (* VPADDB ymm14, ymm14, ymm15 *)
 [0xC5; 0xE9; 0xFC; 0xCB];        (* VPADDB xmm1, xmm2, xmm3 *)
 [0xC4; 0x41; 0x19; 0xFC; 0xDD];  (* VPADDB xmm11, xmm12, xmm13 *)
 [0xC5; 0xD5; 0xFC; 0xD7];        (* VPADDB ymm2, ymm5, ymm7 *)
 [0xC4; 0x41; 0x2D; 0xFC; 0xE3];  (* VPADDB ymm12, ymm10, ymm11 *)
 [0xc5; 0xfd; 0x66; 0xc1]; (* VPCMPGTD ymm0, ymm0, ymm1 *)
 [0xc5; 0xf5; 0x66; 0xca]; (* VPCMPGTD ymm1, ymm1, ymm2 *)
 [0xc5; 0xed; 0x66; 0xd3]; (* VPCMPGTD ymm2, ymm2, ymm3 *)
 [0xc5; 0xe5; 0x66; 0xdc]; (* VPCMPGTD ymm3, ymm3, ymm4 *)
 [0xc5; 0xf9; 0x66; 0xc1]; (* VPCMPGTD xmm0, xmm0, xmm1 *)
 [0xc5; 0xf1; 0x66; 0xca]; (* VPCMPGTD xmm1, xmm1, xmm2 *)
 [0xc5; 0xe9; 0x66; 0xd3]; (* VPCMPGTD xmm2, xmm2, xmm3 *)
 [0xc5; 0xe1; 0x66; 0xdc]; (* VPCMPGTD xmm3, xmm3, xmm4 *)
 [0xc4; 0x41; 0x3d; 0x66; 0xc1]; (* VPCMPGTD ymm8, ymm8, ymm9 *)
 [0xc4; 0x41; 0x2d; 0x66; 0xd3]; (* VPCMPGTD ymm10, ymm10, ymm11 *)
 [0xc4; 0x41; 0x1d; 0x66; 0xe5]; (* VPCMPGTD ymm12, ymm12, ymm13 *)
 [0xc4; 0x41; 0x0d; 0x66; 0xf7]; (* VPCMPGTD ymm14, ymm14, ymm15 *)
 [0xc4; 0x41; 0x39; 0x66; 0xc1]; (* VPCMPGTD xmm8, xmm8, xmm9 *)
 [0xc4; 0x41; 0x29; 0x66; 0xd3]; (* VPCMPGTD xmm10, xmm10, xmm11 *)
 [0xc4; 0x41; 0x19; 0x66; 0xe5]; (* VPCMPGTD xmm12, xmm12, xmm13 *)
 [0xc4; 0x41; 0x09; 0x66; 0xf7]; (* VPCMPGTD xmm14, xmm14, xmm15 *)
 [0xc5; 0xfd; 0x65; 0xc1]; (* VPCMPGTW ymm0, ymm0, ymm1 *)
 [0xc5; 0xf5; 0x65; 0xca]; (* VPCMPGTW ymm1, ymm1, ymm2 *)
 [0xc5; 0xed; 0x65; 0xd3]; (* VPCMPGTW ymm2, ymm2, ymm3 *)
 [0xc5; 0xe5; 0x65; 0xdc]; (* VPCMPGTW ymm3, ymm3, ymm4 *)
 [0xc5; 0xf9; 0x65; 0xc1]; (* VPCMPGTW xmm0, xmm0, xmm1 *)
 [0xc5; 0xf1; 0x65; 0xca]; (* VPCMPGTW xmm1, xmm1, xmm2 *)
 [0xc5; 0xe9; 0x65; 0xd3]; (* VPCMPGTW xmm2, xmm2, xmm3 *)
 [0xc5; 0xe1; 0x65; 0xdc]; (* VPCMPGTW xmm3, xmm3, xmm4 *)
 [0xc4; 0x41; 0x3d; 0x65; 0xc1]; (* VPCMPGTW ymm8, ymm8, ymm9 *)
 [0xc4; 0x41; 0x2d; 0x65; 0xd3]; (* VPCMPGTW ymm10, ymm10, ymm11 *)
 [0xc4; 0x41; 0x1d; 0x65; 0xe5]; (* VPCMPGTW ymm12, ymm12, ymm13 *)
 [0xc4; 0x41; 0x0d; 0x65; 0xf7]; (* VPCMPGTW ymm14, ymm14, ymm15 *)
 [0xc4; 0x41; 0x39; 0x65; 0xc1]; (* VPCMPGTW xmm8, xmm8, xmm9 *)
 [0xc4; 0x41; 0x29; 0x65; 0xd3]; (* VPCMPGTW xmm10, xmm10, xmm11 *)
 [0xc4; 0x41; 0x19; 0x65; 0xe5]; (* VPCMPGTW xmm12, xmm12, xmm13 *)
 [0xc4; 0x41; 0x09; 0x65; 0xf7]; (* VPCMPGTW xmm14, xmm14, xmm15 *)
 [0xc5; 0xfd; 0x75; 0xc1]; (* VPCMPEQW ymm0, ymm0, ymm1 *)
 [0xc5; 0xf5; 0x75; 0xca]; (* VPCMPEQW ymm1, ymm1, ymm2 *)
 [0xc5; 0xed; 0x75; 0xd3]; (* VPCMPEQW ymm2, ymm2, ymm3 *)
 [0xc5; 0xe5; 0x75; 0xdc]; (* VPCMPEQW ymm3, ymm3, ymm4 *)
 [0xc5; 0xf9; 0x75; 0xc1]; (* VPCMPEQW xmm0, xmm0, xmm1 *)
 [0xc5; 0xf1; 0x75; 0xca]; (* VPCMPEQW xmm1, xmm1, xmm2 *)
 [0xc5; 0xe9; 0x75; 0xd3]; (* VPCMPEQW xmm2, xmm2, xmm3 *)
 [0xc5; 0xe1; 0x75; 0xdc]; (* VPCMPEQW xmm3, xmm3, xmm4 *)
 [0xc4; 0x41; 0x3d; 0x75; 0xc1]; (* VPCMPEQW ymm8, ymm8, ymm9 *)
 [0xc4; 0x41; 0x2d; 0x75; 0xd3]; (* VPCMPEQW ymm10, ymm10, ymm11 *)
 [0xc4; 0x41; 0x1d; 0x75; 0xe5]; (* VPCMPEQW ymm12, ymm12, ymm13 *)
 [0xc4; 0x41; 0x0d; 0x75; 0xf7]; (* VPCMPEQW ymm14, ymm14, ymm15 *)
 [0xc4; 0x41; 0x39; 0x75; 0xc1]; (* VPCMPEQW xmm8, xmm8, xmm9 *)
 [0xc4; 0x41; 0x29; 0x75; 0xd3]; (* VPCMPEQW xmm10, xmm10, xmm11 *)
 [0xc4; 0x41; 0x19; 0x75; 0xe5]; (* VPCMPEQW xmm12, xmm12, xmm13 *)
 [0xc4; 0x41; 0x09; 0x75; 0xf7]; (* VPCMPEQW xmm14, xmm14, xmm15 *)
 (* Equal sources, so every lane is equal and the result is all ones *)
 [0xc5; 0xed; 0x75; 0xca]; (* VPCMPEQW ymm1, ymm2, ymm2 *)
 [0xc5; 0xe9; 0x75; 0xca]; (* VPCMPEQW xmm1, xmm2, xmm2 *)
 [0xc5; 0xe5; 0x75; 0xdb]; (* VPCMPEQW ymm3, ymm3, ymm3 *)
 [0xc4; 0x41; 0x2d; 0x75; 0xca]; (* VPCMPEQW ymm9, ymm10, ymm10 *)
 [0xc4; 0x41; 0x29; 0x75; 0xca]; (* VPCMPEQW xmm9, xmm10, xmm10 *)
 [0xc5; 0xfd; 0xfa; 0xc1]; (* VPSUBD ymm0, ymm0, ymm1 *)
 [0xc5; 0xf5; 0xfa; 0xca]; (* VPSUBD ymm1, ymm1, ymm2 *)
 [0xc5; 0xed; 0xfa; 0xd3]; (* VPSUBD ymm2, ymm2, ymm3 *)
 [0xc5; 0xe5; 0xfa; 0xdc]; (* VPSUBD ymm3, ymm3, ymm4 *)
 [0xc5; 0xf9; 0xfa; 0xc1]; (* VPSUBD xmm0, xmm0, xmm1 *)
 [0xc5; 0xf1; 0xfa; 0xca]; (* VPSUBD xmm1, xmm1, xmm2 *)
 [0xc5; 0xe9; 0xfa; 0xd3]; (* VPSUBD xmm2, xmm2, xmm3 *)
 [0xc5; 0xe1; 0xfa; 0xdc]; (* VPSUBD xmm3, xmm3, xmm4 *)
 [0xc4; 0x41; 0x7d; 0xfa; 0xc1]; (* VPSUBD ymm8, ymm8, ymm9 *)
 [0xc4; 0x41; 0x6d; 0xfa; 0xd3]; (* VPSUBD ymm10, ymm10, ymm11 *)
 [0xc4; 0x41; 0x5d; 0xfa; 0xe5]; (* VPSUBD ymm12, ymm12, ymm13 *)
 [0xc4; 0x41; 0x4d; 0xfa; 0xf7]; (* VPSUBD ymm14, ymm14, ymm15 *)
 [0xc4; 0x41; 0x39; 0xfa; 0xc1]; (* VPSUBD xmm8, xmm8, xmm9 *)
 [0xc4; 0x41; 0x29; 0xfa; 0xd3]; (* VPSUBD xmm10, xmm10, xmm11 *)
 [0xc4; 0x41; 0x19; 0xfa; 0xe5]; (* VPSUBD xmm12, xmm12, xmm13 *)
 [0xc4; 0x41; 0x09; 0xfa; 0xf7]; (* VPSUBD xmm14, xmm14, xmm15 *)
 [0xc5; 0xfd; 0xfb; 0xc1]; (* VPSUBQ ymm0, ymm0, ymm1 *)
 [0xc5; 0xf5; 0xfb; 0xca]; (* VPSUBQ ymm1, ymm1, ymm2 *)
 [0xc5; 0xed; 0xfb; 0xd3]; (* VPSUBQ ymm2, ymm2, ymm3 *)
 [0xc5; 0xe5; 0xfb; 0xdc]; (* VPSUBQ ymm3, ymm3, ymm4 *)
 [0xc5; 0xf9; 0xfb; 0xc1]; (* VPSUBQ xmm0, xmm0, xmm1 *)
 [0xc5; 0xf1; 0xfb; 0xca]; (* VPSUBQ xmm1, xmm1, xmm2 *)
 [0xc5; 0xe9; 0xfb; 0xd3]; (* VPSUBQ xmm2, xmm2, xmm3 *)
 [0xc5; 0xe1; 0xfb; 0xdc]; (* VPSUBQ xmm3, xmm3, xmm4 *)
 [0xc4; 0x41; 0x3d; 0xfb; 0xc1]; (* VPSUBQ ymm8, ymm8, ymm9 *)
 [0xc4; 0x41; 0x2d; 0xfb; 0xd3]; (* VPSUBQ ymm10, ymm10, ymm11 *)
 [0xc4; 0x41; 0x1d; 0xfb; 0xe5]; (* VPSUBQ ymm12, ymm12, ymm13 *)
 [0xc4; 0x41; 0x0d; 0xfb; 0xf7]; (* VPSUBQ ymm14, ymm14, ymm15 *)
 [0xc4; 0x41; 0x39; 0xfb; 0xc1]; (* VPSUBQ xmm8, xmm8, xmm9 *)
 [0xc4; 0x41; 0x29; 0xfb; 0xd3]; (* VPSUBQ xmm10, xmm10, xmm11 *)
 [0xc4; 0x41; 0x19; 0xfb; 0xe5]; (* VPSUBQ xmm12, xmm12, xmm13 *)
 [0xc4; 0x41; 0x09; 0xfb; 0xf7]; (* VPSUBQ xmm14, xmm14, xmm15 *)
 [0xc5; 0x81; 0xf9; 0xf6]; (* VPSUBW (%_% xmm6) (%_% xmm15) (%_% xmm6) *)
 [0xc5; 0x85; 0xf9; 0xf6]; (* VPSUBW (%_% ymm6) (%_% ymm15) (%_% ymm6) *)
 [0xc5; 0x45; 0xfd; 0xd9]; (* VPADDW (%_% ymm11) (%_% ymm7) (%_% ymm11) *)
 [0xc5; 0x41; 0xfd; 0xd9]; (* VPADDW (%_% ymm11) (%_% ymm7) (%_% ymm11) *)
 [0xc4; 0xe3; 0x7d; 0x02; 0xc1; 0xff]; (* VPBLENDD ymm0, ymm0, ymm1, 0xff *)
 [0xc4; 0xe3; 0x75; 0x02; 0xca; 0x00]; (* VPBLENDD ymm1, ymm1, ymm2, 0x00 *)
 [0xc4; 0xe3; 0x6d; 0x02; 0xd3; 0x55]; (* VPBLENDD ymm2, ymm2, ymm3, 0x55 *)
 [0xc4; 0xe3; 0x65; 0x02; 0xdc; 0xaa]; (* VPBLENDD ymm3, ymm3, ymm4, 0xaa *)
 [0xc4; 0xe3; 0x5d; 0x02; 0xe5; 0x0f]; (* VPBLENDD ymm4, ymm4, ymm5, 0x0f *)
 [0xc4; 0xe3; 0x55; 0x02; 0xee; 0xf0]; (* VPBLENDD ymm5, ymm5, ymm6, 0xf0 *)
 [0xc4; 0x43; 0x7d; 0x02; 0xc1; 0xf0]; (* VPBLENDD ymm8, ymm8, ymm9, 0xf0 *)
 [0xc4; 0x43; 0x5d; 0x02; 0xd3; 0x33]; (* VPBLENDD ymm10, ymm10, ymm11, 0x33 *)
 [0xc4; 0x43; 0x3d; 0x02; 0xe5; 0xcc]; (* VPBLENDD ymm12, ymm12, ymm13, 0xcc *)
 [0xc4; 0x43; 0x1d; 0x02; 0xf7; 0x3c]; (* VPBLENDD ymm14, ymm14, ymm15, 0x3c *)
 [0xc4; 0xe3; 0x79; 0x02; 0xc1; 0x0f]; (* VPBLENDD xmm0, xmm0, xmm1, 0x0f *)
 [0xc4; 0xe3; 0x71; 0x02; 0xca; 0x00]; (* VPBLENDD xmm1, xmm1, xmm2, 0x00 *)
 [0xc4; 0xe3; 0x69; 0x02; 0xd3; 0x05]; (* VPBLENDD xmm2, xmm2, xmm3, 0x05 *)
 [0xc4; 0xe3; 0x61; 0x02; 0xdc; 0x0a]; (* VPBLENDD xmm3, xmm3, xmm4, 0x0a *)
 [0xc4; 0x43; 0x39; 0x02; 0xc1; 0x0a]; (* VPBLENDD xmm8, xmm8, xmm9, 0x0a *)
 [0xc4; 0x43; 0x59; 0x02; 0xd3; 0x0c]; (* VPBLENDD xmm10, xmm10, xmm11, 0x0c *)
 [0xc4; 0x43; 0x19; 0x02; 0xe5; 0x06]; (* VPBLENDD xmm12, xmm12, xmm13, 0x06 *)
 [0xc4; 0x43; 0x09; 0x02; 0xf7; 0x03]; (* VPBLENDD xmm14, xmm14, xmm15, 0x03 *)
 [0xc4; 0xc3; 0x69; 0x0e; 0xcf; 0x13]; (* VPBLENDW (%_% xmm1) (%_% xmm2) (%_% xmm15) (Imm8 (word 19)) *)
 [0xc4; 0xc3; 0x5d; 0x0e; 0xde; 0x1b]; (* VPBLENDW (%_% ymm3) (%_% ymm4) (%_% ymm14) (Imm8 (word 27)) *)
 [0xc4; 0x43; 0x19; 0x0e; 0xd5; 0x00]; (* VPBLENDW (%_% xmm10) (%_% xmm12) (%_% xmm13) (Imm8 (word 0)) *)
 [0xc4; 0x43; 0x0d; 0x0e; 0xff; 0xff]; (* VPBLENDW (%_% ymm15) (%_% ymm14) (%_% ymm15) (Imm8 (word 255)) *)
 [0xc4; 0xe3; 0x49; 0x0e; 0xfd; 0xde]; (* VPBLENDW (%_% xmm7) (%_% xmm6) (%_% xmm5) (Imm8 (word 222)) *)
 [0xc4; 0x43; 0x3d; 0x0e; 0xcf; 0x65]; (* VPBLENDW (%_% ymm9) (%_% ymm8) (%_% ymm15) (Imm8 (word 101)) *)
 [0xc4; 0xe2; 0x79; 0x58; 0xc1]; (* VPBROADCASTD xmm0, xmm1 *)
 [0xc4; 0xe2; 0x79; 0x58; 0xca]; (* VPBROADCASTD xmm1, xmm2 *)
 [0xc4; 0xe2; 0x7d; 0x58; 0xd3]; (* VPBROADCASTD ymm2, xmm3 *)
 [0xc4; 0x42; 0x7d; 0x58; 0xe5]; (* VPBROADCASTD ymm12, xmm13 *)
 [0xc4; 0x42; 0x79; 0x58; 0xc1]; (* VPBROADCASTD xmm8, xmm9 *)
 [0xc4; 0x42; 0x79; 0x58; 0xd3]; (* VPBROADCASTD xmm10, xmm11 *)
 [0xc4; 0xe2; 0x79; 0x58; 0xfc]; (* VPBROADCASTD xmm7, xmm4 *)
 [0xc4; 0x62; 0x79; 0x58; 0xef]; (* VPBROADCASTD xmm13, xmm7 *)
 [0xc4; 0xe2; 0x7d; 0x59; 0xc1]; (* VPBROADCASTQ ymm0, xmm1 *)
 [0xc4; 0xe2; 0x7d; 0x59; 0xca]; (* VPBROADCASTQ ymm1, xmm2 *)
 [0xc4; 0xe2; 0x7d; 0x59; 0xd3]; (* VPBROADCASTQ ymm2, xmm3 *)
 [0xc4; 0xe2; 0x7d; 0x59; 0xdc]; (* VPBROADCASTQ ymm3, xmm4 *)
 [0xc4; 0x62; 0x7d; 0x59; 0xc1]; (* VPBROADCASTQ ymm8, xmm9 *)
 [0xc4; 0x62; 0x7d; 0x59; 0xd3]; (* VPBROADCASTQ ymm10, xmm11 *)
 [0xc4; 0x62; 0x7d; 0x59; 0xe5]; (* VPBROADCASTQ ymm12, xmm13 *)
 [0xc4; 0x62; 0x7d; 0x59; 0xf7]; (* VPBROADCASTQ ymm14, xmm15 *)
 [0xc4; 0xe2; 0x79; 0x59; 0xc1]; (* VPBROADCASTQ xmm0, xmm1 *)
 [0xc4; 0xe2; 0x79; 0x59; 0xca]; (* VPBROADCASTQ xmm1, xmm2 *)
 [0xc4; 0xe2; 0x79; 0x59; 0xd3]; (* VPBROADCASTQ xmm2, xmm3 *)
 [0xc4; 0xe2; 0x79; 0x59; 0xdc]; (* VPBROADCASTQ xmm3, xmm4 *)
 [0xc4; 0x62; 0x79; 0x59; 0xc1]; (* VPBROADCASTQ xmm8, xmm9 *)
 [0xc4; 0x62; 0x79; 0x59; 0xd3]; (* VPBROADCASTQ xmm10, xmm11 *)
 [0xc4; 0x62; 0x79; 0x59; 0xe5]; (* VPBROADCASTQ xmm12, xmm13 *)
 [0xc4; 0x62; 0x79; 0x59; 0xf7]; (* VPBROADCASTQ xmm14, xmm15 *)
 [0xc4; 0xe2; 0x79; 0x79; 0xc1]; (* VPBROADCASTW xmm0, xmm1 *)
 [0xc4; 0xe2; 0x79; 0x79; 0xca]; (* VPBROADCASTW xmm1, xmm2 *)
 [0xc4; 0xe2; 0x7d; 0x79; 0xd3]; (* VPBROADCASTW ymm2, xmm3 *)
 [0xc4; 0x42; 0x7d; 0x79; 0xe5]; (* VPBROADCASTW ymm12, xmm13 *)
 [0xc4; 0xe2; 0x7d; 0x79; 0xf6]; (* VPBROADCASTW ymm6, xmm6 *)
 [0xc4; 0xe2; 0x7d; 0x79; 0xff]; (* VPBROADCASTW ymm7, xmm7 *)
 [0xc4; 0x42; 0x79; 0x79; 0xc1]; (* VPBROADCASTW xmm8, xmm9 *)
 [0xc4; 0x62; 0x79; 0x79; 0xef]; (* VPBROADCASTW xmm13, xmm7 *)
 [0xc4; 0xc2; 0x5d; 0x36; 0xde]; (* VPERMD (%_% ymm3) (%_% ymm4) (%_% ymm14) *)
 [0xc4; 0xe2; 0x75; 0x36; 0xc2]; (* VPERMD (%_% ymm0) (%_% ymm1) (%_% ymm2) *)
 [0xc4; 0xc2; 0x45; 0x36; 0xe8]; (* VPERMD (%_% ymm5) (%_% ymm7) (%_% ymm8) *)
 [0xc4; 0xc2; 0x35; 0x36; 0xf2]; (* VPERMD (%_% ymm6) (%_% ymm9) (%_% ymm10) *)
 [0xc4; 0xc2; 0x1d; 0x36; 0xc3]; (* VPERMD (%_% ymm0) (%_% ymm12) (%_% ymm11) *)
 [0xc4; 0x42; 0x0d; 0x36; 0xfd]; (* VPERMD (%_% ymm15) (%_% ymm14) (%_% ymm13) *)
 [0xc4; 0xe3; 0xfd; 0x00; 0xc1; 0x4e]; (* VPERMQ ymm0, ymm1, 0x4e *)
 [0xc4; 0xe3; 0xfd; 0x00; 0xd2; 0x1b]; (* VPERMQ ymm2, ymm2, 0x1b *)
 [0xc4; 0xe3; 0xfd; 0x00; 0xdb; 0x93]; (* VPERMQ ymm3, ymm3, 0x93 *)
 [0xc4; 0x43; 0xfd; 0x00; 0xc1; 0x27]; (* VPERMQ ymm8, ymm9, 0x27 *)
 [0xc4; 0x43; 0xfd; 0x00; 0xd3; 0xe4]; (* VPERMQ ymm10, ymm11, 0xe4 *)
 [0xc4; 0x43; 0xfd; 0x00; 0xe5; 0x72]; (* VPERMQ ymm12, ymm13, 0x72 *)
 [0xc4; 0x43; 0xfd; 0x00; 0xf7; 0x39]; (* VPERMQ ymm14, ymm15, 0x39 *)
 [0xc4; 0xe3; 0xfd; 0x00; 0xc0; 0x00]; (* VPERMQ ymm0, ymm0, 0x00 (identity) *)
 [0xc4; 0xe3; 0xfd; 0x00; 0xc9; 0xff]; (* VPERMQ ymm1, ymm1, 0xff (all from q3) *)
 [0xc4; 0xe3; 0x75; 0x46; 0xd3; 0x20]; (* VPERM2I128 ymm2, ymm1, ymm3, 0x20 *)
 [0xc4; 0xe3; 0x6d; 0x46; 0xe4; 0x31]; (* VPERM2I128 ymm4, ymm2, ymm4, 0x31 *)
 [0xc4; 0xe3; 0x65; 0x46; 0xed; 0x02]; (* VPERM2I128 ymm5, ymm3, ymm5, 0x02 *)
 [0xc4; 0x43; 0x3d; 0x46; 0xc1; 0x13]; (* VPERM2I128 ymm8, ymm8, ymm9, 0x13 *)
 [0xc4; 0x43; 0x2d; 0x46; 0xd3; 0x30]; (* VPERM2I128 ymm10, ymm10, ymm11, 0x30 *)
 [0xc4; 0x43; 0x1d; 0x46; 0xe5; 0x21]; (* VPERM2I128 ymm12, ymm12, ymm13, 0x21 *)
 [0xc4; 0x43; 0x0d; 0x46; 0xf7; 0x12]; (* VPERM2I128 ymm14, ymm14, ymm15, 0x12 *)
 [0xc4; 0xe3; 0x7d; 0x46; 0xc0; 0x00]; (* VPERM2I128 ymm0, ymm0, ymm0, 0x00 (identity) *)
 [0xc4; 0xe3; 0x75; 0x46; 0xca; 0x01]; (* VPERM2I128 ymm1, ymm1, ymm2, 0x01 (swap lanes) *)
 [0xc4; 0xe3; 0x75; 0x46; 0xd3; 0x08]; (* VPERM2I128 ymm2, ymm1, ymm3, 0x08 (zero low lane) *)
 [0xc4; 0xe3; 0x6d; 0x46; 0xe4; 0x18]; (* VPERM2I128 ymm4, ymm2, ymm4, 0x18 (zero high lane) *)
 [0xc4; 0xe3; 0x65; 0x46; 0xed; 0x88]; (* VPERM2I128 ymm5, ymm3, ymm5, 0x88 (zero both lanes) *)
 [0xc4; 0xe3; 0x41; 0x22; 0xf8; 0x03]; (* VPINSRD xmm7, xmm7, eax, 0x3  *)
 [0xc4; 0xe3; 0xf9; 0x22; 0xc0; 0x91]; (* VPINSRQ xmm0, xmm0, rax, 0x91 *)
 [0xc4; 0x63; 0x39; 0x22; 0xc1; 0x17]; (* VPINSRD xmm8, xmm8, ecx, 0x17 *)
 [0xc4; 0x63; 0xb1; 0x22; 0xca; 0x76]; (* VPINSRQ xmm9, xmm9, rdx, 0x76 *)
 [0xc4; 0xc3; 0x69; 0x22; 0xd0; 0x19]; (* VPINSRD xmm2, xmm2, r8d, 0x19 *)
 [0xc4; 0xc3; 0xe1; 0x22; 0xdf; 0xff]; (* VPINSRQ xmm3, xmm3, r15, 0xff *)
 [0xc4; 0xc3; 0x69; 0x22; 0xc8; 0xff]; (* VPINSRD (%_% xmm1) (%_% xmm2) (% r8d) (Imm8 (word 255)) *)
 [0xc4; 0x63; 0x79; 0x22; 0xf0; 0x0c]; (* VPINSRD (%_% xmm14) (%_% xmm0) (% eax) (Imm8 (word 12)) *)
 [0xc4; 0xe3; 0x99; 0x22; 0xf1; 0x0b]; (* VPINSRQ (%_% xmm6) (%_% xmm12) (% rcx) (Imm8 (word 11)) *)
 [0xc4; 0x43; 0xe1; 0x22; 0xc4; 0x05]; (* VPINSRQ (%_% xmm8) (%_% xmm3) (% r12) (Imm8 (word 5)) *)
 [0xc5; 0xf9; 0xc4; 0xc0; 0x03]; (* VPINSRW xmm0, xmm0, eax, 0x3 *)
 [0xc5; 0xc1; 0xc4; 0xf9; 0x05]; (* VPINSRW xmm7, xmm7, ecx, 0x5 *)
 [0xc5; 0x39; 0xc4; 0xc2; 0x07]; (* VPINSRW xmm8, xmm8, edx, 0x7 *)
 [0xc5; 0xe9; 0xc4; 0xcb; 0x00]; (* VPINSRW xmm1, xmm2, ebx, 0x0 *)
 [0xc4; 0xe2; 0x7d; 0x47; 0xc1]; (* VPSLLVD ymm0, ymm0, ymm1 *)
 [0xc4; 0xe2; 0x45; 0x47; 0xfa]; (* VPSLLVD ymm7, ymm7, ymm2 *)
 [0xc4; 0x42; 0x3d; 0x47; 0xc1]; (* VPSLLVD ymm8, ymm8, ymm9 *)
 [0xc4; 0xe2; 0x6d; 0x47; 0xcb]; (* VPSLLVD ymm1, ymm2, ymm3 *)
 [0xc4; 0xe2; 0x79; 0x47; 0xc1]; (* VPSLLVD xmm0, xmm0, xmm1 *)
 [0xc4; 0xe2; 0x69; 0x47; 0xcb]; (* VPSLLVD xmm1, xmm2, xmm3 *)
 [0xc4; 0xe2; 0xfd; 0x47; 0xc1]; (* VPSLLVQ ymm0, ymm0, ymm1 *)
 [0xc4; 0xe2; 0xc5; 0x47; 0xfa]; (* VPSLLVQ ymm7, ymm7, ymm2 *)
 [0xc4; 0x42; 0xbd; 0x47; 0xc1]; (* VPSLLVQ ymm8, ymm8, ymm9 *)
 [0xc4; 0xe2; 0xed; 0x47; 0xcb]; (* VPSLLVQ ymm1, ymm2, ymm3 *)
 [0xc4; 0xe2; 0xf9; 0x47; 0xc1]; (* VPSLLVQ xmm0, xmm0, xmm1 *)
 [0xc4; 0xe2; 0xe9; 0x47; 0xcb]; (* VPSLLVQ xmm1, xmm2, xmm3 *)
 [0xc4; 0xe2; 0x7d; 0x45; 0xc1]; (* VPSRLVD ymm0, ymm0, ymm1 *)
 [0xc4; 0xe2; 0x45; 0x45; 0xfa]; (* VPSRLVD ymm7, ymm7, ymm2 *)
 [0xc4; 0x42; 0x3d; 0x45; 0xc1]; (* VPSRLVD ymm8, ymm8, ymm9 *)
 [0xc4; 0xe2; 0x6d; 0x45; 0xcb]; (* VPSRLVD ymm1, ymm2, ymm3 *)
 [0xc4; 0xe2; 0x79; 0x45; 0xc1]; (* VPSRLVD xmm0, xmm0, xmm1 *)
 [0xc4; 0xe2; 0x69; 0x45; 0xcb]; (* VPSRLVD xmm1, xmm2, xmm3 *)
 [0xc4; 0xe2; 0xfd; 0x45; 0xc1]; (* VPSRLVQ ymm0, ymm0, ymm1 *)
 [0xc4; 0xe2; 0xc5; 0x45; 0xfa]; (* VPSRLVQ ymm7, ymm7, ymm2 *)
 [0xc4; 0x42; 0xbd; 0x45; 0xc1]; (* VPSRLVQ ymm8, ymm8, ymm9 *)
 [0xc4; 0xe2; 0xed; 0x45; 0xcb]; (* VPSRLVQ ymm1, ymm2, ymm3 *)
 [0xc4; 0xe2; 0xf9; 0x45; 0xc1]; (* VPSRLVQ xmm0, xmm0, xmm1 *)
 [0xc4; 0xe2; 0xe9; 0x45; 0xcb]; (* VPSRLVQ xmm1, xmm2, xmm3 *)
 [0xc5; 0xfd; 0xf5; 0xc1]; (* VPMADDWD ymm0, ymm0, ymm1 *)
 [0xc5; 0xc5; 0xf5; 0xfa]; (* VPMADDWD ymm7, ymm7, ymm2 *)
 [0xc4; 0x41; 0x3d; 0xf5; 0xc1]; (* VPMADDWD ymm8, ymm8, ymm9 *)
 [0xc5; 0xed; 0xf5; 0xcb]; (* VPMADDWD ymm1, ymm2, ymm3 *)
 [0xc5; 0xf9; 0xf5; 0xc1]; (* VPMADDWD xmm0, xmm0, xmm1 *)
 [0xc5; 0xe9; 0xf5; 0xcb]; (* VPMADDWD xmm1, xmm2, xmm3 *)
 [0xc5; 0xfd; 0x67; 0xc1]; (* VPACKUSWB ymm0, ymm0, ymm1 *)
 [0xc5; 0xc5; 0x67; 0xfa]; (* VPACKUSWB ymm7, ymm7, ymm2 *)
 [0xc4; 0x41; 0x3d; 0x67; 0xc1]; (* VPACKUSWB ymm8, ymm8, ymm9 *)
 [0xc5; 0xed; 0x67; 0xcb]; (* VPACKUSWB ymm1, ymm2, ymm3 *)
 [0xc5; 0xf9; 0x67; 0xc1]; (* VPACKUSWB xmm0, xmm0, xmm1 *)
 [0xc5; 0xe9; 0x67; 0xcb]; (* VPACKUSWB xmm1, xmm2, xmm3 *)
 [0xc4; 0xe2; 0x7d; 0x04; 0xc1]; (* VPMADDUBSW ymm0, ymm0, ymm1 *)
 [0xc4; 0xe2; 0x45; 0x04; 0xfa]; (* VPMADDUBSW ymm7, ymm7, ymm2 *)
 [0xc4; 0x42; 0x3d; 0x04; 0xc1]; (* VPMADDUBSW ymm8, ymm8, ymm9 *)
 [0xc4; 0xe2; 0x6d; 0x04; 0xcb]; (* VPMADDUBSW ymm1, ymm2, ymm3 *)
 [0xc4; 0xe2; 0x79; 0x04; 0xc1]; (* VPMADDUBSW xmm0, xmm0, xmm1 *)
 [0xc4; 0xe2; 0x69; 0x04; 0xcb]; (* VPMADDUBSW xmm1, xmm2, xmm3 *)
 [0xc4; 0xc3; 0x41; 0x4c; 0xf8; 0x60]; (* VPBLENDVB xmm7, xmm7, xmm8, xmm6 *)
 [0xc4; 0xe3; 0x71; 0x4c; 0xc3; 0x20]; (* VPBLENDVB xmm0, xmm1, xmm3, xmm2 *)
 [0xc4; 0xe3; 0x79; 0x4c; 0xc1; 0x90]; (* VPBLENDVB xmm0, xmm0, xmm1, xmm9 *)
 [0xc4; 0xc3; 0x45; 0x4c; 0xf8; 0x60]; (* VPBLENDVB ymm7, ymm7, ymm8, ymm6 *)
 [0xc4; 0xe3; 0x75; 0x4c; 0xc3; 0x20]; (* VPBLENDVB ymm0, ymm1, ymm3, ymm2 *)
 [0xc4; 0xe3; 0x7d; 0x4c; 0xc1; 0x90]; (* VPBLENDVB ymm0, ymm0, ymm1, ymm9 *)
 [0xc5; 0xfd; 0xd4; 0xc1]; (* VPADDQ ymm0, ymm0, ymm1 *)
 [0xc5; 0xc5; 0xd4; 0xfa]; (* VPADDQ ymm7, ymm7, ymm2 *)
 [0xc4; 0x41; 0x3d; 0xd4; 0xc1]; (* VPADDQ ymm8, ymm8, ymm9 *)
 [0xc5; 0xed; 0xd4; 0xcb]; (* VPADDQ ymm1, ymm2, ymm3 *)
 [0xc5; 0xf9; 0xd4; 0xc1]; (* VPADDQ xmm0, xmm0, xmm1 *)
 [0xc5; 0xe9; 0xd4; 0xcb]; (* VPADDQ xmm1, xmm2, xmm3 *)
 [0xc5; 0xfd; 0x73; 0xd9; 0x03]; (* VPSRLDQ ymm0, ymm1, 3 *)
 [0xc5; 0xed; 0x73; 0xdf; 0x07]; (* VPSRLDQ ymm2, ymm7, 7 *)
 [0xc4; 0xc1; 0x3d; 0x73; 0xd9; 0x0f]; (* VPSRLDQ ymm8, ymm9, 15 *)
 [0xc5; 0xf9; 0x73; 0xd9; 0x01]; (* VPSRLDQ xmm0, xmm1, 1 *)
 [0xc5; 0xe9; 0x73; 0xdb; 0x05]; (* VPSRLDQ xmm2, xmm3, 5 *)
 [0xc5; 0xf9; 0xc5; 0xc7; 0x03]; (* VPEXTRW eax, xmm7, 0x3 (0F C5 form) *)
 [0xc4; 0xc1; 0x79; 0xc5; 0xc1; 0x05]; (* VPEXTRW eax, xmm9, 0x5 (0F C5 form) *)
 [0xc4; 0xe3; 0x79; 0x15; 0xf8; 0x03]; (* VPEXTRW eax, xmm7, 0x3 (0F3A 15 form) *)
 [0xc4; 0xe3; 0x79; 0x15; 0xc1; 0x05]; (* VPEXTRW ecx, xmm0, 0x5 (0F3A 15 form) *)
 [0xc4; 0x43; 0x79; 0x15; 0xc0; 0x02]; (* VPEXTRW r8d, xmm8, 0x2 (0F3A 15 form) *)
 [0xc4; 0x63; 0x79; 0x15; 0xc9; 0x01]; (* VPEXTRW ecx, xmm9, 0x1 (0F3A 15 form) *)
 [0xc4; 0xe3; 0x79; 0x16; 0xf8; 0x03]; (* VPEXTRD eax, xmm7, 0x3  *)
 [0xc4; 0xe3; 0xf9; 0x16; 0xc0; 0x91]; (* VPEXTRQ rax, xmm0, 0x91 *)
 [0xc4; 0x63; 0x79; 0x16; 0xc1; 0x17]; (* VPEXTRD ecx, xmm8, 0x17 *)
 [0xc4; 0x63; 0xf9; 0x16; 0xca; 0x76]; (* VPEXTRQ rdx, xmm9, 0x76 *)
 [0xc4; 0xc3; 0x79; 0x16; 0xd0; 0x19]; (* VPEXTRD r8d, xmm2, 0x19 *)
 [0xc4; 0xc3; 0xf9; 0x16; 0xdf; 0xff]; (* VPEXTRQ r15, xmm3, 0xff *)
 [0xc4; 0xe3; 0x75; 0x38; 0xca; 0x00]; (* VINSERTI128 (%_% ymm1) (%_% ymm1) (%_% xmm2) (Imm8 (word 0)) *)
 [0xc4; 0xe3; 0x75; 0x38; 0xda; 0x01]; (* VINSERTI128 (%_% ymm3) (%_% ymm1) (%_% xmm2) (Imm8 (word 1)) *)
 [0xc4; 0xe3; 0x7d; 0x39; 0xca; 0x00]; (* VEXTRACTI128 (%_% xmm2) (%_% ymm1) (Imm8 (word 0)) *)
 [0xc4; 0xe3; 0x7d; 0x39; 0xdb; 0x01]; (* VEXTRACTI128 (%_% xmm3) (%_% ymm3) (Imm8 (word 1)) *)
 [0xc4; 0x62; 0x09; 0x00; 0xec]; (* VPSHUFB (%_% xmm13) (%_% xmm14) (%_% xmm4) *)
 [0xc4; 0xc2; 0x5d; 0x00; 0xde]; (* VPSHUFB (%_% ymm3) (%_% ymm4) (%_% ymm14) *)
 [0xc4; 0xc2; 0x31; 0x00; 0xf8]; (* VPSHUFB (%_% xmm7) (%_% xmm9) (%_% xmm8) *)
 [0xc4; 0xe2; 0x75; 0x00; 0xc2]; (* VPSHUFB (%_% ymm0) (%_% ymm1) (%_% ymm2) *)
 [0xc4; 0x42; 0x01; 0x00; 0xff]; (* VPSHUFB (%_% xmm15) (%_% xmm15) (%_% xmm15) *)
 [0xc4; 0xc2; 0x45; 0x00; 0xe8]; (* VPSHUFB (%_% ymm5) (%_% ymm7) (%_% ymm8) *)
 [0xc4; 0xe2; 0x79; 0x00; 0xca]; (* VPSHUFB (%_% xmm1) (%_% xmm0) (%_% xmm2) *)
 [0xc4; 0xc2; 0x35; 0x00; 0xf2]; (* VPSHUFB (%_% ymm6) (%_% ymm9) (%_% ymm10) *)
 [0xc4; 0xe2; 0x79; 0x00; 0xca]; (* VPSHUFB (%_% xmm1) (%_% xmm0) (%_% xmm2) *)
 [0xc4; 0xc2; 0x1d; 0x00; 0xc3]; (* VPSHUFB (%_% ymm0) (%_% ymm12) (%_% ymm11) *)
 [0xc4; 0xe2; 0x79; 0x00; 0xe4]; (* VPSHUFB (%_% xmm4) (%_% xmm0) (%_% xmm4) *)
 [0xc4; 0x42; 0x0d; 0x00; 0xfd]; (* VPSHUFB (%_% ymm15) (%_% ymm14) (%_% ymm13) *)
 [0xc4; 0xe2; 0xfd; 0x28; 0xc1]; (* VPMULDQ ymm0, ymm0, ymm1 *)
 [0xc4; 0xe2; 0xf5; 0x28; 0xca]; (* VPMULDQ ymm1, ymm1, ymm2 *)
 [0xc4; 0xe2; 0xed; 0x28; 0xd3]; (* VPMULDQ ymm2, ymm2, ymm3 *)
 [0xc4; 0xe2; 0xe5; 0x28; 0xdc]; (* VPMULDQ ymm3, ymm3, ymm4 *)
 [0xc4; 0x62; 0xfd; 0x28; 0xc1]; (* VPMULDQ ymm8, ymm8, ymm9 *)
 [0xc4; 0x62; 0xf5; 0x28; 0xca]; (* VPMULDQ ymm10, ymm10, ymm11 *)
 [0xc4; 0x62; 0xed; 0x28; 0xd3]; (* VPMULDQ ymm12, ymm12, ymm13 *)
 [0xc4; 0x62; 0xe5; 0x28; 0xdc]; (* VPMULDQ ymm14, ymm14, ymm15 *)
 [0xc4; 0xe2; 0x79; 0x28; 0xc1]; (* VPMULDQ xmm0, xmm0, xmm1 *)
 [0xc4; 0xe2; 0x71; 0x28; 0xca]; (* VPMULDQ xmm1, xmm1, xmm2 *)
 [0xc4; 0xe2; 0x69; 0x28; 0xd3]; (* VPMULDQ xmm2, xmm2, xmm3 *)
 [0xc4; 0xe2; 0x61; 0x28; 0xdc]; (* VPMULDQ xmm3, xmm3, xmm4 *)
 [0xc4; 0x62; 0x79; 0x28; 0xc1]; (* VPMULDQ xmm8, xmm8, xmm9 *)
 [0xc4; 0x62; 0x71; 0x28; 0xca]; (* VPMULDQ xmm10, xmm10, xmm11 *)
 [0xc4; 0x62; 0x69; 0x28; 0xd3]; (* VPMULDQ xmm12, xmm12, xmm13 *)
 [0xc4; 0x62; 0x61; 0x28; 0xdc]; (* VPMULDQ xmm14, xmm14, xmm15 *)
 [0xc4; 0xe2; 0x7d; 0x0b; 0xc1]; (* VPMULHRSW ymm0, ymm0, ymm1 *)
 [0xc4; 0xe2; 0x79; 0x0b; 0xc1]; (* VPMULHRSW xmm0, xmm0, xmm1 *)
 [0xc5; 0x45; 0xe5; 0xfb]; (* VPMULHW (%_% ymm15) (%_% ymm7) (%_% ymm3) *)
 [0xc5; 0x41; 0xe5; 0xfb]; (* VPMULHW (%_% xmm15) (%_% xmm7) (%_% xmm3) *)
 [0xc5; 0xfd; 0xe4; 0xc1]; (* VPMULHUW (%_% ymm0) (%_% ymm0) (%_% ymm1) *)
 [0xc5; 0xf9; 0xe4; 0xc1]; (* VPMULHUW (%_% xmm0) (%_% xmm0) (%_% xmm1) *)
 [0xc5; 0x45; 0xe4; 0xfb]; (* VPMULHUW (%_% ymm15) (%_% ymm7) (%_% ymm3) *)
 [0xc5; 0x41; 0xe4; 0xfb]; (* VPMULHUW (%_% xmm15) (%_% xmm7) (%_% xmm3) *)
 [0xc4; 0xe2; 0x7d; 0x40; 0xc1]; (* VPMULLD ymm0, ymm0, ymm1 *)
 [0xc4; 0xe2; 0x75; 0x40; 0xca]; (* VPMULLD ymm1, ymm1, ymm2 *)
 [0xc4; 0xe2; 0x6d; 0x40; 0xd3]; (* VPMULLD ymm2, ymm2, ymm3 *)
 [0xc4; 0xe2; 0x65; 0x40; 0xdc]; (* VPMULLD ymm3, ymm3, ymm4 *)
 [0xc4; 0xe2; 0x79; 0x40; 0xc1]; (* VPMULLD xmm0, xmm0, xmm1 *)
 [0xc4; 0xe2; 0x71; 0x40; 0xca]; (* VPMULLD xmm1, xmm1, xmm2 *)
 [0xc4; 0xe2; 0x69; 0x40; 0xd3]; (* VPMULLD xmm2, xmm2, xmm3 *)
 [0xc4; 0xe2; 0x61; 0x40; 0xdc]; (* VPMULLD xmm3, xmm3, xmm4 *)
 [0xc4; 0x42; 0x3d; 0x40; 0xc1]; (* VPMULLD ymm8, ymm8, ymm9 *)
 [0xc4; 0x42; 0x2d; 0x40; 0xd3]; (* VPMULLD ymm10, ymm10, ymm11 *)
 [0xc4; 0x42; 0x1d; 0x40; 0xe5]; (* VPMULLD ymm12, ymm12, ymm13 *)
 [0xc4; 0x42; 0x0d; 0x40; 0xf7]; (* VPMULLD ymm14, ymm14, ymm15 *)
 [0xc4; 0x42; 0x39; 0x40; 0xc1]; (* VPMULLD xmm8, xmm8, xmm9 *)
 [0xc4; 0x42; 0x29; 0x40; 0xd3]; (* VPMULLD xmm10, xmm10, xmm11 *)
 [0xc4; 0x42; 0x19; 0x40; 0xe5]; (* VPMULLD xmm12, xmm12, xmm13 *)
 [0xc4; 0x42; 0x09; 0x40; 0xf7]; (* VPMULLD xmm14, xmm14, xmm15 *)
 [0xc4; 0xc1; 0x7d; 0xd5; 0xc9]; (* VPMULLW (%_% ymm1) (%_% ymm0) (%_% ymm9) *)
 [0xc4; 0xc1; 0x79; 0xd5; 0xc9]; (* VPMULLW (%_% xmm1) (%_% xmm0) (%_% xmm9) *)
 [0xc5; 0xa1; 0xdb; 0xd2]; (* VPAND (%_% xmm2) (%_% xmm11) (%_% xmm2) *)
 [0xc5; 0xa5; 0xdb; 0xd2]; (* VPAND (%_% ymm2) (%_% ymm11) (%_% ymm2) *)
 [0xc5; 0xa1; 0xdf; 0xd2]; (* VPANDN (%_% xmm2) (%_% xmm11) (%_% xmm2) *)
 [0xc5; 0xa5; 0xdf; 0xd2]; (* VPANDN (%_% ymm2) (%_% ymm11) (%_% ymm2) *)
 [0xc5; 0xfd; 0x73; 0xd1; 0x01;]; (* VPSRLQ (%_% ymm0) (%_% ymm1) (Imm8 (word 1)) *)
 [0xc4; 0xc1; 0x7d; 0x73; 0xd0; 0x08;]; (* VPSRLQ (%_% ymm0) (%_% ymm8) (Imm8 (word 8)) *)
 [0xc5; 0xf5; 0x73; 0xd0; 0x10;]; (* VPSRLQ (%_% ymm1) (%_% ymm0) (Imm8 (word 16)) *)
 [0xc4; 0xc1; 0x75; 0x73; 0xd7; 0x1f;]; (* VPSRLQ (%_% ymm1) (%_% ymm15) (Imm8 (word 31)) *)
 [0xc5; 0xed; 0x73; 0xd6; 0x20;]; (* VPSRLQ (%_% ymm2) (%_% ymm6) (Imm8 (word 32)) *)
 [0xc4; 0xc1; 0x6d; 0x73; 0xd6; 0x2f;]; (* VPSRLQ (%_% ymm2) (%_% ymm14) (Imm8 (word 47)) *)
 [0xc5; 0xe5; 0x73; 0xd3; 0x3f;]; (* VPSRLQ (%_% ymm3) (%_% ymm3) (Imm8 (word 63)) *)
 [0xc4; 0xc1; 0x05; 0x73; 0xd6; 0x40;]; (* VPSRLQ (%_% ymm15) (%_% ymm14) (Imm8 (word 64)) *)
 [0xc5; 0xf9; 0x73; 0xd1; 0x01;]; (* VPSRLQ (%_% xmm0) (%_% xmm1) (Imm8 (word 1)) *)
 [0xc4; 0xc1; 0x79; 0x73; 0xd7; 0x0f;]; (* VPSRLQ (%_% xmm0) (%_% xmm15) (Imm8 (word 15)) *)
 [0xc5; 0xf1; 0x73; 0xd4; 0x20;]; (* VPSRLQ (%_% xmm1) (%_% xmm4) (Imm8 (word 32)) *)
 [0xc4; 0xc1; 0x71; 0x73; 0xd4; 0x3f;]; (* VPSRLQ (%_% xmm1) (%_% xmm12) (Imm8 (word 63)) *)
 [0xc5; 0xfd; 0x71; 0xe1; 0x01;]; (* VPSRAW (%_% ymm0) (%_% ymm1) (Imm8 (word 1)) *)
 [0xc4; 0xc1; 0x7d; 0x71; 0xe0; 0x08;]; (* VPSRAW (%_% ymm0) (%_% ymm8) (Imm8 (word 8)) *)
 [0xc5; 0xf5; 0x71; 0xe0; 0x10;]; (* VPSRAW (%_% ymm1) (%_% ymm0) (Imm8 (word 16)) *)
 [0xc4; 0xc1; 0x75; 0x71; 0xe7; 0x1f;]; (* VPSRAW (%_% ymm1) (%_% ymm15) (Imm8 (word 31)) *)
 [0xc5; 0xed; 0x71; 0xe6; 0x26;]; (* VPSRAW (%_% ymm2) (%_% ymm6) (Imm8 (word 38)) *)
 [0xc4; 0xc1; 0x6d; 0x71; 0xe6; 0x2e;]; (* VPSRAW (%_% ymm2) (%_% ymm14) (Imm8 (word 46)) *)
 [0xc5; 0xe5; 0x71; 0xe3; 0x33;]; (* VPSRAW (%_% ymm3) (%_% ymm3) (Imm8 (word 51)) *)
 [0xc4; 0xc1; 0x05; 0x71; 0xe6; 0xfe;]; (* VPSRAW (%_% ymm15) (%_% ymm14) (Imm8 (word 254)) *)
 [0xc5; 0xfd; 0x71; 0xd1; 0x01;]; (* VPSRLW (%_% ymm0) (%_% ymm1) (Imm8 (word 1)) *)
 [0xc4; 0xc1; 0x7d; 0x71; 0xd7; 0x0f;]; (* VPSRLW (%_% ymm0) (%_% ymm15) (Imm8 (word 15)) *)
 [0xc5; 0xf5; 0x71; 0xd4; 0x14;]; (* VPSRLW (%_% ymm1) (%_% ymm4) (Imm8 (word 20)) *)
 [0xc4; 0xc1; 0x75; 0x71; 0xd4; 0x1c;]; (* VPSRLW (%_% ymm1) (%_% ymm12) (Imm8 (word 28)) *)
 [0xc5; 0xed; 0x71; 0xd3; 0x23;]; (* VPSRLW (%_% ymm2) (%_% ymm3) (Imm8 (word 35)) *)
 [0xc4; 0xc1; 0x6d; 0x71; 0xd0; 0x28;]; (* VPSRLW (%_% ymm2) (%_% ymm8) (Imm8 (word 40)) *)
 [0xc5; 0xe5; 0x71; 0xd7; 0x37;]; (* VPSRLW (%_% ymm3) (%_% ymm7) (Imm8 (word 55)) *)
 [0xc4; 0xc1; 0x05; 0x71; 0xd7; 0xff]; (* VPSRLW (%_% ymm15) (%_% ymm15) (Imm8 (word 255)) *)
 [0xc5; 0xfd; 0x72; 0xe1; 0x01]; (* VPSRAD ymm0, ymm1, 1 *)
 [0xc5; 0xfd; 0x72; 0xe1; 0x10]; (* VPSRAD ymm0, ymm1, 16 *)
 [0xc5; 0xf5; 0x72; 0xe0; 0x1f]; (* VPSRAD ymm1, ymm0, 31 *)
 [0xc4; 0xc1; 0x3d; 0x72; 0xe0; 0x08]; (* VPSRAD ymm8, ymm0, 8 *)
 [0xc4; 0xc1; 0x7d; 0x72; 0xe0; 0x0c]; (* VPSRAD ymm0, ymm8, 12 *)
 [0xc4; 0x41; 0x2d; 0x72; 0xe4; 0x10]; (* VPSRAD ymm10, ymm12, 16 *)
 [0xc4; 0x41; 0x15; 0x72; 0xe1; 0x18]; (* VPSRAD ymm13, ymm9, 24 *)
 [0xc4; 0x41; 0x05; 0x72; 0xe7; 0x1f]; (* VPSRAD ymm15, ymm15, 31 *)
 [0xc5; 0xfd; 0x73; 0xf1; 0x01]; (* VPSLLQ ymm0, ymm1, 1 *)
 [0xc5; 0xfd; 0x73; 0xf1; 0x10]; (* VPSLLQ ymm0, ymm1, 16 *)
 [0xc5; 0xf5; 0x73; 0xf0; 0x3f]; (* VPSLLQ ymm1, ymm0, 63 *)
 [0xc5; 0xf9; 0x73; 0xf1; 0x01]; (* VPSLLQ xmm0, xmm1, 1 *)
 [0xc4; 0xc1; 0x3d; 0x73; 0xf0; 0x08]; (* VPSLLQ ymm8, ymm0, 8 *)
 [0xc4; 0xc1; 0x7d; 0x73; 0xf0; 0x0c]; (* VPSLLQ ymm0, ymm8, 12 *)
 [0xc4; 0x41; 0x2d; 0x73; 0xf4; 0x10]; (* VPSLLQ ymm10, ymm12, 16 *)
 [0xc4; 0x41; 0x15; 0x73; 0xf1; 0x18]; (* VPSLLQ ymm13, ymm9, 24 *)
 [0xc4; 0x41; 0x05; 0x73; 0xf7; 0x3f]; (* VPSLLQ ymm15, ymm15, 63 *)
 [0xc4; 0xc1; 0x79; 0x73; 0xf0; 0x20]; (* VPSLLQ xmm0, xmm8, 32 *)
 [0xc4; 0x41; 0x01; 0x73; 0xf7; 0x3f]; (* VPSLLQ xmm15, xmm15, 63 *)
 [0xc5; 0xf1; 0x71; 0xf2; 0x0b]; (* VPSLLW (%_% xmm1) (%_% xmm2) (Imm8 (word 11)) *)
 [0xc5; 0xd5; 0x71; 0xf5; 0x00]; (* VPSLLW (%_% ymm5) (%_% ymm5) (Imm8 (word 0)) *)
 [0xc4; 0xc1; 0x41; 0x71; 0xf1; 0x10]; (* VPSLLW (%_% xmm7) (%_% xmm9) (Imm8 (word 16)) *)
 [0xc4; 0xc1; 0x3d; 0x71; 0xf2; 0x11]; (* VPSLLW (%_% ymm8) (%_% ymm10) (Imm8 (word 17)) *)
 [0xc4; 0xc1; 0x09; 0x71; 0xf5; 0x21]; (* VPSLLW (%_% xmm14) (%_% xmm13) (Imm8 (word 33)) *)
 [0xc4; 0xc1; 0x1d; 0x71; 0xf7; 0x06]; (* VPSLLW (%_% ymm12) (%_% ymm15) (Imm8 (word 6)) *)
 [0xc4; 0xc1; 0x29; 0x71; 0xf3; 0xff]; (* VPSLLW (%_% xmm10) (%_% xmm11) (Imm8 (word 255)) *)
 [0xc5; 0xa5; 0x71; 0xf0; 0x80]; (* VPSLLW (%_% ymm11) (%_% ymm0) (Imm8 (word 128)) *)
 [0xc5; 0xf1; 0x72; 0xf2; 0x0b]; (* VPSLLD (%_% xmm1) (%_% xmm2) (Imm8 (word 11)) *)
 [0xc5; 0xd5; 0x72; 0xf5; 0x00]; (* VPSLLD (%_% ymm5) (%_% ymm5) (Imm8 (word 0)) *)
 [0xc4; 0xc1; 0x41; 0x72; 0xf1; 0x10]; (* VPSLLD (%_% xmm7) (%_% xmm9) (Imm8 (word 16)) *)
 [0xc4; 0xc1; 0x3d; 0x72; 0xf2; 0x11]; (* VPSLLD (%_% ymm8) (%_% ymm10) (Imm8 (word 17)) *)
 [0xc4; 0xc1; 0x09; 0x72; 0xf5; 0x21]; (* VPSLLD (%_% xmm14) (%_% xmm13) (Imm8 (word 33)) *)
 [0xc4; 0xc1; 0x1d; 0x72; 0xf7; 0x06]; (* VPSLLD (%_% ymm12) (%_% ymm15) (Imm8 (word 6)) *)
 [0xc4; 0xc1; 0x29; 0x72; 0xf3; 0xff]; (* VPSLLD (%_% xmm10) (%_% xmm11) (Imm8 (word 255)) *)
 [0xc5; 0xa5; 0x72; 0xf0; 0x80]; (* VPSLLD (%_% ymm11) (%_% ymm0) (Imm8 (word 128)) *)
 [0xc5; 0xf1; 0x72; 0xd2; 0x0b]; (* VPSRLD (%_% xmm1) (%_% xmm2) (Imm8 (word 11)) *)
 [0xc5; 0xd5; 0x72; 0xd5; 0x00]; (* VPSRLD (%_% ymm5) (%_% ymm5) (Imm8 (word 0)) *)
 [0xc4; 0xc1; 0x41; 0x72; 0xd1; 0x10]; (* VPSRLD (%_% xmm7) (%_% xmm9) (Imm8 (word 16)) *)
 [0xc4; 0xc1; 0x3d; 0x72; 0xd2; 0x11]; (* VPSRLD (%_% ymm8) (%_% ymm10) (Imm8 (word 17)) *)
 [0xc4; 0xc1; 0x09; 0x72; 0xd5; 0x21]; (* VPSRLD (%_% xmm14) (%_% xmm13) (Imm8 (word 33)) *)
 [0xc4; 0xc1; 0x1d; 0x72; 0xd7; 0x06]; (* VPSRLD (%_% ymm12) (%_% ymm15) (Imm8 (word 6)) *)
 [0xc4; 0xc1; 0x29; 0x72; 0xd3; 0xff]; (* VPSRLD (%_% xmm10) (%_% xmm11) (Imm8 (word 255)) *)
 [0xc5; 0xa5; 0x72; 0xd0; 0x80]; (* VPSRLD (%_% ymm11) (%_% ymm0) (Imm8 (word 128)) *)
 [0xc5; 0xfd; 0x6d; 0xc1]; (* VPUNPCKHQDQ ymm0, ymm0, ymm1 *)
 [0xc5; 0xf5; 0x6d; 0xca]; (* VPUNPCKHQDQ ymm1, ymm1, ymm2 *)
 [0xc5; 0xed; 0x6d; 0xd3]; (* VPUNPCKHQDQ ymm2, ymm2, ymm3 *)
 [0xc5; 0xe5; 0x6d; 0xdc]; (* VPUNPCKHQDQ ymm3, ymm3, ymm4 *)
 [0xc5; 0xf9; 0x6d; 0xc1]; (* VPUNPCKHQDQ xmm0, xmm0, xmm1 *)
 [0xc5; 0xf1; 0x6d; 0xca]; (* VPUNPCKHQDQ xmm1, xmm1, xmm2 *)
 [0xc5; 0xe9; 0x6d; 0xd3]; (* VPUNPCKHQDQ xmm2, xmm2, xmm3 *)
 [0xc4; 0x41; 0x7d; 0x6d; 0xc1]; (* VPUNPCKHQDQ ymm8, ymm8, ymm9 *)
 [0xc4; 0x41; 0x79; 0x6d; 0xc1]; (* VPUNPCKHQDQ xmm8, xmm8, xmm9 *)
 [0xc5; 0xfd; 0x6c; 0xc1]; (* VPUNPCKLQDQ ymm0, ymm0, ymm1 *)
 [0xc5; 0xf5; 0x6c; 0xca]; (* VPUNPCKLQDQ ymm1, ymm1, ymm2 *)
 [0xc5; 0xed; 0x6c; 0xd3]; (* VPUNPCKLQDQ ymm2, ymm2, ymm3 *)
 [0xc5; 0xe5; 0x6c; 0xdc]; (* VPUNPCKLQDQ ymm3, ymm3, ymm4 *)
 [0xc4; 0x41; 0x7d; 0x6c; 0xc1]; (* VPUNPCKLQDQ ymm8, ymm8, ymm9 *)
 [0xc4; 0x41; 0x6d; 0x6c; 0xd3]; (* VPUNPCKLQDQ ymm10, ymm10, ymm11 *)
 [0xc4; 0x41; 0x5d; 0x6c; 0xe5]; (* VPUNPCKLQDQ ymm12, ymm12, ymm13 *)
 [0xc4; 0x41; 0x4d; 0x6c; 0xf7]; (* VPUNPCKLQDQ ymm14, ymm14, ymm15 *)
 [0xc5; 0xf9; 0x6c; 0xc1]; (* VPUNPCKLQDQ xmm0, xmm0, xmm1 *)
 [0xc5; 0xf1; 0x6c; 0xca]; (* VPUNPCKLQDQ xmm1, xmm1, xmm2 *)
 [0xc5; 0xe9; 0x6c; 0xd3]; (* VPUNPCKLQDQ xmm2, xmm2, xmm3 *)
 [0xc4; 0x41; 0x79; 0x6c; 0xc1]; (* VPUNPCKLQDQ xmm8, xmm8, xmm9 *)
 [0xf8]; (* CLC *)
 [0xfc]; (* CLD *)
 [0xfd]; (* STD *)
 [0xc4; 0xc1; 0x39; 0x73; 0xd9; 0x7b]; (* VPSRLDQ (%_% xmm8) (%_% xmm9) (Imm8 (word 123)) *)
 [0xc5; 0xf5; 0x73; 0xda; 0x63]; (* VPSRLDQ (%_% ymm1) (%_% ymm2) (Imm8 (word 99)) *)
 [0xc4; 0xc1; 0x79; 0xc5; 0xcc; 0x64]; (* VPEXTRW (% ecx) (%_% xmm12) (Imm8 (word 100)) *)
 [0xc5; 0x79; 0xc5; 0xfe; 0x52]; (* VPEXTRW (% r15d) (%_% xmm6) (Imm8 (word 82)) *)
 [0xc5; 0xfc; 0x50; 0xc1]; (* vmovmskps eax, ymm1 *)
 [0xc5; 0xfc; 0x50; 0xca]; (* vmovmskps ecx, ymm2 *)
 [0xc5; 0xfc; 0x50; 0xd3]; (* vmovmskps edx, ymm3 *)
 [0xc5; 0xfc; 0x50; 0xfc]; (* vmovmskps edi, ymm4 *)
 [0xc4; 0x41; 0x7c; 0x50; 0xc1]; (* vmovmskps r8d, ymm9 *)
 [0xc4; 0x41; 0x7c; 0x50; 0xd3]; (* vmovmskps r10d, ymm11 *)
 [0xc4; 0x41; 0x7c; 0x50; 0xe5]; (* vmovmskps r12d, ymm13 *)
 [0xc4; 0x41; 0x7c; 0x50; 0xf7]; (* vmovmskps r14d, ymm15 *)
 [0xc4; 0xe2; 0x7d; 0x31; 0xc1]; (* vpmovzxbd ymm0, xmm1 *)
 [0xc4; 0xe2; 0x7d; 0x31; 0xca]; (* vpmovzxbd ymm1, xmm2 *)
 [0xc4; 0xe2; 0x7d; 0x31; 0xd3]; (* vpmovzxbd ymm2, xmm3 *)
 [0xc4; 0xe2; 0x7d; 0x31; 0xdc]; (* vpmovzxbd ymm3, xmm4 *)
 [0xc4; 0x42; 0x7d; 0x31; 0xc1]; (* vpmovzxbd ymm8, xmm9 *)
 [0xc4; 0x42; 0x7d; 0x31; 0xd3]; (* vpmovzxbd ymm10, xmm11 *)
 [0xc4; 0x42; 0x7d; 0x31; 0xe5]; (* vpmovzxbd ymm12, xmm13 *)
 [0xc4; 0x42; 0x7d; 0x31; 0xf7]; (* vpmovzxbd ymm14, xmm15 *)
 [0xc4; 0xe2; 0x79; 0x31; 0xc1]; (* vpmovzxbd xmm0, xmm1 *)
 [0xc4; 0xe2; 0x79; 0x31; 0xca]; (* vpmovzxbd xmm1, xmm2 *)
 [0xc4; 0x42; 0x79; 0x31; 0xc1]; (* vpmovzxbd xmm8, xmm9 *)
 [0xc4; 0x42; 0x79; 0x31; 0xf7]; (* vpmovzxbd xmm14, xmm15 *)
 [0xc5; 0xf8; 0x77]; (* vzeroupper *)
 [0xc5; 0xfd; 0xd7; 0xc1]; (* vpmovmskb eax, ymm1 *)
 [0xc5; 0xfd; 0xd7; 0xca]; (* vpmovmskb ecx, ymm2 *)
 [0xc5; 0xfd; 0xd7; 0xd3]; (* vpmovmskb edx, ymm3 *)
 [0xc5; 0xfd; 0xd7; 0xfc]; (* vpmovmskb edi, ymm4 *)
 [0xc4; 0x41; 0x7d; 0xd7; 0xc1]; (* vpmovmskb r8d, ymm9 *)
 [0xc4; 0x41; 0x7d; 0xd7; 0xd3]; (* vpmovmskb r10d, ymm11 *)
 [0xc4; 0x41; 0x7d; 0xd7; 0xe5]; (* vpmovmskb r12d, ymm13 *)
 [0xc4; 0x41; 0x7d; 0xd7; 0xf7]; (* vpmovmskb r14d, ymm15 *)
 [0xc4; 0xe2; 0x7d; 0x21; 0xc1]; (* vpmovsxbd ymm0, xmm1 *)
 [0xc4; 0xe2; 0x7d; 0x21; 0xca]; (* vpmovsxbd ymm1, xmm2 *)
 [0xc4; 0xe2; 0x7d; 0x21; 0xd3]; (* vpmovsxbd ymm2, xmm3 *)
 [0xc4; 0xe2; 0x7d; 0x21; 0xdc]; (* vpmovsxbd ymm3, xmm4 *)
 [0xc4; 0x42; 0x7d; 0x21; 0xc1]; (* vpmovsxbd ymm8, xmm9 *)
 [0xc4; 0x42; 0x7d; 0x21; 0xd3]; (* vpmovsxbd ymm10, xmm11 *)
 [0xc4; 0x42; 0x7d; 0x21; 0xe5]; (* vpmovsxbd ymm12, xmm13 *)
 [0xc4; 0x42; 0x7d; 0x21; 0xf7]; (* vpmovsxbd ymm14, xmm15 *)
 [0xc4; 0xe2; 0x79; 0x21; 0xc1]; (* vpmovsxbd xmm0, xmm1 *)
 [0xc4; 0xe2; 0x79; 0x21; 0xca]; (* vpmovsxbd xmm1, xmm2 *)
 [0xc4; 0x42; 0x79; 0x21; 0xc1]; (* vpmovsxbd xmm8, xmm9 *)
 [0xc4; 0x42; 0x79; 0x21; 0xf7]; (* vpmovsxbd xmm14, xmm15 *)
 [0xc4; 0xe2; 0x7d; 0x30; 0xc1]; (* vpmovzxbw ymm0, xmm1 *)
 [0xc4; 0xe2; 0x7d; 0x30; 0xca]; (* vpmovzxbw ymm1, xmm2 *)
 [0xc4; 0xe2; 0x7d; 0x30; 0xd3]; (* vpmovzxbw ymm2, xmm3 *)
 [0xc4; 0xe2; 0x7d; 0x30; 0xdc]; (* vpmovzxbw ymm3, xmm4 *)
 [0xc4; 0x42; 0x7d; 0x30; 0xc1]; (* vpmovzxbw ymm8, xmm9 *)
 [0xc4; 0x42; 0x7d; 0x30; 0xd3]; (* vpmovzxbw ymm10, xmm11 *)
 [0xc4; 0x42; 0x7d; 0x30; 0xe5]; (* vpmovzxbw ymm12, xmm13 *)
 [0xc4; 0x42; 0x7d; 0x30; 0xf7]; (* vpmovzxbw ymm14, xmm15 *)
 [0xc4; 0xe2; 0x79; 0x30; 0xc1]; (* vpmovzxbw xmm0, xmm1 *)
 [0xc4; 0xe2; 0x79; 0x30; 0xca]; (* vpmovzxbw xmm1, xmm2 *)
 [0xc4; 0x42; 0x79; 0x30; 0xc1]; (* vpmovzxbw xmm8, xmm9 *)
 [0xc4; 0x42; 0x79; 0x30; 0xf7]; (* vpmovzxbw xmm14, xmm15 *)
 [0xc5; 0x81; 0xf8; 0xf6]; (* vpsubb xmm6, xmm15, xmm6 *)
 [0xc5; 0x85; 0xf8; 0xf6]; (* vpsubb ymm6, ymm15, ymm6 *)
 [0xc5; 0xc1; 0xf8; 0xc9]; (* vpsubb xmm1, xmm7, xmm1 *)
 [0xc5; 0xc5; 0xf8; 0xc9]; (* vpsubb ymm1, ymm7, ymm1 *)
 [0xc4; 0x41; 0x29; 0xf8; 0xd3]; (* vpsubb xmm10, xmm10, xmm11 *)
 [0xc4; 0x41; 0x2d; 0xf8; 0xd3]; (* vpsubb ymm10, ymm10, ymm11 *)
 [0xc4; 0x41; 0x09; 0xf8; 0xf7]; (* vpsubb xmm14, xmm14, xmm15 *)
 [0xc4; 0x41; 0x0d; 0xf8; 0xf7]; (* vpsubb ymm14, ymm14, ymm15 *)
 [0xc4; 0xe2; 0x7d; 0x1e; 0xc1]; (* vpabsd ymm0, ymm1 *)
 [0xc4; 0xe2; 0x7d; 0x1e; 0xca]; (* vpabsd ymm1, ymm2 *)
 [0xc4; 0xe2; 0x7d; 0x1e; 0xd3]; (* vpabsd ymm2, ymm3 *)
 [0xc4; 0xe2; 0x7d; 0x1e; 0xdc]; (* vpabsd ymm3, ymm4 *)
 [0xc4; 0x42; 0x7d; 0x1e; 0xc1]; (* vpabsd ymm8, ymm9 *)
 [0xc4; 0x42; 0x7d; 0x1e; 0xd3]; (* vpabsd ymm10, ymm11 *)
 [0xc4; 0x42; 0x7d; 0x1e; 0xe5]; (* vpabsd ymm12, ymm13 *)
 [0xc4; 0x42; 0x7d; 0x1e; 0xf7]; (* vpabsd ymm14, ymm15 *)
 [0xc4; 0xe2; 0x79; 0x1e; 0xc1]; (* vpabsd xmm0, xmm1 *)
 [0xc4; 0xe2; 0x79; 0x1e; 0xca]; (* vpabsd xmm1, xmm2 *)
 [0xc4; 0x42; 0x79; 0x1e; 0xc1]; (* vpabsd xmm8, xmm9 *)
 [0xc4; 0x42; 0x79; 0x1e; 0xf7]; (* vpabsd xmm14, xmm15 *)
 [0xc4; 0xe2; 0x7d; 0x17; 0xc9]; (* vptest ymm1, ymm1 *)
 [0xc4; 0xe2; 0x7d; 0x17; 0xd2]; (* vptest ymm2, ymm2 *)
 [0xc4; 0xe2; 0x7d; 0x17; 0xdb]; (* vptest ymm3, ymm3 *)
 [0xc4; 0xe2; 0x7d; 0x17; 0xe4]; (* vptest ymm4, ymm4 *)
 [0xc4; 0x42; 0x7d; 0x17; 0xc1]; (* vptest ymm8, ymm9 *)
 [0xc4; 0x42; 0x7d; 0x17; 0xd3]; (* vptest ymm10, ymm11 *)
 [0xc4; 0x42; 0x7d; 0x17; 0xe5]; (* vptest ymm12, ymm13 *)
 [0xc4; 0x42; 0x7d; 0x17; 0xf7]; (* vptest ymm14, ymm15 *)
 [0xc4; 0xe2; 0x7d; 0x17; 0xc1]; (* vptest ymm0, ymm1 *)
 [0xc4; 0xe2; 0x7d; 0x17; 0xca]; (* vptest ymm1, ymm2 *)
 [0xc4; 0xe2; 0x79; 0x17; 0xc9]; (* vptest xmm1, xmm1 *)
 [0xc4; 0xe2; 0x79; 0x17; 0xd2]; (* vptest xmm2, xmm2 *)
 [0xc4; 0xe3; 0x69; 0x44; 0xcb; 0x00]; (* VPCLMULQDQ (%_% xmm1) (%_% xmm2) (%_% xmm3) (Imm8 (word 0)) *)
 [0xc4; 0xe3; 0x69; 0x44; 0xcb; 0x01]; (* VPCLMULQDQ (%_% xmm1) (%_% xmm2) (%_% xmm3) (Imm8 (word 1)) *)
 [0xc4; 0xe3; 0x69; 0x44; 0xcb; 0x10]; (* VPCLMULQDQ (%_% xmm1) (%_% xmm2) (%_% xmm3) (Imm8 (word 16)) *)
 [0xc4; 0xe3; 0x69; 0x44; 0xcb; 0x11]; (* VPCLMULQDQ (%_% xmm1) (%_% xmm2) (%_% xmm3) (Imm8 (word 17)) *)
 [0xc4; 0xe3; 0x6d; 0x44; 0xcb; 0x00]; (* VPCLMULQDQ (%_% ymm1) (%_% ymm2) (%_% ymm3) (Imm8 (word 0)) *)
 [0xc4; 0xe3; 0x6d; 0x44; 0xcb; 0x11]; (* VPCLMULQDQ (%_% ymm1) (%_% ymm2) (%_% ymm3) (Imm8 (word 17)) *)
 [0xc4; 0xe3; 0x79; 0x44; 0xc0; 0x00]; (* VPCLMULQDQ (%_% xmm0) (%_% xmm0) (%_% xmm0) (Imm8 (word 0)) *)
 [0xc4; 0xe3; 0x49; 0x44; 0xfd; 0x10]; (* VPCLMULQDQ (%_% xmm7) (%_% xmm6) (%_% xmm5) (Imm8 (word 16)) *)
 [0xc4; 0x43; 0x31; 0x44; 0xd0; 0x11]; (* VPCLMULQDQ (%_% xmm10) (%_% xmm9) (%_% xmm8) (Imm8 (word 17)) *)
 [0xc4; 0x43; 0x35; 0x44; 0xd0; 0x00]; (* VPCLMULQDQ (%_% ymm10) (%_% ymm9) (%_% ymm8) (Imm8 (word 0)) *)
 [0xc4; 0xe3; 0x5d; 0x44; 0xeb; 0x01]; (* VPCLMULQDQ (%_% ymm5) (%_% ymm4) (%_% ymm3) (Imm8 (word 1)) *)
 [0xc4; 0x43; 0x09; 0x44; 0xef; 0x11]; (* VPCLMULQDQ (%_% xmm13) (%_% xmm14) (%_% xmm15) (Imm8 (word 17)) *)
 [0xc4; 0x43; 0x0d; 0x44; 0xfd; 0x10]; (* VPCLMULQDQ (%_% ymm15) (%_% ymm14) (%_% ymm13) (Imm8 (word 16)) *)
 (*** Added for coverage of forms the library does not use: CMOVcc and
  *** SETcc for all 16 conditions, TZCNT, LZCNT, ROR, RCL and RCR, some
  *** 8-bit and 16-bit forms, and shifts and rotates whose masked count
  *** is 0 or a multiple of the operand size. ***)
 (* CMOVcc, all 16 conditions, 64-bit and 32-bit *)
 [0x48; 0x0f; 0x40; 0xc1];            (* cmovo rax, rcx *)
 [0x45; 0x0f; 0x40; 0xca];            (* cmovo r9d, r10d *)
 [0x48; 0x0f; 0x41; 0xc1];            (* cmovno rax, rcx *)
 [0x45; 0x0f; 0x41; 0xca];            (* cmovno r9d, r10d *)
 [0x48; 0x0f; 0x42; 0xc1];            (* cmovb rax, rcx *)
 [0x45; 0x0f; 0x42; 0xca];            (* cmovb r9d, r10d *)
 [0x48; 0x0f; 0x43; 0xc1];            (* cmovnb rax, rcx *)
 [0x45; 0x0f; 0x43; 0xca];            (* cmovnb r9d, r10d *)
 [0x48; 0x0f; 0x44; 0xc1];            (* cmovz rax, rcx *)
 [0x45; 0x0f; 0x44; 0xca];            (* cmovz r9d, r10d *)
 [0x48; 0x0f; 0x45; 0xc1];            (* cmovnz rax, rcx *)
 [0x45; 0x0f; 0x45; 0xca];            (* cmovnz r9d, r10d *)
 [0x48; 0x0f; 0x46; 0xc1];            (* cmovbe rax, rcx *)
 [0x45; 0x0f; 0x46; 0xca];            (* cmovbe r9d, r10d *)
 [0x48; 0x0f; 0x47; 0xc1];            (* cmovnbe rax, rcx *)
 [0x45; 0x0f; 0x47; 0xca];            (* cmovnbe r9d, r10d *)
 [0x48; 0x0f; 0x48; 0xc1];            (* cmovs rax, rcx *)
 [0x45; 0x0f; 0x48; 0xca];            (* cmovs r9d, r10d *)
 [0x48; 0x0f; 0x49; 0xc1];            (* cmovns rax, rcx *)
 [0x45; 0x0f; 0x49; 0xca];            (* cmovns r9d, r10d *)
 [0x48; 0x0f; 0x4a; 0xc1];            (* cmovp rax, rcx *)
 [0x45; 0x0f; 0x4a; 0xca];            (* cmovp r9d, r10d *)
 [0x48; 0x0f; 0x4b; 0xc1];            (* cmovnp rax, rcx *)
 [0x45; 0x0f; 0x4b; 0xca];            (* cmovnp r9d, r10d *)
 [0x48; 0x0f; 0x4c; 0xc1];            (* cmovl rax, rcx *)
 [0x45; 0x0f; 0x4c; 0xca];            (* cmovl r9d, r10d *)
 [0x48; 0x0f; 0x4d; 0xc1];            (* cmovnl rax, rcx *)
 [0x45; 0x0f; 0x4d; 0xca];            (* cmovnl r9d, r10d *)
 [0x48; 0x0f; 0x4e; 0xc1];            (* cmovle rax, rcx *)
 [0x45; 0x0f; 0x4e; 0xca];            (* cmovle r9d, r10d *)
 [0x48; 0x0f; 0x4f; 0xc1];            (* cmovnle rax, rcx *)
 [0x45; 0x0f; 0x4f; 0xca];            (* cmovnle r9d, r10d *)
 (* SETcc, all 16 conditions, legacy and REX byte registers *)
 [0x0f; 0x90; 0xc0];                  (* seto al *)
 [0x41; 0x0f; 0x90; 0xc2];            (* seto r10b *)
 [0x0f; 0x91; 0xc0];                  (* setno al *)
 [0x41; 0x0f; 0x91; 0xc2];            (* setno r10b *)
 [0x0f; 0x92; 0xc0];                  (* setb al *)
 [0x41; 0x0f; 0x92; 0xc2];            (* setb r10b *)
 [0x0f; 0x93; 0xc0];                  (* setnb al *)
 [0x41; 0x0f; 0x93; 0xc2];            (* setnb r10b *)
 [0x0f; 0x94; 0xc0];                  (* setz al *)
 [0x41; 0x0f; 0x94; 0xc2];            (* setz r10b *)
 [0x0f; 0x95; 0xc0];                  (* setnz al *)
 [0x41; 0x0f; 0x95; 0xc2];            (* setnz r10b *)
 [0x0f; 0x96; 0xc0];                  (* setbe al *)
 [0x41; 0x0f; 0x96; 0xc2];            (* setbe r10b *)
 [0x0f; 0x97; 0xc0];                  (* setnbe al *)
 [0x41; 0x0f; 0x97; 0xc2];            (* setnbe r10b *)
 [0x0f; 0x98; 0xc0];                  (* sets al *)
 [0x41; 0x0f; 0x98; 0xc2];            (* sets r10b *)
 [0x0f; 0x99; 0xc0];                  (* setns al *)
 [0x41; 0x0f; 0x99; 0xc2];            (* setns r10b *)
 [0x0f; 0x9a; 0xc0];                  (* setp al *)
 [0x41; 0x0f; 0x9a; 0xc2];            (* setp r10b *)
 [0x0f; 0x9b; 0xc0];                  (* setnp al *)
 [0x41; 0x0f; 0x9b; 0xc2];            (* setnp r10b *)
 [0x0f; 0x9c; 0xc0];                  (* setl al *)
 [0x41; 0x0f; 0x9c; 0xc2];            (* setl r10b *)
 [0x0f; 0x9d; 0xc0];                  (* setnl al *)
 [0x41; 0x0f; 0x9d; 0xc2];            (* setnl r10b *)
 [0x0f; 0x9e; 0xc0];                  (* setle al *)
 [0x41; 0x0f; 0x9e; 0xc2];            (* setle r10b *)
 [0x0f; 0x9f; 0xc0];                  (* setnle al *)
 [0x41; 0x0f; 0x9f; 0xc2];            (* setnle r10b *)
 [0x0f; 0x92; 0xc7];                  (* setb bh *)
 [0x40; 0x0f; 0x92; 0xc7];            (* setb dil *)
 [0x0f; 0x97; 0xc7];                  (* setnbe bh *)
 [0x40; 0x0f; 0x97; 0xc7];            (* setnbe dil *)
 [0x0f; 0x9c; 0xc7];                  (* setl bh *)
 [0x40; 0x0f; 0x9c; 0xc7];            (* setl dil *)
 [0x0f; 0x9f; 0xc7];                  (* setnle bh *)
 [0x40; 0x0f; 0x9f; 0xc7];            (* setnle dil *)
 (* TZCNT, LZCNT, 64-bit and 32-bit *)
 [0xf3; 0x48; 0x0f; 0xbc; 0xc1];      (* tzcnt rax, rcx *)
 [0xf3; 0x0f; 0xbc; 0xc1];            (* tzcnt eax, ecx *)
 [0xf3; 0x4d; 0x0f; 0xbc; 0xcf];      (* tzcnt r9, r15 *)
 [0xf3; 0x44; 0x0f; 0xbc; 0xd3];      (* tzcnt r10d, ebx *)
 [0xf3; 0x48; 0x0f; 0xbd; 0xc1];      (* lzcnt rax, rcx *)
 [0xf3; 0x0f; 0xbd; 0xc1];            (* lzcnt eax, ecx *)
 [0xf3; 0x4d; 0x0f; 0xbd; 0xcf];      (* lzcnt r9, r15 *)
 [0xf3; 0x44; 0x0f; 0xbd; 0xd3];      (* lzcnt r10d, ebx *)
 (* ROR, RCL, RCR by imm8, 1 and CL, 64-bit and 32-bit *)
 [0x48; 0xc1; 0xc8; 0x0d];            (* ror rax, 13 *)
 [0xd1; 0xc9];                        (* ror ecx, 1 *)
 [0x48; 0xd3; 0xca];                  (* ror rdx, cl *)
 [0x41; 0xc1; 0xcb; 0x1f];            (* ror r11d, 31 *)
 [0x48; 0xc1; 0xd3; 0x07];            (* rcl rbx, 7 *)
 [0xd1; 0xd6];                        (* rcl esi, 1 *)
 [0x48; 0xd3; 0xd7];                  (* rcl rdi, cl *)
 [0x49; 0xc1; 0xd4; 0x3f];            (* rcl r12, 63 *)
 [0x49; 0xc1; 0xdd; 0x05];            (* rcr r13, 5 *)
 [0xd3; 0xd8];                        (* rcr eax, cl *)
 [0x41; 0xc1; 0xd8; 0x21];            (* rcr r8d, 33 *)
 [0x48; 0xd1; 0xde];                  (* rcr rsi, 1 *)
 (* 8-bit rotates and shifts *)
 [0xc0; 0xc0; 0x03];                  (* rol al, 3 *)
 [0xc0; 0xc9; 0x09];                  (* ror cl, 9 *)
 [0xc0; 0xd0; 0x09];                  (* rcl al, 9 *)
 [0xd0; 0xda];                        (* rcr dl, 1 *)
 [0x41; 0xd2; 0xc1];                  (* rol r9b, cl *)
 [0xd2; 0xe0];                        (* shl al, cl *)
 [0xc0; 0xeb; 0x03];                  (* shr bl, 3 *)
 [0xd0; 0xf9];                        (* sar cl, 1 *)
 [0x40; 0xc0; 0xe6; 0x07];            (* shl sil, 7 *)
 (* 16-bit rotates and shifts by imm8 *)
 [0x66; 0xc1; 0xc0; 0x05];            (* rol ax, 5 *)
 [0x66; 0xc1; 0xd1; 0x11];            (* rcl cx, 17 *)
 [0x66; 0xc1; 0xcb; 0x10];            (* ror bx, 16 *)
 [0x66; 0xc1; 0xe0; 0x03];            (* shl ax, 3 *)
 [0x66; 0xc1; 0xfa; 0x0f];            (* sar dx, 15 *)
 [0x66; 0x41; 0xc1; 0xe1; 0x09];      (* shl r9w, 9 *)
 (* 8-bit ALU, MOV, TEST, INC, DEC, NEG, NOT, MUL, IMUL *)
 [0x00; 0xc8];                        (* add al, cl *)
 [0x10; 0xf3];                        (* adc bl, dh *)
 [0x45; 0x18; 0xd1];                  (* sbb r9b, r10b *)
 [0x40; 0x28; 0xfe];                  (* sub sil, dil *)
 [0x20; 0xec];                        (* and ah, ch *)
 [0x08; 0xc2];                        (* or dl, al *)
 [0x30; 0xd9];                        (* xor cl, bl *)
 [0x38; 0xc4];                        (* cmp ah, al *)
 [0x3c; 0x7f];                        (* cmp al, 0x7f *)
 [0x04; 0x80];                        (* add al, 0x80 *)
 [0x41; 0x80; 0xc0; 0x80];            (* add r8b, 0x80 *)
 [0x80; 0xef; 0x01];                  (* sub bh, 1 *)
 [0x80; 0xd9; 0x33];                  (* sbb cl, 0x33 *)
 [0x84; 0xd8];                        (* test al, bl *)
 [0x41; 0xf6; 0xc3; 0x55];            (* test r11b, 0x55 *)
 [0x88; 0xe0];                        (* mov al, ah *)
 [0x8a; 0xcf];                        (* mov cl, bh *)
 [0x41; 0xb4; 0x5a];                  (* mov r12b, 0x5a *)
 [0xb4; 0xa5];                        (* mov ah, 0xa5 *)
 [0xc6; 0xc2; 0x33];                  (* mov dl, 0x33 *)
 [0xfe; 0xc0];                        (* inc al *)
 [0x41; 0xfe; 0xcf];                  (* dec r15b *)
 [0xf6; 0xdb];                        (* neg bl *)
 [0xf6; 0xd1];                        (* not cl *)
 [0xf6; 0xe1];                        (* mul cl *)
 [0xf6; 0xee];                        (* imul dh *)
 (* 16-bit ALU and MOV *)
 [0x66; 0x01; 0xc8];                  (* add ax, cx *)
 [0x66; 0x45; 0x29; 0xd1];            (* sub r9w, r10w *)
 [0x66; 0x11; 0xda];                  (* adc dx, bx *)
 [0x66; 0x19; 0xfe];                  (* sbb si, di *)
 [0x66; 0x21; 0xc8];                  (* and ax, cx *)
 [0x66; 0x09; 0xd3];                  (* or bx, dx *)
 [0x66; 0x31; 0xf7];                  (* xor di, si *)
 [0x66; 0x39; 0xc8];                  (* cmp ax, cx *)
 [0x66; 0x81; 0xc1; 0x34; 0x12];      (* add cx, 0x1234 *)
 [0x66; 0x83; 0xe8; 0x05];            (* sub ax, 5 *)
 [0x66; 0x05; 0x34; 0x12];            (* add ax, 0x1234 *)
 [0x66; 0x89; 0xc1];                  (* mov cx, ax *)
 [0x66; 0xb8; 0x34; 0x12];            (* mov ax, 0x1234 *)
 [0x66; 0x41; 0xc7; 0xc1; 0xcd; 0xab]; (* mov r9w, 0xabcd *)
 (* Shifts and rotates by 0 or a multiple of the size after masking *)
 [0xc1; 0xc8; 0x20];                  (* ror eax, 32 *)
 [0xc1; 0xe1; 0x20];                  (* shl ecx, 32 *)
 [0xc1; 0xd2; 0x20];                  (* rcl edx, 32 *)
 [0x48; 0xc1; 0xc8; 0x40];            (* ror rax, 64 *)
 [0x48; 0xc1; 0xeb; 0x40];            (* shr rbx, 64 *)
 [0xc0; 0xc0; 0x08];                  (* rol al, 8 *)
 [0xc0; 0xdb; 0x12];                  (* rcr bl, 18 *)
 [0x66; 0xc1; 0xca; 0x20];            (* ror dx, 32 *)
 (*** Added for coverage of prefix variants the decoder accepts: REX.W
  *** or VEX.W=1 where it is ignored, a REX prefix without W, a repeated
  *** 66, 66 with REX.W (W wins), the 3-byte VEX form for map 0F, and the
  *** segment-prefixed multi-byte NOPs. ***)
 (* REX.W ignored *)
 [0x49; 0xf6; 0xc3; 0x55];                    (* rex.WB test r11b,0x55 *)
 [0x48; 0xf6; 0xd1];                          (* rex.W not cl *)
 [0x48; 0xf6; 0xdb];                          (* rex.W neg bl *)
 [0x48; 0xf6; 0xe1];                          (* rex.W mul cl *)
 [0x48; 0xfe; 0xc0];                          (* rex.W inc al *)
 [0x49; 0xfe; 0xcf];                          (* rex.WB dec r15b *)
 [0x48; 0x00; 0xc8];                          (* rex.W add al,cl *)
 [0x48; 0x3c; 0x7f];                          (* rex.W cmp al,0x7f *)
 [0xf3; 0x48; 0x0f; 0x1e; 0xfa];              (* rex.W endbr64 *)
 [0x66; 0x48; 0x0f; 0x38; 0x00; 0xd3];        (* rex.W pshufb xmm2,xmm3 *)
 [0x66; 0x48; 0x0f; 0x38; 0xdc; 0xc1];        (* rex.W aesenc xmm0,xmm1 *)
 [0x66; 0x48; 0x0f; 0x38; 0xdd; 0xe5];        (* rex.W aesenclast xmm4,xmm5 *)
 [0x66; 0x4d; 0x0f; 0x38; 0xde; 0xc1];        (* rex.WRB aesdec xmm8,xmm9 *)
 [0x66; 0x4d; 0x0f; 0x38; 0xdf; 0xe5];        (* rex.WRB aesdeclast xmm12,xmm13 *)
 [0x66; 0x48; 0x0f; 0x3a; 0x0e; 0xd3; 0xaa];  (* rex.W pblendw xmm2,xmm3,0xaa *)
 [0x66; 0x48; 0x0f; 0x3a; 0xdf; 0xc8; 0x01];  (* rex.W aeskeygenassist xmm1,xmm0,0x1 *)
 [0x66; 0x48; 0x0f; 0x65; 0xca];              (* rex.W pcmpgtw xmm1,xmm2 *)
 [0x66; 0x4d; 0x0f; 0x66; 0xfe];              (* rex.WRB pcmpgtd xmm15,xmm14 *)
 [0x66; 0x48; 0x0f; 0x6f; 0xc8];              (* rex.W movdqa xmm1,xmm0 *)
 [0x66; 0x48; 0x0f; 0x70; 0xc9; 0x55];        (* rex.W pshufd xmm1,xmm1,0x55 *)
 [0x66; 0x48; 0x0f; 0x71; 0xd3; 0x04];        (* rex.W psrlw xmm3,0x4 *)
 [0x66; 0x48; 0x0f; 0x72; 0xe1; 0x1f];        (* rex.W psrad xmm1,0x1f *)
 [0x48; 0x0f; 0x95; 0xc0];                    (* rex.W setne al *)
 [0x66; 0x48; 0x0f; 0xd4; 0xd3];              (* rex.W paddq xmm2,xmm3 *)
 [0x66; 0x49; 0x0f; 0xd6; 0xc7];              (* rex.WB movq xmm15,xmm0 *)
 [0x66; 0x4c; 0x0f; 0xd7; 0xd9];              (* pmovmskb r11,xmm1 *)
 [0x66; 0x48; 0x0f; 0xdb; 0xd5];              (* rex.W pand xmm2,xmm5 *)
 [0x66; 0x48; 0x0f; 0xef; 0xca];              (* rex.W pxor xmm1,xmm2 *)
 [0x66; 0x48; 0x0f; 0xfe; 0xd3];              (* rex.W paddd xmm2,xmm3 *)
 [0x49; 0x80; 0xc0; 0x80];                    (* rex.WB add r8b,0x80 *)
 [0x48; 0x84; 0xd8];                          (* rex.W test al,bl *)
 [0x48; 0x86; 0xfe];                          (* rex.W xchg sil,dil *)
 [0x66; 0x48; 0x90];                          (* xchg rax,rax *)
 [0x49; 0xb4; 0x5a];                          (* rex.WB mov r12b,0x5a *)
 [0x48; 0xc0; 0xc0; 0x03];                    (* rex.W rol al,0x3 *)
 [0x48; 0xc6; 0xc2; 0x33];                    (* rex.W mov dl,0x33 *)
 [0x48; 0xd0; 0xda];                          (* rex.W rcr dl,1 *)
 [0x48; 0xf5];                                (* rex.W cmc *)
 [0x48; 0xf8];                                (* rex.W clc *)
 [0x48; 0xf9];                                (* rex.W stc *)
 [0x48; 0xfc];                                (* rex.W cld *)
 [0x48; 0xfd];                                (* rex.W std *)
 (* REX without W *)
 [0x40; 0xf6; 0xd1];                          (* rex not cl *)
 [0x40; 0xf6; 0xdb];                          (* rex neg bl *)
 [0x40; 0xf6; 0xe1];                          (* rex mul cl *)
 [0x40; 0xff; 0xc0];                          (* rex inc eax *)
 [0x40; 0x3d; 0x00; 0x01; 0x00; 0x00];        (* rex cmp eax,0x100 *)
 [0xf3; 0x40; 0x0f; 0x1e; 0xfa];              (* rex endbr64 *)
 [0x40; 0x0f; 0x1f; 0x4f; 0x00];              (* rex nop DWORD PTR [rdi+0x0] *)
 [0x66; 0x40; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00]; (* rex nop WORD PTR [rax+rax*1+0x0] *)
 [0x66; 0x2e; 0x40; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00]; (* cs rex nop WORD PTR [rax+rax*1+0x0] *)
 [0x66; 0x40; 0x0f; 0x38; 0xdc; 0xc1];        (* rex aesenc xmm0,xmm1 *)
 [0x66; 0x40; 0x0f; 0x38; 0xdd; 0xe5];        (* rex aesenclast xmm4,xmm5 *)
 [0x66; 0x40; 0x0f; 0x38; 0xf6; 0xc1];        (* rex adcx eax,ecx *)
 [0x66; 0x40; 0x0f; 0x3a; 0xdf; 0xc8; 0x01];  (* rex aeskeygenassist xmm1,xmm0,0x1 *)
 [0x66; 0x40; 0x0f; 0x6f; 0xc8];              (* rex movdqa xmm1,xmm0 *)
 [0x40; 0x0f; 0xbc; 0xc1];                    (* rex bsf eax,ecx *)
 [0x40; 0x0f; 0xbd; 0xc1];                    (* rex bsr eax,ecx *)
 [0x40; 0x84; 0xd8];                          (* rex test al,bl *)
 [0x66; 0x40; 0x90];                          (* rex xchg ax,ax *)
 [0x40; 0xf5];                                (* rex cmc *)
 [0x40; 0xf8];                                (* rex clc *)
 [0x40; 0xf9];                                (* rex stc *)
 [0x40; 0xfc];                                (* rex cld *)
 [0x40; 0xfd];                                (* rex std *)
 (* 66 66 repeated *)
 [0x66; 0x66; 0x01; 0xc8];                    (* data16 add ax,cx *)
 [0x66; 0x66; 0x05; 0x34; 0x12];              (* data16 add ax,0x1234 *)
 [0x66; 0x66; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00]; (* data16 nop WORD PTR [rax+rax*1+0x0] *)
 [0x66; 0x66; 0x0f; 0x38; 0x00; 0xd3];        (* data16 pshufb xmm2,xmm3 *)
 [0x66; 0x66; 0x0f; 0x38; 0xdc; 0xc1];        (* data16 aesenc xmm0,xmm1 *)
 [0x66; 0x66; 0x0f; 0x38; 0xdd; 0xe5];        (* data16 aesenclast xmm4,xmm5 *)
 [0x66; 0x66; 0x45; 0x0f; 0x38; 0xde; 0xc1];  (* data16 aesdec xmm8,xmm9 *)
 [0x66; 0x66; 0x45; 0x0f; 0x38; 0xdf; 0xe5];  (* data16 aesdeclast xmm12,xmm13 *)
 [0x66; 0x66; 0x4d; 0x0f; 0x38; 0xf6; 0xd2];  (* data16 adcx r10,r10 *)
 [0x66; 0x66; 0x0f; 0x3a; 0x0e; 0xd3; 0xaa];  (* data16 pblendw xmm2,xmm3,0xaa *)
 [0x66; 0x66; 0x48; 0x0f; 0x3a; 0x22; 0xc0; 0x01]; (* data16 pinsrq xmm0,rax,0x1 *)
 [0x66; 0x66; 0x0f; 0x3a; 0x22; 0xf8; 0x03];  (* data16 pinsrd xmm7,eax,0x3 *)
 [0x66; 0x66; 0x0f; 0x3a; 0xdf; 0xc8; 0x01];  (* data16 aeskeygenassist xmm1,xmm0,0x1 *)
 [0x66; 0x66; 0x0f; 0x65; 0xca];              (* data16 pcmpgtw xmm1,xmm2 *)
 [0x66; 0x66; 0x45; 0x0f; 0x66; 0xfe];        (* data16 pcmpgtd xmm15,xmm14 *)
 [0x66; 0x66; 0x0f; 0x6e; 0xc0];              (* data16 movd xmm0,eax *)
 [0x66; 0x66; 0x48; 0x0f; 0x6e; 0xc0];        (* data16 movq xmm0,rax *)
 [0x66; 0x66; 0x0f; 0x6f; 0xc8];              (* data16 movdqa xmm1,xmm0 *)
 [0x66; 0x66; 0x0f; 0x70; 0xc9; 0x55];        (* data16 pshufd xmm1,xmm1,0x55 *)
 [0x66; 0x66; 0x0f; 0x71; 0xd3; 0x04];        (* data16 psrlw xmm3,0x4 *)
 [0x66; 0x66; 0x0f; 0x72; 0xe1; 0x1f];        (* data16 psrad xmm1,0x1f *)
 [0x66; 0x66; 0x48; 0x0f; 0x7e; 0xd1];        (* data16 movq rcx,xmm2 *)
 [0x66; 0x66; 0x0f; 0x7e; 0xc0];              (* data16 movd eax,xmm0 *)
 [0x66; 0x66; 0x0f; 0xd4; 0xd3];              (* data16 paddq xmm2,xmm3 *)
 [0x66; 0x66; 0x41; 0x0f; 0xd6; 0xc7];        (* data16 movq xmm15,xmm0 *)
 [0x66; 0x66; 0x44; 0x0f; 0xd7; 0xd9];        (* data16 pmovmskb r11d,xmm1 *)
 [0x66; 0x66; 0x0f; 0xdb; 0xd5];              (* data16 pand xmm2,xmm5 *)
 [0x66; 0x66; 0x0f; 0xef; 0xca];              (* data16 pxor xmm1,xmm2 *)
 [0x66; 0x66; 0x0f; 0xfe; 0xd3];              (* data16 paddd xmm2,xmm3 *)
 [0x66; 0x66; 0x81; 0xc1; 0x34; 0x12];        (* data16 add cx,0x1234 *)
 [0x66; 0x66; 0x83; 0xe8; 0x05];              (* data16 sub ax,0x5 *)
 [0x66; 0x66; 0x87; 0xfe];                    (* data16 xchg si,di *)
 [0x66; 0x66; 0x89; 0xc1];                    (* data16 mov cx,ax *)
 [0x66; 0x66; 0x90];                          (* data16 xchg ax,ax *)
 [0x66; 0x66; 0xb8; 0x34; 0x12];              (* data16 mov ax,0x1234 *)
 [0x66; 0x66; 0xc1; 0xc0; 0x05];              (* data16 rol ax,0x5 *)
 [0x66; 0x66; 0x41; 0xc7; 0xc1; 0xcd; 0xab];  (* data16 mov r9w,0xabcd *)
 (* 66 + REX.W *)
 [0x66; 0x48; 0x01; 0xc8];                    (* data16 add rax,rcx *)
 [0x66; 0x48; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00]; (* data16 nop QWORD PTR [rax+rax*1+0x0] *)
 [0x66; 0x2e; 0x48; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00]; (* data16 cs nop QWORD PTR [rax+rax*1+0x0] *)
 [0x66; 0x48; 0x83; 0xe8; 0x05];              (* data16 sub rax,0x5 *)
 [0x66; 0x48; 0x87; 0xfe];                    (* data16 xchg rsi,rdi *)
 [0x66; 0x48; 0x89; 0xc1];                    (* data16 mov rcx,rax *)
 [0x66; 0x48; 0xc1; 0xc0; 0x05];              (* data16 rol rax,0x5 *)
 (* C4 for map 0F *)
 [0xc4; 0xe1; 0x78; 0x77];                    (* vzeroupper *)
 [0xc4; 0x61; 0x79; 0x7e; 0xf1];              (* vmovd ecx,xmm14 *)
 [0xc4; 0xe1; 0x7a; 0x7e; 0xca];              (* vmovq xmm1,xmm2 *)
 [0xc4; 0x61; 0x7d; 0x7f; 0xc4];              (* vmovdqa ymm4,ymm8 *)
 [0xc4; 0x61; 0x7e; 0x7f; 0xfe];              (* vmovdqu ymm6,ymm15 *)
 [0xc4; 0xe1; 0x7d; 0xdb; 0xc1];              (* vpand ymm0,ymm0,ymm1 *)
 (* VEX.W=1 ignored *)
 [0xc4; 0xe2; 0xd1; 0x00; 0xf6];              (* vpshufb xmm6,xmm5,xmm6 *)
 [0xc4; 0xe2; 0xfd; 0x04; 0xc1];              (* vpmaddubsw ymm0,ymm0,ymm1 *)
 [0xc4; 0xc2; 0xf5; 0x0b; 0xcc];              (* vpmulhrsw ymm1,ymm1,ymm12 *)
 [0xc4; 0xe2; 0xfd; 0x17; 0xc9];              (* vptest ymm1,ymm1 *)
 [0xc4; 0xe2; 0xfd; 0x1e; 0xc1];              (* vpabsd ymm0,ymm1 *)
 [0xc4; 0xe2; 0xfd; 0x21; 0xce];              (* vpmovsxbd ymm1,xmm6 *)
 [0xc4; 0xe2; 0xfd; 0x30; 0xc1];              (* vpmovzxbw ymm0,xmm1 *)
 [0xc4; 0xe2; 0xfd; 0x31; 0xe4];              (* vpmovzxbd ymm4,xmm4 *)
 [0xc4; 0x62; 0x9d; 0x40; 0xe0];              (* vpmulld ymm12,ymm12,ymm0 *)
 [0xc4; 0x61; 0xfe; 0x12; 0xd4];              (* vmovsldup ymm10,ymm4 *)
 [0xc4; 0x61; 0xfc; 0x50; 0xc4];              (* vmovmskps r8,ymm4 *)
 [0xc4; 0x61; 0xfd; 0xd7; 0xc1];              (* vpmovmskb r8,ymm1 *)
 [0xc4; 0xe1; 0xfe; 0x16; 0xcb];              (* vmovshdup ymm1,ymm3 *)
 [0xc4; 0xe1; 0xf8; 0x77];                    (* vzeroupper *)
 [0xc4; 0x61; 0xe5; 0x6c; 0xd4];              (* vpunpcklqdq ymm10,ymm3,ymm4 *)
 [0xc4; 0xc1; 0xfd; 0x6d; 0xc2];              (* vpunpckhqdq ymm0,ymm0,ymm10 *)
 [0xc4; 0xe1; 0xfd; 0x67; 0xc1];              (* vpackuswb ymm0,ymm0,ymm1 *)
 [0xc4; 0xe1; 0xfd; 0x6f; 0xd6];              (* vmovdqa ymm2,ymm6 *)
 [0xc4; 0x41; 0xfe; 0x6f; 0xd6];              (* vmovdqu ymm10,ymm14 *)
 [0xc4; 0xe1; 0xfa; 0x7e; 0xca];              (* vmovq xmm1,xmm2 *)
 [0xc4; 0x61; 0xfd; 0x7f; 0xc4];              (* vmovdqa ymm4,ymm8 *)
 [0xc4; 0x61; 0xfe; 0x7f; 0xfe];              (* vmovdqu ymm6,ymm15 *)
 [0xc4; 0xe1; 0xfd; 0x65; 0xc1];              (* vpcmpgtw ymm0,ymm0,ymm1 *)
 [0xc4; 0xe1; 0xfd; 0x66; 0xc2];              (* vpcmpgtd ymm0,ymm0,ymm2 *)
 [0xc4; 0xe1; 0xcd; 0xd4; 0xd2];              (* vpaddq ymm2,ymm6,ymm2 *)
 [0xc4; 0x61; 0x9d; 0xd5; 0xd2];              (* vpmullw ymm10,ymm12,ymm2 *)
 [0xc4; 0xe1; 0xfd; 0xdb; 0xc1];              (* vpand ymm0,ymm0,ymm1 *)
 [0xc4; 0xe1; 0xfd; 0xdf; 0xc1];              (* vpandn ymm0,ymm0,ymm1 *)
 [0xc4; 0xc1; 0xf5; 0xe4; 0xcb];              (* vpmulhuw ymm1,ymm1,ymm11 *)
 [0xc4; 0x41; 0xfd; 0xe5; 0xd2];              (* vpmulhw ymm10,ymm0,ymm10 *)
 [0xc4; 0xe1; 0xfd; 0xeb; 0xc1];              (* vpor ymm0,ymm0,ymm1 *)
 [0xc4; 0xe1; 0xf1; 0xef; 0xc9];              (* vpxor xmm1,xmm1,xmm1 *)
 [0xc4; 0xe1; 0xfd; 0xf5; 0xc1];              (* vpmaddwd ymm0,ymm0,ymm1 *)
 [0xc4; 0xe1; 0xe5; 0xf8; 0xc0];              (* vpsubb ymm0,ymm3,ymm0 *)
 [0xc4; 0x41; 0xad; 0xf9; 0xd4];              (* vpsubw ymm10,ymm10,ymm12 *)
 [0xc4; 0xe1; 0xfd; 0xfa; 0xc1];              (* vpsubd ymm0,ymm0,ymm1 *)
 [0xc4; 0xc1; 0xed; 0xfb; 0xd2];              (* vpsubq ymm2,ymm2,ymm10 *)
 [0xc4; 0xe1; 0xfd; 0xfc; 0xc1];              (* vpaddb ymm0,ymm0,ymm1 *)
 [0xc4; 0x41; 0xad; 0xfd; 0xd4];              (* vpaddw ymm10,ymm10,ymm12 *)
 [0xc4; 0xc1; 0xfd; 0xfe; 0xc3];              (* vpaddd ymm0,ymm0,ymm11 *)
 [0xc4; 0xc1; 0xf5; 0x71; 0xd1; 0x04];        (* vpsrlw ymm1,ymm9,0x4 *)
 [0xc4; 0xc1; 0x9d; 0x71; 0xe4; 0x0a];        (* vpsraw ymm12,ymm12,0xa *)
 [0xc4; 0xe1; 0xf5; 0x71; 0xf0; 0x04];        (* vpsllw ymm1,ymm0,0x4 *)
 [0xc4; 0xe1; 0xf5; 0x72; 0xd1; 0x07];        (* vpsrld ymm1,ymm1,0x7 *)
 [0xc4; 0xc1; 0x9d; 0x72; 0xe4; 0x17];        (* vpsrad ymm12,ymm12,0x17 *)
 [0xc4; 0xe1; 0xfd; 0x72; 0xf0; 0x01];        (* vpslld ymm0,ymm0,0x1 *)
 [0xc4; 0xe1; 0xfd; 0x73; 0xd3; 0x17];        (* vpsrlq ymm0,ymm3,0x17 *)
 [0xc4; 0xe1; 0xd1; 0x73; 0xdd; 0x08];        (* vpsrldq xmm5,xmm5,0x8 *)
 [0xc4; 0xe1; 0xfd; 0x73; 0xf0; 0x01];        (* vpsllq ymm0,ymm0,0x1 *)
 [0xc4; 0xc1; 0xc9; 0xc4; 0xf0; 0x00];        (* vpinsrw xmm6,xmm6,r8d,0x0 *)
 [0xc4; 0x43; 0xe5; 0x0e; 0xd2; 0xaa];        (* vpblendw ymm10,ymm3,ymm10,0xaa *)
 [0xc4; 0xe3; 0xe9; 0x44; 0xcb; 0x00];        (* vpclmullqlqdq xmm1,xmm2,xmm3 *)
 (* Segment-prefixed multi-byte NOPs *)
 [0x2e; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00]; (* cs nop DWORD PTR [rax+rax*1+0x0] *)
 [0x3e; 0x0f; 0x1f; 0x44; 0x00; 0x00];        (* ds nop DWORD PTR [rax+rax*1+0x0] *)
 [0x26; 0x0f; 0x1f; 0x40; 0x00];              (* es nop DWORD PTR [rax+0x0] *)
 [0x36; 0x0f; 0x1f; 0x00];                    (* ss nop DWORD PTR [rax] *)
 [0x66; 0x3e; 0x0f; 0x1f; 0x44; 0x00; 0x00];  (* ds nop WORD PTR [rax+rax*1+0x0] *)
 [0x66; 0x26; 0x0f; 0x1f; 0x84; 0x00; 0x00; 0x00; 0x00; 0x00]; (* es nop WORD PTR [rax+rax*1+0x0] *)
 [0x66; 0x36; 0x0f; 0x1f; 0x40; 0x00];        (* ss nop WORD PTR [rax+0x0] *)
];;

(*** The hand-written AVX-512 cases, each also run once in a cosimulation
 *** with the 312-word layout (see x86_fixed_cases) ***)

let iclasses_avx512 =
[[0x62; 0xF3; 0x75; 0x48; 0x25; 0xC2; 0xCA]; (* VPTERNLOGD zmm0, zmm1, zmm2, 0xCA *)
 [0x62; 0xF3; 0x75; 0x49; 0x25; 0xC2; 0x96]; (* VPTERNLOGD zmm0{k1}, zmm1, zmm2, 0x96 *)
 [0x62; 0xF3; 0x75; 0xCA; 0x25; 0xC2; 0xD2]  (* VPTERNLOGD zmm0{k2}{z}, zmm1, zmm2, 0xD2 *)
] @
[[0x62; 0xf3; 0xf5; 0x48; 0x25; 0xc2; 0x96]; (* vpternlogq $0x96,zmm2,zmm1,zmm0 *)
 [0x62; 0x23; 0xa5; 0x4b; 0x25; 0xf4; 0xd2]; (* vpternlogq $0xd2,zmm20,zmm11,zmm30{k3} *)
 [0x62; 0xf1; 0xf5; 0x48; 0xef; 0xc2];       (* vpxorq zmm2,zmm1,zmm0 *)
 [0x62; 0x21; 0xa5; 0x49; 0xef; 0xf4];       (* vpxorq zmm20,zmm11,zmm30{k1} *)
 [0x62; 0x71; 0xbd; 0xca; 0xef; 0xcf];       (* vpxorq zmm7,zmm8,zmm9{k2}{z} *)
 [0x62; 0xf1; 0xe5; 0x48; 0x72; 0xc8; 0x01]; (* vprolq $1,zmm0,zmm3 *)
 [0x62; 0x91; 0xfd; 0x44; 0x72; 0xcf; 0x11]; (* vprolq $17,zmm31,zmm16{k4} *)
 [0x62; 0xf2; 0xf5; 0x48; 0x15; 0xc5];       (* vprolvq zmm5,zmm1,zmm0 *)
 [0x62; 0x22; 0xc5; 0x45; 0x15; 0xc6];       (* vprolvq zmm22,zmm23,zmm24{k5} *)
 [0x62; 0xf2; 0x95; 0x48; 0x36; 0xd0];       (* vpermq zmm0,zmm13,zmm2 *)
 [0x62; 0xa2; 0xe5; 0x46; 0x36; 0xe2];       (* vpermq zmm18,zmm19,zmm20{k6} *)
 [0x62; 0xf2; 0xf5; 0x4a; 0x64; 0xea];       (* vpblendmq zmm2,zmm1,zmm5{k2} *)
 [0x62; 0x02; 0x95; 0x47; 0x64; 0xf4];       (* vpblendmq zmm28,zmm29,zmm30{k7} *)
 [0x62; 0x71; 0xfd; 0x48; 0x6f; 0xed];       (* vmovdqa64 zmm5,zmm13 *)
 [0x62; 0x01; 0xfd; 0x49; 0x6f; 0xd1];       (* vmovdqa64 zmm25,zmm26{k1} *)
 [0x62; 0x71; 0xfe; 0xcd; 0x6f; 0xed];       (* vmovdqu64 zmm5,zmm13{k5}{z} *)
 [0xc5; 0xcc; 0x46; 0xf6];                   (* kxnorw k6,k6,k6 *)
 [0xc5; 0xec; 0x46; 0xd9];                   (* kxnorw k1,k2,k3 *)
 [0xc4; 0xe3; 0xf9; 0x30; 0xce; 0x0f];       (* kshiftrw $15,k6,k1 *)
 [0xc4; 0xe3; 0xf9; 0x30; 0xe3; 0x0b];       (* kshiftrw $11,k3,k4 *)
 [0xc4; 0xe3; 0xf9; 0x32; 0xd1; 0x01];       (* kshiftlw $1,k1,k2 *)
 [0xc4; 0xe3; 0xf9; 0x32; 0xf5; 0x04]        (* kshiftlw $4,k5,k6 *)
] @
[[0x62; 0xf3; 0xe5; 0x28; 0x43; 0xe2; 0x01];       (* vshufi64x2 $1,ymm2,ymm3,ymm4 *)
 [0x62; 0x93; 0x95; 0x20; 0x43; 0xf9; 0x02];       (* vshufi64x2 $2,ymm25,ymm29,ymm7 *)
 [0x62; 0xf3; 0xe5; 0x48; 0x43; 0xe2; 0xb1];       (* vshufi64x2 $0xb1,zmm2,zmm3,zmm4 *)
 [0x62; 0xa3; 0xdd; 0x40; 0x43; 0xf2; 0x39];       (* vshufi64x2 $0x39,zmm18,zmm20,zmm22 *)
 [0x62; 0xf3; 0x65; 0x28; 0x38; 0xe2; 0x01];       (* vinserti32x4 $1,xmm2,ymm3,ymm4 *)
 [0x62; 0x93; 0x15; 0x20; 0x38; 0xf9; 0x00];       (* vinserti32x4 $0,xmm25,ymm29,ymm7 *)
 [0x62; 0xf3; 0x65; 0x48; 0x38; 0xe2; 0x03];       (* vinserti32x4 $3,xmm2,zmm3,zmm4 *)
 [0x62; 0xf3; 0x7d; 0x28; 0x39; 0xdc; 0x01];       (* vextracti32x4 $1,ymm3,xmm4 *)
 [0x62; 0x83; 0x7d; 0x48; 0x39; 0xe1; 0x02];       (* vextracti32x4 $2,zmm20,xmm25 *)
 [0x62; 0x91; 0x95; 0x20; 0x6d; 0xf9];             (* vpunpckhqdq ymm25,ymm29,ymm7 (EVEX) *)
 [0x62; 0xf1; 0xe5; 0x48; 0x6c; 0xe2];             (* vpunpcklqdq zmm2,zmm3,zmm4 (EVEX) *)
 [0x62; 0x92; 0xfd; 0x48; 0x59; 0xf9]              (* vpbroadcastq zmm7,xmm25 (EVEX) *)
] @
(*** General registers in rm (EVEX.X ignored), and k0 and an ignored VEX.B
 *** in the mask instructions ***)
[[0x62; 0xe1; 0xfd; 0x08; 0x6e; 0xc0]; (* vmovq xmm16,rax (EVEX) *)
 [0x62; 0xe1; 0xfd; 0x08; 0x7e; 0xc0]; (* vmovq rax,xmm16 (EVEX) *)
 [0x62; 0x41; 0xfd; 0x08; 0x6e; 0xf1]; (* vmovq xmm30,r9 (EVEX) *)
 [0x62; 0x41; 0xfd; 0x08; 0x7e; 0xea]; (* vmovq r10,xmm29 (EVEX) *)
 [0x62; 0xe3; 0xed; 0x00; 0x22; 0xca; 0x01]; (* vpinsrq xmm17,xmm18,rdx,0x1 (EVEX) *)
 [0x62; 0xd3; 0xdd; 0x00; 0x22; 0xdb; 0x00]; (* vpinsrq xmm3,xmm20,r11,0x0 (EVEX) *)
 [0x62; 0xe3; 0xfd; 0x08; 0x16; 0xd9; 0x01]; (* vpextrq rcx,xmm19,0x1 (EVEX) *)
 [0x62; 0xc3; 0xfd; 0x08; 0x16; 0xec; 0x00]; (* vpextrq r12,xmm21,0x0 (EVEX) *)
 [0xc5; 0xf4; 0x46; 0xc2]; (* kxnorw k0,k1,k2 *)
 [0xc5; 0xfc; 0x46; 0xd8]; (* kxnorw k3,k0,k0 *)
 [0xc4; 0xe3; 0xf9; 0x30; 0xc0; 0x03]; (* kshiftrw k0,k0,0x3 *)
 [0xc4; 0xe3; 0xf9; 0x32; 0xc8; 0x05]; (* kshiftlw k1,k0,0x5 *)
 [0xc4; 0xc3; 0xf9; 0x30; 0xce; 0x0f]  (* kshiftrw k1,k6,0xf with VEX.B = 0 *)
] @
(*** Encodings that the hardware and the decoder reject. The decoder also
 *** rejects k8-k15 in the mask instructions, which the SDM makes #UD, but
 *** they are not here since a processor has run one (c5 6c 46 d9) ***)
[[0x62; 0xf3; 0xe5; 0x08; 0x43; 0xe2; 0x01]; (* vshufi64x2 with EVEX.L'L = 00 (#UD) *)
 [0x62; 0xf3; 0x7d; 0x08; 0x39; 0xdc; 0x01]; (* vextracti32x4 with EVEX.L'L = 00 (#UD) *)
 [0x62; 0xf2; 0x95; 0x08; 0x36; 0xd0]; (* vpermq (vector) with EVEX.L'L = 00 (#UD) *)
 [0x62; 0xe1; 0xfd; 0x28; 0x6e; 0xc0]; (* vmovq xmm16,rax with EVEX.L'L = 01 (#UD) *)
 [0x62; 0xe3; 0xed; 0x20; 0x22; 0xca; 0x01]; (* vpinsrq with EVEX.L'L = 01 (#UD) *)
 [0x62; 0xf1; 0xf5; 0x28; 0x6f; 0xca]; (* vmovdqa64 with EVEX.vvvv not 1111 (#UD) *)
 [0x62; 0xe2; 0xf5; 0x28; 0x59; 0xc2]; (* vpbroadcastq with EVEX.vvvv not 1111 (#UD) *)
 [0xc4; 0xe3; 0xf1; 0x30; 0xc0; 0x03]; (* kshiftrw with VEX.vvvv not 1111 (#UD) *)
 [0x62; 0xf1; 0xf5; 0xc8; 0xef; 0xc2]; (* vpxorq zmm0{z} with no mask (#UD) *)
 [0x62; 0xf3; 0xe5; 0xc8; 0x43; 0xe2; 0xb1]; (* vshufi64x2 {z} with no mask *)
 [0x62; 0xf1; 0xfd; 0x88; 0x6f; 0xc1]  (* vmovdqa64 xmm0{z} with no mask *)
]
;;

let iclasses = iclasses_base @ iclasses_avx512;;

(* ------------------------------------------------------------------------- *)
(* Run a random example.                                                     *)
(* ------------------------------------------------------------------------- *)

let template =
 `nonoverlapping (word pc,LENGTH ibytes) (stackpointer,256)
  ==> ensures x86
     (\s. bytes_loaded s (word pc) ibytes /\
          additional_assumptions /\
          read RIP s = word pc /\
          read RSP s = stackpointer /\
          regfile s = input_state)
     (\s. read RIP s = word(pc + ibytes_length) /\
          read RSP s = stackpointer /\
          regfile s = output_state)
     (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RBX; RBP; RSI; RDI;
                 R8; R9; R10; R11; R12; R13; R14; R15] ,,
      MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                 ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
      MAYCHANGE [memory :> bytes(stackpointer,256)] ,,
      MAYCHANGE [CF; PF; AF; ZF; SF; OF; DF] ,, MAYCHANGE [events])`;;

let template_zmm =
 `nonoverlapping (word pc,LENGTH ibytes) (stackpointer,256)
  ==> ensures x86
     (\s. bytes_loaded s (word pc) ibytes /\
          additional_assumptions /\
          read RIP s = word pc /\
          read RSP s = stackpointer /\
          regfile_zmm s = input_state)
     (\s. read RIP s = word(pc + ibytes_length) /\
          read RSP s = stackpointer /\
          regfile_zmm s = output_state)
     (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RBX; RBP; RSI; RDI;
                 R8; R9; R10; R11; R12; R13; R14; R15] ,,
      MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                 ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15;
                 ZMM16; ZMM17; ZMM18; ZMM19; ZMM20; ZMM21; ZMM22; ZMM23;
                 ZMM24; ZMM25; ZMM26; ZMM27; ZMM28; ZMM29; ZMM30; ZMM31] ,,
      MAYCHANGE [K0; K1; K2; K3; K4; K5; K6; K7] ,,
      MAYCHANGE [memory :> bytes(stackpointer,256)] ,,
      MAYCHANGE [CF; PF; AF; ZF; SF; OF; DF] ,, MAYCHANGE [events])`;;

let num_two_to_64 = Num.num_of_string "18446744073709551616";;

let rec split_first_n (ls: 'a list) (n: int) =
  if n = 0 then ([], ls)
  else match ls with
    | h::t -> let l1, l2 = split_first_n t (n-1) in (h::l1, l2)
    | [] -> failwith "n cannot be smaller than the length of ls";;

(*** Accept a residual goal if it only constrains undefined values. Each
 *** conjunct must have one of the forms below, and it then suggests a
 *** value for its undefined variable. Since a conjunct can be impossible
 *** on its own (word_zx u = word 4294967296) or contradict another one
 *** (u /\ ~u), check that one choice of all the variables makes the whole
 *** residue true, instead of just checking the conjuncts' shapes.
 ***)

let only_undefinedness =
  let zx_tm = `word_zx:int32->int64`
  and trunc_tm = `word_zx:int64->int32` in
  let is_undefname s =
     String.length s >= 10 && String.sub s 0 10 = "undefined_" in
  let is_undef t = is_var t && is_undefname (fst(dest_var t)) in
  let witness tm = match tm with
      Comb(Comb(Const("=",_),l),r) when is_undef l -> r,l
    | Comb(Comb(Const("=",_),Comb(z,l)),r) when z = zx_tm && is_undef l ->
        mk_comb(trunc_tm,r),l
    | Comb(Const("~",_),l) when is_undef l -> `F`,l
    | _ -> if is_undef tm then `T`,tm else failwith "witness" in
  let add_witness (t,v) theta =
    if exists (fun (_,v') -> v' = v) theta then theta else (t,v)::theta in
  let eval_conv = WORD_REDUCE_CONV THENC REWRITE_CONV[] in
  fun tm ->
    try let theta = itlist add_witness (map witness (conjuncts tm)) [] in
        rhs(concl(eval_conv(vsubst theta tm))) = `T`
    with Failure _ -> false;;

(* This makes MESON quiet. *)
verbose := false;;

(*** Before and after tactics for goals that either do or don't involve
 *** memory operations (memop = they do). Non-memory ones are simpler and
 *** quicker; the memory ones do some more elaborate fiddling with format
 *** of memory assumptions to maximize their usability.
 ***)

let WORD_OF_BITS_DWORD_CONV tm =
  match tm with
  | Comb(Const("word_of_bits",_), setspec)
       when can (find_term (fun t -> match t with
              | Comb(Const("word",_),n) when is_numeral n -> true | _ -> false))
                setspec
         && can (find_term (fun t -> match t with
              | Comb(Comb(Const("DIV",_),_),_) -> true | _ -> false)) setspec ->
    let mty = hd(snd(dest_type(type_of tm))) in
    let m = Num.int_of_num(dest_finty mty) in
    let nt = find_term (fun t -> match t with
       | Comb(Const("word",_),n) when is_numeral n -> true | _ -> false) setspec in
    let n = dest_numeral (rand nt) in
    (* The lane width is the DIV divisor in `bit (i DIV D) (word N)`: 32 for the
       dword masking helpers, 64 for the qword ones. *)
    let divt = find_term (fun t -> match t with
       | Comb(Comb(Const("DIV",_),_),d) when is_numeral d -> true | _ -> false)
       setspec in
    let lanew = Num.int_of_num(dest_numeral (rand divt)) in
    let k = ref num_0 in
    for i = m-1 downto 0 do
      let maskbit =
        Num.mod_num (Num.quo_num n (power_num (num 2) (num (i/lanew)))) (num 2) in
      k := Num.add_num (Num.mult_num (num 2) !k) maskbit
    done;
    let rhstm = mk_comb(inst [mty,`:N`] `word:num->(N)word`, mk_numeral !k) in
    prove(mk_eq(tm, rhstm),
      ONCE_REWRITE_TAC[WORD_EQ_BITS_ALT] THEN
      CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
      REWRITE_TAC[BIT_WORD_OF_BITS; IN_ELIM_THM] THEN
      CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN CONV_TAC NUM_REDUCE_CONV)
  | _ -> failwith "WORD_OF_BITS_DWORD_CONV";;

let evex_mask_tac =
  CONV_TAC(ONCE_DEPTH_CONV WORD_OF_BITS_DWORD_CONV) THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  ASM_REWRITE_TAC[];;

let extra_simp_tac =
  (* pth and the last rule cancel code addresses, as in the call sequences *)
  let pth = prove
   (`word(val(word(x + a):N word) + b):N word = word(x + (a + b))`,
    REWRITE_TAC[WORD_ADD; WORD_VAL; WORD_ADD_ASSOC]) in
  REWRITE_TAC[WORD_RULE `word_sub x (word_add x y):N word = word_neg y`;
              WORD_RULE `word_sub y (word_add x y):N word = word_neg x`;
              WORD_RULE `word_sub (word_add x y) x:N word = y`;
              WORD_RULE `word_sub (word_add x y) y:N word = x`;
              WORD_RULE `word_add x (word(1 * val(word_not (word_add x y)))) =
                         word_neg (word_add y (word 1):N word)`;
              pth; INT_SUB_REFL;
              WORD_RULE `word_sub (word(x + a)) (word(x + b)):N word =
                         word_sub (word a) (word b)`] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[];;

let extra_movsb_tac =
  FIRST_X_ASSUM(MP_TAC o MATCH_MP X86_REVERT_STRINGCOPY) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC; ALL_TAC] THEN
  CONV_TAC(LAND_CONV
    (RAND_CONV(RAND_CONV X86_MOVSB_CONV) THENC
     BINOP_CONV
      (GEN_REWRITE_CONV I [GSYM NUM_OF_WORDLIST_FROM_MEMORY_BYTE] THENC
       RAND_CONV WORDLIST_FROM_MEMORY_CONV) THENC
     GEN_REWRITE_CONV TOP_DEPTH_CONV [NUM_OF_WORDLIST_EQ] THENC
     TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(*** The stack buffer is split down to bytes from 512-bit or 256-bit chunks
 *** (0 = bytes8 up to 5 = bytes512), depending on the layout
 ***)

let memory_split_sizes () =
  if !x86_cosim_zmm then [5;0;1;2;3;4] else 0--4;;

let extra_movsq_tac =
  FIRST_X_ASSUM(MP_TAC o MATCH_MP X86_REVERT_QSTRINGCOPY) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC; ALL_TAC] THEN
  CONV_TAC(LAND_CONV
    (RAND_CONV(RAND_CONV X86_MOVSQ_CONV) THENC
     BINOP_CONV
      (GEN_REWRITE_CONV I [GSYM NUM_OF_WORDLIST_FROM_MEMORY_BYTE] THENC
       RAND_CONV WORDLIST_FROM_MEMORY_CONV) THENC
     GEN_REWRITE_CONV TOP_DEPTH_CONV [NUM_OF_WORDLIST_EQ] THENC
     TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let extra_stosq_tac =
  let rwconv tm =
    let th = PART_MATCH (lhand o rand) READ_WRITE_MEMORY_BYTES tm in
    MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th)))) in
  FIRST_X_ASSUM(MP_TAC o check
   (can (term_match []
     `read (memory :> bytes(a,k)) s =
      read (memory :> bytes(a,k))
       (write (memory :> bytes(a,k)) (nsum {i | i < n} f) t)`) o concl)) THEN
  CONV_TAC(LAND_CONV(RAND_CONV
   (rwconv THENC LAND_CONV X86_NSUM_LT_CONV THENC NUM_REDUCE_CONV))) THEN
  DISCH_THEN(fun th ->
    let k = dest_small_numeral(rand(rand(rand(lhand(lhand(concl th)))))) in
    let bth = MATCH_MP X86_STOSQ_BYTES th in
    MAP_EVERY (fun i ->
      let ith = SPEC (mk_small_numeral i) bth in
      let ith' = MP ith (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl ith)))) in
      ASSUME_TAC(CONV_RULE(NUM_REDUCE_CONV THENC
        ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) ith'))
     (if k = 0 then [] else 0--(k-1)));;

let tac_before memop =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[if !x86_cosim_zmm then regfile_zmm else regfile;
              CONS_11; FLAGENCODING_11; VAL_WORD_GALOIS] THEN
  REWRITE_TAC[DIMINDEX_64; DIMINDEX_128; DIMINDEX_256; DIMINDEX_512] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC(if !x86_cosim_zmm
              then [ZMMENCODING_REGROUP; YMMENCODING_REGROUP]
              else [YMMENCODING_REGROUP]) THEN
  CONV_TAC(DEPTH_CONV WORD_JOIN_CONV) THEN
  REWRITE_TAC[SOME_FLAGS] THEN ONCE_REWRITE_TAC[MESON[]
   `read RSP s = stackpointer /\ P (read RSP s) s <=>
    read RSP s = stackpointer /\ P stackpointer s`] THEN
  ENSURES_INIT_TAC "s0" THEN
  (if memop then MAP_EVERY MEMORY_SPLIT_TAC (memory_split_sizes())
   else ALL_TAC)
and tac_main (memopidx: int option) mc states =
  begin match memopidx with
  | Some idx ->
    let states1, states2 = chop_list idx states in
    (if states1 <> [] then X86_STEPS_TAC mc states1 else ALL_TAC) THEN
    (if states2 <> [] then
       X86_VSTEPS_TAC mc [hd states2] THEN
       TRY(extra_movsb_tac ORELSE extra_movsq_tac ORELSE
           extra_stosq_tac) THEN
       X86_VSTEPS_TAC mc (tl states2)
     else ALL_TAC)
  | None -> X86_STEPS_TAC mc states
  end
and tac_after memop =
  (* MEMORY_SPLIT_TAC will split out the memory write to the stack.
   Assumptions for flags that involves memory reads of more than one byte
   (for example, ADD for byte64) will not be split out into bytes by
   MEMORY_SPLIT_TAC. Instead, the flag expression is only treated until
   it gets into the goal. After it gets into the goal, the first
   READ_MEMORY_FULLMERGE_CONV will split the memory read in the goal that
   represents the flag changes. After that we simplify/rewrite the goal.
   Given that the MEMORY_SPLIT_TAC splits out the memory write to the stack,
   the rewrites pick that up and turn the memory read in the flag expression
   into its RHS, which again isn't in byte form (but rather byte64 for the ADD
   example). To further assist, we will perform the READ_MEMORY_FULLMERGE_CONV
   and rewrite/simplification again for spliting out the memory read and
   simplify the goal. *)
  (if memop then MAP_EVERY MEMORY_SPLIT_TAC (memory_split_sizes())
   else ALL_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  (if memop then CONV_TAC(ONCE_DEPTH_CONV READ_MEMORY_FULLMERGE_CONV)
   else ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN extra_simp_tac THEN
  evex_mask_tac THEN
  (if memop then CONV_TAC(ONCE_DEPTH_CONV READ_MEMORY_FULLMERGE_CONV)
   else ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN extra_simp_tac THEN
  ALL_TAC;;

(* A function that decodes a list of bytes into an x86 instruction.
 Could be used for figuring out if an instruction exist in s2n-bignum. *)
let decode_inst ibytes =
  let ibyteterm =
     mk_flist(map (curry mk_comb `word:num->byte` o mk_small_numeral) ibytes) in
  let execth = X86_MK_EXEC_RULE(REFL ibyteterm) in
  let decoded = mk_flist
     (map (rand o rand o snd o strip_forall o concl o option_get)
       (filter option_is_some (Array.to_list (snd execth)))) in
  let _ = print_term decoded in
  decoded;;

(*** Cosimulate a list of x86_64 instruction codes against hardware.
 *** To pass, the formal simulation has to agree with the hardware,
 *** only modify the 256-byte buffer [RSP,..,RSP+255] and also
 *** leave the final RSP value the same as the initial value, though
 *** it can be modified in between. It must also end with RIP just
 *** after the code, as the hardware does, so that a branch to a wrong
 *** target fails even if the registers agree. The code length is
 *** given as a numeral, the form of n in the word(pc + n) to which
 *** the step tactics reduce RIP.
 ***)

(*** The HOL-side executor client is shared in common/cosim.ml. This file
 *** selects the x86-64 executor and supplies the state-vector shape.
 ***
 *** A session starts with READY 1 x86_64 312 on an executor with the
 *** AVX-512 state and READY 1 x86_64 112 otherwise. The client sends
 *** RUN <hex-instruction-bytes> <decimal-state-word> ... and receives
 *** OK with the resulting words, or TRAP/ERROR.
 ***
 *** The x86-64 executor and state-vector shape are selected below.
 ***)

let x86_cosim_executor = lazy
  (let sizes =
     if List.mem "avx512f" (cosim_expected_features ()) then [312]
     else [112; 312] in
   let executor =
     start_cosim_executor_of_sizes "S2N_BIGNUM_X86_64_EXECUTOR"
       "tools/simulate-persistent x86" "x86_64" sizes in
   x86_cosim_zmm := (executor.cosim_state_words = 312);
   x86_zmm_view := !x86_cosim_zmm;
   executor);;

(*** The CPU features beyond baseline x86-64 that an instruction needs, so
 *** that a case can be skipped if the executor reports that it lacks them
 *** (see common/cosim.ml). The VEX instructions are named with a leading
 *** V. The harness itself (template.S) loads and saves the YMM registers
 *** with VMOVDQU, so every case traps on an executor without AVX, such as
 *** qemu-x86_64 -cpu Snowridge; fail at once if it reports that. ***)

let x86_executor_features =
  lazy (let features =
          cosim_executor_features (Lazy.force x86_cosim_executor) in
        (match features with
           Some names when not (mem "avx" names) ->
             failwith "x86 executor lacks AVX, which the harness needs"
         | _ -> ());
        features);;

let x86_required_features instr =
  let name = try fst(dest_const(fst(strip_comb instr))) with Failure _ -> "" in
  let ymm = can (find_term (fun t ->
     is_const t && let n = fst(dest_const t) in
                   String.length n >= 4 && String.sub n 0 3 = "ymm")) instr in
  match name with
    "POPCNT" -> ["popcnt"]
  | "LZCNT" -> ["abm"]
  | "TZCNT" -> ["bmi1"]
  | "ADCX" | "ADOX" -> ["adx"]
  | "MULX4" | "PEXT" -> ["bmi2"]
  | "AESENC" | "AESENCLAST" | "AESDEC" | "AESDECLAST"
  | "AESKEYGENASSIST" -> ["aes"]
  | "PSHUFB" -> ["ssse3"]
  | "PBLENDW" | "PINSRD" | "PINSRQ" -> ["sse4_1"]
  | "PCLMULQDQ" -> ["pclmulqdq"]
  | "VPCLMULQDQ" -> if ymm then ["avx2"; "vpclmulqdq"]
                    else ["avx"; "pclmulqdq"]
  | "VMOVDQA" | "VMOVDQU" | "VMOVSHDUP" | "VMOVSLDUP" | "VPTEST"
  | "VZEROUPPER" | "VMOVMSKPS" -> ["avx"]
  | "VPBROADCASTW" | "VPBROADCASTD" | "VPBROADCASTQ" | "VPBLENDD"
  | "VPSLLVD" | "VPSLLVQ" | "VPSRLVD" | "VPSRLVQ" | "VPERMD" | "VPERMQ"
  | "VPERM2I128" | "VINSERTI128" | "VEXTRACTI128" -> ["avx2"]
  | "VPTERNLOGD" | "VPTERNLOGQ" | "VPXORQ" | "VPROLQ" | "VPROLVQ"
  | "VPERMQV" | "VPBLENDMQ" | "VMOVDQA64" | "VMOVDQU64" | "VSHUFI64X2"
  | "VINSERTI32X4" | "VEXTRACTI32X4" -> ["avx512f"; "avx512vl"]
  | "KXNORW" | "KSHIFTRW" | "KSHIFTLW" -> ["avx512f"]
  | _ -> if String.length name > 1 && String.get name 0 = 'V'
         then [if ymm then "avx2" else "avx"] else [];;

(*** An EVEX-encoded instruction needs AVX-512 whatever it decodes to, and
 *** the EVEX forms of vpinsrq and vpextrq need AVX-512DQ
 ***)

let x86_evex_features ibytes_list =
  if exists (fun bs -> bs <> [] && hd bs = 0x62) ibytes_list
  then ["avx512f"; "avx512vl"; "avx512dq"] else [];;

(*** The 112-word layout has neither the opmask registers nor ZMM16-31, nor
 *** the top halves of ZMM0-15, so not all results of a case that needs
 *** AVX-512 could be compared. Such a case is skipped unless the executor
 *** uses the 312-word layout, even if it reports the features (or none).
 ***)

let x86_skip_lacking required =
  cosim_skip_lacking (Lazy.force x86_executor_features) required ||
  (not !x86_cosim_zmm && mem "avx512f" required &&
   cosim_skip_lacking (Some []) ["the 312-word ZMM state"]);;

(*** The instructions are normally simulated one step each. With a branch
 *** they need not all run, so nsteps can give the number of steps instead.
 ***)

let cosimulate_instructions_steps (nsteps: int option)
      (memopidx: int option) (add_assum: int) ibytes_list =
  let ibyte_to_icode_fn =
    fun ibyte -> (itlist (fun h t -> num h +/ num 256 */ t) (List.rev ibyte) num_0) in
  let icodes = map ibyte_to_icode_fn ibytes_list in
  let icodestring =
    end_itlist (fun s t -> s^","^t) (map string_of_num_hex icodes) in
  let _ =
    (Format.print_string("Cosimulating "^icodestring);
     Format.print_newline()) in

  let ibytes = itlist (fun a b -> a @ b) ibytes_list [] in

  let ibyteterm =
    mk_flist(map (curry mk_comb `word:num->byte` o mk_small_numeral) ibytes) in

  let _ = Lazy.force x86_cosim_executor in
  let input_state = random_regstate() in

  (*** Decode first, so that a case that needs a CPU feature the executor
   *** lacks can be skipped without being run (see common/cosim.ml).
   ***)

  let execth_opt =
    try Some(X86_MK_EXEC_RULE(REFL ibyteterm)) with Failure _ -> None in
  let instrs_of execth =
    map (snd o dest_pair o rand o rand o snd o
         strip_forall o concl o option_get)
        (filter option_is_some (Array.to_list (snd execth))) in
  let skip =
    match execth_opt with
      Some execth ->
        x86_skip_lacking
          (itlist ((@) o x86_required_features) (instrs_of execth)
             (x86_evex_features ibytes_list))
    | None -> false in
  if skip then mk_flist (instrs_of (option_get execth_opt)),true else

  let execution =
    cosim_execute (Lazy.force x86_cosim_executor)
      (cosim_hex_of_bytes ibytes) (map string_of_num input_state) in

  (*** This branch determines whether the actual simulation worked ***)
  (*** In each branch we try to confirm that we likewise do or don't ***)

  match execution with
  | Cosim_ok output_words ->
    let output_state_raw =
      map num_of_string output_words in

    (* Synthesize q registers from two 64 ints *)
    let output_state = output_state_raw in

    let add_assum_subst =
      if add_assum = 32
      then `aligned 32 stackpointer /\ aligned 16 (stackpointer:int64):bool`,`additional_assumptions:bool`
      else if add_assum = 16 then `aligned 16 (stackpointer:int64):bool`,`additional_assumptions:bool`
      else `T:bool`,`additional_assumptions:bool` in
    let goal = subst
      [ibyteterm,`ibytes:byte list`;
       mk_small_numeral(length ibytes),`ibytes_length:num`;
       mk_flist(map mk_numeral input_state),`input_state:num list`;
       mk_flist(map mk_numeral output_state),`output_state:num list`;
       add_assum_subst]
      (if !x86_cosim_zmm then template_zmm else template) in

    let execth =
      match execth_opt with
        Some th -> th
      | None -> X86_MK_EXEC_RULE(REFL ibyteterm) in

    let inst_th = option_get (snd execth).(0) in
    let decoded = mk_flist
      (map (rand o rand o snd o strip_forall o concl o option_get)
        (filter option_is_some (Array.to_list (snd execth)))) in

    let result =
      match
       (PURE_REWRITE_TAC [fst execth] THEN
        (tac_before (memopidx <> None) THEN
         tac_main memopidx execth
           (1--(match nsteps with Some n -> n | None -> length icodes)) THEN
         tac_after (memopidx <> None)))
       ([],goal)
      with
        _,[_,endres],_ ->
         (if endres = `T` then true
          else if only_undefinedness endres then
            (Format.print_string "Modulo undefinedness "; true)
          else
            let _,[_,gsd],_ =
             (REWRITE_TAC[if !x86_cosim_zmm then regfile_zmm else regfile;
                          CONS_11; FLAGENCODING_11; VAL_WORD_GALOIS] THEN
              REWRITE_TAC[DIMINDEX_64; DIMINDEX_128; DIMINDEX_256; DIMINDEX_512] THEN
              CONV_TAC NUM_REDUCE_CONV THEN
              REWRITE_TAC[SOME_FLAGS]) ([], goal) in
             (print_qterm gsd; Format.print_newline(); false))
     | _,[],_ -> true in
    (decoded,result)
  | Cosim_trap _ ->
    let decoded = mk_flist(map mk_numeral icodes) in
    (match execth_opt with None -> decoded,true | Some _ -> decoded,false);;

let cosimulate_instructions = cosimulate_instructions_steps None;;

(*** Pick random instances from register-to-register iclasses and run ***)

let run_random_regsimulation () =
  let ibytes:int list = random_instruction iclasses in
  cosimulate_instructions None 0 [ibytes];;

(* ------------------------------------------------------------------------- *)
(* Branches. In each sequence both outcomes of a conditional branch run the  *)
(* same number of instructions, given with the sequence, so that it can be   *)
(* simulated a fixed number of steps; EAX tells which way the branch went.   *)
(* The flags come from the random input state.                               *)
(* ------------------------------------------------------------------------- *)

let branch_iclasses =
  let mov_eax n = [0xb8; n; 0x00; 0x00; 0x00] in
  (* Forward Jcc rel8 and rel32, all 16 conditions:
       jcc L; mov eax,1; jmp E; L: mov eax,2; nop; E:              *)
  map (fun cc -> [[0x70 + cc; 0x07]; mov_eax 1; [0xeb; 0x06];
                  mov_eax 2; [0x90]],3) (0--15) @
  map (fun cc -> [[0x0f; 0x80 + cc; 0x07; 0x00; 0x00; 0x00];
                  mov_eax 1; [0xeb; 0x06]; mov_eax 2; [0x90]],3) (0--15) @
  (* Backward Jcc rel8 and rel32, all 16 conditions:
       jmp A; B: mov eax,2; jmp E; A: jcc B; mov eax,1; jmp E; E:  *)
  map (fun cc -> [[0xeb; 0x07]; mov_eax 2; [0xeb; 0x09];
                  [0x70 + cc; 0xf7]; mov_eax 1; [0xeb; 0x00]],4) (0--15) @
  map (fun cc -> [[0xeb; 0x07]; mov_eax 2; [0xeb; 0x0d];
                  [0x0f; 0x80 + cc; 0xf3; 0xff; 0xff; 0xff];
                  mov_eax 1; [0xeb; 0x00]],4) (0--15) @
  (* Forward JMP rel8 and rel32: jmp L; mov eax,1; L: mov eax,2 *)
  [[[0xeb; 0x05]; mov_eax 1; mov_eax 2],2;
   [[0xe9; 0x05; 0x00; 0x00; 0x00]; mov_eax 1; mov_eax 2],2;
  (* Backward JMP rel8 and rel32: jmp A; B: jmp E; A: jmp B; E: *)
   [[0xeb; 0x02]; [0xeb; 0x02]; [0xeb; 0xfc]],3;
   [[0xe9; 0x05; 0x00; 0x00; 0x00]; [0xe9; 0x05; 0x00; 0x00; 0x00];
    [0xe9; 0xf6; 0xff; 0xff; 0xff]],3];;

(* ------------------------------------------------------------------------- *)
(* Calls. The return address that CALL pushes and the result of a RIP-       *)
(* relative LEA both depend on the code address, so the sequence keeps only  *)
(* their difference, in REG (any register but RSP) and in the stack slot,    *)
(* and then sets the flags by CMP REG,REG, since after the SUB they depend   *)
(* on the code address too. RSP is raised by 16 to keep the push inside the  *)
(* buffer. The result is the sequence and the number of steps.               *)
(* ------------------------------------------------------------------------- *)

let cosimulate_call_harness() =
  let reg = let r = Random.int 15 in if r < 4 then r else r + 1 in
  let rex = if reg < 8 then 0x48 else 0x4c
  and modrm = 8 * (reg mod 8)
  and d = 4 * Random.bits() + Random.int 4 in
  let tail =
    [[rex; 0x8d; 0x05 + modrm; d land 0xff; (d lsr 8) land 0xff;
      (d lsr 16) land 0xff; d lsr 24];                (* lea REG, [rip+d] *)
     [rex; 0x2b; 0x44 + modrm; 0x24; 0xf8];           (* sub REG, [rsp-8] *)
     [rex; 0x89; 0x44 + modrm; 0x24; 0xf8];           (* mov [rsp-8], REG *)
     [rex + reg / 8; 0x39; 0xc0 + 9 * (reg mod 8)];   (* cmp REG, REG *)
     [0x48; 0x8d; 0x64; 0x24; 0xf0]] in               (* lea rsp, [rsp-16] *)
  if Random.bool() then
    (* Forward: call F; ...; jmp E; F: ret; E: *)
    [[0x48; 0x8d; 0x64; 0x24; 0x10];                  (* lea rsp, [rsp+16] *)
     [0xe8; 0x1b; 0x00; 0x00; 0x00]] @ tail @         (* call F *)
    [[0xeb; 0x01]; [0xc3]],9                          (* jmp E; F: ret; E: *)
  else
    (* Backward: jmp S; F: ret; S: call F; ...; E: *)
    [[0x48; 0x8d; 0x64; 0x24; 0x10];                  (* lea rsp, [rsp+16] *)
     [0xeb; 0x01]; [0xc3];                            (* jmp S; F: ret *)
     [0xe8; 0xfa; 0xff; 0xff; 0xff]] @ tail,9;;       (* S: call F *)

(* ------------------------------------------------------------------------- *)
(* Indirect jumps, JMP r/m64 (FF /4). The target T is the return address     *)
(* that a CALL pushes, as for RET in the call sequences above, since the     *)
(* simulation cannot step to an address computed by a RIP-relative LEA. The  *)
(* register form pops it into REG (any register but RSP), and the memory     *)
(* form jumps through the stack slot itself. The instruction after JMP       *)
(* would set REG or the slot to 1; T clears it instead, so that no code      *)
(* address is left. RSP is raised by 16 to keep the push inside the buffer,  *)
(* and REX.W, which JMP ignores, is set at random. The result is the         *)
(* sequence and the number of steps.                                         *)
(* ------------------------------------------------------------------------- *)

let cosimulate_jmp_indirect_harness() =
  let reg = let r = Random.int 15 in if r < 4 then r else r + 1 in
  let r8 = reg mod 8 and b = reg / 8 and w = Random.bool() in
  let rexb = if b = 1 then [0x41] else [] in
  let up = [0x48; 0x8d; 0x64; 0x24; 0x10]          (* lea rsp, [rsp+16] *)
  and call d = [0xe8; d; 0x00; 0x00; 0x00] in      (* call F *)
  if Random.bool() then
    (* lea rsp,[rsp+16]; call F; T: mov REG32,0; mov [rsp-8],REG; jmp E;
       F: pop REG; jmp REG; mov REG32,1; E: lea rsp,[rsp-16] *)
    let movk k = rexb @ [0xb8 + r8; k; 0x00; 0x00; 0x00]
    and clear = [(if b = 1 then 0x4c else 0x48); 0x89; 0x44 + 8 * r8;
                 0x24; 0xf8]
    and pop = rexb @ [0x58 + r8]
    and jmp_reg =
      (if w || b = 1 then [0x40 + (if w then 8 else 0) + b] else []) @
      [0xff; 0xe0 + r8] in
    let m0 = movk 0 and m1 = movk 1 in
    [up; call (length m0 + length clear + 2); m0; clear;
     [0xeb; length pop + length jmp_reg + length m1]; pop; jmp_reg; m1;
     [0x48; 0x8d; 0x64; 0x24; 0xf0]],8
  else
    (* lea rsp,[rsp+16]; call F; T: mov QWORD PTR [rsp],0; jmp E;
       F: jmp QWORD PTR [rsp]; mov QWORD PTR [rsp],1; E: lea rsp,[rsp-8] *)
    let s0 = [0x48; 0xc7; 0x04; 0x24; 0x00; 0x00; 0x00; 0x00]
    and s1 = [0x48; 0xc7; 0x04; 0x24; 0x01; 0x00; 0x00; 0x00]
    and jmp_mem = (if w then [0x48] else []) @ [0xff; 0x24; 0x24] in
    [up; call (length s0 + 2); s0; [0xeb; length jmp_mem + length s1];
     jmp_mem; s1; [0x48; 0x8d; 0x64; 0x24; 0xf8]],6;;

(*** The call and indirect-jump sequences are slow to simulate, so they ***)
(*** are drawn rarely                                                   ***)

let run_random_branchsimulation () =
  match Random.int 16 with
    0 ->
    let ibytes_list,nsteps = cosimulate_call_harness() in
    cosimulate_instructions_steps (Some nsteps) (Some 1) 0 ibytes_list
  | 1 ->
    let ibytes_list,nsteps = cosimulate_jmp_indirect_harness() in
    cosimulate_instructions_steps (Some nsteps) (Some 1) 0 ibytes_list
  | _ ->
    let ibytes_list,nsteps = el (Random.int (length branch_iclasses))
                                branch_iclasses in
    cosimulate_instructions_steps (Some nsteps) None 0 ibytes_list;;

(* ------------------------------------------------------------------------- *)
(* Setting up safe self-contained tests for memory accessing instructions.   *)
(* ------------------------------------------------------------------------- *)

(* Auxiliary instructions are for making sure operand registers don't depend
   on RSP. This is because RSP in the theorem statement is an arbitrary value
   represented by `stackpointer`. However in actual machine run, it is a
   concrete value. If certain register's value depends on RSP value then the
   machine run and the instruction modeling result won't match. *)

let rand_scale_index index_bound rest =
  let index = if rest = 0 then 0 else Random.int (min rest index_bound) in
  let log2_int = fun x -> int_of_float (Float.log2 (float_of_int x)) in
  let scale =
    (if index = 0 then Random.int 4
     else
       let scale_range = (log2_int (rest/index)) + 1 in
         Random.int (min scale_range 4)) in
  let rest = rest - index * int_of_float (2.0 ** (float_of_int scale)) in
  [rest, scale, index]

(* Mode: base + scale*index + displacement
   Fixed: use of registers, operand size = 64, displacement size = 8
   Randomized: addressing mode parameters *)
let cosimulate_mem_full_harness(opcode) = fun () ->
   (* disp8 is sign-extended *)
   let base = Random.int 128 in
   let rest = 248 - base in
   let [rest, scale, index] = rand_scale_index 128 rest in
   (* disp8 is sign-extended *)
   let disp = if rest = 0 then 0 else Random.int (min 128 rest) in
   let sib = scale * int_of_float (2.0**6.0) + 0b001011 in
   [[0x48; 0xc7; 0xc1; index; 0x00; 0x00; 0x00]; (* MOV rcx, index *)
    [0x48; 0x89; 0xda]; (* MOV rdx, rbx *)
    [0x48; 0x8d; 0x5c; 0x24; base]; (* LEA rbx, [rsp+base] *)
    [0x48] @ opcode @ [0x44; sib; disp];  (* INST [rbx + scale*rcx + displacement], rax *)
    [0x48; 0x89; 0xd3]; (* MOV rbx, rdx *)
   ];;

(* Mode: base + displacement
   Fixed: use of registers, operand size = 64, displacement size = 8
   Randomized: addressing mode parameters
   *)
let cosimulate_mem_base_disp_harness(opcode) = fun () ->
  (* disp8 is sign-extended *)
  let stack_start = Random.int 128 in
  let rest = 248 - stack_start in
  let disp = if rest = 0 then 0 else Random.int (min 128 rest) in
  [[0x48; 0x89; 0xda]; (* MOV rdx, rbx *)
   [0x48; 0x8d; 0x5c; 0x24; stack_start]; (* LEA rbx, [rsp+stack_start] *)
   [0x48] @ opcode @ [0x43; disp];  (* INST [rbx + displacement], rax *)
   [0x48; 0x89; 0xd3]; (* MOV rbx, rdx *)
  ];;

(* Mode: base + displacement
   Fixed: use of registers, operand size = 16, displacement size = 8
   Randomized: addressing mode parameters
   *)
let cosimulate_mem16_base_disp_harness(opcode) = fun () ->
  (* disp8 is sign-extended *)
  let stack_start = Random.int 128 in
  let rest = 248 - stack_start in
  let disp = if rest = 0 then 0 else Random.int (min 128 rest) in
  [[0x48; 0x89; 0xda]; (* MOV rdx, rbx *)
   [0x48; 0x8d; 0x5c; 0x24; stack_start]; (* LEA rbx, [rsp+stack_start] *)
   [0x66] @ opcode @ [0x43; disp];  (* INST [rbx + displacement], ax *)
   [0x48; 0x89; 0xd3]; (* MOV rbx, rdx *)
  ];;

(* Mode: base (rsp) + scale*index + displacement
   Fixed: use of registers, operand size = 64
   Randomized: addressing mode parameters *)
let cosimulate_mem_rsp_harness(opcode) = fun () ->
  let [rest, scale, index] = rand_scale_index 128 248 in
  (* disp8 is a sign-extended *)
  let disp = if rest = 0 then 0 else Random.int (min 128 rest) in
  let sib = scale * int_of_float (2.0**6.0) + 0b001100 in
  [[0x48; 0xc7; 0xc1; index; 0x00; 0x00; 0x00]; (* MOV rcx, index *)
   [0x48] @ opcode @ [0x44; sib; disp];  (* INST [rsp + scale*rcx + displacement], rax *)
  ];;

(* Mode: base + scale*index + displacement
   Fixed: use of registers, operand size = 64
   Randomized: addressing mode parameters *)
let cosimulate_mul_full_harness() = fun () ->
  (* disp8 is sign-extended *)
  let base = Random.int 128 in
  let rest = 248 - base in
  let [rest, scale, index] = rand_scale_index 128 rest in
  (* disp8 is sign-extended *)
  let disp = if rest = 0 then 0 else Random.int (min 128 rest) in
  let sib = scale * int_of_float (2.0**6.0) + 0b001011 in
  [[0x48; 0xc7; 0xc1; index; 0x00; 0x00; 0x00]; (* MOV rcx, index *)
   [0x49; 0x89; 0xd8]; (* MOV r8, rbx *)
   [0x48; 0x8d; 0x5c; 0x24; base]; (* LEA rbx, [rsp+base] *)
   [0x48; 0xf7; 0x64; sib; disp];  (* MUL [rbx + scale*rcx + displacement] *)
   [0x4c; 0x89; 0xc3]; (* MOV rbx, r8 *)
  ];;

(* Mode: base + displacement
   Fixed: use of registers, operand size = 64
   Randomized: addressing mode parameters
  *)
let cosimulate_mul_base_disp_harness() = fun () ->
  (* disp8 is sign-extended *)
  let stack_start = Random.int 128 in
  let rest = 248 - stack_start in
  let disp = if rest = 0 then 0 else Random.int (min 128 rest) in
  [[0x49; 0x89; 0xd8]; (* MOV r8, rbx *)
   [0x48; 0x8d; 0x5c; 0x24; stack_start]; (* LEA rbx, [rsp+stack_start] *)
   [0x48; 0xf7; 0x63; disp];  (* MUL [rbx + displacement] *)
   [0x4c; 0x89; 0xc3]; (* MOV rbx, r8 *)
  ];;

(* Mode: base (rsp) + scale*index + displacement
   Fixed: use of registers, operand size = 64
   Randomized: addressing mode parameters *)
let cosimulate_mul_rsp_harness() = fun () ->
   let [rest, scale, index] = rand_scale_index 128 248 in
   (* disp8 is a sign-extended *)
   let disp = if rest = 0 then 0 else Random.int (min 128 rest) in
   let sib = scale * int_of_float (2.0**6.0) + 0b001100 in
   [[0x48; 0xc7; 0xc1; index; 0x00; 0x00; 0x00]; (* MOV rcx, index *)
    [0x48; 0xf7; 0x64; sib; disp];  (* MUL [rsp + scale*rcx + displacement], rax *)
   ];;

(* Fixed: operand size = 64 *)
let cosimulate_push_harness() = fun () ->
  let reg = Random.int 16 in
  let push_inst = if reg < 8 then [0x50 + reg] else [0x41; 0x48 + reg] in
  if reg = 4 then
    [[0x48; 0x8d; 0x64; 0x24; 0x10]; (* lea rsp, [rsp + 16] *)
     [0x48; 0x8b; 0x44; 0x24; 0xf8]; (* mov rax, [rsp - 8] *)
     push_inst; (* push rsp *)
     [0x48; 0x8b; 0x24; 0x24]; (* mov rsp, [rsp] *)
     [0x48; 0x89; 0x44; 0x24; 0xf8]; (* mov [rsp - 8], rax *)
     [0x48; 0x8d; 0x64; 0x24; 0xf0]; (* lea rsp, [rsp - 16] *)
    ]
  else
    [[0x48; 0x8d; 0x64; 0x24; 0x10]; (* lea rsp, [rsp + 16] *)
     push_inst; (* push REG *)
     [0x48; 0x8d; 0x64; 0x24; 0xf8] (* lea rsp, [rsp - 8] *)
    ];;

(* Fixed: operand size = 64 *)
let cosimulate_pop_harness() = fun () ->
  let reg = Random.int 16 in
  let pop_inst = if reg < 8 then [0x58 + reg] else [0x41; 0x50 + reg] in
  if reg = 4 then
    [[0x48; 0x8d; 0x64; 0x24; 0x10]; (* lea rsp, [rsp + 16] *)
     [0x48; 0x8b; 0x04; 0x24]; (* mov rax, [rsp] *)
     [0x48; 0x89; 0x24; 0x24]; (* mov [rsp], rsp *)
     pop_inst; (* pop rsp *)
     [0x48; 0x89; 0x04; 0x24]; (* mov [rsp], rax *)
     [0x48; 0x8d; 0x64; 0x24; 0xf0] (* lea rsp, [rsp - 16] *)
    ]
  else
    [[0x48; 0x8d; 0x64; 0x24; 0x10]; (* lea rsp, [rsp + 16] *)
     pop_inst; (* pop REG *)
     [0x48; 0x8d; 0x64; 0x24; 0xe8] (* lea rsp, [rsp - 24] *)
    ];;

(* PUSH imm8 or imm32, sign-extended to 64 bits *)
let cosimulate_push_imm_harness() = fun () ->
  let push_inst =
    if Random.bool() then [0x6a; Random.int 256]
    else [0x68; Random.int 256; Random.int 256; Random.int 256;
          Random.int 256] in
  [[0x48; 0x8d; 0x64; 0x24; 0x10]; (* lea rsp, [rsp + 16] *)
   push_inst; (* push imm *)
   [0x48; 0x8d; 0x64; 0x24; 0xf8] (* lea rsp, [rsp - 8] *)
  ];;

(* PUSH r/m64 (FF /6) of a register, RSP included, or of a memory operand
   [rsp+d] in the buffer, which PUSH reads before it lowers RSP. REX.W,
   which PUSH ignores, is set at random. *)
let cosimulate_push_rm_harness() = fun () ->
  let w = Random.bool() in
  if Random.int 3 = 0 then
    let d = Random.int 128 in
    [[0x48; 0x8d; 0x64; 0x24; 0x10]; (* lea rsp, [rsp + 16] *)
     (if w then [0x48] else []) @ [0xff; 0x74; 0x24; d]; (* push [rsp + d] *)
     [0x48; 0x8d; 0x64; 0x24; 0xf8] (* lea rsp, [rsp - 8] *)
    ]
  else
    let reg = Random.int 16 in
    let push_inst =
      (if w || reg >= 8 then [0x40 + (if w then 8 else 0) + reg / 8]
       else []) @ [0xff; 0xf0 + reg mod 8] in
    if reg = 4 then
      [[0x48; 0x8d; 0x64; 0x24; 0x10]; (* lea rsp, [rsp + 16] *)
       [0x48; 0x8b; 0x44; 0x24; 0xf8]; (* mov rax, [rsp - 8] *)
       push_inst; (* push rsp *)
       [0x48; 0x8b; 0x24; 0x24]; (* mov rsp, [rsp] *)
       [0x48; 0x89; 0x44; 0x24; 0xf8]; (* mov [rsp - 8], rax *)
       [0x48; 0x8d; 0x64; 0x24; 0xf0]; (* lea rsp, [rsp - 16] *)
      ]
    else
      [[0x48; 0x8d; 0x64; 0x24; 0x10]; (* lea rsp, [rsp + 16] *)
       push_inst; (* push REG *)
       [0x48; 0x8d; 0x64; 0x24; 0xf8] (* lea rsp, [rsp - 8] *)
      ];;

(* LEAVE, without REX or with REX or REX.W, which it ignores. RBP points
   at slot k of the buffer, so LEAVE loads RBP from that slot and sets RSP
   to RSP + 8 * k + 8, which the last LEA undoes. *)
let cosimulate_leave_harness() = fun () ->
  let k = Random.int 16 in
  let leave_inst = el (Random.int 3) [[0xc9]; [0x40; 0xc9]; [0x48; 0xc9]] in
  [[0x48; 0x8d; 0x6c; 0x24; 8 * k]; (* lea rbp, [rsp + 8 * k] *)
   leave_inst; (* leave *)
   [0x48; 0x8d; 0x64; 0x24; 0xf8 - 8 * k] (* lea rsp, [rsp - 8 * k - 8] *)
  ];;

(* Mode: base + scale*index + displacement
   Fixed: use of registers, displacement size = 8
   Randomized: addressing mode parameters *)
let cosimulate_sse_mov_unaligned_full_harness(pfx, opcode) = fun () ->
   (* disp8 is sign-extended *)
   let base = Random.int 128 in
   let rest = 240 - base in
   let [rest, scale, index] = rand_scale_index 128 rest in
   (* disp8 is sign-extended *)
   let disp = if rest = 0 then 0 else Random.int (min 128 rest) in
   let sib = scale * int_of_float (2.0**6.0) + 0b001011 in
   let rex = if Random.int 2 = 0 then [0x44] else [] in
   [[0x48; 0xc7; 0xc1; index; 0x00; 0x00; 0x00]; (* MOV rcx, index *)
    [0x48; 0x89; 0xda]; (* MOV rdx, rbx *)
    [0x48; 0x8d; 0x5c; 0x24; base]; (* LEA rbx, [rsp+base] *)
    pfx @ rex @ opcode @ [0x4c; sib; disp];  (* INST [rbx + scale*rcx + displacement], imm1/9 *)
    [0x48; 0x89; 0xd3]; (* MOV rbx, rdx *)
   ];;

(* Mode: base + displacement
   Fixed: use of registers, displacement size = 8
   Randomized: addressing mode parameters
   *)
let cosimulate_sse_mov_unaligned_base_disp_harness(pfx, opcode) = fun () ->
  (* disp8 is sign-extended *)
  let stack_start = Random.int 128 in
  let rest = 240 - stack_start in
  let disp = if rest = 0 then 0 else Random.int (min 128 rest) in
  let rex = if Random.int 2 = 0 then [0x44] else [] in
  [[0x48; 0x89; 0xda]; (* MOV rdx, rbx *)
   [0x48; 0x8d; 0x5c; 0x24; stack_start]; (* LEA rbx, [rsp+stack_start] *)
   pfx @ rex @ opcode @ [0x4b; disp];  (* INST [rbx + displacement], imm1/9 *)
   [0x48; 0x89; 0xd3]; (* MOV rbx, rdx *)
  ];;

(* Mode: base (rsp) + scale*index + displacement
   Fixed: use of registers
   Randomized: addressing mode parameters *)
let cosimulate_sse_mov_unaligned_rsp_harness(pfx, opcode) = fun () ->
  let [rest, scale, index] = rand_scale_index 128 240 in
  (* disp8 is a sign-extended *)
  let disp = if rest = 0 then 0 else Random.int (min 128 rest) in
  let sib = scale * int_of_float (2.0**6.0) + 0b001100 in
  let rex = if Random.int 2 = 0 then [0x44] else [] in
  [[0x48; 0xc7; 0xc1; index; 0x00; 0x00; 0x00]; (* MOV rcx, index *)
   pfx @ rex @ opcode @ [0x4c; sib; disp];  (* INST [rsp + scale*rcx + displacement], imm1/9 *)
  ];;

(* Mode: base + scale*index + displacement
   Fixed: use of registers, displacement size = 8
   Randomized: addressing mode parameters
   Note: address should be 16-aligned *)
let cosimulate_sse_mov_aligned_full_harness(pfx, opcode) = fun () ->
   (* Divide 256 by 16 because the address needs to be 16bytes aligned. *)
   let base = Random.int 8 in
   let rest = 15 - base in
   let [rest, scale, index] = rand_scale_index 8 rest in
   (* disp8 is sign-extended *)
   let disp = if rest = 0 then 0 else Random.int (min 8 rest) in
   let sib = scale * int_of_float (2.0**6.0) + 0b001011 in
   let rex = if Random.int 2 = 0 then [0x44] else [] in
   [[0x48; 0xc7; 0xc1; index*16; 0x00; 0x00; 0x00]; (* MOV rcx, index *)
    [0x48; 0x89; 0xda]; (* MOV rdx, rbx *)
    [0x48; 0x8d; 0x5c; 0x24; base*16]; (* LEA rbx, [rsp+base] *)
    pfx @ rex @ opcode @ [0x4c; sib; disp*16];  (* INST [rbx + scale*rcx + displacement], imm1/9 *)
    [0x48; 0x89; 0xd3]; (* MOV rbx, rdx *)
   ];;

(* Mode: base + displacement
   Fixed: use of registers, displacement size = 8
   Randomized: addressing mode parameters
   Note: address should be 16-aligned
   *)
let cosimulate_sse_mov_aligned_base_disp_harness(pfx, opcode) = fun () ->
  (* disp8 is sign-extended *)
  let stack_start = Random.int 8 in
  let rest = 15 - stack_start in
  let disp = if rest = 0 then 0 else Random.int (min 8 rest) in
  let rex = if Random.int 2 = 0 then [0x44] else [] in
  [[0x48; 0x89; 0xda]; (* MOV rdx, rbx *)
   [0x48; 0x8d; 0x5c; 0x24; stack_start*16]; (* LEA rbx, [rsp+stack_start] *)
   pfx @ rex @ opcode @ [0x4b; disp*16];  (* INST [rbx + displacement], imm1/9 *)
   [0x48; 0x89; 0xd3]; (* MOV rbx, rdx *)
  ];;

(* Mode: base (rsp) + scale*index + displacement
   Fixed: use of registers
   Randomized: addressing mode parameters
   Note: address should be 16-aligned
*)
let cosimulate_sse_mov_aligned_rsp_harness(pfx, opcode) = fun () ->
  let [rest, scale, index] = rand_scale_index 8 15 in
  (* disp8 is a sign-extended *)
  let disp = if rest = 0 then 0 else Random.int (min 8 rest) in
  let sib = scale * int_of_float (2.0**6.0) + 0b001100 in
  let rex = if Random.int 2 = 0 then [0x44] else [] in
  [[0x48; 0xc7; 0xc1; index*16; 0x00; 0x00; 0x00]; (* MOV rcx, index *)
   pfx @ rex @ opcode @ [0x4c; sib; disp*16];  (* INST [rsp + scale*rcx + displacement], imm1/9 *)
  ];;

let cosimulate_movsb_full_harness() = fun () ->
  let src = 64 + Random.int 32
  and dest = 64 + Random.int 32
  and count = Random.int 8
  and rep = Random.int 3 in
  [[0x48; 0x8d; 0x7c; 0x24; dest]; (* LEA rdi, [rsp+dest] *)
   [0x48; 0x8d; 0x74; 0x24; src]; (* LEA rsi, [rsp+src] *)
   [0xb9; count; 0x00; 0x00; 0x00]; (* MOV ecx, count *)
   (if rep = 0 then [0xa4] (* MOVSB *)
    else if rep = 1 then [0xf3; 0xa4] (* REPZ MOVSB *)
    else [0xf2; 0xa4] (* REPZ MOVSB *)
   );
   [0x48; 0xf7; 0xd7;]; (* NOT rdi *)
   [0x48; 0xf7; 0xd6;]; (* NOT rsi *)
   [0x48; 0x8d; 0x3c; 0x3c]; (* LEA rdi, [rsp + rdi] *)
   [0x48; 0x8d; 0x34; 0x34]; (* LEA rsi, [rsp + rsi] *)
  ];;

let cosimulate_movsq_full_harness() = fun () ->
  let src = 64 + Random.int 32
  and dest = 64 + Random.int 32
  and count = Random.int 8
  and rep = Random.int 3 in
  [[0x48; 0x8d; 0x7c; 0x24; dest]; (* LEA rdi, [rsp+dest] *)
   [0x48; 0x8d; 0x74; 0x24; src]; (* LEA rsi, [rsp+src] *)
   [0xb9; count; 0x00; 0x00; 0x00]; (* MOV ecx, count *)
   (if rep = 0 then [0x48; 0xa5] (* MOVSQ *)
    else if rep = 1 then [0xf3; 0x48; 0xa5] (* REP MOVSQ *)
    else [0xf2; 0x48; 0xa5] (* REPNZ MOVSQ, the same as REP MOVSQ *)
   );
   [0x48; 0xf7; 0xd7;]; (* NOT rdi *)
   [0x48; 0xf7; 0xd6;]; (* NOT rsi *)
   [0x48; 0x8d; 0x3c; 0x3c]; (* LEA rdi, [rsp + rdi] *)
   [0x48; 0x8d; 0x34; 0x34]; (* LEA rsi, [rsp + rsi] *)
  ];;

let cosimulate_stosq_full_harness() = fun () ->
  let src = 64 + Random.int 32
  and dest = 64 + Random.int 32
  and count = Random.int 8
  and rep = Random.int 3 in
  [[0x48; 0x8d; 0x7c; 0x24; dest]; (* LEA rdi, [rsp+dest] *)
   [0x48; 0x8d; 0x74; 0x24; src]; (* LEA rsi, [rsp+src] *)
   [0xb9; count; 0x00; 0x00; 0x00]; (* MOV ecx, count *)
   (if rep = 0 then [0x48; 0xab] (* STOSQ *)
    else if rep = 1 then [0xf3; 0x48; 0xab] (* REP STOSQ *)
    else [0xf2; 0x48; 0xab] (* REPNZ STOSQ, the same as REP STOSQ *)
   );
   [0x48; 0xf7; 0xd7;]; (* NOT rdi *)
   [0x48; 0xf7; 0xd6;]; (* NOT rsi *)
   [0x48; 0x8d; 0x3c; 0x3c]; (* LEA rdi, [rsp + rdi] *)
   [0x48; 0x8d; 0x34; 0x34]; (* LEA rsi, [rsp + rsi] *)
  ];;

(* Each mem simulation is a pair consists of a list of instructions
  to execute and a bool representing whether additional assumptions
  are needed. Currently the additional assumption is for stack
  alignment for certain instructions. To make the tests more diverse
  the evaluation of harnesses are deferred until an instruction is
  chosen from mem_iclasses *)
let mem_iclasses = [
  (* ADD r/m16, r16, SUB r/m16, r16 and CMP r/m16, r16 *)
  (cosimulate_mem16_base_disp_harness([0x01]), false);
  (cosimulate_mem16_base_disp_harness([0x29]), false);
  (cosimulate_mem16_base_disp_harness([0x39]), false);
  (* ADC r/m64, r64 *)
  (cosimulate_mem_full_harness([0x11]), false);
  (cosimulate_mem_base_disp_harness([0x11]), false);
  (cosimulate_mem_rsp_harness([0x11]), false);
  (* ADC r64, r/m64 *)
  (cosimulate_mem_full_harness([0x13]), false);
  (cosimulate_mem_base_disp_harness([0x13]), false);
  (cosimulate_mem_rsp_harness([0x013]), false);
  (* ADD r/m64, r64 *)
  (cosimulate_mem_full_harness([0x01]), false);
  (cosimulate_mem_base_disp_harness([0x01]), false);
  (cosimulate_mem_rsp_harness([0x01]), false);
  (* ADD r64, r/m64 *)
  (cosimulate_mem_full_harness([0x03]), false);
  (cosimulate_mem_base_disp_harness([0x03]), false);
  (cosimulate_mem_rsp_harness([0x03]), false);
  (* CMOVA r64, r/m64 *)
  (cosimulate_mem_full_harness([0x0F; 0x47]), false);
  (cosimulate_mem_base_disp_harness([0x0F; 0x47]), false);
  (cosimulate_mem_rsp_harness([0x0F; 0x47]), false);
  (* CMOVB r64, r/m64 *)
  (cosimulate_mem_full_harness([0x0F; 0x42]), false);
  (cosimulate_mem_base_disp_harness([0x0F; 0x42]), false);
  (cosimulate_mem_rsp_harness([0x0F; 0x42]), false);
  (* LEAVE *)
  (cosimulate_leave_harness(), false);
  (* MOV r/m64, r64 *)
  (cosimulate_mem_full_harness([0x89]), false);
  (cosimulate_mem_base_disp_harness([0x89]), false);
  (cosimulate_mem_rsp_harness([0x89]), false);
  (* MOV r64, r/m64 *)
  (cosimulate_mem_full_harness([0x8B]), false);
  (cosimulate_mem_base_disp_harness([0x8B]), false);
  (cosimulate_mem_rsp_harness([0x8B]), false);
  (* MOVAPS xmm1, xmm2/m128 *)
  (cosimulate_sse_mov_aligned_full_harness([], [0x0f; 0x28]), true);
  (cosimulate_sse_mov_aligned_base_disp_harness([], [0x0f; 0x28]), true);
  (cosimulate_sse_mov_aligned_rsp_harness([], [0x0f; 0x28]), true);
  (* MOVAPS xmm2/m128, xmm1 *)
  (cosimulate_sse_mov_aligned_full_harness([], [0x0f; 0x29]), true);
  (cosimulate_sse_mov_aligned_base_disp_harness([], [0x0f; 0x29]), true);
  (cosimulate_sse_mov_aligned_rsp_harness([], [0x0f; 0x29]), true);
  (* MOVDQA xmm1, xmm2/m128 *)
  (cosimulate_sse_mov_aligned_full_harness([0x66], [0x0f; 0x6f]), true);
  (cosimulate_sse_mov_aligned_base_disp_harness([0x66], [0x0f; 0x6f]), true);
  (cosimulate_sse_mov_aligned_rsp_harness([0x66], [0x0f; 0x6f]), true);
  (* MOVDQA xmm2/m128, xmm1 *)
  (cosimulate_sse_mov_aligned_full_harness([0x66], [0x0f; 0x7f]), true);
  (cosimulate_sse_mov_aligned_base_disp_harness([0x66], [0x0f; 0x7f]), true);
  (cosimulate_sse_mov_aligned_rsp_harness([0x66], [0x0f; 0x7f]), true);
  (* MOVDQU xmm1, xmm2/m128 *)
  (cosimulate_sse_mov_unaligned_full_harness([0xf3], [0x0f; 0x6f]), false);
  (cosimulate_sse_mov_unaligned_base_disp_harness([0xf3], [0x0f; 0x6f]), false);
  (cosimulate_sse_mov_unaligned_rsp_harness([0xf3], [0x0f; 0x6f]), false);
  (* MOVDQU xmm2/m128, xmm1 *)
  (cosimulate_sse_mov_unaligned_full_harness([0xf3], [0x0f; 0x7f]), false);
  (cosimulate_sse_mov_unaligned_base_disp_harness([0xf3], [0x0f; 0x7f]), false);
  (cosimulate_sse_mov_unaligned_rsp_harness([0xf3], [0x0f; 0x7f]), false);
  (* MOVSB and REP MOVSB *)
  (cosimulate_movsb_full_harness(),false);
  (* MOVSQ and REP MOVSQ *)
  (cosimulate_movsq_full_harness(),false);
  (* STOSQ and REP STOSQ *)
  (cosimulate_stosq_full_harness(),false);
  (* MOVUPS xmm1, xmm2/m128 *)
  (cosimulate_sse_mov_unaligned_full_harness([], [0x0f; 0x10]), false);
  (cosimulate_sse_mov_unaligned_base_disp_harness([], [0x0f; 0x10]), false);
  (cosimulate_sse_mov_unaligned_rsp_harness([], [0x0f; 0x10]), false);
  (* MOVUPS xmm2/m128, xmm1 *)
  (cosimulate_sse_mov_unaligned_full_harness([], [0x0f; 0x11]), false);
  (cosimulate_sse_mov_unaligned_base_disp_harness([], [0x0f; 0x11]), false);
  (cosimulate_sse_mov_unaligned_rsp_harness([], [0x0f; 0x11]), false);
  (* MUL r/m64 *)
  (cosimulate_mul_full_harness(), false);
  (cosimulate_mul_base_disp_harness(), false);
  (cosimulate_mul_rsp_harness(), false);
  (* OR r/m64, r64 *)
  (cosimulate_mem_full_harness([0x09]), false);
  (cosimulate_mem_base_disp_harness([0x09]), false);
  (cosimulate_mem_rsp_harness([0x09]), false);
  (* OR r64, r/m64 *)
  (cosimulate_mem_full_harness([0x0B]), false);
  (cosimulate_mem_base_disp_harness([0x0B]), false);
  (cosimulate_mem_rsp_harness([0x0B]), false);
  (* PUSH r64 *)
  (cosimulate_push_harness(), false);
  (* PUSH imm8/imm32 *)
  (cosimulate_push_imm_harness(), false);
  (* PUSH r/m64 *)
  (cosimulate_push_rm_harness(), false);
  (* POP r64 *)
  (cosimulate_pop_harness(), false);
  (* SBB r/m64, r64 *)
  (cosimulate_mem_full_harness([0x19]), false);
  (cosimulate_mem_base_disp_harness([0x19]), false);
  (cosimulate_mem_rsp_harness([0x19]), false);
  (* SBB r64, r/m64 *)
  (cosimulate_mem_full_harness([0x1B]), false);
  (cosimulate_mem_base_disp_harness([0x1B]), false);
  (cosimulate_mem_rsp_harness([0x1B]), false);
  (* SUB r/m64, r64 *)
  (cosimulate_mem_full_harness([0x29]), false);
  (cosimulate_mem_base_disp_harness([0x29]), false);
  (cosimulate_mem_rsp_harness([0x29]), false);
  (* SUB r64, r/m64 *)
  (cosimulate_mem_full_harness([0x2B]), false);
  (cosimulate_mem_base_disp_harness([0x2B]), false);
  (cosimulate_mem_rsp_harness([0x2B]), false);
  (* XOR r/m64, r64 *)
  (cosimulate_mem_full_harness([0x31]), false);
  (cosimulate_mem_base_disp_harness([0x31]), false);
  (cosimulate_mem_rsp_harness([0x31]), false);
  (* XOR r64, r/m64 *)
  (cosimulate_mem_full_harness([0x33]), false);
  (cosimulate_mem_base_disp_harness([0x33]), false);
  (cosimulate_mem_rsp_harness([0x33]), false);
  ];;

let run_random_memopsimulation() =
  let deferred_icodes,add_assum =
    el (Random.int (length mem_iclasses)) mem_iclasses in
  let icodes = deferred_icodes() in
  let l = length icodes in
  let _ = assert (l >= 2) in
  let memop_index = if l = 8 then 3 else if l >= 6 then l - 4 else l - 2 in
  cosimulate_instructions
     (Some memop_index)  (if add_assum then 16 else 0) icodes;;

(* ------------------------------------------------------------------------- *)
(* Cosimulation of simple memory instructions with uniform [rsp+32] address  *)
(* ------------------------------------------------------------------------- *)

let simple_memory_iclasses_base =
  iclasses_simplemem @ iclasses_forms_mem @ iclasses_encodings_mem @
[
  (*** these were added manually for extra checks ***)

  [0x66; 0x0f; 0x3a; 0x22; 0x7c; 0x24; 0x07; 0x04]; (* pinsrd xmm7, [rsp + 0x7], 0x4 *)
  [0x66; 0x44; 0x0f; 0x3a; 0x22; 0x74; 0x24; 0x06; 0x63]; (* pinsrd xmm14, [rsp + 0x6], 0x63 *)
  [0x66; 0x48; 0x0f; 0x3a; 0x22; 0x44; 0x24; 0x05; 0x2a]; (* pinsrq xmm0, [rsp + 0x5], 0x2a *)
  [0x66; 0x4c; 0x0f; 0x3a; 0x22; 0x44; 0x24; 0x04; 0x0d]; (* pinsrq xmm8, [rsp + 0x4], 0xd *)
  [0xc4; 0xe3; 0x69; 0x22; 0x4c; 0x24; 0x07; 0xff]; (* vpinsrd xmm1, xmm2, [rsp + 0x7], 0xff *)
  [0xc4; 0x63; 0x79; 0x22; 0x74; 0x24; 0x06; 0x0c]; (* vpinsrd xmm14, xmm0, [rsp + 0x6], 0xc *)
  [0xc4; 0xe3; 0x99; 0x22; 0x74; 0x24; 0x05; 0x0b]; (* vpinsrq xmm6, xmm12, [rsp + 0x5], 0xb *)
  [0xc4; 0x63; 0xb9; 0x22; 0x44; 0x24; 0x04; 0x05]; (* vpinsrq xmm8, xmm8, [rsp + 0x4], 0x5 *)
  [0xc4; 0x63; 0x79; 0x16; 0x5c; 0x24; 0x03; 0x13]; (* vpextrd [rsp + 0x3], xmm11, 0x13 *)
  [0xc4; 0xe3; 0x79; 0x16; 0x4c; 0x24; 0x02; 0x07]; (* vpextrd [rsp + 0x2], xmm1, 0x7 *)
  [0xc4; 0xe3; 0xf9; 0x16; 0x74; 0x24; 0x01; 0x13]; (* vpextrq [rsp + 0x1], xmm6, 0x13 *)
  [0xc4; 0x63; 0xf9; 0x16; 0x3c; 0x24; 0x07]; (* vpextrq [rsp], xmm15, 0x7 *)
  [0x66; 0x0f; 0x6e; 0x0c; 0x24]; (* movd xmm1, [rsp] *)
  [0x66; 0x0f; 0x7e; 0x0c; 0x24]; (* movd [rsp], xmm1 *)
  [0xf3; 0x0f; 0x7e; 0x0c; 0x24]; (* movq xmm1, [rsp] *)
  [0x66; 0x48; 0x0f; 0x7e; 0x0c; 0x24]; (* movq [rsp], xmm1 [nonstandard encoding] *)
  [0xc5; 0xf9; 0x6e; 0x0c; 0x24]; (* vmovd xmm1, [rsp] *)
  [0xc5; 0xf9; 0x7e; 0x0c; 0x24]; (* vmovd [rsp], xmm1 *)
  [0xc5; 0xfa; 0x7e; 0x0c; 0x24]; (* vmovq xmm1, [rsp] *)
  [0xc4; 0xe1; 0xf9; 0x7e; 0x0c; 0x24]; (* vmovq [rsp], xmm1 [nonstandard encoding] *)
  [0x66; 0x44; 0x0f; 0xd6; 0x3c; 0x24]; (* movq [rsp], xmm15 *)
  [0xf3; 0x44; 0x0f; 0x7e; 0x3c; 0x24]; (* movq xmm15, [rsp] *)
  [0xc5; 0xf9; 0xd6; 0x04; 0x24]; (* vmovq [rsp], xmm0 *)
  [0xc5; 0xfa; 0x7e; 0x04; 0x24]; (* vmovq xmm0, [rsp] *)
  [0xc5; 0xf9; 0x17; 0x04; 0x24]; (* vmovhpd [rsp], xmm0 *)
  [0xc5; 0xf9; 0x17; 0x0c; 0x24]; (* vmovhpd [rsp], xmm1 *)
  [0xc4; 0x61; 0x79; 0x17; 0x04; 0x24]; (* vmovhpd [rsp], xmm8 *)
  [0xc4; 0x61; 0x79; 0x17; 0x3c; 0x24];  (* vmovhpd [rsp], xmm15 *)
  [0xc5; 0xe9; 0xc4; 0x4c; 0x24; 0x07; 0x05]; (* vpinsrw xmm1, xmm2, [rsp + 0x7], 0x5 *)
  [0xc5; 0x79; 0xc4; 0x74; 0x24; 0x06; 0x0c]; (* vpinsrw xmm14, xmm0, [rsp + 0x6], 0xc *)
  [0xC5; 0x99; 0xFC; 0x0C; 0x24]; (* VPADDB (%_% xmm1) (%_% xmm12) (Memop Word128 (%% (rsp,0))) *)
  [0xC5; 0xD9; 0xFC; 0x54; 0x24; 0x10]; (* VPADDB (%_% xmm2) (%_% xmm4) (Memop Word128 (%% (rsp,16))) *)
  [0xC5; 0x65; 0xFC; 0x44; 0x24; 0x20]; (* VPADDB (%_% ymm8) (%_% ymm3) (Memop Word256 (%% (rsp,32))) *)
  [0xC5; 0x0D; 0xFC; 0x74; 0x24; 0x40]; (* VPADDB (%_% ymm14) (%_% ymm14) (Memop Word256 (%% (rsp,64))) *)
  [0xc5; 0x99; 0xd4; 0x0c; 0x24]; (* VPADDQ (%_% xmm1) (%_% xmm12) (Memop Word128 (%% (rsp,0))) *)
  [0xc5; 0x65; 0xd4; 0x44; 0x24; 0x20]; (* VPADDQ (%_% ymm8) (%_% ymm3) (Memop Word256 (%% (rsp,32))) *)
  [0xc5; 0x0d; 0xd4; 0x74; 0x24; 0x40]; (* VPADDQ (%_% ymm14) (%_% ymm14) (Memop Word256 (%% (rsp,64))) *)
  [0xc4; 0x63; 0x79; 0x15; 0x1c; 0x24; 0x01]; (* VPEXTRW (Memop Word (%% (rsp,0))) (%_% xmm11) (Imm8 (word 1)) *)
  [0xc4; 0xe3; 0x79; 0x15; 0x54; 0x24; 0x20; 0xc2]; (* VPEXTRW (Memop Word (%% (rsp,32))) (%_% xmm2) (Imm8 (word 194)) *)
  [0xc5; 0xb9; 0x67; 0x4c; 0x24; 0x40]; (* VPACKUSWB (%_% xmm1) (%_% xmm8) (Memop Word128 (%% (rsp,64))) *)
  [0xc5; 0x35; 0x67; 0x0c; 0x24]; (* VPACKUSWB (%_% ymm9) (%_% ymm9) (Memop Word256 (%% (rsp,0))) *)
  [0xc4; 0xe3; 0x51; 0x4c; 0x4c; 0x24; 0x20; 0x90]; (* VPBLENDVB (%_% xmm1) (%_% xmm5) (Memop Word128 (%% (rsp,32))) (%_% xmm9) *)
  [0xc4; 0x63; 0x5d; 0x4c; 0x1c; 0x24; 0x90]; (* VPBLENDVB (%_% ymm11) (%_% ymm4) (Memop Word256 (%% (rsp,0))) (%_% ymm9) *)
  [0xc4; 0xe2; 0x49; 0x04; 0xb4; 0x24; 0x80; 0x00; 0x00; 0x00]; (* VPMADDUBSW (%_% xmm6) (%_% xmm6) (Memop Word128 (%% (rsp,128))) *)
  [0xc4; 0x62; 0x6d; 0x04; 0x24; 0x24]; (* VPMADDUBSW (%_% ymm12) (%_% ymm2) (Memop Word256 (%% (rsp,0))) *)
  [0xc5; 0x39; 0xf5; 0x4c; 0x24; 0x20]; (* VPMADDWD (%_% xmm9) (%_% xmm8) (Memop Word128 (%% (rsp,32))) *)
  [0xc5; 0x75; 0xf5; 0x34; 0x24]; (* VPMADDWD (%_% ymm14) (%_% ymm1) (Memop Word256 (%% (rsp,0))) *)
  [0xc4; 0xe2; 0x7d; 0x21; 0x04; 0x24]; (* VPMOVSXBD (%_% ymm0) (Memop Quadword (%% (rsp,0))) *)
  [0xc4; 0xe2; 0x79; 0x21; 0x04; 0x24]; (* VPMOVSXBD (%_% xmm0) (Memop Doubleword (%% (rsp,0))) *)
  [0xc4; 0xe2; 0x7d; 0x31; 0x04; 0x24]; (* VPMOVZXBD (%_% ymm0) (Memop Quadword (%% (rsp,0))) *)
  [0xc4; 0xe2; 0x79; 0x31; 0x04; 0x24]; (* VPMOVZXBD (%_% xmm0) (Memop Doubleword (%% (rsp,0))) *)
  [0xc4; 0xe2; 0x7d; 0x30; 0x04; 0x24]; (* VPMOVZXBW (%_% ymm0) (Memop Word128 (%% (rsp,0))) *)
  [0xc4; 0xe2; 0x79; 0x30; 0x04; 0x24]; (* VPMOVZXBW (%_% xmm0) (Memop Quadword (%% (rsp,0))) *)
  [0xc5; 0xed; 0xf8; 0x0c; 0x24]; (* VPSUBB (%_% ymm1) (%_% ymm2) (Memop Word256 (%% (rsp,0))) *)
  [0xc5; 0xe9; 0xf8; 0x0c; 0x24]; (* VPSUBB (%_% xmm1) (%_% xmm2) (Memop Word128 (%% (rsp,0))) *)
  [0x80; 0x3c; 0x24; 0x00]; (* CMP (Memop Byte (%% (rsp,0))) (Imm8 (word 0)) *)

  (*** Added for coverage: memory forms of instructions whose register
   *** forms alone were tested ***)
  [0x48; 0xf7; 0x44; 0x24; 0x20; 0x45; 0x23; 0x01; 0x00]; (* test qword ptr [rsp+0x20],0x12345 *)
  [0xf6; 0x44; 0x24; 0x20; 0x5a];                  (* test byte ptr [rsp+0x20],0x5a *)
  [0x48; 0xf7; 0x5c; 0x24; 0x20];                  (* neg qword ptr [rsp+0x20] *)
  [0xf6; 0x5c; 0x24; 0x20];                        (* neg byte ptr [rsp+0x20] *)
  [0x48; 0xf7; 0x6c; 0x24; 0x20];                  (* imul qword ptr [rsp+0x20] *)
  [0x48; 0xff; 0x44; 0x24; 0x20];                  (* inc qword ptr [rsp+0x20] *)
  [0xff; 0x4c; 0x24; 0x20];                        (* dec dword ptr [rsp+0x20] *)
  [0x66; 0x0f; 0x38; 0x00; 0x4c; 0x24; 0x20];      (* pshufb xmm1,xmmword ptr [rsp+0x20] *)
  [0x66; 0x0f; 0x38; 0xdc; 0x54; 0x24; 0x20];      (* aesenc xmm2,xmmword ptr [rsp+0x20] *)
  [0x66; 0x0f; 0x38; 0xdd; 0x5c; 0x24; 0x20];      (* aesenclast xmm3,xmmword ptr [rsp+0x20] *)
  [0x66; 0x0f; 0x38; 0xde; 0x64; 0x24; 0x20];      (* aesdec xmm4,xmmword ptr [rsp+0x20] *)
  [0x66; 0x0f; 0x38; 0xdf; 0x6c; 0x24; 0x20];      (* aesdeclast xmm5,xmmword ptr [rsp+0x20] *)
  [0x66; 0x0f; 0x3a; 0x0e; 0x74; 0x24; 0x20; 0xa5]; (* pblendw xmm6,xmmword ptr [rsp+0x20],0xa5 *)
  [0x66; 0x0f; 0x3a; 0xdf; 0x7c; 0x24; 0x20; 0x1b]; (* aeskeygenassist xmm7,xmmword ptr [rsp+0x20],0x1b *)
  [0x66; 0x44; 0x0f; 0x65; 0x44; 0x24; 0x20];      (* pcmpgtw xmm8,xmmword ptr [rsp+0x20] *)
  [0x66; 0x44; 0x0f; 0x66; 0x4c; 0x24; 0x20];      (* pcmpgtd xmm9,xmmword ptr [rsp+0x20] *)
  [0x66; 0x4c; 0x0f; 0x6e; 0x54; 0x24; 0x20];      (* movq xmm10,qword ptr [rsp+0x20] *)
  [0x66; 0x48; 0x0f; 0x7e; 0x5c; 0x24; 0x20];      (* movq qword ptr [rsp+0x20],xmm3 *)
  [0x66; 0x44; 0x0f; 0x70; 0x5c; 0x24; 0x20; 0x4e]; (* pshufd xmm11,xmmword ptr [rsp+0x20],0x4e *)
  [0x0f; 0x95; 0x44; 0x24; 0x20];                  (* setne byte ptr [rsp+0x20] *)
  [0x0f; 0x92; 0x44; 0x24; 0x20];                  (* setb byte ptr [rsp+0x20] *)
  [0x48; 0x0f; 0xa4; 0x44; 0x24; 0x20; 0x0d];      (* shld qword ptr [rsp+0x20],rax,0xd *)
  [0x0f; 0xac; 0x4c; 0x24; 0x20; 0x07];            (* shrd dword ptr [rsp+0x20],ecx,0x7 *)
  [0x48; 0x0f; 0xa5; 0x54; 0x24; 0x20];            (* shld qword ptr [rsp+0x20],rdx,cl *)
  [0x48; 0x0f; 0xad; 0x5c; 0x24; 0x20];            (* shrd qword ptr [rsp+0x20],rbx,cl *)
  [0xf3; 0x48; 0x0f; 0xb8; 0x44; 0x24; 0x20];      (* popcnt rax,qword ptr [rsp+0x20] *)
  [0x48; 0x0f; 0xba; 0x64; 0x24; 0x20; 0x25];      (* bt qword ptr [rsp+0x20],0x25 *)
  [0x48; 0x0f; 0xba; 0x6c; 0x24; 0x20; 0x05];      (* bts qword ptr [rsp+0x20],0x5 *)
  [0x0f; 0xba; 0x74; 0x24; 0x20; 0x1f];            (* btr dword ptr [rsp+0x20],0x1f *)
  [0x48; 0x0f; 0xba; 0x7c; 0x24; 0x20; 0x3f];      (* btc qword ptr [rsp+0x20],0x3f *)
  [0x48; 0x0f; 0xbc; 0x44; 0x24; 0x20];            (* bsf rax,qword ptr [rsp+0x20] *)
  [0x48; 0x0f; 0xbd; 0x4c; 0x24; 0x20];            (* bsr rcx,qword ptr [rsp+0x20] *)
  [0x66; 0x44; 0x0f; 0xd4; 0x64; 0x24; 0x20];      (* paddq xmm12,xmmword ptr [rsp+0x20] *)
  [0x66; 0x44; 0x0f; 0xdb; 0x6c; 0x24; 0x20];      (* pand xmm13,xmmword ptr [rsp+0x20] *)
  [0x66; 0x44; 0x0f; 0xef; 0x74; 0x24; 0x20];      (* pxor xmm14,xmmword ptr [rsp+0x20] *)
  [0x66; 0x44; 0x0f; 0xfe; 0x7c; 0x24; 0x20];      (* paddd xmm15,xmmword ptr [rsp+0x20] *)
  [0x48; 0x63; 0x44; 0x24; 0x20];                  (* movsxd rax,dword ptr [rsp+0x20] *)
  [0x48; 0x69; 0x44; 0x24; 0x20; 0x34; 0x12; 0x00; 0x00]; (* imul rax,qword ptr [rsp+0x20],0x1234 *)
  [0x6b; 0x4c; 0x24; 0x20; 0xfb];                  (* imul ecx,dword ptr [rsp+0x20],0xfffffffb *)
  [0x48; 0x85; 0x54; 0x24; 0x20];                  (* test qword ptr [rsp+0x20],rdx *)
  [0x84; 0x44; 0x24; 0x20];                        (* test byte ptr [rsp+0x20],al *)
  [0x48; 0x87; 0x74; 0x24; 0x20];                  (* xchg qword ptr [rsp+0x20],rsi *)
  [0x86; 0x4c; 0x24; 0x20];                        (* xchg byte ptr [rsp+0x20],cl *)
  [0x48; 0xc1; 0x44; 0x24; 0x20; 0x07];            (* rol qword ptr [rsp+0x20],0x7 *)
  [0xc1; 0x4c; 0x24; 0x20; 0x03];                  (* ror dword ptr [rsp+0x20],0x3 *)
  [0xc0; 0x64; 0x24; 0x20; 0x02];                  (* shl byte ptr [rsp+0x20],0x2 *)
  [0x48; 0xc1; 0x7c; 0x24; 0x20; 0x11];            (* sar qword ptr [rsp+0x20],0x11 *)
  [0x48; 0xc1; 0x54; 0x24; 0x20; 0x05];            (* rcl qword ptr [rsp+0x20],0x5 *)
  [0x48; 0xd1; 0x6c; 0x24; 0x20];                  (* shr qword ptr [rsp+0x20],1 *)
  [0xd3; 0x7c; 0x24; 0x20];                        (* sar dword ptr [rsp+0x20],cl *)
  [0xd2; 0x44; 0x24; 0x20];                        (* rol byte ptr [rsp+0x20],cl *)
  [0xc4; 0xe2; 0x6d; 0x0b; 0x4c; 0x24; 0x20];      (* vpmulhrsw ymm1,ymm2,ymmword ptr [rsp+0x20] *)
  [0xc4; 0xe2; 0x7d; 0x17; 0x5c; 0x24; 0x20];      (* vptest ymm3,ymmword ptr [rsp+0x20] *)
  [0xc4; 0xe2; 0x79; 0x17; 0x5c; 0x24; 0x20];      (* vptest xmm3,xmmword ptr [rsp+0x20] *)
  [0xc4; 0xe2; 0x55; 0x28; 0x64; 0x24; 0x20];      (* vpmuldq ymm4,ymm5,ymmword ptr [rsp+0x20] *)
  [0xc4; 0xe2; 0xc5; 0x45; 0x74; 0x24; 0x20];      (* vpsrlvq ymm6,ymm7,ymmword ptr [rsp+0x20] *)
  [0xc4; 0x62; 0x35; 0x45; 0x44; 0x24; 0x20];      (* vpsrlvd ymm8,ymm9,ymmword ptr [rsp+0x20] *)
  [0xc4; 0x62; 0x25; 0x47; 0x54; 0x24; 0x20];      (* vpsllvd ymm10,ymm11,ymmword ptr [rsp+0x20] *)
  [0xc4; 0x62; 0x7d; 0x79; 0x64; 0x24; 0x20];      (* vpbroadcastw ymm12,word ptr [rsp+0x20] *)
  [0xc4; 0xe2; 0x79; 0x79; 0x5c; 0x24; 0x20];      (* vpbroadcastw xmm3,word ptr [rsp+0x20] *)
  [0xc4; 0x62; 0x0d; 0x40; 0x6c; 0x24; 0x20];      (* vpmulld ymm13,ymm14,ymmword ptr [rsp+0x20] *)
  [0xc4; 0xe2; 0xe2; 0xf5; 0x44; 0x24; 0x20];      (* pext rax,rbx,qword ptr [rsp+0x20] *)
  [0xc5; 0x7e; 0x12; 0x7c; 0x24; 0x20];            (* vmovsldup ymm15,ymmword ptr [rsp+0x20] *)
  [0xc5; 0xfe; 0x16; 0x44; 0x24; 0x20];            (* vmovshdup ymm0,ymmword ptr [rsp+0x20] *)
  [0xc5; 0xed; 0x6c; 0x4c; 0x24; 0x20];            (* vpunpcklqdq ymm1,ymm2,ymmword ptr [rsp+0x20] *)
  [0xc5; 0xdd; 0x6d; 0x5c; 0x24; 0x20];            (* vpunpckhqdq ymm3,ymm4,ymmword ptr [rsp+0x20] *)
  [0xc5; 0xfa; 0x7e; 0x6c; 0x24; 0x20];            (* vmovq xmm5,qword ptr [rsp+0x20] *)
  [0xc5; 0xf9; 0xd6; 0x74; 0x24; 0x20];            (* vmovq qword ptr [rsp+0x20],xmm6 *)
  [0xc5; 0xbd; 0x65; 0x7c; 0x24; 0x20];            (* vpcmpgtw ymm7,ymm8,ymmword ptr [rsp+0x20] *)
  [0xc5; 0x2d; 0xd5; 0x4c; 0x24; 0x20];            (* vpmullw ymm9,ymm10,ymmword ptr [rsp+0x20] *)
  [0xc5; 0x1d; 0xdb; 0x5c; 0x24; 0x20];            (* vpand ymm11,ymm12,ymmword ptr [rsp+0x20] *)
  [0xc5; 0x19; 0xdb; 0x5c; 0x24; 0x20];            (* vpand xmm11,xmm12,xmmword ptr [rsp+0x20] *)
  [0xc5; 0x0d; 0xe4; 0x6c; 0x24; 0x20];            (* vpmulhuw ymm13,ymm14,ymmword ptr [rsp+0x20] *)
  [0xc5; 0x7d; 0xe5; 0x7c; 0x24; 0x20];            (* vpmulhw ymm15,ymm0,ymmword ptr [rsp+0x20] *)
  [0xc5; 0xed; 0xeb; 0x4c; 0x24; 0x20];            (* vpor ymm1,ymm2,ymmword ptr [rsp+0x20] *)
  [0xc5; 0xdd; 0xf9; 0x5c; 0x24; 0x20];            (* vpsubw ymm3,ymm4,ymmword ptr [rsp+0x20] *)
  [0xc5; 0xcd; 0xfa; 0x6c; 0x24; 0x20];            (* vpsubd ymm5,ymm6,ymmword ptr [rsp+0x20] *)
  [0xc5; 0xbd; 0xfb; 0x7c; 0x24; 0x20];            (* vpsubq ymm7,ymm8,ymmword ptr [rsp+0x20] *)
  [0xc5; 0x2d; 0xfd; 0x4c; 0x24; 0x20];            (* vpaddw ymm9,ymm10,ymmword ptr [rsp+0x20] *)
  [0xc4; 0x63; 0x1d; 0x02; 0x5c; 0x24; 0x20; 0x96]; (* vpblendd ymm11,ymm12,ymmword ptr [rsp+0x20],0x96 *)
  [0xc4; 0x63; 0x0d; 0x0e; 0x6c; 0x24; 0x20; 0x3c]; (* vpblendw ymm13,ymm14,ymmword ptr [rsp+0x20],0x3c *)
  [0xc4; 0x63; 0x7d; 0x38; 0x7c; 0x24; 0x20; 0x01]; (* vinserti128 ymm15,ymm0,xmmword ptr [rsp+0x20],0x1 *)
  [0xc4; 0xe3; 0x7d; 0x39; 0x4c; 0x24; 0x20; 0x01]; (* vextracti128 xmmword ptr [rsp+0x20],ymm1,0x1 *)
  [0xc4; 0xe3; 0x61; 0x44; 0x54; 0x24; 0x20; 0x11]; (* vpclmulhqhqdq xmm2,xmm3,xmmword ptr [rsp+0x20] *)
  [0xc4; 0xe3; 0x55; 0x46; 0x64; 0x24; 0x20; 0x31]; (* vperm2i128 ymm4,ymm5,ymmword ptr [rsp+0x20],0x31 *)
  [0xf3; 0x48; 0x0f; 0xbc; 0x44; 0x24; 0x20];      (* tzcnt rax,qword ptr [rsp+0x20] *)
  [0xf3; 0x0f; 0xbd; 0x4c; 0x24; 0x20];            (* lzcnt ecx,dword ptr [rsp+0x20] *)
  [0x48; 0x0f; 0x4e; 0x44; 0x24; 0x20];            (* cmovle rax,qword ptr [rsp+0x20] *)
  [0x0f; 0x4a; 0x4c; 0x24; 0x20];                  (* cmovp ecx,dword ptr [rsp+0x20] *)
  [0x66; 0x01; 0x4c; 0x24; 0x20];                  (* add word ptr [rsp+0x20],cx *)
  [0x80; 0x6c; 0x24; 0x20; 0x11];                  (* sub byte ptr [rsp+0x20],0x11 *)
  [0x66; 0x81; 0x54; 0x24; 0x20; 0x34; 0x12];      (* adc word ptr [rsp+0x20],0x1234 *)
  [0x66; 0x39; 0x44; 0x24; 0x20];                  (* cmp word ptr [rsp+0x20],ax *)
  [0x1a; 0x44; 0x24; 0x20];                        (* sbb al,byte ptr [rsp+0x20] *)
  [0xc4; 0xe1; 0xf9; 0x6e; 0x6c; 0x24; 0x20];      (* vmovq xmm5,qword ptr [rsp+0x20] *)
  [0xc4; 0xe1; 0xf9; 0x7e; 0x74; 0x24; 0x20];      (* vmovq qword ptr [rsp+0x20],xmm6 *)
];;

(*** The hand-written AVX-512 cases (and the VEX forms to compare), each also
 *** run once in a cosimulation with the 312-word layout ***)

let simple_memory_iclasses_avx512 =
[[0x62; 0xF3; 0x75; 0x5C; 0x25; 0x44; 0x24; 0x20; 0x96]; (* VPTERNLOGD zmm0{k4}, zmm1, DWORD BCST [rsp+0x80], 0x96 *)
 [0x62; 0xF3; 0x5D; 0xDD; 0x25; 0x5C; 0x24; 0x20; 0x80]  (* VPTERNLOGD zmm3{k5}{z}, zmm4, DWORD BCST [rsp+0x80], 0x80 *)
] @
[[0x62; 0xf1; 0xf5; 0x48; 0xef; 0x04; 0x24];       (* vpxorq (rsp),zmm1,zmm0 *)
 [0x62; 0xf1; 0xed; 0x49; 0xef; 0x5c; 0x24; 0x01]; (* vpxorq 0x40(rsp),zmm2,zmm3{k1} *)
 [0x62; 0xf1; 0xfe; 0xca; 0x6f; 0x7c; 0x24; 0x02]  (* vmovdqu64 0x80(rsp),zmm7{k2}{z} *)
] @
[[0x62; 0x61; 0xfd; 0x08; 0x6e; 0x44; 0x24; 0x05]; (* vmovq 0x28(rsp),xmm24 (EVEX) *)
 [0x62; 0x61; 0xfd; 0x08; 0x7e; 0x44; 0x24; 0x05]; (* vmovq xmm24,0x28(rsp) (EVEX) *)
 [0xc4; 0xe2; 0x7d; 0x59; 0x5c; 0x24; 0x30];       (* vpbroadcastq 0x30(rsp),ymm3 (VEX) *)
 [0x62; 0x62; 0xfd; 0x48; 0x59; 0x4c; 0x24; 0x06]; (* vpbroadcastq 0x30(rsp),zmm25 (EVEX) *)
 [0xc4; 0xe3; 0xe9; 0x22; 0x54; 0x24; 0x40; 0x01]; (* vpinsrq $1,0x40(rsp),xmm2,xmm2 (VEX) *)
 [0x62; 0x63; 0xbd; 0x00; 0x22; 0x44; 0x24; 0x08; 0x01]; (* vpinsrq $1,0x40(rsp),xmm24,xmm24 (EVEX) *)
 [0xc4; 0xe3; 0xf9; 0x16; 0x54; 0x24; 0x48; 0x01]; (* vpextrq $1,xmm2,0x48(rsp) (VEX) *)
 [0x62; 0x63; 0xfd; 0x08; 0x16; 0x44; 0x24; 0x09; 0x01]  (* vpextrq $1,xmm24,0x48(rsp) (EVEX) *)
] @
(*** 64-bit embedded broadcast, and zero-masking of a store (#UD) ***)
[[0x62; 0xf1; 0xed; 0x38; 0xef; 0x4c; 0x24; 0x04]; (* vpxorq ymm1,ymm2,QWORD BCST [rsp+0x20] *)
 [0x62; 0xf1; 0xdd; 0x58; 0xef; 0x5c; 0x24; 0x05]; (* vpxorq zmm3,zmm4,QWORD BCST [rsp+0x28] *)
 [0x62; 0xe1; 0xed; 0x10; 0xef; 0x4c; 0x24; 0x06]; (* vpxorq xmm17,xmm18,QWORD BCST [rsp+0x30] *)
 [0x62; 0xe1; 0xdd; 0x31; 0xef; 0x5c; 0x24; 0x07]; (* vpxorq ymm19{k1},ymm20,QWORD BCST [rsp+0x38] *)
 [0x62; 0xf3; 0xcd; 0x38; 0x25; 0x6c; 0x24; 0x04; 0x96]; (* vpternlogq ymm5,ymm6,QWORD BCST [rsp+0x20],0x96 *)
 [0x62; 0xe3; 0xc5; 0xd2; 0x25; 0x74; 0x24; 0x08; 0xe8]; (* vpternlogq zmm22{k2}{z},zmm23,QWORD BCST [rsp+0x40],0xe8 *)
 [0x62; 0xf1; 0xfe; 0xa9; 0x7f; 0x4c; 0x24; 0x01]  (* vmovdqu64 [rsp+0x20]{k1}{z},ymm1 (#UD) *)
]
;;

let simple_memory_iclasses =
  simple_memory_iclasses_base @ simple_memory_iclasses_avx512;;

let simplemem_iclasses =
  map (fun l -> [l],true) simple_memory_iclasses;;

let run_random_simplememopsimulation() =
  let icodes,add_assum =
    el (Random.int (length simplemem_iclasses)) simplemem_iclasses in
  let memop_index = 0 in
  cosimulate_instructions (Some memop_index) 32 icodes;;

(* ------------------------------------------------------------------------- *)
(* Keep running tests till a failure happens then return it.                 *)
(* ------------------------------------------------------------------------- *)

(*** Cases to run before any random ones, each a list of instruction bytes
 *** and whether it is a simple-memory case ***)

let x86_fixed_cases = ref ([]:(int list * bool) list);;

let run_random_simulation() =
  match !x86_fixed_cases with
    (ibytes,smp)::rest ->
      x86_fixed_cases := rest;
      let decoded, result =
        if smp then cosimulate_instructions (Some 0) 32 [ibytes]
        else cosimulate_instructions None 0 [ibytes] in
      decoded,result,(if smp then 2 else 0)
  | [] ->
  let rn = Random.int 100 in
  if rn < 75 then
    let decoded, result = run_random_regsimulation() in
    decoded,result,0
  else if rn < 80 then
    let decoded, result = run_random_branchsimulation() in
    decoded,result,3
  else if rn < 90 then
    let decoded, result = run_random_memopsimulation() in
    decoded,result,1
  else
    let decoded, result = run_random_simplememopsimulation() in
    decoded,result,2;;

let time_limit_sec = sematest_seconds 2400.0;;
let case_limit = sematest_case_limit ();;
let tested_reg_instances = ref 0;;
let tested_mem_instances = ref 0;;
let tested_smp_instances = ref 0;;
let tested_br_instances = ref 0;;
let skipped_instances = ref 0;;

let rec run_random_simulations start_t =
  let decoded,result,simty = run_random_simulation() in
  let missing = cosim_take_skipped () in
  if result then begin
    if missing <> [] then begin
      skipped_instances := !skipped_instances + 1;
      cosim_report_skipped missing decoded
    end else begin
      tested_reg_instances := !tested_reg_instances + (if simty = 0 then 1 else 0);
      tested_mem_instances := !tested_mem_instances + (if simty = 1 then 1 else 0);
      tested_smp_instances := !tested_smp_instances + (if simty = 2 then 1 else 0);
      tested_br_instances := !tested_br_instances + (if simty = 3 then 1 else 0);
      let fey = if is_numeral decoded
                then " (fails correctly) instruction code " else " " in
      Format.print_string("OK:" ^ fey ^ string_of_term decoded);
      Format.print_newline()
    end;
    let total = !tested_reg_instances + !tested_mem_instances +
                !tested_smp_instances + !tested_br_instances in
    if sematest_finished time_limit_sec case_limit start_t total then
      let _ = Printf.printf "Finished (time limit: %fs, tested register-only: %d, general memory: %d, special memory: %d, branch: %d, total: %d, skipped: %d)\n"
          time_limit_sec !tested_reg_instances !tested_mem_instances !tested_smp_instances
          !tested_br_instances total !skipped_instances in
      cosim_warn_skipped !skipped_instances total;
      None
    else run_random_simulations start_t
  end
  else Some (decoded,result);;

(*** Depending on the degree of repeatability wanted.
 *** After a few experiments I'm now going full random.
 ***
 *** Random.init(Hashtbl.hash (Sys.getenv "HOST"));;
 ***)

sematest_random_init ();;

(*** A random choice rarely picks a hand-written AVX-512 case, so with the
 *** 312-word layout each of them is run once first ***)

let _ = Lazy.force x86_cosim_executor in
x86_fixed_cases :=
  if !x86_cosim_zmm then
    map (fun l -> l,false) iclasses_avx512 @
    map (fun l -> l,true) simple_memory_iclasses_avx512
  else [];;

let start_t = Unix.gettimeofday() (* unit is sec *) in
  match run_random_simulations start_t with
  | Some (t,_) -> Printf.printf "Error: term `%s`" (string_of_term t); failwith "simulator"
  | None -> ();;
