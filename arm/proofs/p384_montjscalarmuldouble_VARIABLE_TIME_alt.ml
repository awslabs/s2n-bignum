(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Double scalar multiplication for NIST P-384, not constant-time: given a  *)
(* point P and scalars n and m, compute n * P + m * G for the standard      *)
(* generator G, using width-5 wNAF for n with a table of odd multiples of P *)
(* built at runtime and width-7 wNAF for m with a static table of G.        *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;
needs "Library/isum.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/p384_montjadd_alt.ml";;
needs "arm/proofs/p384_montjdouble_alt.ml";;
needs "arm/proofs/p384_montjmixadd_alt.ml";;
needs "arm/proofs/bignum_montinv_p384.ml";;
needs "arm/proofs/bignum_montmul_p384_alt.ml";;

(* ------------------------------------------------------------------------- *)
(* Code.                                                                     *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_relocs_from_elf
        "arm/p384/p384_montjscalarmuldouble_VARIABLE_TIME_alt.o";;
 ****)

let p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc,
    p384_montjscalarmuldouble_VARIABLE_TIME_alt_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "p384_montjscalarmuldouble_VARIABLE_TIME_alt_table"
      | "_p384_montjscalarmuldouble_VARIABLE_TIME_alt_table"
        -> "p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc"
    "arm/p384/p384_montjscalarmuldouble_VARIABLE_TIME_alt.o"
(fun w BL ADR ADRP ADD_rri64 -> [
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bf9;         (* arm_STP X25 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd13c43ff;         (* arm_SUB SP SP (rvalue (word 3856)) *)
  w 0xaa0003f9;         (* arm_MOV X25 X0 *)
  ADRP (mk_var("p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data",`:num`),0,24,19);
  ADD_rri64 (mk_var("p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data",`:num`),0,19,19);
  w 0x912ec3ef;         (* arm_ADD X15 SP (rvalue (word 2992)) *)
  w 0xa9401464;         (* arm_LDP X4 X5 X3 (Immediate_Offset (iword (&0))) *)
  w 0xa90015e4;         (* arm_STP X4 X5 X15 (Immediate_Offset (iword (&0))) *)
  w 0xa9411464;         (* arm_LDP X4 X5 X3 (Immediate_Offset (iword (&16))) *)
  w 0xa90115e4;         (* arm_STP X4 X5 X15 (Immediate_Offset (iword (&16))) *)
  w 0xa9421464;         (* arm_LDP X4 X5 X3 (Immediate_Offset (iword (&32))) *)
  w 0xa90215e4;         (* arm_STP X4 X5 X15 (Immediate_Offset (iword (&32))) *)
  w 0xa9037dff;         (* arm_STP XZR XZR X15 (Immediate_Offset (iword (&48))) *)
  w 0xa9461444;         (* arm_LDP X4 X5 X2 (Immediate_Offset (iword (&96))) *)
  w 0xa9471c46;         (* arm_LDP X6 X7 X2 (Immediate_Offset (iword (&112))) *)
  w 0xa9482448;         (* arm_LDP X8 X9 X2 (Immediate_Offset (iword (&128))) *)
  w 0xaa05008a;         (* arm_ORR X10 X4 X5 *)
  w 0xaa0700cb;         (* arm_ORR X11 X6 X7 *)
  w 0xaa09010c;         (* arm_ORR X12 X8 X9 *)
  w 0xaa0b014a;         (* arm_ORR X10 X10 X11 *)
  w 0xaa0c014a;         (* arm_ORR X10 X10 X12 *)
  w 0xeb1f015f;         (* arm_CMP X10 XZR *)
  w 0x912dc3ef;         (* arm_ADD X15 SP (rvalue (word 2928)) *)
  w 0xa9402c2a;         (* arm_LDP X10 X11 X1 (Immediate_Offset (iword (&0))) *)
  w 0x9a9f114a;         (* arm_CSEL X10 X10 XZR Condition_NE *)
  w 0x9a9f116b;         (* arm_CSEL X11 X11 XZR Condition_NE *)
  w 0xa9002dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&0))) *)
  w 0xa9412c2a;         (* arm_LDP X10 X11 X1 (Immediate_Offset (iword (&16))) *)
  w 0x9a9f114a;         (* arm_CSEL X10 X10 XZR Condition_NE *)
  w 0x9a9f116b;         (* arm_CSEL X11 X11 XZR Condition_NE *)
  w 0xa9012dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&16))) *)
  w 0xa9422c2a;         (* arm_LDP X10 X11 X1 (Immediate_Offset (iword (&32))) *)
  w 0x9a9f114a;         (* arm_CSEL X10 X10 XZR Condition_NE *)
  w 0x9a9f116b;         (* arm_CSEL X11 X11 XZR Condition_NE *)
  w 0xa9022dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&32))) *)
  w 0xa9037dff;         (* arm_STP XZR XZR X15 (Immediate_Offset (iword (&48))) *)
  w 0x910783ef;         (* arm_ADD X15 SP (rvalue (word 480)) *)
  w 0xa9402c4a;         (* arm_LDP X10 X11 X2 (Immediate_Offset (iword (&0))) *)
  w 0xa940366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&0))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0xa9002dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&0))) *)
  w 0xa9412c4a;         (* arm_LDP X10 X11 X2 (Immediate_Offset (iword (&16))) *)
  w 0xa941366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0xa9012dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&16))) *)
  w 0xa9422c4a;         (* arm_LDP X10 X11 X2 (Immediate_Offset (iword (&32))) *)
  w 0xa942366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&32))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0xa9022dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&32))) *)
  w 0xa9432c4a;         (* arm_LDP X10 X11 X2 (Immediate_Offset (iword (&48))) *)
  w 0xa943366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0xa9032dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&48))) *)
  w 0xa9442c4a;         (* arm_LDP X10 X11 X2 (Immediate_Offset (iword (&64))) *)
  w 0xa944366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&64))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0xa9042dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&64))) *)
  w 0xa9452c4a;         (* arm_LDP X10 X11 X2 (Immediate_Offset (iword (&80))) *)
  w 0xa945366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0xa9052dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&80))) *)
  w 0xb26083ec;         (* arm_MOV X12 (rvalue (word 18446744069414584321)) *)
  w 0xb2407fed;         (* arm_MOV X13 (rvalue (word 4294967295)) *)
  w 0xd280002e;         (* arm_MOV X14 (rvalue (word 1)) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0x9a8e10c6;         (* arm_CSEL X6 X6 X14 Condition_NE *)
  w 0x9a9f10e7;         (* arm_CSEL X7 X7 XZR Condition_NE *)
  w 0x9a9f1108;         (* arm_CSEL X8 X8 XZR Condition_NE *)
  w 0x9a9f1129;         (* arm_CSEL X9 X9 XZR Condition_NE *)
  w 0xa90615e4;         (* arm_STP X4 X5 X15 (Immediate_Offset (iword (&96))) *)
  w 0xa9071de6;         (* arm_STP X6 X7 X15 (Immediate_Offset (iword (&112))) *)
  w 0xa90825e8;         (* arm_STP X8 X9 X15 (Immediate_Offset (iword (&128))) *)
  w 0x912fc3e0;         (* arm_ADD X0 SP (rvalue (word 3056)) *)
  w 0x912dc3e1;         (* arm_ADD X1 SP (rvalue (word 2928)) *)
  w 0xd28000a2;         (* arm_MOV X2 (rvalue (word 5)) *)
  w 0x9400012c;         (* arm_BL (word 1200) *)
  w 0x913603e0;         (* arm_ADD X0 SP (rvalue (word 3456)) *)
  w 0x912ec3e1;         (* arm_ADD X1 SP (rvalue (word 2992)) *)
  w 0xd28000e2;         (* arm_MOV X2 (rvalue (word 7)) *)
  w 0x94000128;         (* arm_BL (word 1184) *)
  w 0x910243e0;         (* arm_ADD X0 SP (rvalue (word 144)) *)
  w 0x910783e1;         (* arm_ADD X1 SP (rvalue (word 480)) *)
  w 0x9400126b;         (* arm_BL (word 18860) *)
  w 0x9109c3e0;         (* arm_ADD X0 SP (rvalue (word 624)) *)
  w 0x910783e1;         (* arm_ADD X1 SP (rvalue (word 480)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x940001a2;         (* arm_BL (word 1672) *)
  w 0x910c03e0;         (* arm_ADD X0 SP (rvalue (word 768)) *)
  w 0x9109c3e1;         (* arm_ADD X1 SP (rvalue (word 624)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x9400019e;         (* arm_BL (word 1656) *)
  w 0x910e43e0;         (* arm_ADD X0 SP (rvalue (word 912)) *)
  w 0x910c03e1;         (* arm_ADD X1 SP (rvalue (word 768)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x9400019a;         (* arm_BL (word 1640) *)
  w 0x911083e0;         (* arm_ADD X0 SP (rvalue (word 1056)) *)
  w 0x910e43e1;         (* arm_ADD X1 SP (rvalue (word 912)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000196;         (* arm_BL (word 1624) *)
  w 0x9112c3e0;         (* arm_ADD X0 SP (rvalue (word 1200)) *)
  w 0x911083e1;         (* arm_ADD X1 SP (rvalue (word 1056)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000192;         (* arm_BL (word 1608) *)
  w 0x911503e0;         (* arm_ADD X0 SP (rvalue (word 1344)) *)
  w 0x9112c3e1;         (* arm_ADD X1 SP (rvalue (word 1200)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x9400018e;         (* arm_BL (word 1592) *)
  w 0x911743e0;         (* arm_ADD X0 SP (rvalue (word 1488)) *)
  w 0x911503e1;         (* arm_ADD X1 SP (rvalue (word 1344)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x9400018a;         (* arm_BL (word 1576) *)
  w 0x912583e0;         (* arm_ADD X0 SP (rvalue (word 2400)) *)
  w 0x910903e1;         (* arm_ADD X1 SP (rvalue (word 576)) *)
  w 0x910b43e2;         (* arm_ADD X2 SP (rvalue (word 720)) *)
  w 0x94002b8e;         (* arm_BL (word 44600) *)
  w 0x912643e0;         (* arm_ADD X0 SP (rvalue (word 2448)) *)
  w 0x912583e1;         (* arm_ADD X1 SP (rvalue (word 2400)) *)
  w 0x910d83e2;         (* arm_ADD X2 SP (rvalue (word 864)) *)
  w 0x94002b8a;         (* arm_BL (word 44584) *)
  w 0x912703e0;         (* arm_ADD X0 SP (rvalue (word 2496)) *)
  w 0x912643e1;         (* arm_ADD X1 SP (rvalue (word 2448)) *)
  w 0x910fc3e2;         (* arm_ADD X2 SP (rvalue (word 1008)) *)
  w 0x94002b86;         (* arm_BL (word 44568) *)
  w 0x9127c3e0;         (* arm_ADD X0 SP (rvalue (word 2544)) *)
  w 0x912703e1;         (* arm_ADD X1 SP (rvalue (word 2496)) *)
  w 0x911203e2;         (* arm_ADD X2 SP (rvalue (word 1152)) *)
  w 0x94002b82;         (* arm_BL (word 44552) *)
  w 0x912883e0;         (* arm_ADD X0 SP (rvalue (word 2592)) *)
  w 0x9127c3e1;         (* arm_ADD X1 SP (rvalue (word 2544)) *)
  w 0x911443e2;         (* arm_ADD X2 SP (rvalue (word 1296)) *)
  w 0x94002b7e;         (* arm_BL (word 44536) *)
  w 0x912943e0;         (* arm_ADD X0 SP (rvalue (word 2640)) *)
  w 0x912883e1;         (* arm_ADD X1 SP (rvalue (word 2592)) *)
  w 0x911683e2;         (* arm_ADD X2 SP (rvalue (word 1440)) *)
  w 0x94002b7a;         (* arm_BL (word 44520) *)
  w 0x912a03e0;         (* arm_ADD X0 SP (rvalue (word 2688)) *)
  w 0x912943e1;         (* arm_ADD X1 SP (rvalue (word 2640)) *)
  w 0x9118c3e2;         (* arm_ADD X2 SP (rvalue (word 1584)) *)
  w 0x94002b76;         (* arm_BL (word 44504) *)
  w 0x912ac3e0;         (* arm_ADD X0 SP (rvalue (word 2736)) *)
  w 0x912a03e1;         (* arm_ADD X1 SP (rvalue (word 2688)) *)
  w 0x9400267b;         (* arm_BL (word 39404) *)
  w 0x912b83e0;         (* arm_ADD X0 SP (rvalue (word 2784)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x912943e2;         (* arm_ADD X2 SP (rvalue (word 2640)) *)
  w 0x94002b6f;         (* arm_BL (word 44476) *)
  w 0x912ac3e0;         (* arm_ADD X0 SP (rvalue (word 2736)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x9118c3e2;         (* arm_ADD X2 SP (rvalue (word 1584)) *)
  w 0x94002b6b;         (* arm_BL (word 44460) *)
  w 0x912c43e0;         (* arm_ADD X0 SP (rvalue (word 2832)) *)
  w 0x912b83e1;         (* arm_ADD X1 SP (rvalue (word 2784)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002b67;         (* arm_BL (word 44444) *)
  w 0x912d03e0;         (* arm_ADD X0 SP (rvalue (word 2880)) *)
  w 0x912c43e1;         (* arm_ADD X1 SP (rvalue (word 2832)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002b63;         (* arm_BL (word 44428) *)
  w 0x912403e0;         (* arm_ADD X0 SP (rvalue (word 2304)) *)
  w 0x911743e1;         (* arm_ADD X1 SP (rvalue (word 1488)) *)
  w 0x912c43e2;         (* arm_ADD X2 SP (rvalue (word 2832)) *)
  w 0x94002b5f;         (* arm_BL (word 44412) *)
  w 0x9124c3e0;         (* arm_ADD X0 SP (rvalue (word 2352)) *)
  w 0x911803e1;         (* arm_ADD X1 SP (rvalue (word 1536)) *)
  w 0x912d03e2;         (* arm_ADD X2 SP (rvalue (word 2880)) *)
  w 0x94002b5b;         (* arm_BL (word 44396) *)
  w 0x912b83e0;         (* arm_ADD X0 SP (rvalue (word 2784)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x912883e2;         (* arm_ADD X2 SP (rvalue (word 2592)) *)
  w 0x94002b57;         (* arm_BL (word 44380) *)
  w 0x912ac3e0;         (* arm_ADD X0 SP (rvalue (word 2736)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x911683e2;         (* arm_ADD X2 SP (rvalue (word 1440)) *)
  w 0x94002b53;         (* arm_BL (word 44364) *)
  w 0x912c43e0;         (* arm_ADD X0 SP (rvalue (word 2832)) *)
  w 0x912b83e1;         (* arm_ADD X1 SP (rvalue (word 2784)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002b4f;         (* arm_BL (word 44348) *)
  w 0x912d03e0;         (* arm_ADD X0 SP (rvalue (word 2880)) *)
  w 0x912c43e1;         (* arm_ADD X1 SP (rvalue (word 2832)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002b4b;         (* arm_BL (word 44332) *)
  w 0x912283e0;         (* arm_ADD X0 SP (rvalue (word 2208)) *)
  w 0x911503e1;         (* arm_ADD X1 SP (rvalue (word 1344)) *)
  w 0x912c43e2;         (* arm_ADD X2 SP (rvalue (word 2832)) *)
  w 0x94002b47;         (* arm_BL (word 44316) *)
  w 0x912343e0;         (* arm_ADD X0 SP (rvalue (word 2256)) *)
  w 0x9115c3e1;         (* arm_ADD X1 SP (rvalue (word 1392)) *)
  w 0x912d03e2;         (* arm_ADD X2 SP (rvalue (word 2880)) *)
  w 0x94002b43;         (* arm_BL (word 44300) *)
  w 0x912b83e0;         (* arm_ADD X0 SP (rvalue (word 2784)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x9127c3e2;         (* arm_ADD X2 SP (rvalue (word 2544)) *)
  w 0x94002b3f;         (* arm_BL (word 44284) *)
  w 0x912ac3e0;         (* arm_ADD X0 SP (rvalue (word 2736)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x911443e2;         (* arm_ADD X2 SP (rvalue (word 1296)) *)
  w 0x94002b3b;         (* arm_BL (word 44268) *)
  w 0x912c43e0;         (* arm_ADD X0 SP (rvalue (word 2832)) *)
  w 0x912b83e1;         (* arm_ADD X1 SP (rvalue (word 2784)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002b37;         (* arm_BL (word 44252) *)
  w 0x912d03e0;         (* arm_ADD X0 SP (rvalue (word 2880)) *)
  w 0x912c43e1;         (* arm_ADD X1 SP (rvalue (word 2832)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002b33;         (* arm_BL (word 44236) *)
  w 0x912103e0;         (* arm_ADD X0 SP (rvalue (word 2112)) *)
  w 0x9112c3e1;         (* arm_ADD X1 SP (rvalue (word 1200)) *)
  w 0x912c43e2;         (* arm_ADD X2 SP (rvalue (word 2832)) *)
  w 0x94002b2f;         (* arm_BL (word 44220) *)
  w 0x9121c3e0;         (* arm_ADD X0 SP (rvalue (word 2160)) *)
  w 0x911383e1;         (* arm_ADD X1 SP (rvalue (word 1248)) *)
  w 0x912d03e2;         (* arm_ADD X2 SP (rvalue (word 2880)) *)
  w 0x94002b2b;         (* arm_BL (word 44204) *)
  w 0x912b83e0;         (* arm_ADD X0 SP (rvalue (word 2784)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x912703e2;         (* arm_ADD X2 SP (rvalue (word 2496)) *)
  w 0x94002b27;         (* arm_BL (word 44188) *)
  w 0x912ac3e0;         (* arm_ADD X0 SP (rvalue (word 2736)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x911203e2;         (* arm_ADD X2 SP (rvalue (word 1152)) *)
  w 0x94002b23;         (* arm_BL (word 44172) *)
  w 0x912c43e0;         (* arm_ADD X0 SP (rvalue (word 2832)) *)
  w 0x912b83e1;         (* arm_ADD X1 SP (rvalue (word 2784)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002b1f;         (* arm_BL (word 44156) *)
  w 0x912d03e0;         (* arm_ADD X0 SP (rvalue (word 2880)) *)
  w 0x912c43e1;         (* arm_ADD X1 SP (rvalue (word 2832)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002b1b;         (* arm_BL (word 44140) *)
  w 0x911f83e0;         (* arm_ADD X0 SP (rvalue (word 2016)) *)
  w 0x911083e1;         (* arm_ADD X1 SP (rvalue (word 1056)) *)
  w 0x912c43e2;         (* arm_ADD X2 SP (rvalue (word 2832)) *)
  w 0x94002b17;         (* arm_BL (word 44124) *)
  w 0x912043e0;         (* arm_ADD X0 SP (rvalue (word 2064)) *)
  w 0x911143e1;         (* arm_ADD X1 SP (rvalue (word 1104)) *)
  w 0x912d03e2;         (* arm_ADD X2 SP (rvalue (word 2880)) *)
  w 0x94002b13;         (* arm_BL (word 44108) *)
  w 0x912b83e0;         (* arm_ADD X0 SP (rvalue (word 2784)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x912643e2;         (* arm_ADD X2 SP (rvalue (word 2448)) *)
  w 0x94002b0f;         (* arm_BL (word 44092) *)
  w 0x912ac3e0;         (* arm_ADD X0 SP (rvalue (word 2736)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x910fc3e2;         (* arm_ADD X2 SP (rvalue (word 1008)) *)
  w 0x94002b0b;         (* arm_BL (word 44076) *)
  w 0x912c43e0;         (* arm_ADD X0 SP (rvalue (word 2832)) *)
  w 0x912b83e1;         (* arm_ADD X1 SP (rvalue (word 2784)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002b07;         (* arm_BL (word 44060) *)
  w 0x912d03e0;         (* arm_ADD X0 SP (rvalue (word 2880)) *)
  w 0x912c43e1;         (* arm_ADD X1 SP (rvalue (word 2832)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002b03;         (* arm_BL (word 44044) *)
  w 0x911e03e0;         (* arm_ADD X0 SP (rvalue (word 1920)) *)
  w 0x910e43e1;         (* arm_ADD X1 SP (rvalue (word 912)) *)
  w 0x912c43e2;         (* arm_ADD X2 SP (rvalue (word 2832)) *)
  w 0x94002aff;         (* arm_BL (word 44028) *)
  w 0x911ec3e0;         (* arm_ADD X0 SP (rvalue (word 1968)) *)
  w 0x910f03e1;         (* arm_ADD X1 SP (rvalue (word 960)) *)
  w 0x912d03e2;         (* arm_ADD X2 SP (rvalue (word 2880)) *)
  w 0x94002afb;         (* arm_BL (word 44012) *)
  w 0x912b83e0;         (* arm_ADD X0 SP (rvalue (word 2784)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x912583e2;         (* arm_ADD X2 SP (rvalue (word 2400)) *)
  w 0x94002af7;         (* arm_BL (word 43996) *)
  w 0x912ac3e0;         (* arm_ADD X0 SP (rvalue (word 2736)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x910d83e2;         (* arm_ADD X2 SP (rvalue (word 864)) *)
  w 0x94002af3;         (* arm_BL (word 43980) *)
  w 0x912c43e0;         (* arm_ADD X0 SP (rvalue (word 2832)) *)
  w 0x912b83e1;         (* arm_ADD X1 SP (rvalue (word 2784)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002aef;         (* arm_BL (word 43964) *)
  w 0x912d03e0;         (* arm_ADD X0 SP (rvalue (word 2880)) *)
  w 0x912c43e1;         (* arm_ADD X1 SP (rvalue (word 2832)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002aeb;         (* arm_BL (word 43948) *)
  w 0x911c83e0;         (* arm_ADD X0 SP (rvalue (word 1824)) *)
  w 0x910c03e1;         (* arm_ADD X1 SP (rvalue (word 768)) *)
  w 0x912c43e2;         (* arm_ADD X2 SP (rvalue (word 2832)) *)
  w 0x94002ae7;         (* arm_BL (word 43932) *)
  w 0x911d43e0;         (* arm_ADD X0 SP (rvalue (word 1872)) *)
  w 0x910cc3e1;         (* arm_ADD X1 SP (rvalue (word 816)) *)
  w 0x912d03e2;         (* arm_ADD X2 SP (rvalue (word 2880)) *)
  w 0x94002ae3;         (* arm_BL (word 43916) *)
  w 0x912b83e0;         (* arm_ADD X0 SP (rvalue (word 2784)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x910903e2;         (* arm_ADD X2 SP (rvalue (word 576)) *)
  w 0x94002adf;         (* arm_BL (word 43900) *)
  w 0x912ac3e0;         (* arm_ADD X0 SP (rvalue (word 2736)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x910b43e2;         (* arm_ADD X2 SP (rvalue (word 720)) *)
  w 0x94002adb;         (* arm_BL (word 43884) *)
  w 0x912c43e0;         (* arm_ADD X0 SP (rvalue (word 2832)) *)
  w 0x912b83e1;         (* arm_ADD X1 SP (rvalue (word 2784)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002ad7;         (* arm_BL (word 43868) *)
  w 0x912d03e0;         (* arm_ADD X0 SP (rvalue (word 2880)) *)
  w 0x912c43e1;         (* arm_ADD X1 SP (rvalue (word 2832)) *)
  w 0x912b83e2;         (* arm_ADD X2 SP (rvalue (word 2784)) *)
  w 0x94002ad3;         (* arm_BL (word 43852) *)
  w 0x911b03e0;         (* arm_ADD X0 SP (rvalue (word 1728)) *)
  w 0x9109c3e1;         (* arm_ADD X1 SP (rvalue (word 624)) *)
  w 0x912c43e2;         (* arm_ADD X2 SP (rvalue (word 2832)) *)
  w 0x94002acf;         (* arm_BL (word 43836) *)
  w 0x911bc3e0;         (* arm_ADD X0 SP (rvalue (word 1776)) *)
  w 0x910a83e1;         (* arm_ADD X1 SP (rvalue (word 672)) *)
  w 0x912d03e2;         (* arm_ADD X2 SP (rvalue (word 2880)) *)
  w 0x94002acb;         (* arm_BL (word 43820) *)
  w 0x912c43e0;         (* arm_ADD X0 SP (rvalue (word 2832)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x912ac3e2;         (* arm_ADD X2 SP (rvalue (word 2736)) *)
  w 0x94002ac7;         (* arm_BL (word 43804) *)
  w 0x912d03e0;         (* arm_ADD X0 SP (rvalue (word 2880)) *)
  w 0x912c43e1;         (* arm_ADD X1 SP (rvalue (word 2832)) *)
  w 0x912ac3e2;         (* arm_ADD X2 SP (rvalue (word 2736)) *)
  w 0x94002ac3;         (* arm_BL (word 43788) *)
  w 0x911983e0;         (* arm_ADD X0 SP (rvalue (word 1632)) *)
  w 0x910783e1;         (* arm_ADD X1 SP (rvalue (word 480)) *)
  w 0x912c43e2;         (* arm_ADD X2 SP (rvalue (word 2832)) *)
  w 0x94002abf;         (* arm_BL (word 43772) *)
  w 0x911a43e0;         (* arm_ADD X0 SP (rvalue (word 1680)) *)
  w 0x910843e1;         (* arm_ADD X1 SP (rvalue (word 528)) *)
  w 0x912d03e2;         (* arm_ADD X2 SP (rvalue (word 2880)) *)
  w 0x94002abb;         (* arm_BL (word 43756) *)
  w 0xa9007fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&0))) *)
  w 0xa9017fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&16))) *)
  w 0xa9027fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&32))) *)
  w 0xa9037fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&48))) *)
  w 0xa9047fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&64))) *)
  w 0xa9057fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&80))) *)
  w 0xa9067fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&96))) *)
  w 0xa9077fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&112))) *)
  w 0xa9087fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&128))) *)
  w 0xd2803018;         (* arm_MOV X24 (rvalue (word 384)) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x9400116b;         (* arm_BL (word 17836) *)
  w 0x912fc3e0;         (* arm_ADD X0 SP (rvalue (word 3056)) *)
  w 0x38b86801;         (* arm_LDRSB X1 X0 (Register_Offset X24) *)
  w 0xb4000061;         (* arm_CBZ X1 (word 12) *)
  w 0x911983e0;         (* arm_ADD X0 SP (rvalue (word 1632)) *)
  w 0x9400003b;         (* arm_BL (word 236) *)
  w 0x913603e0;         (* arm_ADD X0 SP (rvalue (word 3456)) *)
  w 0x38b86801;         (* arm_LDRSB X1 X0 (Register_Offset X24) *)
  w 0xb4000061;         (* arm_CBZ X1 (word 12) *)
  w 0xaa1303e0;         (* arm_MOV X0 X19 *)
  w 0x94000036;         (* arm_BL (word 216) *)
  w 0xf1000718;         (* arm_SUBS X24 X24 (rvalue (word 1)) *)
  w 0x54fffe42;         (* arm_BCS (word 2097096) *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9000720;         (* arm_STP X0 X1 X25 (Immediate_Offset (iword (&0))) *)
  w 0xa94107e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9010720;         (* arm_STP X0 X1 X25 (Immediate_Offset (iword (&16))) *)
  w 0xa94207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9020720;         (* arm_STP X0 X1 X25 (Immediate_Offset (iword (&32))) *)
  w 0xa94307e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9030720;         (* arm_STP X0 X1 X25 (Immediate_Offset (iword (&48))) *)
  w 0xa94407e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9040720;         (* arm_STP X0 X1 X25 (Immediate_Offset (iword (&64))) *)
  w 0xa94507e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9050720;         (* arm_STP X0 X1 X25 (Immediate_Offset (iword (&80))) *)
  w 0xa94607e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9060720;         (* arm_STP X0 X1 X25 (Immediate_Offset (iword (&96))) *)
  w 0xa94707e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9070720;         (* arm_STP X0 X1 X25 (Immediate_Offset (iword (&112))) *)
  w 0xa94807e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9080720;         (* arm_STP X0 X1 X25 (Immediate_Offset (iword (&128))) *)
  w 0x913c43ff;         (* arm_ADD SP SP (rvalue (word 3856)) *)
  w 0xa8c17bf9;         (* arm_LDP X25 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd2800023;         (* arm_MOV X3 (rvalue (word 1)) *)
  w 0x9ac22064;         (* arm_LSLV X4 X3 X2 *)
  w 0xd1000445;         (* arm_SUB X5 X2 (rvalue (word 1)) *)
  w 0x9ac52065;         (* arm_LSLV X5 X3 X5 *)
  w 0xd1000486;         (* arm_SUB X6 X4 (rvalue (word 1)) *)
  w 0xf9400027;         (* arm_LDR X7 X1 (Immediate_Offset (word 0)) *)
  w 0x8a0600e7;         (* arm_AND X7 X7 X6 *)
  w 0xaa1f03e8;         (* arm_MOV X8 XZR *)
  w 0x8a0500e9;         (* arm_AND X9 X7 X5 *)
  w 0xcb0904ea;         (* arm_SUB X10 X7 (Shiftedreg X9 LSL 1) *)
  w 0xd341fceb;         (* arm_LSR X11 X7 1 *)
  w 0xf24000ff;         (* arm_TST X7 (rvalue (word 1)) *)
  w 0x9a9f114a;         (* arm_CSEL X10 X10 XZR Condition_NE *)
  w 0x9a8b1127;         (* arm_CSEL X7 X9 X11 Condition_NE *)
  w 0x3828680a;         (* arm_STRB W10 X0 (Register_Offset X8) *)
  w 0x8b02010c;         (* arm_ADD X12 X8 X2 *)
  w 0xd346fd8d;         (* arm_LSR X13 X12 6 *)
  w 0xf86d782e;         (* arm_LDR X14 X1 (Shiftreg_Offset X13 3) *)
  w 0x9acc25ce;         (* arm_LSRV X14 X14 X12 *)
  w 0x924001ce;         (* arm_AND X14 X14 (rvalue (word 1)) *)
  w 0xcb0e03ee;         (* arm_NEG X14 X14 *)
  w 0x8a0501ce;         (* arm_AND X14 X14 X5 *)
  w 0x8b0e00e7;         (* arm_ADD X7 X7 X14 *)
  w 0x91000508;         (* arm_ADD X8 X8 (rvalue (word 1)) *)
  w 0xf106051f;         (* arm_CMP X8 (rvalue (word 385)) *)
  w 0x54fffde1;         (* arm_BNE (word 2097084) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf7ffe;         (* arm_STP X30 XZR SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xeb1f003f;         (* arm_CMP X1 XZR *)
  w 0xda815422;         (* arm_CNEG X2 X1 Condition_MI *)
  w 0xd341fc42;         (* arm_LSR X2 X2 1 *)
  w 0x8b020442;         (* arm_ADD X2 X2 (Shiftedreg X2 LSL 1) *)
  w 0x8b021400;         (* arm_ADD X0 X0 (Shiftedreg X2 LSL 5) *)
  w 0xa9400c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9130fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9410c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9140fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9420c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9150fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9430c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9451c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0xb2607fe9;         (* arm_MOV X9 (rvalue (word 18446744069414584320)) *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0x9280002a;         (* arm_MOVN X10 (word 1) 0 *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0501ab;         (* arm_SBCS X11 X13 X5 *)
  w 0xfa0601ac;         (* arm_SBCS X12 X13 X6 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0xeb1f003f;         (* arm_CMP X1 XZR *)
  w 0x9a824102;         (* arm_CSEL X2 X8 X2 Condition_MI *)
  w 0x9a834123;         (* arm_CSEL X3 X9 X3 Condition_MI *)
  w 0x9a844144;         (* arm_CSEL X4 X10 X4 Condition_MI *)
  w 0x9a854165;         (* arm_CSEL X5 X11 X5 Condition_MI *)
  w 0x9a864186;         (* arm_CSEL X6 X12 X6 Condition_MI *)
  w 0x9a8741a7;         (* arm_CSEL X7 X13 X7 Condition_MI *)
  w 0xa9160fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91717e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9181fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&384))) *)
  w 0x910283e0;         (* arm_ADD X0 SP (rvalue (word 160)) *)
  w 0x910043e1;         (* arm_ADD X1 SP (rvalue (word 16)) *)
  w 0x9104c3e2;         (* arm_ADD X2 SP (rvalue (word 304)) *)
  w 0x9400199c;         (* arm_BL (word 26224) *)
  w 0xa95007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9510fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&272))) *)
  w 0xa95217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&288))) *)
  w 0xaa010000;         (* arm_ORR X0 X0 X1 *)
  w 0xaa030042;         (* arm_ORR X2 X2 X3 *)
  w 0xaa050084;         (* arm_ORR X4 X4 X5 *)
  w 0xaa020000;         (* arm_ORR X0 X0 X2 *)
  w 0xaa040000;         (* arm_ORR X0 X0 X4 *)
  w 0xb5000460;         (* arm_CBNZ X0 (word 140) *)
  w 0x910643e0;         (* arm_ADD X0 SP (rvalue (word 400)) *)
  w 0x9101c3e1;         (* arm_ADD X1 SP (rvalue (word 112)) *)
  w 0x9101c3e2;         (* arm_ADD X2 SP (rvalue (word 112)) *)
  w 0x94002a3b;         (* arm_BL (word 43244) *)
  w 0x910703e0;         (* arm_ADD X0 SP (rvalue (word 448)) *)
  w 0x910643e1;         (* arm_ADD X1 SP (rvalue (word 400)) *)
  w 0x9101c3e2;         (* arm_ADD X2 SP (rvalue (word 112)) *)
  w 0x94002a37;         (* arm_BL (word 43228) *)
  w 0x910643e0;         (* arm_ADD X0 SP (rvalue (word 400)) *)
  w 0x910583e1;         (* arm_ADD X1 SP (rvalue (word 352)) *)
  w 0x910703e2;         (* arm_ADD X2 SP (rvalue (word 448)) *)
  w 0x94002a33;         (* arm_BL (word 43212) *)
  w 0xa95907e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9440fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xca020000;         (* arm_EOR X0 X0 X2 *)
  w 0xca030021;         (* arm_EOR X1 X1 X3 *)
  w 0xaa010004;         (* arm_ORR X4 X0 X1 *)
  w 0xa95a07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9450fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xca020000;         (* arm_EOR X0 X0 X2 *)
  w 0xca030021;         (* arm_EOR X1 X1 X3 *)
  w 0xaa010000;         (* arm_ORR X0 X0 X1 *)
  w 0xaa000084;         (* arm_ORR X4 X4 X0 *)
  w 0xa95b07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9460fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xca020000;         (* arm_EOR X0 X0 X2 *)
  w 0xca030021;         (* arm_EOR X1 X1 X3 *)
  w 0xaa010000;         (* arm_ORR X0 X0 X1 *)
  w 0xaa000084;         (* arm_ORR X4 X4 X0 *)
  w 0xb50000a4;         (* arm_CBNZ X4 (word 20) *)
  w 0x910043e0;         (* arm_ADD X0 SP (rvalue (word 16)) *)
  w 0x910043e1;         (* arm_ADD X1 SP (rvalue (word 16)) *)
  w 0x940010db;         (* arm_BL (word 17260) *)
  w 0x14000013;         (* arm_B (word 76) *)
  w 0xa94a07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90107e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94b07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&176))) *)
  w 0xa90207e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94c07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90307e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94d07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90407e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94e07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90507e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94f07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&240))) *)
  w 0xa90607e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xa95007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&256))) *)
  w 0xa90707e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&112))) *)
  w 0xa95107e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&272))) *)
  w 0xa90807e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa95207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&288))) *)
  w 0xa90907e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&144))) *)
  w 0xa8c17ffe;         (* arm_LDP X30 XZR SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd106c3ff;         (* arm_SUB SP SP (rvalue (word 432)) *)
  w 0xa91553f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9165bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91763f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9186bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&384))) *)
  w 0xa91973fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&400))) *)
  w 0xa91a7bfd;         (* arm_STP X29 X30 SP (Immediate_Offset (iword (&416))) *)
  w 0xaa0103fd;         (* arm_MOV X29 X1 *)
  w 0xaa0203fe;         (* arm_MOV X30 X2 *)
  w 0xa94613a3;         (* arm_LDP X3 X4 X29 (Immediate_Offset (iword (&96))) *)
  w 0xa9471ba5;         (* arm_LDP X5 X6 X29 (Immediate_Offset (iword (&112))) *)
  w 0xa9481fa1;         (* arm_LDP X1 X7 X29 (Immediate_Offset (iword (&128))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9000fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90107e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94613c3;         (* arm_LDP X3 X4 X30 (Immediate_Offset (iword (&96))) *)
  w 0xa9471bc5;         (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&112))) *)
  w 0xa9481fc1;         (* arm_LDP X1 X7 X30 (Immediate_Offset (iword (&128))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa90f0fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91007e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9111be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94613c3;         (* arm_LDP X3 X4 X30 (Immediate_Offset (iword (&96))) *)
  w 0xf9401ba5;         (* arm_LDR X5 X29 (Immediate_Offset (word 48)) *)
  w 0xf9401fa6;         (* arm_LDR X6 X29 (Immediate_Offset (word 56)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9472bc9;         (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&112))) *)
  w 0xa9482fc1;         (* arm_LDP X1 X11 X30 (Immediate_Offset (iword (&128))) *)
  w 0xf94023ac;         (* arm_LDR X12 X29 (Immediate_Offset (word 64)) *)
  w 0xf94027ad;         (* arm_LDR X13 X29 (Immediate_Offset (word 72)) *)
  w 0xf9402bae;         (* arm_LDR X14 X29 (Immediate_Offset (word 80)) *)
  w 0xf9402fa2;         (* arm_LDR X2 X29 (Immediate_Offset (word 88)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9120fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91317e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9140be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&320))) *)
  w 0xa94613a3;         (* arm_LDP X3 X4 X29 (Immediate_Offset (iword (&96))) *)
  w 0xf9401bc5;         (* arm_LDR X5 X30 (Immediate_Offset (word 48)) *)
  w 0xf9401fc6;         (* arm_LDR X6 X30 (Immediate_Offset (word 56)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9472ba9;         (* arm_LDP X9 X10 X29 (Immediate_Offset (iword (&112))) *)
  w 0xa9482fa1;         (* arm_LDP X1 X11 X29 (Immediate_Offset (iword (&128))) *)
  w 0xf94023cc;         (* arm_LDR X12 X30 (Immediate_Offset (word 64)) *)
  w 0xf94027cd;         (* arm_LDR X13 X30 (Immediate_Offset (word 72)) *)
  w 0xf9402bce;         (* arm_LDR X14 X30 (Immediate_Offset (word 80)) *)
  w 0xf9402fc2;         (* arm_LDR X2 X30 (Immediate_Offset (word 88)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9030fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9050be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xf94003c5;         (* arm_LDR X5 X30 (Immediate_Offset (word 0)) *)
  w 0xf94007c6;         (* arm_LDR X6 X30 (Immediate_Offset (word 8)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9412be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9422fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9400bcc;         (* arm_LDR X12 X30 (Immediate_Offset (word 16)) *)
  w 0xf9400fcd;         (* arm_LDR X13 X30 (Immediate_Offset (word 24)) *)
  w 0xf94013ce;         (* arm_LDR X14 X30 (Immediate_Offset (word 32)) *)
  w 0xf94017c2;         (* arm_LDR X2 X30 (Immediate_Offset (word 40)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9060fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90717e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9080be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xf94003a5;         (* arm_LDR X5 X29 (Immediate_Offset (word 0)) *)
  w 0xf94007a6;         (* arm_LDR X6 X29 (Immediate_Offset (word 8)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9502be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9512fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0xf9400bac;         (* arm_LDR X12 X29 (Immediate_Offset (word 16)) *)
  w 0xf9400fad;         (* arm_LDR X13 X29 (Immediate_Offset (word 24)) *)
  w 0xf94013ae;         (* arm_LDR X14 X29 (Immediate_Offset (word 32)) *)
  w 0xf94017a2;         (* arm_LDR X2 X29 (Immediate_Offset (word 40)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa90c0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xf9401be5;         (* arm_LDR X5 SP (Immediate_Offset (word 48)) *)
  w 0xf9401fe6;         (* arm_LDR X6 SP (Immediate_Offset (word 56)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9412be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9422fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf94023ec;         (* arm_LDR X12 SP (Immediate_Offset (word 64)) *)
  w 0xf94027ed;         (* arm_LDR X13 SP (Immediate_Offset (word 72)) *)
  w 0xf9402bee;         (* arm_LDR X14 SP (Immediate_Offset (word 80)) *)
  w 0xf9402fe2;         (* arm_LDR X2 SP (Immediate_Offset (word 88)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9030fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9050be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xf94093e5;         (* arm_LDR X5 SP (Immediate_Offset (word 288)) *)
  w 0xf94097e6;         (* arm_LDR X6 SP (Immediate_Offset (word 296)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9502be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9512fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0xf9409bec;         (* arm_LDR X12 SP (Immediate_Offset (word 304)) *)
  w 0xf9409fed;         (* arm_LDR X13 SP (Immediate_Offset (word 312)) *)
  w 0xf940a3ee;         (* arm_LDR X14 SP (Immediate_Offset (word 320)) *)
  w 0xf940a7e2;         (* arm_LDR X2 SP (Immediate_Offset (word 328)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9120fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91317e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9140be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9431be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9520fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9530fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&304))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9540fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&320))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9031be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9052be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9511fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&272))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9090fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a07e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9451fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9000fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90107e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xf94063e5;         (* arm_LDR X5 SP (Immediate_Offset (word 192)) *)
  w 0xf94067e6;         (* arm_LDR X6 SP (Immediate_Offset (word 200)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xf9406bec;         (* arm_LDR X12 SP (Immediate_Offset (word 208)) *)
  w 0xf9406fed;         (* arm_LDR X13 SP (Immediate_Offset (word 216)) *)
  w 0xf94073ee;         (* arm_LDR X14 SP (Immediate_Offset (word 224)) *)
  w 0xf94077e2;         (* arm_LDR X2 SP (Immediate_Offset (word 232)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa90c0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xf94033e5;         (* arm_LDR X5 SP (Immediate_Offset (word 96)) *)
  w 0xf94037e6;         (* arm_LDR X6 SP (Immediate_Offset (word 104)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xf9403bec;         (* arm_LDR X12 SP (Immediate_Offset (word 112)) *)
  w 0xf9403fed;         (* arm_LDR X13 SP (Immediate_Offset (word 120)) *)
  w 0xf94043ee;         (* arm_LDR X14 SP (Immediate_Offset (word 128)) *)
  w 0xf94047e2;         (* arm_LDR X2 SP (Immediate_Offset (word 136)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9060fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90717e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9080be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9091be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xf94033a5;         (* arm_LDR X5 X29 (Immediate_Offset (word 96)) *)
  w 0xf94037a6;         (* arm_LDR X6 X29 (Immediate_Offset (word 104)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9502be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9512fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0xf9403bac;         (* arm_LDR X12 X29 (Immediate_Offset (word 112)) *)
  w 0xf9403fad;         (* arm_LDR X13 X29 (Immediate_Offset (word 120)) *)
  w 0xf94043ae;         (* arm_LDR X14 X29 (Immediate_Offset (word 128)) *)
  w 0xf94047a2;         (* arm_LDR X2 X29 (Immediate_Offset (word 136)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa90f0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91017e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9110be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xf94093e5;         (* arm_LDR X5 SP (Immediate_Offset (word 288)) *)
  w 0xf94097e6;         (* arm_LDR X6 SP (Immediate_Offset (word 296)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xf9409bec;         (* arm_LDR X12 SP (Immediate_Offset (word 304)) *)
  w 0xf9409fed;         (* arm_LDR X13 SP (Immediate_Offset (word 312)) *)
  w 0xf940a3ee;         (* arm_LDR X14 SP (Immediate_Offset (word 320)) *)
  w 0xf940a7e2;         (* arm_LDR X2 SP (Immediate_Offset (word 328)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9090fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xf94033c5;         (* arm_LDR X5 X30 (Immediate_Offset (word 96)) *)
  w 0xf94037c6;         (* arm_LDR X6 X30 (Immediate_Offset (word 104)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9502be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9512fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0xf9403bcc;         (* arm_LDR X12 X30 (Immediate_Offset (word 112)) *)
  w 0xf9403fcd;         (* arm_LDR X13 X30 (Immediate_Offset (word 120)) *)
  w 0xf94043ce;         (* arm_LDR X14 X30 (Immediate_Offset (word 128)) *)
  w 0xf94047c2;         (* arm_LDR X2 X30 (Immediate_Offset (word 136)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa90f0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91017e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9110be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xf94063e5;         (* arm_LDR X5 SP (Immediate_Offset (word 192)) *)
  w 0xf94067e6;         (* arm_LDR X6 SP (Immediate_Offset (word 200)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9442be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9452fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xf9406bec;         (* arm_LDR X12 SP (Immediate_Offset (word 208)) *)
  w 0xf9406fed;         (* arm_LDR X13 SP (Immediate_Offset (word 216)) *)
  w 0xf94073ee;         (* arm_LDR X14 SP (Immediate_Offset (word 224)) *)
  w 0xf94077e2;         (* arm_LDR X2 SP (Immediate_Offset (word 232)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa90c0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94a0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94b0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94607b8;         (* arm_LDP X24 X1 X29 (Immediate_Offset (iword (&96))) *)
  w 0xa9470fa2;         (* arm_LDP X2 X3 X29 (Immediate_Offset (iword (&112))) *)
  w 0xa94817a4;         (* arm_LDP X4 X5 X29 (Immediate_Offset (iword (&128))) *)
  w 0xaa010314;         (* arm_ORR X20 X24 X1 *)
  w 0xaa030055;         (* arm_ORR X21 X2 X3 *)
  w 0xaa050096;         (* arm_ORR X22 X4 X5 *)
  w 0xaa150294;         (* arm_ORR X20 X20 X21 *)
  w 0xaa160294;         (* arm_ORR X20 X20 X22 *)
  w 0xeb1f029f;         (* arm_CMP X20 XZR *)
  w 0x9a9f07f4;         (* arm_CSET X20 Condition_NE *)
  w 0xa9461fc6;         (* arm_LDP X6 X7 X30 (Immediate_Offset (iword (&96))) *)
  w 0xa94727c8;         (* arm_LDP X8 X9 X30 (Immediate_Offset (iword (&112))) *)
  w 0xa9482fca;         (* arm_LDP X10 X11 X30 (Immediate_Offset (iword (&128))) *)
  w 0xaa0700d5;         (* arm_ORR X21 X6 X7 *)
  w 0xaa090116;         (* arm_ORR X22 X8 X9 *)
  w 0xaa0b0157;         (* arm_ORR X23 X10 X11 *)
  w 0xaa1602b5;         (* arm_ORR X21 X21 X22 *)
  w 0xaa1702b5;         (* arm_ORR X21 X21 X23 *)
  w 0xeb1f02bf;         (* arm_CMP X21 XZR *)
  w 0x9a9f07f5;         (* arm_CSET X21 Condition_NE *)
  w 0xeb1402bf;         (* arm_CMP X21 X20 *)
  w 0xa94f37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
  w 0x9a8c330c;         (* arm_CSEL X12 X24 X12 Condition_CC *)
  w 0x9a8d302d;         (* arm_CSEL X13 X1 X13 Condition_CC *)
  w 0x9a8c80cc;         (* arm_CSEL X12 X6 X12 Condition_HI *)
  w 0x9a8d80ed;         (* arm_CSEL X13 X7 X13 Condition_HI *)
  w 0xa9503fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&256))) *)
  w 0x9a8e304e;         (* arm_CSEL X14 X2 X14 Condition_CC *)
  w 0x9a8f306f;         (* arm_CSEL X15 X3 X15 Condition_CC *)
  w 0x9a8e810e;         (* arm_CSEL X14 X8 X14 Condition_HI *)
  w 0x9a8f812f;         (* arm_CSEL X15 X9 X15 Condition_HI *)
  w 0xa95147f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&272))) *)
  w 0x9a903090;         (* arm_CSEL X16 X4 X16 Condition_CC *)
  w 0x9a9130b1;         (* arm_CSEL X17 X5 X17 Condition_CC *)
  w 0x9a908150;         (* arm_CSEL X16 X10 X16 Condition_HI *)
  w 0x9a918171;         (* arm_CSEL X17 X11 X17 Condition_HI *)
  w 0xa94057b4;         (* arm_LDP X20 X21 X29 (Immediate_Offset (iword (&0))) *)
  w 0xa94007f8;         (* arm_LDP X24 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0x9a983298;         (* arm_CSEL X24 X20 X24 Condition_CC *)
  w 0x9a8132a1;         (* arm_CSEL X1 X21 X1 Condition_CC *)
  w 0xa94057d4;         (* arm_LDP X20 X21 X30 (Immediate_Offset (iword (&0))) *)
  w 0x9a988298;         (* arm_CSEL X24 X20 X24 Condition_HI *)
  w 0x9a8182a1;         (* arm_CSEL X1 X21 X1 Condition_HI *)
  w 0xa94157b4;         (* arm_LDP X20 X21 X29 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0x9a823282;         (* arm_CSEL X2 X20 X2 Condition_CC *)
  w 0x9a8332a3;         (* arm_CSEL X3 X21 X3 Condition_CC *)
  w 0xa94157d4;         (* arm_LDP X20 X21 X30 (Immediate_Offset (iword (&16))) *)
  w 0x9a828282;         (* arm_CSEL X2 X20 X2 Condition_HI *)
  w 0x9a8382a3;         (* arm_CSEL X3 X21 X3 Condition_HI *)
  w 0xa94257b4;         (* arm_LDP X20 X21 X29 (Immediate_Offset (iword (&32))) *)
  w 0xa94217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&32))) *)
  w 0x9a843284;         (* arm_CSEL X4 X20 X4 Condition_CC *)
  w 0x9a8532a5;         (* arm_CSEL X5 X21 X5 Condition_CC *)
  w 0xa94257d4;         (* arm_LDP X20 X21 X30 (Immediate_Offset (iword (&32))) *)
  w 0x9a848284;         (* arm_CSEL X4 X20 X4 Condition_HI *)
  w 0x9a8582a5;         (* arm_CSEL X5 X21 X5 Condition_HI *)
  w 0xa94357b4;         (* arm_LDP X20 X21 X29 (Immediate_Offset (iword (&48))) *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0x9a863286;         (* arm_CSEL X6 X20 X6 Condition_CC *)
  w 0x9a8732a7;         (* arm_CSEL X7 X21 X7 Condition_CC *)
  w 0xa94357d4;         (* arm_LDP X20 X21 X30 (Immediate_Offset (iword (&48))) *)
  w 0x9a868286;         (* arm_CSEL X6 X20 X6 Condition_HI *)
  w 0x9a8782a7;         (* arm_CSEL X7 X21 X7 Condition_HI *)
  w 0xa94457b4;         (* arm_LDP X20 X21 X29 (Immediate_Offset (iword (&64))) *)
  w 0xa94d27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0x9a883288;         (* arm_CSEL X8 X20 X8 Condition_CC *)
  w 0x9a8932a9;         (* arm_CSEL X9 X21 X9 Condition_CC *)
  w 0xa94457d4;         (* arm_LDP X20 X21 X30 (Immediate_Offset (iword (&64))) *)
  w 0x9a888288;         (* arm_CSEL X8 X20 X8 Condition_HI *)
  w 0x9a8982a9;         (* arm_CSEL X9 X21 X9 Condition_HI *)
  w 0xa94557b4;         (* arm_LDP X20 X21 X29 (Immediate_Offset (iword (&80))) *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0x9a8a328a;         (* arm_CSEL X10 X20 X10 Condition_CC *)
  w 0x9a8b32ab;         (* arm_CSEL X11 X21 X11 Condition_CC *)
  w 0xa94557d4;         (* arm_LDP X20 X21 X30 (Immediate_Offset (iword (&80))) *)
  w 0x9a8a828a;         (* arm_CSEL X10 X20 X10 Condition_HI *)
  w 0x9a8b82ab;         (* arm_CSEL X11 X21 X11 Condition_HI *)
  w 0xa9000418;         (* arm_STP X24 X1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9010c02;         (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9021404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9031c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9042408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9052c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa906340c;         (* arm_STP X12 X13 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9073c0e;         (* arm_STP X14 X15 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9084410;         (* arm_STP X16 X17 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa95553f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9565bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95763f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9586bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95973fb;         (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a7bfd;         (* arm_LDP X29 X30 SP (Immediate_Offset (iword (&416))) *)
  w 0x9106c3ff;         (* arm_ADD SP SP (rvalue (word 432)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd106c3ff;         (* arm_SUB SP SP (rvalue (word 432)) *)
  w 0xa91553f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9165bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91763f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9186bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&384))) *)
  w 0xa91973fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&400))) *)
  w 0xa91a7bfd;         (* arm_STP X29 X30 SP (Immediate_Offset (iword (&416))) *)
  w 0xaa0003fd;         (* arm_MOV X29 X0 *)
  w 0xaa0103fe;         (* arm_MOV X30 X1 *)
  w 0xa94613c3;         (* arm_LDP X3 X4 X30 (Immediate_Offset (iword (&96))) *)
  w 0xa9471bc5;         (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&112))) *)
  w 0xa9481fc1;         (* arm_LDP X1 X7 X30 (Immediate_Offset (iword (&128))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9000fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90107e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94313c3;         (* arm_LDP X3 X4 X30 (Immediate_Offset (iword (&48))) *)
  w 0xa9441bc5;         (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&64))) *)
  w 0xa9451fc1;         (* arm_LDP X1 X7 X30 (Immediate_Offset (iword (&80))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9030fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90407e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9051be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9401bc5;         (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa94123c7;         (* arm_LDP X7 X8 X30 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa9422bc9;         (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&32))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xba040129;         (* arm_ADCS X9 X9 X4 *)
  w 0xba03014a;         (* arm_ADCS X10 X10 X3 *)
  w 0xda9f33e3;         (* arm_CSETM X3 Condition_CS *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0xda03014a;         (* arm_SBC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9401bc5;         (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123c7;         (* arm_LDP X7 X8 X30 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422bc9;         (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&32))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xf94063e5;         (* arm_LDR X5 SP (Immediate_Offset (word 192)) *)
  w 0xf94067e6;         (* arm_LDR X6 SP (Immediate_Offset (word 200)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9502be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9512fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0xf9406bec;         (* arm_LDR X12 SP (Immediate_Offset (word 208)) *)
  w 0xf9406fed;         (* arm_LDR X13 SP (Immediate_Offset (word 216)) *)
  w 0xf94073ee;         (* arm_LDR X14 SP (Immediate_Offset (word 224)) *)
  w 0xf94077e2;         (* arm_LDR X2 SP (Immediate_Offset (word 232)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9060fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90717e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9080be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9431bc5;         (* arm_LDP X5 X6 X30 (Immediate_Offset (iword (&48))) *)
  w 0xa9460fc4;         (* arm_LDP X4 X3 X30 (Immediate_Offset (iword (&96))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa94423c7;         (* arm_LDP X7 X8 X30 (Immediate_Offset (iword (&64))) *)
  w 0xa9470fc4;         (* arm_LDP X4 X3 X30 (Immediate_Offset (iword (&112))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa9452bc9;         (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&80))) *)
  w 0xa9480fc4;         (* arm_LDP X4 X3 X30 (Immediate_Offset (iword (&128))) *)
  w 0xba040129;         (* arm_ADCS X9 X9 X4 *)
  w 0xba03014a;         (* arm_ADCS X10 X10 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xeb0400bf;         (* arm_CMP X5 X4 *)
  w 0xb2607fe4;         (* arm_MOV X4 (rvalue (word 18446744069414584320)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0xfa0400ff;         (* arm_SBCS XZR X7 X4 *)
  w 0xba1f011f;         (* arm_ADCS XZR X8 XZR *)
  w 0xba1f013f;         (* arm_ADCS XZR X9 XZR *)
  w 0xba1f015f;         (* arm_ADCS XZR X10 XZR *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0xda03014a;         (* arm_SBC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9481fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9120fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91307e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9141be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa94013c3;         (* arm_LDP X3 X4 X30 (Immediate_Offset (iword (&0))) *)
  w 0xf9401be5;         (* arm_LDR X5 SP (Immediate_Offset (word 48)) *)
  w 0xf9401fe6;         (* arm_LDR X6 SP (Immediate_Offset (word 56)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9412bc9;         (* arm_LDP X9 X10 X30 (Immediate_Offset (iword (&16))) *)
  w 0xa9422fc1;         (* arm_LDP X1 X11 X30 (Immediate_Offset (iword (&32))) *)
  w 0xf94023ec;         (* arm_LDR X12 SP (Immediate_Offset (word 64)) *)
  w 0xf94027ed;         (* arm_LDR X13 SP (Immediate_Offset (word 72)) *)
  w 0xf9402bee;         (* arm_LDR X14 SP (Immediate_Offset (word 80)) *)
  w 0xf9402fe2;         (* arm_LDR X2 SP (Immediate_Offset (word 88)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9090fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9511fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&272))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa90c0fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d07e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa95207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&288))) *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0xeb0000c6;         (* arm_SUBS X6 X6 X0 *)
  w 0xb2607fe7;         (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  w 0xfa0100e7;         (* arm_SBCS X7 X7 X1 *)
  w 0xa95307e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&304))) *)
  w 0x92800028;         (* arm_MOVN X8 (word 1) 0 *)
  w 0xfa000108;         (* arm_SBCS X8 X8 X0 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0101a9;         (* arm_SBCS X9 X13 X1 *)
  w 0xa95407e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&320))) *)
  w 0xfa0001aa;         (* arm_SBCS X10 X13 X0 *)
  w 0xda0101ab;         (* arm_SBC X11 X13 X1 *)
  w 0xd280012c;         (* arm_MOV X12 (rvalue (word 9)) *)
  w 0x9b067d80;         (* arm_MUL X0 X12 X6 *)
  w 0x9b077d81;         (* arm_MUL X1 X12 X7 *)
  w 0x9b087d82;         (* arm_MUL X2 X12 X8 *)
  w 0x9b097d83;         (* arm_MUL X3 X12 X9 *)
  w 0x9b0a7d84;         (* arm_MUL X4 X12 X10 *)
  w 0x9b0b7d85;         (* arm_MUL X5 X12 X11 *)
  w 0x9bc67d86;         (* arm_UMULH X6 X12 X6 *)
  w 0x9bc77d87;         (* arm_UMULH X7 X12 X7 *)
  w 0x9bc87d88;         (* arm_UMULH X8 X12 X8 *)
  w 0x9bc97d89;         (* arm_UMULH X9 X12 X9 *)
  w 0x9bca7d8a;         (* arm_UMULH X10 X12 X10 *)
  w 0x9bcb7d8c;         (* arm_UMULH X12 X12 X11 *)
  w 0xab060021;         (* arm_ADDS X1 X1 X6 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xd2800026;         (* arm_MOV X6 (rvalue (word 1)) *)
  w 0x9a060186;         (* arm_ADC X6 X12 X6 *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&176))) *)
  w 0xd280018e;         (* arm_MOV X14 (rvalue (word 12)) *)
  w 0x9b087dcf;         (* arm_MUL X15 X14 X8 *)
  w 0x9bc87dc8;         (* arm_UMULH X8 X14 X8 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0x9b097dcf;         (* arm_MUL X15 X14 X9 *)
  w 0x9bc97dc9;         (* arm_UMULH X9 X14 X9 *)
  w 0xba0f0021;         (* arm_ADCS X1 X1 X15 *)
  w 0x9b0a7dcf;         (* arm_MUL X15 X14 X10 *)
  w 0x9bca7dca;         (* arm_UMULH X10 X14 X10 *)
  w 0xba0f0042;         (* arm_ADCS X2 X2 X15 *)
  w 0x9b0b7dcf;         (* arm_MUL X15 X14 X11 *)
  w 0x9bcb7dcb;         (* arm_UMULH X11 X14 X11 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9b0c7dcf;         (* arm_MUL X15 X14 X12 *)
  w 0x9bcc7dcc;         (* arm_UMULH X12 X14 X12 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x9b0d7dcf;         (* arm_MUL X15 X14 X13 *)
  w 0x9bcd7dcd;         (* arm_UMULH X13 X14 X13 *)
  w 0xba0f00a5;         (* arm_ADCS X5 X5 X15 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xab080021;         (* arm_ADDS X1 X1 X8 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba0a0063;         (* arm_ADCS X3 X3 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0xba0c00a5;         (* arm_ADCS X5 X5 X12 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xd3607cc7;         (* arm_LSL X7 X6 32 *)
  w 0xeb0700c8;         (* arm_SUBS X8 X6 X7 *)
  w 0xda1f00e7;         (* arm_SBC X7 X7 XZR *)
  w 0xab080000;         (* arm_ADDS X0 X0 X8 *)
  w 0xba070021;         (* arm_ADCS X1 X1 X7 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0x8a0600e7;         (* arm_AND X7 X7 X6 *)
  w 0xab070000;         (* arm_ADDS X0 X0 X7 *)
  w 0xca0600e7;         (* arm_EOR X7 X7 X6 *)
  w 0xba070021;         (* arm_ADCS X1 X1 X7 *)
  w 0x92800027;         (* arm_MOVN X7 (word 1) 0 *)
  w 0x8a0600e7;         (* arm_AND X7 X7 X6 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba060063;         (* arm_ADCS X3 X3 X6 *)
  w 0xba060084;         (* arm_ADCS X4 X4 X6 *)
  w 0x9a0600a5;         (* arm_ADC X5 X5 X6 *)
  w 0xa91207e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9130fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&304))) *)
  w 0xa91417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&320))) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9451fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa90c0fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d07e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9430fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95023e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9512be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9061ba5;         (* arm_STP X5 X6 X29 (Immediate_Offset (iword (&96))) *)
  w 0xa90723a7;         (* arm_STP X7 X8 X29 (Immediate_Offset (iword (&112))) *)
  w 0xa9082ba9;         (* arm_STP X9 X10 X29 (Immediate_Offset (iword (&128))) *)
  w 0xa95213e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&288))) *)
  w 0xf94033e5;         (* arm_LDR X5 SP (Immediate_Offset (word 96)) *)
  w 0xf94037e6;         (* arm_LDR X6 SP (Immediate_Offset (word 104)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9532be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9542fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&320))) *)
  w 0xf9403bec;         (* arm_LDR X12 SP (Immediate_Offset (word 112)) *)
  w 0xf9403fed;         (* arm_LDR X13 SP (Immediate_Offset (word 120)) *)
  w 0xf94043ee;         (* arm_LDR X14 SP (Immediate_Offset (word 128)) *)
  w 0xf94047e2;         (* arm_LDR X2 SP (Immediate_Offset (word 136)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa90f0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91017e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9110be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9490be1;         (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0xd37ef420;         (* arm_LSL X0 X1 2 *)
  w 0xa95223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&288))) *)
  w 0xeb070000;         (* arm_SUBS X0 X0 X7 *)
  w 0x93c1f841;         (* arm_EXTR X1 X2 X1 62 *)
  w 0xfa080021;         (* arm_SBCS X1 X1 X8 *)
  w 0xa95323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0x93c2f862;         (* arm_EXTR X2 X3 X2 62 *)
  w 0xfa070042;         (* arm_SBCS X2 X2 X7 *)
  w 0x93c3f883;         (* arm_EXTR X3 X4 X3 62 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x93c4f8a4;         (* arm_EXTR X4 X5 X4 62 *)
  w 0xa95423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0xfa070084;         (* arm_SBCS X4 X4 X7 *)
  w 0x93c5f8c5;         (* arm_EXTR X5 X6 X5 62 *)
  w 0xfa0800a5;         (* arm_SBCS X5 X5 X8 *)
  w 0xd37efcc6;         (* arm_LSR X6 X6 62 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xd3607cc7;         (* arm_LSL X7 X6 32 *)
  w 0xeb0700c8;         (* arm_SUBS X8 X6 X7 *)
  w 0xda1f00e7;         (* arm_SBC X7 X7 XZR *)
  w 0xab080000;         (* arm_ADDS X0 X0 X8 *)
  w 0xba070021;         (* arm_ADCS X1 X1 X7 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0xb2407fe9;         (* arm_MOV X9 (rvalue (word 4294967295)) *)
  w 0x8a080129;         (* arm_AND X9 X9 X8 *)
  w 0xab090000;         (* arm_ADDS X0 X0 X9 *)
  w 0xca080129;         (* arm_EOR X9 X9 X8 *)
  w 0xba090021;         (* arm_ADCS X1 X1 X9 *)
  w 0x92800029;         (* arm_MOVN X9 (word 1) 0 *)
  w 0x8a080129;         (* arm_AND X9 X9 X8 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0xa90007a0;         (* arm_STP X0 X1 X29 (Immediate_Offset (iword (&0))) *)
  w 0xa9010fa2;         (* arm_STP X2 X3 X29 (Immediate_Offset (iword (&16))) *)
  w 0xa90217a4;         (* arm_STP X4 X5 X29 (Immediate_Offset (iword (&32))) *)
  w 0xa94c07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0xeb0000c6;         (* arm_SUBS X6 X6 X0 *)
  w 0xb2607fe7;         (* arm_MOV X7 (rvalue (word 18446744069414584320)) *)
  w 0xfa0100e7;         (* arm_SBCS X7 X7 X1 *)
  w 0xa94d07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&208))) *)
  w 0x92800028;         (* arm_MOVN X8 (word 1) 0 *)
  w 0xfa000108;         (* arm_SBCS X8 X8 X0 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0101a9;         (* arm_SBCS X9 X13 X1 *)
  w 0xa94e07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa0001aa;         (* arm_SBCS X10 X13 X0 *)
  w 0xda0101ab;         (* arm_SBC X11 X13 X1 *)
  w 0xd37df0c0;         (* arm_LSL X0 X6 3 *)
  w 0x93c6f4e1;         (* arm_EXTR X1 X7 X6 61 *)
  w 0x93c7f502;         (* arm_EXTR X2 X8 X7 61 *)
  w 0x93c8f523;         (* arm_EXTR X3 X9 X8 61 *)
  w 0x93c9f544;         (* arm_EXTR X4 X10 X9 61 *)
  w 0x93caf565;         (* arm_EXTR X5 X11 X10 61 *)
  w 0xd37dfd66;         (* arm_LSR X6 X11 61 *)
  w 0x910004c6;         (* arm_ADD X6 X6 (rvalue (word 1)) *)
  w 0xa94f27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9502fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95137ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&272))) *)
  w 0xd280006e;         (* arm_MOV X14 (rvalue (word 3)) *)
  w 0x9b087dcf;         (* arm_MUL X15 X14 X8 *)
  w 0x9bc87dc8;         (* arm_UMULH X8 X14 X8 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0x9b097dcf;         (* arm_MUL X15 X14 X9 *)
  w 0x9bc97dc9;         (* arm_UMULH X9 X14 X9 *)
  w 0xba0f0021;         (* arm_ADCS X1 X1 X15 *)
  w 0x9b0a7dcf;         (* arm_MUL X15 X14 X10 *)
  w 0x9bca7dca;         (* arm_UMULH X10 X14 X10 *)
  w 0xba0f0042;         (* arm_ADCS X2 X2 X15 *)
  w 0x9b0b7dcf;         (* arm_MUL X15 X14 X11 *)
  w 0x9bcb7dcb;         (* arm_UMULH X11 X14 X11 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9b0c7dcf;         (* arm_MUL X15 X14 X12 *)
  w 0x9bcc7dcc;         (* arm_UMULH X12 X14 X12 *)
  w 0xba0f0084;         (* arm_ADCS X4 X4 X15 *)
  w 0x9b0d7dcf;         (* arm_MUL X15 X14 X13 *)
  w 0x9bcd7dcd;         (* arm_UMULH X13 X14 X13 *)
  w 0xba0f00a5;         (* arm_ADCS X5 X5 X15 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xab080021;         (* arm_ADDS X1 X1 X8 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba0a0063;         (* arm_ADCS X3 X3 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0xba0c00a5;         (* arm_ADCS X5 X5 X12 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xd3607cc7;         (* arm_LSL X7 X6 32 *)
  w 0xeb0700c8;         (* arm_SUBS X8 X6 X7 *)
  w 0xda1f00e7;         (* arm_SBC X7 X7 XZR *)
  w 0xab080000;         (* arm_ADDS X0 X0 X8 *)
  w 0xba070021;         (* arm_ADCS X1 X1 X7 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0x8a0600e7;         (* arm_AND X7 X7 X6 *)
  w 0xab070000;         (* arm_ADDS X0 X0 X7 *)
  w 0xca0600e7;         (* arm_EOR X7 X7 X6 *)
  w 0xba070021;         (* arm_ADCS X1 X1 X7 *)
  w 0x92800027;         (* arm_MOVN X7 (word 1) 0 *)
  w 0x8a0600e7;         (* arm_AND X7 X7 X6 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba060063;         (* arm_ADCS X3 X3 X6 *)
  w 0xba060084;         (* arm_ADCS X4 X4 X6 *)
  w 0x9a0600a5;         (* arm_ADC X5 X5 X6 *)
  w 0xa90307a0;         (* arm_STP X0 X1 X29 (Immediate_Offset (iword (&48))) *)
  w 0xa9040fa2;         (* arm_STP X2 X3 X29 (Immediate_Offset (iword (&64))) *)
  w 0xa90517a4;         (* arm_STP X4 X5 X29 (Immediate_Offset (iword (&80))) *)
  w 0xa95553f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9565bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95763f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9586bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95973fb;         (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a7bfd;         (* arm_LDP X29 X30 SP (Immediate_Offset (iword (&416))) *)
  w 0x9106c3ff;         (* arm_ADD SP SP (rvalue (word 432)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd10603ff;         (* arm_SUB SP SP (rvalue (word 384)) *)
  w 0xa91253f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9135bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&304))) *)
  w 0xa91463f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9156bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&336))) *)
  w 0xa91673fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9177bfd;         (* arm_STP X29 X30 SP (Immediate_Offset (iword (&368))) *)
  w 0xaa0103fd;         (* arm_MOV X29 X1 *)
  w 0xaa0203fe;         (* arm_MOV X30 X2 *)
  w 0xa94613a3;         (* arm_LDP X3 X4 X29 (Immediate_Offset (iword (&96))) *)
  w 0xa9471ba5;         (* arm_LDP X5 X6 X29 (Immediate_Offset (iword (&112))) *)
  w 0xa9481fa1;         (* arm_LDP X1 X7 X29 (Immediate_Offset (iword (&128))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9000fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90107e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94613a3;         (* arm_LDP X3 X4 X29 (Immediate_Offset (iword (&96))) *)
  w 0xf9401bc5;         (* arm_LDR X5 X30 (Immediate_Offset (word 48)) *)
  w 0xf9401fc6;         (* arm_LDR X6 X30 (Immediate_Offset (word 56)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9472ba9;         (* arm_LDP X9 X10 X29 (Immediate_Offset (iword (&112))) *)
  w 0xa9482fa1;         (* arm_LDP X1 X11 X29 (Immediate_Offset (iword (&128))) *)
  w 0xf94023cc;         (* arm_LDR X12 X30 (Immediate_Offset (word 64)) *)
  w 0xf94027cd;         (* arm_LDR X13 X30 (Immediate_Offset (word 72)) *)
  w 0xf9402bce;         (* arm_LDR X14 X30 (Immediate_Offset (word 80)) *)
  w 0xf9402fc2;         (* arm_LDR X2 X30 (Immediate_Offset (word 88)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9030fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9050be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xf94003c5;         (* arm_LDR X5 X30 (Immediate_Offset (word 0)) *)
  w 0xf94007c6;         (* arm_LDR X6 X30 (Immediate_Offset (word 8)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9412be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9422fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9400bcc;         (* arm_LDR X12 X30 (Immediate_Offset (word 16)) *)
  w 0xf9400fcd;         (* arm_LDR X13 X30 (Immediate_Offset (word 24)) *)
  w 0xf94013ce;         (* arm_LDR X14 X30 (Immediate_Offset (word 32)) *)
  w 0xf94017c2;         (* arm_LDR X2 X30 (Immediate_Offset (word 40)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9060fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90717e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9080be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xf9401be5;         (* arm_LDR X5 SP (Immediate_Offset (word 48)) *)
  w 0xf9401fe6;         (* arm_LDR X6 SP (Immediate_Offset (word 56)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9412be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9422fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0xf94023ec;         (* arm_LDR X12 SP (Immediate_Offset (word 64)) *)
  w 0xf94027ed;         (* arm_LDR X13 SP (Immediate_Offset (word 72)) *)
  w 0xf9402bee;         (* arm_LDR X14 SP (Immediate_Offset (word 80)) *)
  w 0xf9402fe2;         (* arm_LDR X2 SP (Immediate_Offset (word 88)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9030fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9050be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9400fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9410fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9420fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91023e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9431be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9430fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&48))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9440fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&64))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9450fa4;         (* arm_LDP X4 X3 X29 (Immediate_Offset (iword (&80))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9031be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9052be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9511fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&272))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9090fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a07e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9451fe1;         (* arm_LDP X1 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xd2800029;         (* arm_MOV X9 (rvalue (word 1)) *)
  w 0x9b047c6a;         (* arm_MUL X10 X3 X4 *)
  w 0x9b037c6b;         (* arm_MUL X11 X3 X3 *)
  w 0x9bc47c6c;         (* arm_UMULH X12 X3 X4 *)
  w 0x9bc37c6d;         (* arm_UMULH X13 X3 X3 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc57c6f;         (* arm_UMULH X15 X3 X5 *)
  w 0xd3607d70;         (* arm_LSL X16 X11 32 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9b067c6e;         (* arm_MUL X14 X3 X6 *)
  w 0xba0f01ce;         (* arm_ADCS X14 X14 X15 *)
  w 0x9b017c6f;         (* arm_MUL X15 X3 X1 *)
  w 0x9bc67c71;         (* arm_UMULH X17 X3 X6 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9b077c71;         (* arm_MUL X17 X3 X7 *)
  w 0x9bc17c73;         (* arm_UMULH X19 X3 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b057c93;         (* arm_MUL X19 X4 X5 *)
  w 0xab1301ce;         (* arm_ADDS X14 X14 X19 *)
  w 0x9b067c93;         (* arm_MUL X19 X4 X6 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0x9b017c93;         (* arm_MUL X19 X4 X1 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9b077c93;         (* arm_MUL X19 X4 X7 *)
  w 0xba130063;         (* arm_ADCS X3 X3 X19 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1401ef;         (* arm_ADDS X15 X15 X20 *)
  w 0x9bc67c94;         (* arm_UMULH X20 X4 X6 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0x9bc17c94;         (* arm_UMULH X20 X4 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9bc77c94;         (* arm_UMULH X20 X4 X7 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x9b067cb4;         (* arm_MUL X20 X5 X6 *)
  w 0xab140231;         (* arm_ADDS X17 X17 X20 *)
  w 0x9b017cb4;         (* arm_MUL X20 X5 X1 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0x9b077cb4;         (* arm_MUL X20 X5 X7 *)
  w 0xba140273;         (* arm_ADCS X19 X19 X20 *)
  w 0x9a1f03f4;         (* arm_ADC X20 XZR XZR *)
  w 0x9bc67cb5;         (* arm_UMULH X21 X5 X6 *)
  w 0xab150063;         (* arm_ADDS X3 X3 X21 *)
  w 0x9bc17cb5;         (* arm_UMULH X21 X5 X1 *)
  w 0xba150273;         (* arm_ADCS X19 X19 X21 *)
  w 0x9bc77cb5;         (* arm_UMULH X21 X5 X7 *)
  w 0x9a150294;         (* arm_ADC X20 X20 X21 *)
  w 0x9b017cd5;         (* arm_MUL X21 X6 X1 *)
  w 0xab150273;         (* arm_ADDS X19 X19 X21 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0xba150294;         (* arm_ADCS X20 X20 X21 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0x9bc17cd6;         (* arm_UMULH X22 X6 X1 *)
  w 0xab160294;         (* arm_ADDS X20 X20 X22 *)
  w 0x9bc77cd6;         (* arm_UMULH X22 X6 X7 *)
  w 0x9a1602b5;         (* arm_ADC X21 X21 X22 *)
  w 0x9b077c36;         (* arm_MUL X22 X1 X7 *)
  w 0xab1602b5;         (* arm_ADDS X21 X21 X22 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab0a014a;         (* arm_ADDS X10 X10 X10 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0xba0f01ef;         (* arm_ADCS X15 X15 X15 *)
  w 0xba110231;         (* arm_ADCS X17 X17 X17 *)
  w 0xba030063;         (* arm_ADCS X3 X3 X3 *)
  w 0xba130273;         (* arm_ADCS X19 X19 X19 *)
  w 0xba140294;         (* arm_ADCS X20 X20 X20 *)
  w 0xba1502b5;         (* arm_ADCS X21 X21 X21 *)
  w 0x9bc77c37;         (* arm_UMULH X23 X1 X7 *)
  w 0x8b1702d6;         (* arm_ADD X22 X22 X23 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b047c98;         (* arm_MUL X24 X4 X4 *)
  w 0xab10016b;         (* arm_ADDS X11 X11 X16 *)
  w 0xd360fd79;         (* arm_LSR X25 X11 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc47c84;         (* arm_UMULH X4 X4 X4 *)
  w 0xab0d014a;         (* arm_ADDS X10 X10 X13 *)
  w 0xba18018c;         (* arm_ADCS X12 X12 X24 *)
  w 0xba0401c4;         (* arm_ADCS X4 X14 X4 *)
  w 0x9b057cad;         (* arm_MUL X13 X5 X5 *)
  w 0xba0d01ed;         (* arm_ADCS X13 X15 X13 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xba050225;         (* arm_ADCS X5 X17 X5 *)
  w 0x9b067cce;         (* arm_MUL X14 X6 X6 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0x9bc67cc6;         (* arm_UMULH X6 X6 X6 *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0x9b017c2e;         (* arm_MUL X14 X1 X1 *)
  w 0xba0e028e;         (* arm_ADCS X14 X20 X14 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0xba0102a1;         (* arm_ADCS X1 X21 X1 *)
  w 0x9b077cef;         (* arm_MUL X15 X7 X7 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0x9a0702e7;         (* arm_ADC X7 X23 X7 *)
  w 0xcb100151;         (* arm_SUB X17 X10 X16 *)
  w 0x8b1a0231;         (* arm_ADD X17 X17 X26 *)
  w 0xeb1a0210;         (* arm_SUBS X16 X16 X26 *)
  w 0xda1f0333;         (* arm_SBC X19 X25 XZR *)
  w 0xd3607e34;         (* arm_LSL X20 X17 32 *)
  w 0xab0b0273;         (* arm_ADDS X19 X19 X11 *)
  w 0x9a1f03f5;         (* arm_ADC X21 XZR XZR *)
  w 0xeb10015f;         (* arm_CMP X10 X16 *)
  w 0xfa13018a;         (* arm_SBCS X10 X12 X19 *)
  w 0xfa150084;         (* arm_SBCS X4 X4 X21 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab140230;         (* arm_ADDS X16 X17 X20 *)
  w 0xd360fe11;         (* arm_LSR X17 X16 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140155;         (* arm_SUB X21 X10 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab100231;         (* arm_ADDS X17 X17 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13015f;         (* arm_CMP X10 X19 *)
  w 0xfa110084;         (* arm_SBCS X4 X4 X17 *)
  w 0xfa0c01aa;         (* arm_SBCS X10 X13 X12 *)
  w 0x9a9f27ec;         (* arm_CSET X12 Condition_CC *)
  w 0xab1402ad;         (* arm_ADDS X13 X21 X20 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0d0231;         (* arm_ADDS X17 X17 X13 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110144;         (* arm_SBCS X4 X10 X17 *)
  w 0xfa0c00a5;         (* arm_SBCS X5 X5 X12 *)
  w 0x9a9f27ea;         (* arm_CSET X10 Condition_CC *)
  w 0xab1402ac;         (* arm_ADDS X12 X21 X20 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0c0231;         (* arm_ADDS X17 X17 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa1100a4;         (* arm_SBCS X4 X5 X17 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402aa;         (* arm_ADDS X10 X21 X20 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140095;         (* arm_SUB X21 X4 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xd3607eb4;         (* arm_LSL X20 X21 32 *)
  w 0xab0a0231;         (* arm_ADDS X17 X17 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13009f;         (* arm_CMP X4 X19 *)
  w 0xfa110063;         (* arm_SBCS X3 X3 X17 *)
  w 0xfa0500c4;         (* arm_SBCS X4 X6 X5 *)
  w 0x9a9f27e5;         (* arm_CSET X5 Condition_CC *)
  w 0xab1402a6;         (* arm_ADDS X6 X21 X20 *)
  w 0xd360fcd1;         (* arm_LSR X17 X6 32 *)
  w 0x9a913633;         (* arm_CINC X19 X17 Condition_CS *)
  w 0xcb140075;         (* arm_SUB X21 X3 X20 *)
  w 0x8b1302b5;         (* arm_ADD X21 X21 X19 *)
  w 0xeb130293;         (* arm_SUBS X19 X20 X19 *)
  w 0xda1f0231;         (* arm_SBC X17 X17 XZR *)
  w 0xab060231;         (* arm_ADDS X17 X17 X6 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb13007f;         (* arm_CMP X3 X19 *)
  w 0xfa110083;         (* arm_SBCS X3 X4 X17 *)
  w 0xfa0501c4;         (* arm_SBCS X4 X14 X5 *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f01e5;         (* arm_SBCS X5 X15 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f03ee;         (* arm_NGC X14 XZR *)
  w 0xab0b02ab;         (* arm_ADDS X11 X21 X11 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0xba0d0084;         (* arm_ADCS X4 X4 X13 *)
  w 0xba0c0021;         (* arm_ADCS X1 X1 X12 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0xeb08016a;         (* arm_SUBS X10 X11 X8 *)
  w 0xba080068;         (* arm_ADCS X8 X3 X8 *)
  w 0xba090089;         (* arm_ADCS X9 X4 X9 *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f00ad;         (* arm_ADCS X13 X5 XZR *)
  w 0xba1f00ce;         (* arm_ADCS X14 X6 XZR *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8a3167;         (* arm_CSEL X7 X11 X10 Condition_CC *)
  w 0x9a883063;         (* arm_CSEL X3 X3 X8 Condition_CC *)
  w 0x9a893084;         (* arm_CSEL X4 X4 X9 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0xa9000fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90107e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xf94003a5;         (* arm_LDR X5 X29 (Immediate_Offset (word 0)) *)
  w 0xf94007a6;         (* arm_LDR X6 X29 (Immediate_Offset (word 8)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xf9400bac;         (* arm_LDR X12 X29 (Immediate_Offset (word 16)) *)
  w 0xf9400fad;         (* arm_LDR X13 X29 (Immediate_Offset (word 24)) *)
  w 0xf94013ae;         (* arm_LDR X14 X29 (Immediate_Offset (word 32)) *)
  w 0xf94017a2;         (* arm_LDR X2 X29 (Immediate_Offset (word 40)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa90c0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xf94033e5;         (* arm_LDR X5 SP (Immediate_Offset (word 96)) *)
  w 0xf94037e6;         (* arm_LDR X6 SP (Immediate_Offset (word 104)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xf9403bec;         (* arm_LDR X12 SP (Immediate_Offset (word 112)) *)
  w 0xf9403fed;         (* arm_LDR X13 SP (Immediate_Offset (word 120)) *)
  w 0xf94043ee;         (* arm_LDR X14 SP (Immediate_Offset (word 128)) *)
  w 0xf94047e2;         (* arm_LDR X2 SP (Immediate_Offset (word 136)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9060fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90717e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9080be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9091be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xf94033a5;         (* arm_LDR X5 X29 (Immediate_Offset (word 96)) *)
  w 0xf94037a6;         (* arm_LDR X6 X29 (Immediate_Offset (word 104)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9502be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9512fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0xf9403bac;         (* arm_LDR X12 X29 (Immediate_Offset (word 112)) *)
  w 0xf9403fad;         (* arm_LDR X13 X29 (Immediate_Offset (word 120)) *)
  w 0xf94043ae;         (* arm_LDR X14 X29 (Immediate_Offset (word 128)) *)
  w 0xf94047a2;         (* arm_LDR X2 X29 (Immediate_Offset (word 136)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa90f0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xa91017e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9110be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xf9401ba5;         (* arm_LDR X5 X29 (Immediate_Offset (word 48)) *)
  w 0xf9401fa6;         (* arm_LDR X6 X29 (Immediate_Offset (word 56)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b2fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xf94023ac;         (* arm_LDR X12 X29 (Immediate_Offset (word 64)) *)
  w 0xf94027ad;         (* arm_LDR X13 X29 (Immediate_Offset (word 72)) *)
  w 0xf9402bae;         (* arm_LDR X14 X29 (Immediate_Offset (word 80)) *)
  w 0xf9402fa2;         (* arm_LDR X2 X29 (Immediate_Offset (word 88)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9090fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xf94063e5;         (* arm_LDR X5 SP (Immediate_Offset (word 192)) *)
  w 0xf94067e6;         (* arm_LDR X6 SP (Immediate_Offset (word 200)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9442be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9452fe1;         (* arm_LDP X1 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xf9406bec;         (* arm_LDR X12 SP (Immediate_Offset (word 208)) *)
  w 0xf9406fed;         (* arm_LDR X13 SP (Immediate_Offset (word 216)) *)
  w 0xf94073ee;         (* arm_LDR X14 SP (Immediate_Offset (word 224)) *)
  w 0xf94077e2;         (* arm_LDR X2 SP (Immediate_Offset (word 232)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa90c0fe6;         (* arm_STP X6 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94a0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94b0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xca030084;         (* arm_EOR X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x92800024;         (* arm_MOVN X4 (word 1) 0 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94607b8;         (* arm_LDP X24 X1 X29 (Immediate_Offset (iword (&96))) *)
  w 0xa9470fa2;         (* arm_LDP X2 X3 X29 (Immediate_Offset (iword (&112))) *)
  w 0xa94817a4;         (* arm_LDP X4 X5 X29 (Immediate_Offset (iword (&128))) *)
  w 0xaa010306;         (* arm_ORR X6 X24 X1 *)
  w 0xaa030047;         (* arm_ORR X7 X2 X3 *)
  w 0xaa050088;         (* arm_ORR X8 X4 X5 *)
  w 0xaa0700c6;         (* arm_ORR X6 X6 X7 *)
  w 0xaa0800c6;         (* arm_ORR X6 X6 X8 *)
  w 0xeb1f00df;         (* arm_CMP X6 XZR *)
  w 0xa94007f8;         (* arm_LDP X24 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94053d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&0))) *)
  w 0x9a931318;         (* arm_CSEL X24 X24 X19 Condition_NE *)
  w 0x9a941021;         (* arm_CSEL X1 X1 X20 Condition_NE *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94153d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&16))) *)
  w 0x9a931042;         (* arm_CSEL X2 X2 X19 Condition_NE *)
  w 0x9a941063;         (* arm_CSEL X3 X3 X20 Condition_NE *)
  w 0xa94217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94253d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&32))) *)
  w 0x9a931084;         (* arm_CSEL X4 X4 X19 Condition_NE *)
  w 0x9a9410a5;         (* arm_CSEL X5 X5 X20 Condition_NE *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94353d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&48))) *)
  w 0x9a9310c6;         (* arm_CSEL X6 X6 X19 Condition_NE *)
  w 0x9a9410e7;         (* arm_CSEL X7 X7 X20 Condition_NE *)
  w 0xa94d27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94453d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&64))) *)
  w 0x9a931108;         (* arm_CSEL X8 X8 X19 Condition_NE *)
  w 0x9a941129;         (* arm_CSEL X9 X9 X20 Condition_NE *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94553d3;         (* arm_LDP X19 X20 X30 (Immediate_Offset (iword (&80))) *)
  w 0x9a93114a;         (* arm_CSEL X10 X10 X19 Condition_NE *)
  w 0x9a94116b;         (* arm_CSEL X11 X11 X20 Condition_NE *)
  w 0xa94f37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
  w 0xb26083f3;         (* arm_MOV X19 (rvalue (word 18446744069414584321)) *)
  w 0xb2407ff4;         (* arm_MOV X20 (rvalue (word 4294967295)) *)
  w 0x9a93118c;         (* arm_CSEL X12 X12 X19 Condition_NE *)
  w 0x9a9411ad;         (* arm_CSEL X13 X13 X20 Condition_NE *)
  w 0xa9503fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&256))) *)
  w 0xd2800033;         (* arm_MOV X19 (rvalue (word 1)) *)
  w 0x9a9311ce;         (* arm_CSEL X14 X14 X19 Condition_NE *)
  w 0x9a9f11ef;         (* arm_CSEL X15 X15 XZR Condition_NE *)
  w 0xa95147f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&272))) *)
  w 0x9a9f1210;         (* arm_CSEL X16 X16 XZR Condition_NE *)
  w 0x9a9f1231;         (* arm_CSEL X17 X17 XZR Condition_NE *)
  w 0xa9000418;         (* arm_STP X24 X1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9010c02;         (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9021404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9031c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9042408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9052c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa906340c;         (* arm_STP X12 X13 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9073c0e;         (* arm_STP X14 X15 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9084410;         (* arm_STP X16 X17 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa95253f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9535bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&304))) *)
  w 0xa95463f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9556bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95673fb;         (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9577bfd;         (* arm_LDP X29 X30 SP (Immediate_Offset (iword (&368))) *)
  w 0x910603ff;         (* arm_ADD SP SP (rvalue (word 384)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10403ff;         (* arm_SUB SP SP (rvalue (word 256)) *)
  w 0xaa0003f4;         (* arm_MOV X20 X0 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x9280002c;         (* arm_MOVN X12 (word 1) 0 *)
  w 0x9280000f;         (* arm_MOVN X15 (word 0) 0 *)
  w 0xa9002fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9013fec;         (* arm_STP X12 X15 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9023fef;         (* arm_STP X15 X15 SP (Immediate_Offset (iword (&32))) *)
  w 0xf9001bff;         (* arm_STR XZR SP (Immediate_Offset (word 48)) *)
  w 0xa9400c22;         (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  w 0xeb0a004a;         (* arm_SUBS X10 X2 X10 *)
  w 0xfa0b006b;         (* arm_SBCS X11 X3 X11 *)
  w 0xa9411424;         (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xfa0c008c;         (* arm_SBCS X12 X4 X12 *)
  w 0xfa0f00ad;         (* arm_SBCS X13 X5 X15 *)
  w 0xa9421c26;         (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  w 0xfa0f00ce;         (* arm_SBCS X14 X6 X15 *)
  w 0xfa0f00ef;         (* arm_SBCS X15 X7 X15 *)
  w 0x9a8a3042;         (* arm_CSEL X2 X2 X10 Condition_CC *)
  w 0x9a8b3063;         (* arm_CSEL X3 X3 X11 Condition_CC *)
  w 0x9a8c3084;         (* arm_CSEL X4 X4 X12 Condition_CC *)
  w 0x9a8d30a5;         (* arm_CSEL X5 X5 X13 Condition_CC *)
  w 0x9a8e30c6;         (* arm_CSEL X6 X6 X14 Condition_CC *)
  w 0x9a8f30e7;         (* arm_CSEL X7 X7 X15 Condition_CC *)
  w 0xa9040fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90517e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9061fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&96))) *)
  w 0xf9003bff;         (* arm_STR XZR SP (Immediate_Offset (word 112)) *)
  w 0xa9087fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&128))) *)
  w 0xa9097fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&160))) *)
  w 0xb2544fec;         (* arm_MOV X12 (rvalue (word 18446726481523507200)) *)
  w 0xb275018a;         (* arm_ORR X10 X12 (rvalue (word 2048)) *)
  w 0xa90c2bff;         (* arm_STP XZR X10 SP (Immediate_Offset (iword (&192))) *)
  w 0xd280ffeb;         (* arm_MOV X11 (rvalue (word 2047)) *)
  w 0xb254016b;         (* arm_ORR X11 X11 (rvalue (word 17592186044416)) *)
  w 0xa90d33eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&208))) *)
  w 0xd281000c;         (* arm_MOV X12 (rvalue (word 2048)) *)
  w 0xa90e33eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&224))) *)
  w 0xd28001f5;         (* arm_MOV X21 (rvalue (word 15)) *)
  w 0xd2800036;         (* arm_MOV X22 (rvalue (word 1)) *)
  w 0x140001b9;         (* arm_B (word 1764) *)
  w 0xeb1f015f;         (* arm_CMP X10 XZR *)
  w 0xda9f53ee;         (* arm_CSETM X14 Condition_MI *)
  w 0xda8a554a;         (* arm_CNEG X10 X10 Condition_MI *)
  w 0xeb1f017f;         (* arm_CMP X11 XZR *)
  w 0xda9f53ef;         (* arm_CSETM X15 Condition_MI *)
  w 0xda8b556b;         (* arm_CNEG X11 X11 Condition_MI *)
  w 0xeb1f019f;         (* arm_CMP X12 XZR *)
  w 0xda9f53f0;         (* arm_CSETM X16 Condition_MI *)
  w 0xda8c558c;         (* arm_CNEG X12 X12 Condition_MI *)
  w 0xeb1f01bf;         (* arm_CMP X13 XZR *)
  w 0xda9f53f1;         (* arm_CSETM X17 Condition_MI *)
  w 0xda8d55ad;         (* arm_CNEG X13 X13 Condition_MI *)
  w 0x8a0e0140;         (* arm_AND X0 X10 X14 *)
  w 0x8a0f0161;         (* arm_AND X1 X11 X15 *)
  w 0x8b010009;         (* arm_ADD X9 X0 X1 *)
  w 0x8a100180;         (* arm_AND X0 X12 X16 *)
  w 0x8a1101a1;         (* arm_AND X1 X13 X17 *)
  w 0x8b010013;         (* arm_ADD X19 X0 X1 *)
  w 0xf94003e7;         (* arm_LDR X7 SP (Immediate_Offset (word 0)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000124;         (* arm_ADDS X4 X9 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94023e8;         (* arm_LDR X8 SP (Immediate_Offset (word 64)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000265;         (* arm_ADDS X5 X19 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf94007e7;         (* arm_LDR X7 SP (Immediate_Offset (word 8)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf94027e8;         (* arm_LDR X8 SP (Immediate_Offset (word 72)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0x93c4ec44;         (* arm_EXTR X4 X2 X4 59 *)
  w 0xf90003e4;         (* arm_STR X4 SP (Immediate_Offset (word 0)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0x93c5ec65;         (* arm_EXTR X5 X3 X5 59 *)
  w 0xf90023e5;         (* arm_STR X5 SP (Immediate_Offset (word 64)) *)
  w 0xf9400be7;         (* arm_LDR X7 SP (Immediate_Offset (word 16)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf9402be8;         (* arm_LDR X8 SP (Immediate_Offset (word 80)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0x93c2ecc2;         (* arm_EXTR X2 X6 X2 59 *)
  w 0xf90007e2;         (* arm_STR X2 SP (Immediate_Offset (word 8)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0x93c3ec83;         (* arm_EXTR X3 X4 X3 59 *)
  w 0xf90027e3;         (* arm_STR X3 SP (Immediate_Offset (word 72)) *)
  w 0xf9400fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 24)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xf9402fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 88)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0x93c6eca6;         (* arm_EXTR X6 X5 X6 59 *)
  w 0xf9000be6;         (* arm_STR X6 SP (Immediate_Offset (word 16)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0x93c4ec44;         (* arm_EXTR X4 X2 X4 59 *)
  w 0xf9002be4;         (* arm_STR X4 SP (Immediate_Offset (word 80)) *)
  w 0xf94013e7;         (* arm_LDR X7 SP (Immediate_Offset (word 32)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xf94033e8;         (* arm_LDR X8 SP (Immediate_Offset (word 96)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0x93c5ec65;         (* arm_EXTR X5 X3 X5 59 *)
  w 0xf9000fe5;         (* arm_STR X5 SP (Immediate_Offset (word 24)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0x93c2ecc2;         (* arm_EXTR X2 X6 X2 59 *)
  w 0xf9002fe2;         (* arm_STR X2 SP (Immediate_Offset (word 88)) *)
  w 0xf94017e7;         (* arm_LDR X7 SP (Immediate_Offset (word 40)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0xf9401bf7;         (* arm_LDR X23 SP (Immediate_Offset (word 48)) *)
  w 0xca0e02e2;         (* arm_EOR X2 X23 X14 *)
  w 0x8a0a0042;         (* arm_AND X2 X2 X10 *)
  w 0xcb0203e2;         (* arm_NEG X2 X2 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf94037e8;         (* arm_LDR X8 SP (Immediate_Offset (word 104)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0xf9403bf8;         (* arm_LDR X24 SP (Immediate_Offset (word 112)) *)
  w 0xca0f0300;         (* arm_EOR X0 X24 X15 *)
  w 0x8a0b0000;         (* arm_AND X0 X0 X11 *)
  w 0xcb000042;         (* arm_SUB X2 X2 X0 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0x93c3ec83;         (* arm_EXTR X3 X4 X3 59 *)
  w 0xf90013e3;         (* arm_STR X3 SP (Immediate_Offset (word 32)) *)
  w 0x93c4ec44;         (* arm_EXTR X4 X2 X4 59 *)
  w 0xf90017e4;         (* arm_STR X4 SP (Immediate_Offset (word 40)) *)
  w 0x937bfc42;         (* arm_ASR X2 X2 59 *)
  w 0xf9001be2;         (* arm_STR X2 SP (Immediate_Offset (word 48)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0xca1002e4;         (* arm_EOR X4 X23 X16 *)
  w 0x8a0c0084;         (* arm_AND X4 X4 X12 *)
  w 0xcb0403e4;         (* arm_NEG X4 X4 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0xca110300;         (* arm_EOR X0 X24 X17 *)
  w 0x8a0d0000;         (* arm_AND X0 X0 X13 *)
  w 0xcb000084;         (* arm_SUB X4 X4 X0 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0x93c6eca6;         (* arm_EXTR X6 X5 X6 59 *)
  w 0xf90033e6;         (* arm_STR X6 SP (Immediate_Offset (word 96)) *)
  w 0x93c5ec85;         (* arm_EXTR X5 X4 X5 59 *)
  w 0xf90037e5;         (* arm_STR X5 SP (Immediate_Offset (word 104)) *)
  w 0x937bfc84;         (* arm_ASR X4 X4 59 *)
  w 0xf9003be4;         (* arm_STR X4 SP (Immediate_Offset (word 112)) *)
  w 0xf94043e7;         (* arm_LDR X7 SP (Immediate_Offset (word 128)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000124;         (* arm_ADDS X4 X9 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94063e8;         (* arm_LDR X8 SP (Immediate_Offset (word 192)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf90043e4;         (* arm_STR X4 SP (Immediate_Offset (word 128)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000265;         (* arm_ADDS X5 X19 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf90063e5;         (* arm_STR X5 SP (Immediate_Offset (word 192)) *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf94047e7;         (* arm_LDR X7 SP (Immediate_Offset (word 136)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf94067e8;         (* arm_LDR X8 SP (Immediate_Offset (word 200)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf90047e2;         (* arm_STR X2 SP (Immediate_Offset (word 136)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xf90067e3;         (* arm_STR X3 SP (Immediate_Offset (word 200)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xf9404be7;         (* arm_LDR X7 SP (Immediate_Offset (word 144)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf9406be8;         (* arm_LDR X8 SP (Immediate_Offset (word 208)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xf9004be6;         (* arm_STR X6 SP (Immediate_Offset (word 144)) *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf9006be4;         (* arm_STR X4 SP (Immediate_Offset (word 208)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf9404fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 152)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xf9406fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 216)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf9004fe5;         (* arm_STR X5 SP (Immediate_Offset (word 152)) *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf9006fe2;         (* arm_STR X2 SP (Immediate_Offset (word 216)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf94053e7;         (* arm_LDR X7 SP (Immediate_Offset (word 160)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xf94073e8;         (* arm_LDR X8 SP (Immediate_Offset (word 224)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xf90053e3;         (* arm_STR X3 SP (Immediate_Offset (word 160)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xf90073e6;         (* arm_STR X6 SP (Immediate_Offset (word 224)) *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xf94057e7;         (* arm_LDR X7 SP (Immediate_Offset (word 168)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x8a0a01c2;         (* arm_AND X2 X14 X10 *)
  w 0xcb0203e2;         (* arm_NEG X2 X2 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf94077e8;         (* arm_LDR X8 SP (Immediate_Offset (word 232)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x8a0b01e0;         (* arm_AND X0 X15 X11 *)
  w 0xcb000042;         (* arm_SUB X2 X2 X0 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf90057e4;         (* arm_STR X4 SP (Immediate_Offset (word 168)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf9005be2;         (* arm_STR X2 SP (Immediate_Offset (word 176)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x8a0c0204;         (* arm_AND X4 X16 X12 *)
  w 0xcb0403e4;         (* arm_NEG X4 X4 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x8a0d0220;         (* arm_AND X0 X17 X13 *)
  w 0xcb000084;         (* arm_SUB X4 X4 X0 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf90077e5;         (* arm_STR X5 SP (Immediate_Offset (word 232)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xf9007be4;         (* arm_STR X4 SP (Immediate_Offset (word 240)) *)
  w 0xa94807e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9490fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&160))) *)
  w 0xf9405be6;         (* arm_LDR X6 SP (Immediate_Offset (word 176)) *)
  w 0xd2fc0007;         (* arm_MOVZ X7 (word 57344) 48 *)
  w 0xab070000;         (* arm_ADDS X0 X0 X7 *)
  w 0xb24073e8;         (* arm_MOV X8 (rvalue (word 536870911)) *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xb2638be9;         (* arm_MOV X9 (rvalue (word 18446744073172680704)) *)
  w 0x9242f929;         (* arm_AND X9 X9 (rvalue (word 16140901064495857663)) *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa1f0084;         (* arm_SBCS X4 X4 XZR *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0x92fc0007;         (* arm_MOVN X7 (word 57344) 48 *)
  w 0x9a0700c6;         (* arm_ADC X6 X6 X7 *)
  w 0x8b008000;         (* arm_ADD X0 X0 (Shiftedreg X0 LSL 32) *)
  w 0xb26083e7;         (* arm_MOV X7 (rvalue (word 18446744069414584321)) *)
  w 0x9bc07ce7;         (* arm_UMULH X7 X7 X0 *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0x9b007d09;         (* arm_MUL X9 X8 X0 *)
  w 0x9bc07d08;         (* arm_UMULH X8 X8 X0 *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0xba000108;         (* arm_ADCS X8 X8 X0 *)
  w 0x9a9f37e9;         (* arm_CSET X9 Condition_CS *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a9f37e0;         (* arm_CSET X0 Condition_CS *)
  w 0xeb070021;         (* arm_SUBS X1 X1 X7 *)
  w 0xfa080042;         (* arm_SBCS X2 X2 X8 *)
  w 0xfa090063;         (* arm_SBCS X3 X3 X9 *)
  w 0xfa1f0084;         (* arm_SBCS X4 X4 XZR *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f0000;         (* arm_SBCS X0 X0 XZR *)
  w 0xcb0003e0;         (* arm_NEG X0 X0 *)
  w 0x92407c07;         (* arm_AND X7 X0 (rvalue (word 4294967295)) *)
  w 0x92607c08;         (* arm_AND X8 X0 (rvalue (word 18446744069414584320)) *)
  w 0x927ff809;         (* arm_AND X9 X0 (rvalue (word 18446744073709551614)) *)
  w 0xeb070021;         (* arm_SUBS X1 X1 X7 *)
  w 0xfa080042;         (* arm_SBCS X2 X2 X8 *)
  w 0xfa090063;         (* arm_SBCS X3 X3 X9 *)
  w 0xfa000084;         (* arm_SBCS X4 X4 X0 *)
  w 0xfa0000a5;         (* arm_SBCS X5 X5 X0 *)
  w 0xda0000c6;         (* arm_SBC X6 X6 X0 *)
  w 0xa9080be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90913e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94c07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xf9407be6;         (* arm_LDR X6 SP (Immediate_Offset (word 240)) *)
  w 0xd2fc0007;         (* arm_MOVZ X7 (word 57344) 48 *)
  w 0xab070000;         (* arm_ADDS X0 X0 X7 *)
  w 0xb24073e8;         (* arm_MOV X8 (rvalue (word 536870911)) *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xb2638be9;         (* arm_MOV X9 (rvalue (word 18446744073172680704)) *)
  w 0x9242f929;         (* arm_AND X9 X9 (rvalue (word 16140901064495857663)) *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa1f0084;         (* arm_SBCS X4 X4 XZR *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0x92fc0007;         (* arm_MOVN X7 (word 57344) 48 *)
  w 0x9a0700c6;         (* arm_ADC X6 X6 X7 *)
  w 0x8b008000;         (* arm_ADD X0 X0 (Shiftedreg X0 LSL 32) *)
  w 0xb26083e7;         (* arm_MOV X7 (rvalue (word 18446744069414584321)) *)
  w 0x9bc07ce7;         (* arm_UMULH X7 X7 X0 *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0x9b007d09;         (* arm_MUL X9 X8 X0 *)
  w 0x9bc07d08;         (* arm_UMULH X8 X8 X0 *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0xba000108;         (* arm_ADCS X8 X8 X0 *)
  w 0x9a9f37e9;         (* arm_CSET X9 Condition_CS *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a9f37e0;         (* arm_CSET X0 Condition_CS *)
  w 0xeb070021;         (* arm_SUBS X1 X1 X7 *)
  w 0xfa080042;         (* arm_SBCS X2 X2 X8 *)
  w 0xfa090063;         (* arm_SBCS X3 X3 X9 *)
  w 0xfa1f0084;         (* arm_SBCS X4 X4 XZR *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f0000;         (* arm_SBCS X0 X0 XZR *)
  w 0xcb0003e0;         (* arm_NEG X0 X0 *)
  w 0x92407c07;         (* arm_AND X7 X0 (rvalue (word 4294967295)) *)
  w 0x92607c08;         (* arm_AND X8 X0 (rvalue (word 18446744069414584320)) *)
  w 0x927ff809;         (* arm_AND X9 X0 (rvalue (word 18446744073709551614)) *)
  w 0xeb070021;         (* arm_SUBS X1 X1 X7 *)
  w 0xfa080042;         (* arm_SBCS X2 X2 X8 *)
  w 0xfa090063;         (* arm_SBCS X3 X3 X9 *)
  w 0xfa000084;         (* arm_SBCS X4 X4 X0 *)
  w 0xfa0000a5;         (* arm_SBCS X5 X5 X0 *)
  w 0xda0000c6;         (* arm_SBC X6 X6 X0 *)
  w 0xa90c0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d13e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xaa1603e1;         (* arm_MOV X1 X22 *)
  w 0xf94003e2;         (* arm_LDR X2 SP (Immediate_Offset (word 0)) *)
  w 0xf94023e3;         (* arm_LDR X3 SP (Immediate_Offset (word 64)) *)
  w 0x92404c44;         (* arm_AND X4 X2 (rvalue (word 1048575)) *)
  w 0xb2575884;         (* arm_ORR X4 X4 (rvalue (word 18446741874686296064)) *)
  w 0x92404c65;         (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  w 0xb24204a5;         (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x91440088;         (* arm_ADD X8 X4 (rvalue (word 1048576)) *)
  w 0x9355a508;         (* arm_SBFM X8 X8 21 41 *)
  w 0xd2a0020b;         (* arm_MOVZ X11 (word 16) 16 *)
  w 0x8b0b556b;         (* arm_ADD X11 X11 (Shiftedreg X11 LSL 21) *)
  w 0x8b0b0089;         (* arm_ADD X9 X4 X11 *)
  w 0x936afd29;         (* arm_ASR X9 X9 42 *)
  w 0x914400aa;         (* arm_ADD X10 X5 (rvalue (word 1048576)) *)
  w 0x9355a54a;         (* arm_SBFM X10 X10 21 41 *)
  w 0x8b0b00ab;         (* arm_ADD X11 X5 X11 *)
  w 0x936afd6b;         (* arm_ASR X11 X11 42 *)
  w 0x9b027d06;         (* arm_MUL X6 X8 X2 *)
  w 0x9b037d27;         (* arm_MUL X7 X9 X3 *)
  w 0x9b027d42;         (* arm_MUL X2 X10 X2 *)
  w 0x9b037d63;         (* arm_MUL X3 X11 X3 *)
  w 0x8b0700c4;         (* arm_ADD X4 X6 X7 *)
  w 0x8b030045;         (* arm_ADD X5 X2 X3 *)
  w 0x9354fc82;         (* arm_ASR X2 X4 20 *)
  w 0x9354fca3;         (* arm_ASR X3 X5 20 *)
  w 0x92404c44;         (* arm_AND X4 X2 (rvalue (word 1048575)) *)
  w 0xb2575884;         (* arm_ORR X4 X4 (rvalue (word 18446741874686296064)) *)
  w 0x92404c65;         (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  w 0xb24204a5;         (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9144008c;         (* arm_ADD X12 X4 (rvalue (word 1048576)) *)
  w 0x9355a58c;         (* arm_SBFM X12 X12 21 41 *)
  w 0xd2a0020f;         (* arm_MOVZ X15 (word 16) 16 *)
  w 0x8b0f55ef;         (* arm_ADD X15 X15 (Shiftedreg X15 LSL 21) *)
  w 0x8b0f008d;         (* arm_ADD X13 X4 X15 *)
  w 0x936afdad;         (* arm_ASR X13 X13 42 *)
  w 0x914400ae;         (* arm_ADD X14 X5 (rvalue (word 1048576)) *)
  w 0x9355a5ce;         (* arm_SBFM X14 X14 21 41 *)
  w 0x8b0f00af;         (* arm_ADD X15 X5 X15 *)
  w 0x936afdef;         (* arm_ASR X15 X15 42 *)
  w 0x9b027d86;         (* arm_MUL X6 X12 X2 *)
  w 0x9b037da7;         (* arm_MUL X7 X13 X3 *)
  w 0x9b027dc2;         (* arm_MUL X2 X14 X2 *)
  w 0x9b037de3;         (* arm_MUL X3 X15 X3 *)
  w 0x8b0700c4;         (* arm_ADD X4 X6 X7 *)
  w 0x8b030045;         (* arm_ADD X5 X2 X3 *)
  w 0x9354fc82;         (* arm_ASR X2 X4 20 *)
  w 0x9354fca3;         (* arm_ASR X3 X5 20 *)
  w 0x92404c44;         (* arm_AND X4 X2 (rvalue (word 1048575)) *)
  w 0xb2575884;         (* arm_ORR X4 X4 (rvalue (word 18446741874686296064)) *)
  w 0x92404c65;         (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  w 0xb24204a5;         (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9b087d82;         (* arm_MUL X2 X12 X8 *)
  w 0x9b097d83;         (* arm_MUL X3 X12 X9 *)
  w 0x9b087dc6;         (* arm_MUL X6 X14 X8 *)
  w 0x9b097dc7;         (* arm_MUL X7 X14 X9 *)
  w 0x9b0a09a8;         (* arm_MADD X8 X13 X10 X2 *)
  w 0x9b0b0da9;         (* arm_MADD X9 X13 X11 X3 *)
  w 0x9b0a19f0;         (* arm_MADD X16 X15 X10 X6 *)
  w 0x9b0b1df1;         (* arm_MADD X17 X15 X11 X7 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9144008c;         (* arm_ADD X12 X4 (rvalue (word 1048576)) *)
  w 0x9356a98c;         (* arm_SBFM X12 X12 22 42 *)
  w 0xd2a0020f;         (* arm_MOVZ X15 (word 16) 16 *)
  w 0x8b0f55ef;         (* arm_ADD X15 X15 (Shiftedreg X15 LSL 21) *)
  w 0x8b0f008d;         (* arm_ADD X13 X4 X15 *)
  w 0x936bfdad;         (* arm_ASR X13 X13 43 *)
  w 0x914400ae;         (* arm_ADD X14 X5 (rvalue (word 1048576)) *)
  w 0x9356a9ce;         (* arm_SBFM X14 X14 22 42 *)
  w 0x8b0f00af;         (* arm_ADD X15 X5 X15 *)
  w 0x936bfdef;         (* arm_ASR X15 X15 43 *)
  w 0x9b08fd82;         (* arm_MNEG X2 X12 X8 *)
  w 0x9b09fd83;         (* arm_MNEG X3 X12 X9 *)
  w 0x9b08fdc4;         (* arm_MNEG X4 X14 X8 *)
  w 0x9b09fdc5;         (* arm_MNEG X5 X14 X9 *)
  w 0x9b1089aa;         (* arm_MSUB X10 X13 X16 X2 *)
  w 0x9b118dab;         (* arm_MSUB X11 X13 X17 X3 *)
  w 0x9b1091ec;         (* arm_MSUB X12 X15 X16 X4 *)
  w 0x9b1195ed;         (* arm_MSUB X13 X15 X17 X5 *)
  w 0xaa0103f6;         (* arm_MOV X22 X1 *)
  w 0xf10006b5;         (* arm_SUBS X21 X21 (rvalue (word 1)) *)
  w 0x54ff7cc1;         (* arm_BNE (word 2092952) *)
  w 0xf94003e0;         (* arm_LDR X0 SP (Immediate_Offset (word 0)) *)
  w 0xf94023e1;         (* arm_LDR X1 SP (Immediate_Offset (word 64)) *)
  w 0x9b0a7c00;         (* arm_MUL X0 X0 X10 *)
  w 0x9b0b0021;         (* arm_MADD X1 X1 X11 X0 *)
  w 0x937ffc20;         (* arm_ASR X0 X1 63 *)
  w 0xeb1f015f;         (* arm_CMP X10 XZR *)
  w 0xda9f53ee;         (* arm_CSETM X14 Condition_MI *)
  w 0xda8a554a;         (* arm_CNEG X10 X10 Condition_MI *)
  w 0xca0001ce;         (* arm_EOR X14 X14 X0 *)
  w 0xeb1f017f;         (* arm_CMP X11 XZR *)
  w 0xda9f53ef;         (* arm_CSETM X15 Condition_MI *)
  w 0xda8b556b;         (* arm_CNEG X11 X11 Condition_MI *)
  w 0xca0001ef;         (* arm_EOR X15 X15 X0 *)
  w 0xeb1f019f;         (* arm_CMP X12 XZR *)
  w 0xda9f53f0;         (* arm_CSETM X16 Condition_MI *)
  w 0xda8c558c;         (* arm_CNEG X12 X12 Condition_MI *)
  w 0xca000210;         (* arm_EOR X16 X16 X0 *)
  w 0xeb1f01bf;         (* arm_CMP X13 XZR *)
  w 0xda9f53f1;         (* arm_CSETM X17 Condition_MI *)
  w 0xda8d55ad;         (* arm_CNEG X13 X13 Condition_MI *)
  w 0xca000231;         (* arm_EOR X17 X17 X0 *)
  w 0x8a0e0140;         (* arm_AND X0 X10 X14 *)
  w 0x8a0f0161;         (* arm_AND X1 X11 X15 *)
  w 0x8b010009;         (* arm_ADD X9 X0 X1 *)
  w 0xf94043e7;         (* arm_LDR X7 SP (Immediate_Offset (word 128)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000124;         (* arm_ADDS X4 X9 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94063e8;         (* arm_LDR X8 SP (Immediate_Offset (word 192)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf90043e4;         (* arm_STR X4 SP (Immediate_Offset (word 128)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf94047e7;         (* arm_LDR X7 SP (Immediate_Offset (word 136)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf94067e8;         (* arm_LDR X8 SP (Immediate_Offset (word 200)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf90047e2;         (* arm_STR X2 SP (Immediate_Offset (word 136)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf9404be7;         (* arm_LDR X7 SP (Immediate_Offset (word 144)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf9406be8;         (* arm_LDR X8 SP (Immediate_Offset (word 208)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xf9004be6;         (* arm_STR X6 SP (Immediate_Offset (word 144)) *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xf9404fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 152)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xf9406fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 216)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf9004fe5;         (* arm_STR X5 SP (Immediate_Offset (word 152)) *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf94053e7;         (* arm_LDR X7 SP (Immediate_Offset (word 160)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xf94073e8;         (* arm_LDR X8 SP (Immediate_Offset (word 224)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xf90053e3;         (* arm_STR X3 SP (Immediate_Offset (word 160)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xf94057e7;         (* arm_LDR X7 SP (Immediate_Offset (word 168)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x8a0a01c2;         (* arm_AND X2 X14 X10 *)
  w 0xcb0203e2;         (* arm_NEG X2 X2 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf94077e8;         (* arm_LDR X8 SP (Immediate_Offset (word 232)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x8a0b01e0;         (* arm_AND X0 X15 X11 *)
  w 0xcb000042;         (* arm_SUB X2 X2 X0 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf90057e4;         (* arm_STR X4 SP (Immediate_Offset (word 168)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf9005be2;         (* arm_STR X2 SP (Immediate_Offset (word 176)) *)
  w 0xa94803ea;         (* arm_LDP X10 X0 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9490be1;         (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xf9405be5;         (* arm_LDR X5 SP (Immediate_Offset (word 176)) *)
  w 0xd2fc0007;         (* arm_MOVZ X7 (word 57344) 48 *)
  w 0xab07014a;         (* arm_ADDS X10 X10 X7 *)
  w 0xb24073e8;         (* arm_MOV X8 (rvalue (word 536870911)) *)
  w 0xba080000;         (* arm_ADCS X0 X0 X8 *)
  w 0xb2638be9;         (* arm_MOV X9 (rvalue (word 18446744073172680704)) *)
  w 0x9242f929;         (* arm_AND X9 X9 (rvalue (word 16140901064495857663)) *)
  w 0xba090021;         (* arm_ADCS X1 X1 X9 *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa1f0084;         (* arm_SBCS X4 X4 XZR *)
  w 0x92fc0007;         (* arm_MOVN X7 (word 57344) 48 *)
  w 0x9a0700a5;         (* arm_ADC X5 X5 X7 *)
  w 0x8b0a814a;         (* arm_ADD X10 X10 (Shiftedreg X10 LSL 32) *)
  w 0xb26083e7;         (* arm_MOV X7 (rvalue (word 18446744069414584321)) *)
  w 0x9bca7ce7;         (* arm_UMULH X7 X7 X10 *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0x9b0a7d09;         (* arm_MUL X9 X8 X10 *)
  w 0x9bca7d08;         (* arm_UMULH X8 X8 X10 *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0xba0a0108;         (* arm_ADCS X8 X8 X10 *)
  w 0x9a9f37e9;         (* arm_CSET X9 Condition_CS *)
  w 0xab0a00a5;         (* arm_ADDS X5 X5 X10 *)
  w 0x9a9f37ea;         (* arm_CSET X10 Condition_CS *)
  w 0xeb070000;         (* arm_SUBS X0 X0 X7 *)
  w 0xfa080021;         (* arm_SBCS X1 X1 X8 *)
  w 0xfa090042;         (* arm_SBCS X2 X2 X9 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa1f0084;         (* arm_SBCS X4 X4 XZR *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xcb0a03ea;         (* arm_NEG X10 X10 *)
  w 0x92407d47;         (* arm_AND X7 X10 (rvalue (word 4294967295)) *)
  w 0x92607d48;         (* arm_AND X8 X10 (rvalue (word 18446744069414584320)) *)
  w 0x927ff949;         (* arm_AND X9 X10 (rvalue (word 18446744073709551614)) *)
  w 0xeb070000;         (* arm_SUBS X0 X0 X7 *)
  w 0xfa080021;         (* arm_SBCS X1 X1 X8 *)
  w 0xfa090042;         (* arm_SBCS X2 X2 X9 *)
  w 0xfa0a0063;         (* arm_SBCS X3 X3 X10 *)
  w 0xfa0a0084;         (* arm_SBCS X4 X4 X10 *)
  w 0xda0a00a5;         (* arm_SBC X5 X5 X10 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0xeb0a000a;         (* arm_SUBS X10 X0 X10 *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0xfa0b002b;         (* arm_SBCS X11 X1 X11 *)
  w 0x9280002c;         (* arm_MOVN X12 (word 1) 0 *)
  w 0xfa0c004c;         (* arm_SBCS X12 X2 X12 *)
  w 0x9280000f;         (* arm_MOVN X15 (word 0) 0 *)
  w 0xfa0f006d;         (* arm_SBCS X13 X3 X15 *)
  w 0xfa0f008e;         (* arm_SBCS X14 X4 X15 *)
  w 0xfa0f00af;         (* arm_SBCS X15 X5 X15 *)
  w 0x9a8a3000;         (* arm_CSEL X0 X0 X10 Condition_CC *)
  w 0x9a8b3021;         (* arm_CSEL X1 X1 X11 Condition_CC *)
  w 0x9a8c3042;         (* arm_CSEL X2 X2 X12 Condition_CC *)
  w 0x9a8d3063;         (* arm_CSEL X3 X3 X13 Condition_CC *)
  w 0x9a8e3084;         (* arm_CSEL X4 X4 X14 Condition_CC *)
  w 0x9a8f30a5;         (* arm_CSEL X5 X5 X15 Condition_CC *)
  w 0xa9000680;         (* arm_STP X0 X1 X20 (Immediate_Offset (iword (&0))) *)
  w 0xa9010e82;         (* arm_STP X2 X3 X20 (Immediate_Offset (iword (&16))) *)
  w 0xa9021684;         (* arm_STP X4 X5 X20 (Immediate_Offset (iword (&32))) *)
  w 0x910403ff;         (* arm_ADD SP SP (rvalue (word 256)) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bb53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &80))) *)
  w 0xa9015bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90263f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9036bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90473fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9401023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  w 0xf9400045;         (* arm_LDR X5 X2 (Immediate_Offset (word 0)) *)
  w 0xf9400446;         (* arm_LDR X6 X2 (Immediate_Offset (word 8)) *)
  w 0xb2407fe7;         (* arm_MOV X7 (rvalue (word 4294967295)) *)
  w 0xd2800028;         (* arm_MOV X8 (rvalue (word 1)) *)
  w 0xa9412829;         (* arm_LDP X9 X10 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9422c21;         (* arm_LDP X1 X11 X1 (Immediate_Offset (iword (&32))) *)
  w 0xf940084c;         (* arm_LDR X12 X2 (Immediate_Offset (word 16)) *)
  w 0xf9400c4d;         (* arm_LDR X13 X2 (Immediate_Offset (word 24)) *)
  w 0xf940104e;         (* arm_LDR X14 X2 (Immediate_Offset (word 32)) *)
  w 0xf9401442;         (* arm_LDR X2 X2 (Immediate_Offset (word 40)) *)
  w 0x9b057c6f;         (* arm_MUL X15 X3 X5 *)
  w 0x9bc57c70;         (* arm_UMULH X16 X3 X5 *)
  w 0x9b057c91;         (* arm_MUL X17 X4 X5 *)
  w 0x9bc57c93;         (* arm_UMULH X19 X4 X5 *)
  w 0x9b057d34;         (* arm_MUL X20 X9 X5 *)
  w 0xd3607df5;         (* arm_LSL X21 X15 32 *)
  w 0x9b067c76;         (* arm_MUL X22 X3 X6 *)
  w 0x9bc57d37;         (* arm_UMULH X23 X9 X5 *)
  w 0x9b067c98;         (* arm_MUL X24 X4 X6 *)
  w 0xab100230;         (* arm_ADDS X16 X17 X16 *)
  w 0xba130291;         (* arm_ADCS X17 X20 X19 *)
  w 0x9b057d53;         (* arm_MUL X19 X10 X5 *)
  w 0xba170273;         (* arm_ADCS X19 X19 X23 *)
  w 0x9b057c34;         (* arm_MUL X20 X1 X5 *)
  w 0x9bc57d57;         (* arm_UMULH X23 X10 X5 *)
  w 0xba170294;         (* arm_ADCS X20 X20 X23 *)
  w 0x9b057d77;         (* arm_MUL X23 X11 X5 *)
  w 0x9bc57c39;         (* arm_UMULH X25 X1 X5 *)
  w 0xba1902f7;         (* arm_ADCS X23 X23 X25 *)
  w 0x9bc57d65;         (* arm_UMULH X5 X11 X5 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xd360fdf9;         (* arm_LSR X25 X15 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc67c7b;         (* arm_UMULH X27 X3 X6 *)
  w 0xcb15021c;         (* arm_SUB X28 X16 X21 *)
  w 0xeb1a02b5;         (* arm_SUBS X21 X21 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a039a;         (* arm_ADD X26 X28 X26 *)
  w 0xab0f0339;         (* arm_ADDS X25 X25 X15 *)
  w 0x9a1f03fc;         (* arm_ADC X28 XZR XZR *)
  w 0xeb15021f;         (* arm_CMP X16 X21 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1c0271;         (* arm_SBCS X17 X19 X28 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab160355;         (* arm_ADDS X21 X26 X22 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9b067d56;         (* arm_MUL X22 X10 X6 *)
  w 0xba160294;         (* arm_ADCS X20 X20 X22 *)
  w 0x9b067c36;         (* arm_MUL X22 X1 X6 *)
  w 0xba1602f6;         (* arm_ADCS X22 X23 X22 *)
  w 0x9b067d77;         (* arm_MUL X23 X11 X6 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9bc67c98;         (* arm_UMULH X24 X4 X6 *)
  w 0x9b0c7c79;         (* arm_MUL X25 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x9bc67d38;         (* arm_UMULH X24 X9 X6 *)
  w 0xba180294;         (* arm_ADCS X20 X20 X24 *)
  w 0x9bc67d58;         (* arm_UMULH X24 X10 X6 *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9bc67c38;         (* arm_UMULH X24 X1 X6 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0x9a0602e6;         (* arm_ADC X6 X23 X6 *)
  w 0x9b0c7c97;         (* arm_MUL X23 X4 X12 *)
  w 0xd3607eb8;         (* arm_LSL X24 X21 32 *)
  w 0xab1802b5;         (* arm_ADDS X21 X21 X24 *)
  w 0xd360feba;         (* arm_LSR X26 X21 32 *)
  w 0x9a9a375b;         (* arm_CINC X27 X26 Condition_CS *)
  w 0xcb18021c;         (* arm_SUB X28 X16 X24 *)
  w 0xeb1b0318;         (* arm_SUBS X24 X24 X27 *)
  w 0xda1f035a;         (* arm_SBC X26 X26 XZR *)
  w 0x8b1b039b;         (* arm_ADD X27 X28 X27 *)
  w 0xab15035a;         (* arm_ADDS X26 X26 X21 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1a0230;         (* arm_SBCS X16 X17 X26 *)
  w 0xfa130291;         (* arm_SBCS X17 X20 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0xab190374;         (* arm_ADDS X20 X27 X25 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0c7d37;         (* arm_MUL X23 X9 X12 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0c7d57;         (* arm_MUL X23 X10 X12 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9b0c7c37;         (* arm_MUL X23 X1 X12 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0c7d77;         (* arm_MUL X23 X11 X12 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e98;         (* arm_LSL X24 X20 32 *)
  w 0xab180294;         (* arm_ADDS X20 X20 X24 *)
  w 0xd360fe99;         (* arm_LSR X25 X20 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bcc7c7b;         (* arm_UMULH X27 X3 X12 *)
  w 0xab1b0210;         (* arm_ADDS X16 X16 X27 *)
  w 0x9bcc7c9b;         (* arm_UMULH X27 X4 X12 *)
  w 0xba1b0231;         (* arm_ADCS X17 X17 X27 *)
  w 0x9bcc7d3b;         (* arm_UMULH X27 X9 X12 *)
  w 0xba1b02d6;         (* arm_ADCS X22 X22 X27 *)
  w 0x9bcc7d5b;         (* arm_UMULH X27 X10 X12 *)
  w 0xba1b00a5;         (* arm_ADCS X5 X5 X27 *)
  w 0x9bcc7c3b;         (* arm_UMULH X27 X1 X12 *)
  w 0xba1b00c6;         (* arm_ADCS X6 X6 X27 *)
  w 0x9bcc7d6c;         (* arm_UMULH X12 X11 X12 *)
  w 0x9a0c02ec;         (* arm_ADC X12 X23 X12 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab140339;         (* arm_ADDS X25 X25 X20 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1302d1;         (* arm_SBCS X17 X22 X19 *)
  w 0x9a9f27f3;         (* arm_CSET X19 Condition_CC *)
  w 0x9b0d7c76;         (* arm_MUL X22 X3 X13 *)
  w 0xab1602f6;         (* arm_ADDS X22 X23 X22 *)
  w 0x9b0d7c97;         (* arm_MUL X23 X4 X13 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0d7d37;         (* arm_MUL X23 X9 X13 *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0x9b0d7d57;         (* arm_MUL X23 X10 X13 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0d7c37;         (* arm_MUL X23 X1 X13 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0d7d77;         (* arm_MUL X23 X11 X13 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0x9b0e7c78;         (* arm_MUL X24 X3 X14 *)
  w 0x9bcd7c79;         (* arm_UMULH X25 X3 X13 *)
  w 0xab190210;         (* arm_ADDS X16 X16 X25 *)
  w 0x9bcd7c99;         (* arm_UMULH X25 X4 X13 *)
  w 0xba190231;         (* arm_ADCS X17 X17 X25 *)
  w 0x9bcd7d39;         (* arm_UMULH X25 X9 X13 *)
  w 0xba1900a5;         (* arm_ADCS X5 X5 X25 *)
  w 0x9bcd7d59;         (* arm_UMULH X25 X10 X13 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0x9bcd7c39;         (* arm_UMULH X25 X1 X13 *)
  w 0xba19018c;         (* arm_ADCS X12 X12 X25 *)
  w 0x9bcd7d6d;         (* arm_UMULH X13 X11 X13 *)
  w 0x9a0d02ed;         (* arm_ADC X13 X23 X13 *)
  w 0xd3607ed7;         (* arm_LSL X23 X22 32 *)
  w 0xab1702d6;         (* arm_ADDS X22 X22 X23 *)
  w 0xd360fed9;         (* arm_LSR X25 X22 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0xcb17021b;         (* arm_SUB X27 X16 X23 *)
  w 0xeb1a02f7;         (* arm_SUBS X23 X23 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a037a;         (* arm_ADD X26 X27 X26 *)
  w 0xab160339;         (* arm_ADDS X25 X25 X22 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb17021f;         (* arm_CMP X16 X23 *)
  w 0xfa190230;         (* arm_SBCS X16 X17 X25 *)
  w 0xfa1300a5;         (* arm_SBCS X5 X5 X19 *)
  w 0x9a9f27f1;         (* arm_CSET X17 Condition_CC *)
  w 0xab180353;         (* arm_ADDS X19 X26 X24 *)
  w 0x9b0e7c97;         (* arm_MUL X23 X4 X14 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x9b0e7d37;         (* arm_MUL X23 X9 X14 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b0e7d57;         (* arm_MUL X23 X10 X14 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b0e7c37;         (* arm_MUL X23 X1 X14 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b0e7d77;         (* arm_MUL X23 X11 X14 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e78;         (* arm_LSL X24 X19 32 *)
  w 0xab180273;         (* arm_ADDS X19 X19 X24 *)
  w 0xd360fe79;         (* arm_LSR X25 X19 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9b027c7b;         (* arm_MUL X27 X3 X2 *)
  w 0x9bce7c7c;         (* arm_UMULH X28 X3 X14 *)
  w 0x9bc27c63;         (* arm_UMULH X3 X3 X2 *)
  w 0xab1c0210;         (* arm_ADDS X16 X16 X28 *)
  w 0x9bce7c9c;         (* arm_UMULH X28 X4 X14 *)
  w 0xba1c00a5;         (* arm_ADCS X5 X5 X28 *)
  w 0x9bce7d3c;         (* arm_UMULH X28 X9 X14 *)
  w 0xba1c00c6;         (* arm_ADCS X6 X6 X28 *)
  w 0x9bce7d5c;         (* arm_UMULH X28 X10 X14 *)
  w 0xba1c018c;         (* arm_ADCS X12 X12 X28 *)
  w 0x9bce7c3c;         (* arm_UMULH X28 X1 X14 *)
  w 0xba1c01ad;         (* arm_ADCS X13 X13 X28 *)
  w 0x9bce7d6e;         (* arm_UMULH X14 X11 X14 *)
  w 0x9a0e02ee;         (* arm_ADC X14 X23 X14 *)
  w 0xcb180217;         (* arm_SUB X23 X16 X24 *)
  w 0xeb1a0318;         (* arm_SUBS X24 X24 X26 *)
  w 0xda1f0339;         (* arm_SBC X25 X25 XZR *)
  w 0x8b1a02f7;         (* arm_ADD X23 X23 X26 *)
  w 0xab130339;         (* arm_ADDS X25 X25 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xeb18021f;         (* arm_CMP X16 X24 *)
  w 0xfa1900a5;         (* arm_SBCS X5 X5 X25 *)
  w 0xfa1100c6;         (* arm_SBCS X6 X6 X17 *)
  w 0x9a9f27f0;         (* arm_CSET X16 Condition_CC *)
  w 0xab1b02f1;         (* arm_ADDS X17 X23 X27 *)
  w 0x9b027c97;         (* arm_MUL X23 X4 X2 *)
  w 0xba1700a5;         (* arm_ADCS X5 X5 X23 *)
  w 0x9b027d37;         (* arm_MUL X23 X9 X2 *)
  w 0xba1700c6;         (* arm_ADCS X6 X6 X23 *)
  w 0x9b027d57;         (* arm_MUL X23 X10 X2 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0x9b027c37;         (* arm_MUL X23 X1 X2 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x9b027d77;         (* arm_MUL X23 X11 X2 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0x9a1f03f7;         (* arm_ADC X23 XZR XZR *)
  w 0xd3607e38;         (* arm_LSL X24 X17 32 *)
  w 0xab180231;         (* arm_ADDS X17 X17 X24 *)
  w 0xd360fe39;         (* arm_LSR X25 X17 32 *)
  w 0x9a99373a;         (* arm_CINC X26 X25 Condition_CS *)
  w 0x9bc27c84;         (* arm_UMULH X4 X4 X2 *)
  w 0xab0300a3;         (* arm_ADDS X3 X5 X3 *)
  w 0xba0400c4;         (* arm_ADCS X4 X6 X4 *)
  w 0x9bc27d25;         (* arm_UMULH X5 X9 X2 *)
  w 0xba050185;         (* arm_ADCS X5 X12 X5 *)
  w 0x9bc27d46;         (* arm_UMULH X6 X10 X2 *)
  w 0xba0601a6;         (* arm_ADCS X6 X13 X6 *)
  w 0x9bc27c21;         (* arm_UMULH X1 X1 X2 *)
  w 0xba0101c1;         (* arm_ADCS X1 X14 X1 *)
  w 0x9bc27d62;         (* arm_UMULH X2 X11 X2 *)
  w 0x9a0202e2;         (* arm_ADC X2 X23 X2 *)
  w 0xcb180069;         (* arm_SUB X9 X3 X24 *)
  w 0xeb1a030a;         (* arm_SUBS X10 X24 X26 *)
  w 0xda1f032b;         (* arm_SBC X11 X25 XZR *)
  w 0x8b1a0129;         (* arm_ADD X9 X9 X26 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a1f020c;         (* arm_ADC X12 X16 XZR *)
  w 0xeb0a007f;         (* arm_CMP X3 X10 *)
  w 0xfa0b0083;         (* arm_SBCS X3 X4 X11 *)
  w 0xfa0c00a4;         (* arm_SBCS X4 X5 X12 *)
  w 0xfa1f00c5;         (* arm_SBCS X5 X6 XZR *)
  w 0xfa1f0021;         (* arm_SBCS X1 X1 XZR *)
  w 0xfa1f0042;         (* arm_SBCS X2 X2 XZR *)
  w 0xda1f03e6;         (* arm_NGC X6 XZR *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba150063;         (* arm_ADCS X3 X3 X21 *)
  w 0xba140084;         (* arm_ADCS X4 X4 X20 *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba130021;         (* arm_ADCS X1 X1 X19 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xeb07012a;         (* arm_SUBS X10 X9 X7 *)
  w 0xba070067;         (* arm_ADCS X7 X3 X7 *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0xba1f002c;         (* arm_ADCS X12 X1 XZR *)
  w 0xba1f004d;         (* arm_ADCS X13 X2 XZR *)
  w 0xfa1f00df;         (* arm_SBCS XZR X6 XZR *)
  w 0x9a8a3126;         (* arm_CSEL X6 X9 X10 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c3021;         (* arm_CSEL X1 X1 X12 Condition_CC *)
  w 0x9a8d3042;         (* arm_CSEL X2 X2 X13 Condition_CC *)
  w 0xa9000c06;         (* arm_STP X6 X3 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9011404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9020801;         (* arm_STP X1 X2 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa94473fb;         (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9436bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94263f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9415bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  w 0xa8c553f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&80))) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data =
  last p384_montjscalarmuldouble_VARIABLE_TIME_alt_const_data_list;;

let P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC =
  ARM_MK_EXEC_RULE p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc;;

(* ========================================================================= *)
(* Strengthened specification of p384_montjmixadd_alt: as the standard one,  *)
(* plus the fact that the output z coordinate is 0 when the inputs P1 and P2 *)
(* are the same point (P2 is always finite, being affine, so this is the     *)
(* case of a finite P1 equal to P2, where the mixed addition gives the wrong *)
(* answer and the caller must do a doubling instead).                        *)
(*                                                                           *)
(* From p384_montjmixadd_alt.ml this uses only p384_montjmixadd_alt_mc,      *)
(* P384_MONTJMIXADD_ALT_EXEC and the definitions of represents_p384 and      *)
(* represents2_p384, and from the files that it loads only the core tactics  *)
(* BIGNUM_MONTSQR_P384_ALT_TAC and BIGNUM_MONTMUL_P384_ALT_TAC. Everything   *)
(* else it needs from p384_montjmixadd_alt.ml is copied here under names     *)
(* with the prefix MIXSTRONG_ or mixstrong_, so it does not depend on which  *)
(* point operation proof was loaded last (they all bind names such as lvs,   *)
(* LOCAL_MONTMUL_P384_TAC, unilemma0 or pumont).                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Common supporting definitions and lemmas for component proofs.            *)
(* ------------------------------------------------------------------------- *)

let mixstrong_lvs =
 ["x_1",[`X29`;`0`];
  "y_1",[`X29`;`48`];
  "z_1",[`X29`;`96`];
  "x_2",[`X30`;`0`];
  "y_2",[`X30`;`48`];
  "x_3",[`X0`;`0`];
  "y_3",[`X0`;`48`];
  "z_3",[`X0`;`96`];
  "zp2",[`SP`;`0`];
  "ww",[`SP`;`0`];
  "resx",[`SP`;`0`];
  "yd",[`SP`;`48`];
  "y2a",[`SP`;`48`];
  "x2a",[`SP`;`96`];
  "zzx2",[`SP`;`96`];
  "zz",[`SP`;`144`];
  "t1",[`SP`;`144`];
  "t2",[`SP`;`192`];
  "zzx1",[`SP`;`192`];
  "resy",[`SP`;`192`];
  "xd",[`SP`;`240`];
  "resz",[`SP`;`240`]];;

let MIXSTRONG_DESUM_RULE' = cache DESUM_RULE
and MIXSTRONG_DECARRY_RULE' = cache DECARRY_RULE;;

(* ------------------------------------------------------------------------- *)
(* Instances of montsqr.                                                     *)
(* ------------------------------------------------------------------------- *)

let MIXSTRONG_MONTSQR_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_MONTJMIXADD_ALT_EXEC
    p384_montjmixadd_alt_mc 208 mixstrong_lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = a
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x2ed0) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_montjmixadd_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X0 s = read X0 t /\
              read X29 s = read X29 t /\
              read X30 s = read X30 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              a)
             (\s. read PC s = pcout /\
                  (a EXP 2 <= 2 EXP 384 * p_384
                   ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 6)) s =
                       (inverse_mod p_384 (2 EXP 384) * a EXP 2) MOD p_384))
           (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10;
                       X11; X12; X13; X14; X15; X16; X17; X19; X20;
                       X21; X22; X23; X24; X25; X26] ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_MONTSQR_P384_ALT_TAC P384_MONTJMIXADD_ALT_EXEC);;

(* ------------------------------------------------------------------------- *)
(* Instances of montmul.                                                     *)
(* ------------------------------------------------------------------------- *)

let MIXSTRONG_MONTMUL_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_MONTJMIXADD_ALT_EXEC
    p384_montjmixadd_alt_mc 264 mixstrong_lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = a
    ==>
    !b. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = b
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x2ed0) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_montjmixadd_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X0 s = read X0 t /\
              read X29 s = read X29 t /\
              read X30 s = read X30 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              a /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              b)
             (\s. read PC s = pcout /\
                  (a * b <= 2 EXP 384 * p_384
                   ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s =
                       (inverse_mod p_384 (2 EXP 384) * a * b) MOD p_384))
            (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                        X10; X11; X12; X13; X14; X15; X16; X17; X19;
                        X20; X21; X22; X23; X24; X25; X26; X27; X28] ,,
              MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_MONTMUL_P384_ALT_TAC P384_MONTJMIXADD_ALT_EXEC);;

(* ------------------------------------------------------------------------- *)
(* Instances of sub.                                                         *)
(* ------------------------------------------------------------------------- *)

let MIXSTRONG_SUB_P384_TAC =
  ARM_MACRO_SIM_ABBREV_TAC P384_MONTJMIXADD_ALT_EXEC
    p384_montjmixadd_alt_mc 27 mixstrong_lvs
  `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) t = n
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x2ed0) (word_add (read p3 t) (word n3),48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) p384_montjmixadd_alt_mc /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X0 s = read X0 t /\
              read X29 s = read X29 t /\
              read X30 s = read X30 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 6)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 6)) s =
              n)
             (\s. read PC s = pcout /\
                  (m < p_384 /\ n < p_384
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 6)) s) = (&m - &n) rem &p_384))
            (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  ARM_ACCSTEPS_TAC P384_MONTJMIXADD_ALT_EXEC (1--12) (1--12) THEN

  SUBGOAL_THEN `carry_s12 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST
     (MP_TAC o end_itlist CONJ o MIXSTRONG_DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  ARM_STEPS_TAC P384_MONTJMIXADD_ALT_EXEC [13] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN

  ARM_ACCSTEPS_TAC P384_MONTJMIXADD_ALT_EXEC (14--27) (14--27) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s27" THEN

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
  ACCUMULATOR_POP_ASSUM_LIST
   (MP_TAC o end_itlist CONJ o MIXSTRONG_DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Overall point operation proof.                                            *)
(* ------------------------------------------------------------------------- *)

let mixstrong_unilemma0 = prove
 (`x = a MOD p_384 ==> x < p_384 /\ &x = &a rem &p_384`,
  REWRITE_TAC[INT_OF_NUM_REM; p_384] THEN ARITH_TAC);;

let mixstrong_unilemma1 = prove
 (`&x = a rem &p_384 ==> x < p_384 /\ &x = a rem &p_384`,
  SIMP_TAC[GSYM INT_OF_NUM_LT; INT_LT_REM_EQ; p_384] THEN INT_ARITH_TAC);;

let mixstrong_lemont = prove
 (`(&i * x * y) rem &p_384 = (&i * x rem &p_384 * y rem &p_384) rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let mixstrong_demont = prove
 (`(&(NUMERAL n) * &x) rem &p_384 = (&(NUMERAL n) * &x rem &p_384) rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let mixstrong_pumont = prove
 (`(&(inverse_mod p_384 (2 EXP 384)) *
    (&2 pow 384 * x) rem &p_384 * (&2 pow 384 * y) rem &p_384) rem &p_384 =
   (&2 pow 384 * x * y) rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(i * t:int == &1) (mod p)
    ==> (i * (t * x) * (t * y) == t * x * y) (mod p)`) THEN
  REWRITE_TAC[GSYM num_congruent; INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let mixstrong_dismont = prove
 (`((&2 pow 384 * x) rem &p_384 + (&2 pow 384 * y) rem &p_384) rem &p_384 =
   (&2 pow 384 * (x + y)) rem &p_384 /\
   ((&2 pow 384 * x) rem &p_384 - (&2 pow 384 * y) rem &p_384) rem &p_384 =
   (&2 pow 384 * (x - y)) rem &p_384 /\
   (&(NUMERAL n) * (&2 pow 384 * x) rem &p_384) rem &p_384 =
   (&2 pow 384 * (&(NUMERAL n) * x)) rem &p_384`,
  REPEAT CONJ_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let mixstrong_unmont = prove
 (`(&(inverse_mod p_384 (2 EXP 384)) * (&2 pow 384 * x) rem &p_384)
   rem &p_384 = x rem &p_384`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(i * e:int == &1) (mod p) ==> (i * e * x == x) (mod p)`) THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent; INVERSE_MOD_LMUL_EQ] THEN
  REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let mixstrong_unreplemma = prove
 (`!x. x < p_384
         ==> x =
             (2 EXP 384 * (inverse_mod p_384 (2 EXP 384) * x) MOD p_384) MOD
             p_384`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_REWRITE_TAC[MOD_UNIQUE] THEN
  REWRITE_TAC[CONG] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
   `(i * e == 1) (mod p) ==> (i * e * x == x) (mod p)`) THEN
  REWRITE_TAC[INVERSE_MOD_RMUL_EQ] THEN
  REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let mixstrong_weierstrass_of_affine_p384 = prove
 (`weierstrass_of_jacobian (integer_mod_ring p_384)
                           (x rem &p_384,y rem &p_384,&1 rem &p_384) =
   SOME(x rem &p_384,y rem &p_384)`,
  MP_TAC(ISPEC `integer_mod_ring p_384` RING_INV_1) THEN
  REWRITE_TAC[weierstrass_of_jacobian; ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[GSYM p_384; option_INJ; PAIR_EQ; INT_MUL_RID; INT_REM_REM]);;

let mixstrong_weierstrass_of_jacobian_p384_add = prove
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

(* ------------------------------------------------------------------------- *)
(* Extra lemmas for the case P1 = P2.                                        *)
(* ------------------------------------------------------------------------- *)

let mixstrong_remcong = prove
 (`!x y p:int. x = y rem p ==> (x == y) (mod p)`,
  SIMP_TAC[INT_CONG_LREM; INT_CONG_REFL]);;

(*** The algebra, with i = 1/R where R is the Montgomery radix ***)

let mixstrong_ringlemma = prove
 (`!i r p x1 x2 z1 zp2 x2a xd resz:int.
        (i * r == &1) (mod p) /\
        (i * x1 == (i * x2) * (i * z1) pow 2) (mod p) /\
        (zp2 == i * z1 pow 2) (mod p) /\
        (x2a == i * zp2 * x2) (mod p) /\
        (xd == x2a - x1) (mod p) /\
        (resz == i * xd * z1) (mod p)
        ==> (resz == &0) (mod p)`,
  CONV_TAC INTEGER_RULE);;

(*** If a Montgomery-Jacobian triple and a Montgomery affine pair ***)
(*** represent the same point, then z1 <> 0 and x1 == x2 * z1^2   ***)
(*** in the decoded (Montgomery) domain                           ***)

let mixstrong_samelemma = prove
 (`!P x1 y1 z1 x2 y2.
        represents_p384 P (x1,y1,z1) /\ represents2_p384 P (x2,y2)
        ==> ~(z1 = 0) /\
            (&(inverse_mod p_384 (2 EXP 384) * x1):int ==
             &(inverse_mod p_384 (2 EXP 384) * x2) *
             &(inverse_mod p_384 (2 EXP 384) * z1) pow 2) (mod &p_384)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents_p384; represents2_p384; tripled; paired;
              montgomery_decode] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o last o CONJUNCTS) (SUBST1_TAC o SYM o last o CONJUNCTS)) THEN
  REWRITE_TAC[GSYM mixstrong_weierstrass_of_affine_p384] THEN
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

(*** The specific chain of field operations computing resz ***)

let mixstrong_reszlemma = prove
 (`!x1 x2 z1 zp2 x2a xd resz.
        (&(inverse_mod p_384 (2 EXP 384) * x1):int ==
         &(inverse_mod p_384 (2 EXP 384) * x2) *
         &(inverse_mod p_384 (2 EXP 384) * z1) pow 2) (mod &p_384) /\
        &zp2 = &(inverse_mod p_384 (2 EXP 384) * z1 EXP 2) rem &p_384 /\
        &x2a = &(inverse_mod p_384 (2 EXP 384) * zp2 * x2) rem &p_384 /\
        &xd = (&x2a - &x1) rem &p_384 /\
        &resz = &(inverse_mod p_384 (2 EXP 384) * xd * z1) rem &p_384
        ==> (&resz:int == &0) (mod &p_384)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o MATCH_MP mixstrong_remcong))) THEN
  MATCH_MP_TAC mixstrong_ringlemma THEN
  MAP_EVERY EXISTS_TAC
   [`&(inverse_mod p_384 (2 EXP 384)):int`; `(&2:int) pow 384`;
    `&x1:int`; `&x2:int`; `&z1:int`; `&zp2:int`; `&x2a:int`; `&xd:int`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The extra part of the strong specification. At the final state of the     *)
(* main proof, this proves                                                   *)
(*                                                                           *)
(*   P1 = P2                                                                 *)
(*   ==> represents_p384 P1 (x1,y1,z1) /\ represents2_p384 P2 (x2,y2)        *)
(*       ==> (z coordinate of the output) = 0                                *)
(*                                                                           *)
(* The output z coordinate is resz = montmul(xd,z1), where xd = x2a - x1 and *)
(* x2a = montmul(montsqr(z1),x2), and z1 <> 0 so the final multiplexing      *)
(* selects resz. When P1 = P2, x1 == x2 * z1^2 in the decoded domain, so     *)
(* xd == 0 and resz == 0 (mod p_384), and resz < p_384.                      *)
(* ------------------------------------------------------------------------- *)

let MIXSTRONG_SAMEPOINT_TAC =
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP mixstrong_samelemma th) THEN MP_TAC th) THEN
  REWRITE_TAC[represents_p384; represents2_p384; tripled; paired] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP mixstrong_unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP mixstrong_unilemma1) ORELSE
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
    MAP_EVERY EXISTS_TAC
     [`x1:num`; `x2:num`; `z1:num`; `zp2:num`; `x2a:num`; `xd:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* The strengthened specifications. The hypotheses, preconditions and frames *)
(* are exactly those of P384_MONTJMIXADD_ALT_CORRECT and                     *)
(* P384_MONTJMIXADD_ALT_SUBROUTINE_CORRECT; the postcondition also says      *)
(* that the output z coordinate is 0 when P1 = P2.                           *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJMIXADD_ALT_STRONG_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,288))
            [(word pc,0x2ed0); (p1,144); (p2,96); (p3,144)] /\
        nonoverlapping (p3,144) (word pc,0x2ed0)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p384_montjmixadd_alt_mc /\
                  read PC s = word(pc + 0x1c) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  bignum_triple_from_memory (p1,6) s = t1 /\
                  bignum_pair_from_memory (p2,6) s = t2)
             (\s. read PC s = word (pc + 0x2eb0) /\
                  !P1 P2. represents_p384 P1 t1 /\
                          represents2_p384 P2 t2
                          ==> (~(P1 = P2)
                               ==> represents_p384 (group_mul p384_group P1 P2)
                                    (bignum_triple_from_memory(p3,6) s)) /\
                              (P1 = P2
                               ==> bignum_from_memory
                                     (word_add p3 (word 96),6) s = 0))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20;
                      X21; X22; X23; X24; X25; X26; X27; X28; X29; X30] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(stackpointer,288)])`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
    `x2:num`; `y2:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ;
              bignum_pair_from_memory; bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN

  MIXSTRONG_MONTSQR_P384_TAC 2 ["zp2";"z_1"] THEN
  MIXSTRONG_MONTMUL_P384_TAC 0 ["y2a";"z_1";"y_2"] THEN
  MIXSTRONG_MONTMUL_P384_TAC 0 ["x2a";"zp2";"x_2"] THEN
  MIXSTRONG_MONTMUL_P384_TAC 0 ["y2a";"zp2";"y2a"] THEN
  MIXSTRONG_SUB_P384_TAC 0 ["xd";"x2a";"x_1"] THEN
  MIXSTRONG_SUB_P384_TAC 0 ["yd";"y2a";"y_1"] THEN
  MIXSTRONG_MONTSQR_P384_TAC 0 ["zz";"xd"] THEN
  MIXSTRONG_MONTSQR_P384_TAC 0 ["ww";"yd"] THEN
  MIXSTRONG_MONTMUL_P384_TAC 0 ["zzx1";"zz";"x_1"] THEN
  MIXSTRONG_MONTMUL_P384_TAC 0 ["zzx2";"zz";"x2a"] THEN
  MIXSTRONG_SUB_P384_TAC 0 ["resx";"ww";"zzx1"] THEN
  MIXSTRONG_SUB_P384_TAC 0 ["t1";"zzx2";"zzx1"] THEN
  MIXSTRONG_MONTMUL_P384_TAC 0 ["resz";"xd";"z_1"] THEN
  MIXSTRONG_SUB_P384_TAC 0 ["resx";"resx";"zzx2"] THEN
  MIXSTRONG_SUB_P384_TAC 0 ["t2";"zzx1";"resx"] THEN
  MIXSTRONG_MONTMUL_P384_TAC 0 ["t1";"t1";"y_1"] THEN
  MIXSTRONG_MONTMUL_P384_TAC 0 ["t2";"yd";"t2"] THEN
  MIXSTRONG_SUB_P384_TAC 0 ["resy";"t2";"t1"] THEN

  BIGNUM_LDIGITIZE_TAC "z1_"
   `read (memory :> bytes (word_add p1 (word 96),8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "x2_"
   `read (memory :> bytes (p2,8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "y2_"
   `read (memory :> bytes (word_add p2 (word 48),8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "resx_"
   `read (memory :> bytes (stackpointer,8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "resy_"
   `read (memory :> bytes (word_add stackpointer (word 192),8 * 6)) s20` THEN
  BIGNUM_LDIGITIZE_TAC "resz_"
   `read (memory :> bytes (word_add stackpointer (word 240),8 * 6)) s20` THEN
  ARM_STEPS_TAC P384_MONTJMIXADD_ALT_EXEC (21--74) THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s74" THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[TAUT
   `(a /\ b ==> (~q ==> r) /\ (q ==> s)) <=>
    (a /\ b /\ ~q ==> r) /\ (q ==> a /\ b ==> s)`] THEN
  CONJ_TAC THENL [ALL_TAC; MIXSTRONG_SAMEPOINT_TAC] THEN

  (*** The case ~(P1 = P2), exactly as in P384_MONTJMIXADD_ALT_CORRECT ***)

  REWRITE_TAC[represents_p384; represents2_p384; tripled; paired] THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_384] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_384]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP mixstrong_unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP mixstrong_unilemma1) ORELSE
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
    REWRITE_TAC[mixstrong_weierstrass_of_affine_p384] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "P1" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P384_GROUP; weierstrass_add];
    ALL_TAC] THEN
  MAP_EVERY (MP_TAC o C SPEC mixstrong_unreplemma)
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
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[mixstrong_lemont; mixstrong_demont]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_REM] THEN
  REWRITE_TAC[mixstrong_pumont; mixstrong_dismont; mixstrong_unmont] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GSYM
    mixstrong_weierstrass_of_affine_p384]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC mixstrong_weierstrass_of_jacobian_p384_add THEN
  ASM_REWRITE_TAC[] THEN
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
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let P384_MONTJMIXADD_ALT_STRONG_SUBROUTINE_LEMMA = time prove
 (`!p3 p1 t1 p2 t2 pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 384),384))
            [(word pc,0x2ed0); (p1,144); (p2,96); (p3,144)] /\
        nonoverlapping (p3,144) (word pc,0x2ed0)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p384_montjmixadd_alt_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  bignum_triple_from_memory (p1,6) s = t1 /\
                  bignum_pair_from_memory (p2,6) s = t2)
             (\s. read PC s = returnaddress /\
                  !P1 P2. represents_p384 P1 t1 /\
                          represents2_p384 P2 t2
                          ==> (~(P1 = P2)
                               ==> represents_p384 (group_mul p384_group P1 P2)
                                    (bignum_triple_from_memory(p3,6) s)) /\
                              (P1 = P2
                               ==> bignum_from_memory
                                     (word_add p3 (word 96),6) s = 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(p3,144);
                      memory :> bytes(word_sub stackpointer (word 384),384)])`,
  ARM_ADD_RETURN_STACK_TAC P384_MONTJMIXADD_ALT_EXEC
   P384_MONTJMIXADD_ALT_STRONG_CORRECT
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 384);;

(* ========================================================================= *)
(* The static table of odd multiples of the P-384 generator used by          *)
(* p384_montjscalarmuldouble_VARIABLE_TIME_alt: entry i < 32 holds the       *)
(* affine point (2 * i + 1) * G_384, x then y, each coordinate in Montgomery *)
(* form as 6 little-endian 64-bit words, 96 bytes per entry (3072 bytes).    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The representation predicates, exactly as in p384_montjmixadd_alt.ml (an  *)
(* identical new_definition is accepted as a benign redefinition).           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* No point of the group has y = 0: such a point would be its own inverse,   *)
(* hence of order dividing 2, but the group has odd prime order n_384.       *)
(* ------------------------------------------------------------------------- *)

let P384_REPRESENTS2_Y_NONZERO = prove
 (`!T x y. T IN group_carrier p384_group /\ represents2_p384 T (x,y)
           ==> ~(y = 0)`,
  MAP_EVERY X_GEN_TAC [`P:(int#int)option`; `x:num`; `y:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[represents2_p384; paired] THEN
  ASM_CASES_TAC `y = 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_inv p384_group P:(int#int)option = P` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[P384_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode; MULT_CLAUSES] THEN
    REWRITE_TAC[INT_REM_ZERO; INT_NEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow p384_group P 2 = group_id p384_group` MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_2] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV];
    ASM_SIMP_TAC[GROUP_POW_EQ_ID; P384_GROUP_ELEMENT_ORDER]] THEN
  COND_CASES_TAC THENL
   [ASM_MESON_TAC[P384_GROUP; option_DISTINCT];
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    REWRITE_TAC[n_384] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Chord additions on represents2_p384 facts with numeral coordinates, with  *)
(* the slopes and the quotient witnesses of the congruences computed outside *)
(* the logic and checked by inference. Copied, with the prefix DMUL_/dmul_,  *)
(* from p384_montjscalarmulbase_alt.ml so as not to load that proof.         *)
(* ------------------------------------------------------------------------- *)

let DMUL_ODD_P384 = prove
 (`ODD p_384`,
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let DMUL_WEIERSTRASS_ADD_CHORD = prove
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

let DMUL_CONG_SCALE_LEMMA = INTEGER_RULE
 `!p i l a b c d:int.
    (l * (a - b) == c - d) (mod p)
    ==> (l * (i * a - i * b) == i * c - i * d) (mod p)`;;

let DMUL_P384_MONTGOMERY_INVERSE = prove
 (`(&(inverse_mod p_384 (2 EXP 384)) * &2 pow 384 == &1:int) (mod &p_384)`,
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  REWRITE_TAC[COPRIME_LEXP; COPRIME_2; DMUL_ODD_P384]);;

let DMUL_CHORD_X_LEMMA = INTEGER_RULE
 `!p i r l a1 a2 a3:int.
    (i * r == &1) (mod p) /\ (a3 == r * l pow 2 - a1 - a2) (mod p)
    ==> (i * a3 == l pow 2 - (i * a1 + i * a2)) (mod p)`;;

let DMUL_CHORD_Y_LEMMA = INTEGER_RULE
 `!p i r l a1 a2 a3 b1 b3:int.
    (i * r == &1) (mod p) /\ (a3 == r * l pow 2 - a1 - a2) (mod p) /\
    (b3 == l * (a1 - a3) - b1) (mod p)
    ==> (i * b3 == l * (i * a1 - (l pow 2 - (i * a1 + i * a2))) - i * b1)
        (mod p)`;;

let DMUL_REPRESENTS2_P384_CHORD = prove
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
    `l rem &p_384`] DMUL_WEIERSTRASS_ADD_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
              IN_INTEGER_MOD_RING_CARRIER] THEN
  SIMP_TAC[MONTGOMERY_DECODE; DMUL_ODD_P384] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM p_384] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `montgomery_encode(384,p_384)`) THEN
      ASM_SIMP_TAC[MONTGOMERY_ENCODE_DECODE; DMUL_ODD_P384];
      REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode] THEN
      CONV_TAC INT_REM_DOWN_CONV THEN
      REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
      MATCH_MP_TAC DMUL_CONG_SCALE_LEMMA THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DMUL_CHORD_X_LEMMA; MATCH_MP_TAC DMUL_CHORD_Y_LEMMA] THEN
  EXISTS_TAC `(&2:int) pow 384` THEN
  ASM_REWRITE_TAC[DMUL_P384_MONTGOMERY_INVERSE] THEN
  EXISTS_TAC `&x3:int` THEN ASM_REWRITE_TAC[]);;

let DMUL_REPRESENTS2_P384_POW_CHORD = prove
 (`!m1 m2 x1 y1 x2 y2 x3 y3 (l:int).
        represents2_p384 (group_pow p384_group G_384 m1) (x1,y1) /\
        represents2_p384 (group_pow p384_group G_384 m2) (x2,y2) /\
        x3 < p_384 /\ y3 < p_384 /\ ~(x1 = x2) /\
        (l * (&x2 - &x1) == &y2 - &y1) (mod &p_384) /\
        (&x3 == &2 pow 384 * l pow 2 - &x1 - &x2) (mod &p_384) /\
        (&y3 == l * (&x1 - &x3) - &y1) (mod &p_384)
        ==> represents2_p384 (group_pow p384_group G_384 (m1 + m2)) (x3,y3)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GROUP_POW_ADD; GENERATOR_IN_GROUP_CARRIER_384] THEN
  MATCH_MP_TAC DMUL_REPRESENTS2_P384_CHORD THEN
  MAP_EVERY EXISTS_TAC [`x1:num`; `y1:num`; `x2:num`; `y2:num`; `l:int`] THEN
  ASM_REWRITE_TAC[]);;

let DMUL_CONG_WITNESS = prove
 (`!a b n d:int. a - b = n * d ==> (a == b) (mod n)`,
  REWRITE_TAC[int_congruent] THEN MESON_TAC[]);;

(* Arithmetic outside the logic, used only to find the chord slopes and the *)
(* quotient witnesses; every result is checked by inference.               *)

let dmul_p = dest_numeral(rand(concl p_384));;
let dmul_r = power_num (num 2) (num 384);;
let dmul_mod a = let r = mod_num a dmul_p in if r </ num 0 then r +/ dmul_p else r;;
let dmul_inv a =
  let rec gcdex(m,n) =
    if n </ m then let (x,y) = gcdex(n,m) in (y,x)
    else if m =/ num 0 then (num 0,num 1) else
    let q = quo_num n m in
    let r = n -/ q */ m in
    let (x,y) = gcdex(r,m) in (y -/ q */ x,x) in
  let (x,_) = gcdex(dmul_mod a,dmul_p) in dmul_mod x;;

let dmul_mk_int n =
  if n </ num 0
  then mk_comb(`(--):int->int`,mk_comb(`(&):num->int`,mk_numeral(minus_num n)))
  else mk_comb(`(&):num->int`,mk_numeral n);;

let dmul_p_tm = `&p_384:int`;;
let dmul_isub = mk_binop `(-):int->int->int`
and dmul_imul = mk_binop `( * ):int->int->int`;;

let DMUL_P384_RED = REWRITE_CONV[p_384] THENC INT_REDUCE_CONV;;

(* Prove (a == b) (mod &p_384) given the values va and vb of a and b. *)

let dmul_cong a b va vb =
  let d = quo_num (va -/ vb) dmul_p in
  if not (va -/ vb =/ d */ dmul_p) then failwith "dmul_cong: not congruent" else
  let tm = mk_eq(dmul_isub a b,dmul_imul dmul_p_tm (dmul_mk_int d)) in
  MATCH_MP DMUL_CONG_WITNESS (EQT_ELIM(DMUL_P384_RED tm));;

let DMUL_NUM_P384_RED = REWRITE_CONV[p_384] THENC NUM_REDUCE_CONV;;

(* One chord step: from represents2_p384 facts for m1 * G and m2 * G with
   numeral coordinates, derive the one for (m1 + m2) * G. *)

let dmul_chord th1 th2 =
  let pt1 = rand(concl th1) and pt2 = rand(concl th2) in
  let x1t,y1t = dest_pair pt1 and x2t,y2t = dest_pair pt2 in
  let x1 = dest_numeral x1t and y1 = dest_numeral y1t
  and x2 = dest_numeral x2t and y2 = dest_numeral y2t in
  let l = dmul_mod ((y2 -/ y1) */ dmul_inv (x2 -/ x1)) in
  let x3 = dmul_mod (dmul_r */ l */ l -/ x1 -/ x2) in
  let y3 = dmul_mod (l */ (x1 -/ x3) -/ y1) in
  let x3t = mk_numeral x3 and y3t = mk_numeral y3 and lt = dmul_mk_int l in
  let ix1 = mk_comb(`(&):num->int`,x1t) and iy1 = mk_comb(`(&):num->int`,y1t)
  and ix2 = mk_comb(`(&):num->int`,x2t) and iy2 = mk_comb(`(&):num->int`,y2t)
  and ix3 = mk_comb(`(&):num->int`,x3t) and iy3 = mk_comb(`(&):num->int`,y3t) in
  let c1 = dmul_cong (dmul_imul lt (dmul_isub ix2 ix1)) (dmul_isub iy2 iy1)
                     (l */ (x2 -/ x1)) (y2 -/ y1)
  and c2 = dmul_cong ix3
             (dmul_isub (dmul_isub (dmul_imul `(&2:int) pow 384`
                (mk_binop `(pow):int->num->int` lt `2`)) ix1) ix2)
             x3 (dmul_r */ l */ l -/ x1 -/ x2)
  and c3 = dmul_cong iy3 (dmul_isub (dmul_imul lt (dmul_isub ix1 ix3)) iy1)
             y3 (l */ (x1 -/ x3) -/ y1) in
  let lt_p t = mk_binop `(<):num->num->bool` t `p_384` in
  let b3x = EQT_ELIM(DMUL_NUM_P384_RED (lt_p x3t))
  and b3y = EQT_ELIM(DMUL_NUM_P384_RED (lt_p y3t))
  and ne = EQT_ELIM(NUM_REDUCE_CONV (mk_neg(mk_eq(x1t,x2t)))) in
  let th = MATCH_MP DMUL_REPRESENTS2_P384_POW_CHORD
    (end_itlist CONJ [th1;th2;b3x;b3y;ne;c1;c2;c3]) in
  CONV_RULE (LAND_CONV(RAND_CONV NUM_ADD_CONV)) th;;

(* The starting points G and 2 * G (the latter by explicit group arithmetic). *)

let dmul_mk_represents2 n thg =
  let pt = rand(rand(concl thg)) in
  let gx = dest_numeral(rand(fst(dest_pair pt)))
  and gy = dest_numeral(rand(snd(dest_pair pt))) in
  let xg = dmul_mod (dmul_r */ gx) and yg = dmul_mod (dmul_r */ gy) in
  let tm = vsubst [mk_numeral xg,`xg:num`; mk_numeral yg,`yg:num`;
                   mk_small_numeral n,`n:num`]
    `represents2_p384 (group_pow p384_group G_384 n) (xg,yg)` in
  prove(tm,
    REWRITE_TAC[thg] THEN
    REWRITE_TAC[represents2_p384; paired; montgomery_decode; p_384] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    CONV_TAC INT_REDUCE_CONV);;

let DMUL_REPRESENTS2_P384_G1 =
  dmul_mk_represents2 1
   ((REWRITE_CONV[G_384] THENC ECGROUP_POW_CONV)
    `group_pow p384_group G_384 1`);;

let DMUL_REPRESENTS2_P384_G2 =
  dmul_mk_represents2 2
   ((REWRITE_CONV[G_384] THENC ECGROUP_POW_CONV)
    `group_pow p384_group G_384 2`);;

(* The 32 table points: (2 * i + 3) * G = (2 * i + 1) * G + 2 * G. Element  *)
(* i of the list is |- represents2_p384 (group_pow p384_group G_384 m)      *)
(* (x,y) with m the numeral 2 * i + 1 and x, y numerals.                    *)

let DMUL_GTABLE_POINTS =
  let rec loop i acc =
    if i >= 32 then rev acc else
    loop (i + 1) (dmul_chord (hd acc) DMUL_REPRESENTS2_P384_G2 :: acc) in
  loop 1 [DMUL_REPRESENTS2_P384_G1];;

(* ------------------------------------------------------------------------- *)
(* The table in memory. DMUL_GTABLE_TAC data_th proves                       *)
(*                                                                           *)
(*   read (memory :> bytes(wpc,3072)) s = num_of_bytelist DATA               *)
(*   ==> !i. i < 32                                                          *)
(*           ==> represents2_p384 (group_pow p384_group G_384 (2 * i + 1))   *)
(*                 (bignum_from_memory (word_add wpc (word(96 * i)),6) s,    *)
(*                  bignum_from_memory (word_add wpc (word(96 * i + 48)),6) s) *)
(*                                                                           *)
(* where data_th is the definition |- DATA = [word ...; ...] of the table's  *)
(* byte-list constant made by define_assert_relocs_from_elf, and             *)
(* DMUL_GTABLE_RULE data_th returns that theorem.                            *)
(* ------------------------------------------------------------------------- *)

let dmul_read_tbl : (string, thm) Hashtbl.t = Hashtbl.create 1000;;

let dmul_is_read64 tm =
  match tm with
    Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                   Comb(Const("bytes64",_),_))),_) -> true
  | _ -> false;;

let DMUL_READ_CONV tm =
  if dmul_is_read64 tm then
    try Hashtbl.find dmul_read_tbl (string_of_term tm)
    with Not_found -> failwith "DMUL_READ_CONV: not found"
  else failwith "DMUL_READ_CONV";;

let DMUL_FILL_READ_TABLE_TAC (asl,w) =
  Hashtbl.clear dmul_read_tbl;
  List.iter
   (fun c -> Hashtbl.replace dmul_read_tbl (string_of_term(lhs(concl c))) c)
   (CONJUNCTS(snd(hd asl)));
  ALL_TAC (asl,w);;

let DMUL_GTABLE_TAC data_th =
  let data_tm = lhs(concl data_th) in
  let bl_th = prove
   (vsubst [data_tm,`d:byte list`]
     `bytes_loaded s tab d <=>
      read (memory :> bytes(tab,3072)) s = num_of_bytelist d`,
    REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
      CONV_RULE (RAND_CONV LENGTH_CONV)
       (AP_TERM `LENGTH:byte list->num` data_th)]) in
  REWRITE_TAC[GSYM bl_th; data_th] THEN
  W(fun (asl,w) ->
    let a = lhand(lhand w) in
    SUBST1_TAC(WORD_RULE (mk_eq(a,mk_comb(`word:num->int64`,
       mk_binop `(+):num->num->num` (mk_comb(`val:int64->num`,a)) `0`))))
    THEN SPEC_TAC(mk_comb(`val:int64->num`,a),`pc:num`)) THEN
  GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  DMUL_FILL_READ_TABLE_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV DMUL_READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC DMUL_GTABLE_POINTS;;

let DMUL_GTABLE_RULE data_th =
  let data_tm = lhs(concl data_th) in
  prove
   (vsubst [data_tm,`DATA:byte list`]
     `read (memory :> bytes(wpc,3072)) s = num_of_bytelist DATA
      ==> !i. i < 32
              ==> represents2_p384 (group_pow p384_group G_384 (2 * i + 1))
                    (bignum_from_memory (word_add wpc (word(96 * i)),6) s,
                     bignum_from_memory (word_add wpc (word(96 * i + 48)),6) s)`,
    DMUL_GTABLE_TAC data_th);;

(* ========================================================================= *)
(* Width-w NAF (wNAF) recoding of a scalar, as computed by the recoding      *)
(* subroutine of p384_montjscalarmuldouble_VARIABLE_TIME_alt. Pure           *)
(* arithmetic: the window recurrence, the digit ranges and the value of the  *)
(* digit sum, for any width w >= 2 (the code uses w = 5 and w = 7).          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The window win_j, the digit d_j and the Horner partial sums of the        *)
(* digits from position j upwards for the 385 positions 0..384. With         *)
(* R_j = win_j + 2^w * (k DIV 2^(j+w)) we have R_0 = k and                   *)
(* R_j = 2 * R_(j+1) + d_j, and R_385 = 0 when k < 2^384.                    *)
(* ------------------------------------------------------------------------- *)

let wnaf_win = define
 `(wnaf_win w k 0 = k MOD 2 EXP w) /\
  (wnaf_win w k (SUC j) =
     (if ODD(wnaf_win w k j)
      then (if 2 EXP (w - 1) <= wnaf_win w k j then 2 EXP (w - 1) else 0)
      else wnaf_win w k j DIV 2) +
     2 EXP (w - 1) * ((k DIV 2 EXP (j + w)) MOD 2))`;;

let wnaf_digit = new_definition
 `wnaf_digit w k j =
    if ODD(wnaf_win w k j)
    then (if 2 EXP (w - 1) <= wnaf_win w k j
          then &(wnaf_win w k j) - &2 pow w
          else &(wnaf_win w k j))
    else &0:int`;;

let wnaf_top = new_definition
 `wnaf_top w k j = isum (j..384) (\i. wnaf_digit w k i * &2 pow (i - j))`;;

(* ------------------------------------------------------------------------- *)
(* Small arithmetic helpers.                                                 *)
(* ------------------------------------------------------------------------- *)

let WNAF_EXP_SPLIT = prove
 (`!w. 2 <= w
       ==> 2 EXP w = 4 * 2 EXP (w - 2) /\ 2 EXP (w - 1) = 2 * 2 EXP (w - 2)`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `v:num` SUBST1_TAC o
    REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[ARITH_RULE `(2 + v) - 2 = v /\ (2 + v) - 1 = v + 1`] THEN
  REWRITE_TAC[EXP_ADD] THEN ARITH_TAC);;

let WNAF_BIT_CASES = prove
 (`!n. n MOD 2 = 0 \/ n MOD 2 = 1`,
  GEN_TAC THEN MP_TAC(SPECL [`n:num`; `2`] MOD_LT_EQ) THEN ARITH_TAC);;

let WNAF_ODD_NE_DOUBLE = prove
 (`!v x. ODD v ==> ~(v = 2 * x)`,
  REWRITE_TAC[GSYM NOT_EVEN; EVEN_EXISTS] THEN MESON_TAC[]);;

let WNAF_DIV_STEP = prove
 (`!k j w. k DIV 2 EXP ((j + 1) + w) = (k DIV 2 EXP (j + w)) DIV 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DIV_DIV] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `(j + 1) + w = SUC(j + w)`; EXP] THEN ARITH_TAC);;

(* If v is a "negative digit" window then rounding v + 2^b * c up to the     *)
(* next multiple of 2^b keeps the bound 2^a * (...) <= 2^n.                 *)

let WNAF_ROUNDUP = prove
 (`!a b c v n.
        2 EXP (b - 1) < v /\ v < 2 EXP b /\
        2 EXP a * (v + 2 EXP b * c) <= 2 EXP n
        ==> 2 EXP a * 2 EXP b * (c + 1) <= 2 EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a + b <= n` MP_TAC THENL
   [SUBGOAL_THEN `2 EXP (a + (b - 1)) < 2 EXP n /\ 2 EXP (b - 1) < 2 EXP b`
    MP_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      REWRITE_TAC[EXP_ADD] THEN MATCH_MP_TAC LTE_TRANS THEN
      EXISTS_TAC `2 EXP a * (v + 2 EXP b * c)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LTE_TRANS THEN
      EXISTS_TAC `2 EXP a * v` THEN
      ASM_REWRITE_TAC[LT_MULT_LCANCEL; LE_MULT_LCANCEL; EXP_EQ_0; ARITH_EQ] THEN
      ARITH_TAC;
      REWRITE_TAC[LT_EXP] THEN ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      REWRITE_RULE[LE_EXISTS]) THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[EXP_ADD; GSYM MULT_ASSOC; LE_MULT_LCANCEL; EXP_EQ_0; ARITH_EQ] THEN
    DISCH_TAC THEN REWRITE_TAC[ARITH_RULE `c + 1 <= d <=> c < d`] THEN
    SUBGOAL_THEN `2 EXP b * c < 2 EXP b * 2 EXP d` MP_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[LT_MULT_LCANCEL; EXP_EQ_0; ARITH_EQ]]]);;

(* ------------------------------------------------------------------------- *)
(* Windows and digits.                                                       *)
(* ------------------------------------------------------------------------- *)

let WNAF_WIN_BOUND = prove
 (`!w k j. 2 <= w ==> wnaf_win w k j <= 2 EXP w`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP WNAF_EXP_SPLIT) THEN
  SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THEN REWRITE_TAC[wnaf_win] THENL
   [REWRITE_TAC[LE_LT; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`wnaf_win w k j`,`v:num`) THEN GEN_TAC THEN
  MP_TAC(SPEC `k DIV 2 EXP (j + w)` WNAF_BIT_CASES) THEN
  SPEC_TAC(`(k DIV 2 EXP (j + w)) MOD 2`,`b:num`) THEN
  SPEC_TAC(`2 EXP (w - 2)`,`q:num`) THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ARITH_TAC);;

let WNAF_WIN_ODD_LT = prove
 (`!w k j. 2 <= w /\ ODD(wnaf_win w k j) ==> wnaf_win w k j < 2 EXP w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LT_LE] THEN
  ASM_SIMP_TAC[WNAF_WIN_BOUND] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP WNAF_EXP_SPLIT th)]) THEN
  ASM_MESON_TAC[WNAF_ODD_NE_DOUBLE; ARITH_RULE `4 * x = 2 * (2 * x)`]);;

let WNAF_DIGIT_CASES = prove
 (`!w k j.
        2 <= w
        ==> wnaf_digit w k j = &0 \/
            ?i. i < 2 EXP (w - 2) /\
                (wnaf_digit w k j = &(2 * i + 1) \/
                 wnaf_digit w k j = --(&(2 * i + 1)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] WNAF_WIN_BOUND) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[th] THEN
    STRIP_ASSUME_TAC(MATCH_MP WNAF_EXP_SPLIT th)) THEN
  ASM_REWRITE_TAC[wnaf_digit; INT_OF_NUM_POW] THEN
  SPEC_TAC(`wnaf_win w k j`,`v:num`) THEN
  SPEC_TAC(`2 EXP (w - 2)`,`q:num`) THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    REWRITE_RULE[ODD_EXISTS]) THEN
  DISCH_TAC THEN COND_CASES_TAC THEN DISJ2_TAC THENL
   [EXISTS_TAC `2 * q - m - 1` THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; DISJ2_TAC] THEN
    REWRITE_TAC[INT_ARITH `a - b:int = --c <=> a + c = b`] THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    EXISTS_TAC `m:num` THEN REWRITE_TAC[ADD1] THEN ASM_ARITH_TAC]);;

let WNAF_DIGIT_EQ_0 = prove
 (`!w k j. 2 <= w ==> (wnaf_digit w k j = &0 <=> EVEN(wnaf_win w k j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_ODD] THEN
  ASM_CASES_TAC `ODD(wnaf_win w k j)` THEN ASM_REWRITE_TAC[wnaf_digit] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
  SPEC_TAC(`wnaf_win w k j`,`v:num`) THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC o REWRITE_RULE[ODD_EXISTS]) THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_SUB_0; INT_OF_NUM_EQ] THEN ARITH_TAC);;

let WNAF_DIGIT_BOUND = prove
 (`!w k j. 2 <= w ==> abs(wnaf_digit w k j) < &2 pow (w - 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] WNAF_DIGIT_CASES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WNAF_EXP_SPLIT) THEN
  MP_TAC(SPECL [`2`; `w - 2`] EXP_EQ_0) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_POW] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_ABS_NUM; INT_ABS_NEG; INT_OF_NUM_LT] THEN
  ASM_ARITH_TAC);;

(* The window recurrence in the form win_(j+1) = (win_j - d_j) / 2 + ...     *)

let WNAF_WIN_DIGIT_STEP = prove
 (`!w k j.
        2 <= w
        ==> &2 * &(wnaf_win w k (j + 1)):int =
            &(wnaf_win w k j) - wnaf_digit w k j +
            &2 pow w * &((k DIV 2 EXP (j + w)) MOD 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WNAF_EXP_SPLIT) THEN
  REWRITE_TAC[GSYM ADD1; wnaf_win; wnaf_digit; INT_OF_NUM_POW] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(k DIV 2 EXP (j + w)) MOD 2`,`b:num`) THEN
  SPEC_TAC(`wnaf_win w k j`,`v:num`) THEN
  SPEC_TAC(`2 EXP (w - 2)`,`q:num`) THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `ODD v` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    INT_ARITH_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
      REWRITE_RULE[NOT_ODD; EVEN_EXISTS]) THEN
    REWRITE_TAC[ARITH_RULE `(2 * m) DIV 2 = m`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The remainders R_j = win_j + 2^w * (k DIV 2^(j+w)).                       *)
(* ------------------------------------------------------------------------- *)

let WNAF_REM_0 = prove
 (`!w k. wnaf_win w k 0 + 2 EXP w * k DIV 2 EXP (0 + w) = k`,
  REWRITE_TAC[wnaf_win; ADD_CLAUSES] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[DIVISION_SIMP]);;

let WNAF_REM_STEP = prove
 (`!w k j.
        2 <= w
        ==> &(wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w)):int =
            &2 * &(wnaf_win w k (j + 1) +
                   2 EXP w * k DIV 2 EXP ((j + 1) + w)) +
            wnaf_digit w k j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WNAF_EXP_SPLIT) THEN
  REWRITE_TAC[WNAF_DIV_STEP] THEN
  REWRITE_TAC[GSYM ADD1; wnaf_win; wnaf_digit; INT_OF_NUM_POW] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k DIV 2 EXP (j + w)`; `2`] (CONJUNCT2 DIVISION_SIMP)) THEN
  SPEC_TAC(`k DIV 2 EXP (j + w)`,`c:num`) THEN
  SPEC_TAC(`wnaf_win w k j`,`v:num`) THEN
  SPEC_TAC(`2 EXP (w - 2)`,`q:num`) THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`c DIV 2`,`e:num`) THEN SPEC_TAC(`c MOD 2`,`b:num`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_CASES_TAC `ODD v` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    INT_ARITH_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
      REWRITE_RULE[NOT_ODD; EVEN_EXISTS]) THEN
    REWRITE_TAC[ARITH_RULE `(2 * m) DIV 2 = m`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC]);;

(* 2^j * R_j <= 2^n for every j when k < 2^n: a zero or positive digit at   *)
(* least halves R_j; for a negative digit R_j MOD 2^w = win_j > 2^(w-1),   *)
(* which forces j + w <= n, so rounding up to a multiple of 2^w is safe.    *)

let WNAF_REM_BOUND = prove
 (`!w k n j.
        2 <= w /\ k < 2 EXP n
        ==> 2 EXP j * (wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w))
            <= 2 EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`j:num`,`j:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[WNAF_REM_0; EXP; MULT_CLAUSES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ADD1] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] WNAF_REM_STEP) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] WNAF_WIN_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`wnaf_win w k (j + 1) + 2 EXP w * k DIV 2 EXP ((j + 1) + w)`,
           `r:num`) THEN
  UNDISCH_TAC
   `2 EXP j * (wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w)) <= 2 EXP n` THEN
  REWRITE_TAC[wnaf_digit] THEN
  SPEC_TAC(`k DIV 2 EXP (j + w)`,`c:num`) THEN
  SPEC_TAC(`wnaf_win w k j`,`v:num`) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_OF_NUM_POW; EXP_ADD; EXP_1; GSYM MULT_ASSOC] THEN
  REPEAT DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `ODD v` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `2 EXP (w - 1) <= v` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `2 * r = 2 EXP w * (c + 1)` SUBST1_TAC THENL
       [POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC;
        MATCH_MP_TAC WNAF_ROUNDUP THEN EXISTS_TAC `v:num` THEN
        ASM_REWRITE_TAC[LT_LE] THEN
        MP_TAC(MATCH_MP WNAF_EXP_SPLIT (ASSUME `2 <= w`)) THEN
        ASM_MESON_TAC[WNAF_ODD_NE_DOUBLE; ARITH_RULE `4 * x = 2 * (2 * x)`]];
      DISCH_TAC THEN
      SUBGOAL_THEN `2 * r = 2 EXP w * c` SUBST1_TAC THENL
       [POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC;
        MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `2 EXP j * (v + 2 EXP w * c)` THEN
        ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC]];
    DISCH_TAC THEN
    SUBGOAL_THEN `2 * r = v + 2 EXP w * c` SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[]]]);;

let WNAF_REM_ZERO = prove
 (`!w k n j.
        2 <= w /\ k < 2 EXP n /\ n < j
        ==> wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w) = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `n:num`; `j:num`] WNAF_REM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w)`,`r:num`) THEN
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[NOT_LE] THEN MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `2 EXP j` THEN ASM_REWRITE_TAC[LT_EXP] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x = x * 1`] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let WNAF_DIGIT_HIGH = prove
 (`!w k n j. 2 <= w /\ k < 2 EXP n /\ n < j ==> wnaf_digit w k j = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP WNAF_REM_ZERO) THEN
  SIMP_TAC[ADD_EQ_0; wnaf_digit; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The value of the recoding, for any number n + 1 of digits.                *)
(* ------------------------------------------------------------------------- *)

let WNAF_VALUE_GEN = prove
 (`!w k n.
        2 <= w /\ k < 2 EXP n
        ==> isum (0..n) (\j. wnaf_digit w k j * &2 pow j) = &k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. &k = isum (0..m) (\j. wnaf_digit w k j * &2 pow j) +
             &2 pow (m + 1) *
             &(wnaf_win w k (m + 1) + 2 EXP w * k DIV 2 EXP ((m + 1) + w))`
   (MP_TAC o SPEC `n:num`)
  THENL
   [INDUCT_TAC THENL
     [MP_TAC(SPECL [`w:num`; `k:num`] WNAF_REM_0) THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      MP_TAC(SPECL [`w:num`; `k:num`; `0`] WNAF_REM_STEP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ISUM_CLAUSES_NUMSEG] THEN
      CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
      REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0; ADD1] THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      MP_TAC(SPECL [`w:num`; `k:num`; `m + 1`] WNAF_REM_STEP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_POW_ADD; INT_POW_1] THEN INT_ARITH_TAC];
    ASM_SIMP_TAC[WNAF_REM_ZERO; ARITH_RULE `n < n + 1`] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let WNAF_VALUE = prove
 (`!w k. 2 <= w /\ k < 2 EXP 384
         ==> isum (0..384) (\j. wnaf_digit w k j * &2 pow j) = &k`,
  REWRITE_TAC[WNAF_VALUE_GEN]);;

(* ------------------------------------------------------------------------- *)
(* The Horner partial sums used by the main loop (j = 384 down to 0), first  *)
(* for any top position n and then for wnaf_top (n = 384).                   *)
(* ------------------------------------------------------------------------- *)

let WNAF_TOP_GEN_TRIV = prove
 (`!w k n j.
        n < j ==> isum (j..n) (\i. wnaf_digit w k i * &2 pow (i - j)) = &0`,
  SIMP_TAC[ISUM_TRIV_NUMSEG]);;

let WNAF_TOP_GEN_STEP = prove
 (`!w k n j.
        j <= n
        ==> isum (j..n) (\i. wnaf_digit w k i * &2 pow (i - j)) =
            &2 * isum (j + 1..n) (\i. wnaf_digit w k i * &2 pow (i - (j + 1))) +
            wnaf_digit w k j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_RID; GSYM ISUM_LMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [INT_ADD_SYM] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `i - j = SUC(i - (j + 1))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW] THEN INT_ARITH_TAC]);;

let WNAF_TOP_GEN_0 = prove
 (`!w k n.
        2 <= w /\ k < 2 EXP n
        ==> isum (0..n) (\i. wnaf_digit w k i * &2 pow (i - 0)) = &k`,
  REWRITE_TAC[SUB_0; WNAF_VALUE_GEN]);;

let WNAF_TOP_385 = prove
 (`!w k. wnaf_top w k 385 = &0`,
  REWRITE_TAC[wnaf_top] THEN SIMP_TAC[WNAF_TOP_GEN_TRIV; ARITH]);;

let WNAF_TOP_STEP = prove
 (`!w k j. j <= 384
           ==> wnaf_top w k j = &2 * wnaf_top w k (j + 1) + wnaf_digit w k j`,
  REWRITE_TAC[wnaf_top; WNAF_TOP_GEN_STEP]);;

let WNAF_TOP_0 = prove
 (`!w k. 2 <= w /\ k < 2 EXP 384 ==> wnaf_top w k 0 = &k`,
  REWRITE_TAC[wnaf_top; WNAF_TOP_GEN_0]);;

(* ------------------------------------------------------------------------- *)
(* The digit array in memory as a byte string.                               *)
(* ------------------------------------------------------------------------- *)

let wnaf_bytes = define
 `(wnaf_bytes w k 0 = 0) /\
  (wnaf_bytes w k (SUC j) =
     wnaf_bytes w k j +
     2 EXP (8 * j) * val(word_zx(iword(wnaf_digit w k j):int64):byte))`;;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas for the digit arrays, the table entries and small word     *)
(* facts.                                                                    *)
(* ------------------------------------------------------------------------- *)

let WNAF_BYTES_BOUND = prove
 (`!w k n. wnaf_bytes w k n < 2 EXP (8 * n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[wnaf_bytes] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC n = 8 * n + 8`; EXP_ADD] THEN
  MP_TAC(ISPEC `word_zx(iword(wnaf_digit w k n):int64):byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  TRANS_TAC LTE_TRANS
   `2 EXP (8 * n) *
    (val(word_zx(iword(wnaf_digit w k n):int64):byte) + 1)` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let WNAF_BYTES_DIGIT = prove
 (`!w k n j.
        j < n
        ==> (wnaf_bytes w k n DIV 2 EXP (8 * j)) MOD 256 =
            val(word_zx(iword(wnaf_digit w k j):int64):byte)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[wnaf_bytes] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `n:num`] WNAF_BYTES_BOUND) THEN
  MP_TAC(ISPEC `word_zx(iword(wnaf_digit w k n):int64):byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ONCE_REWRITE_TAC[ARITH_RULE `a + e * b:num = b * e + a`] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    ASM_SIMP_TAC[DIV_LT; ADD_CLAUSES; MOD_LT];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP th (ASSUME `j < n`))]) THEN
    SUBGOAL_THEN `2 EXP (8 * n) = 2 EXP (8 * j) * 256 * 2 EXP (8 * (n - j - 1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 8`); GSYM EXP_ADD] THEN
      AP_TERM_TAC THEN UNDISCH_TAC `j < n` THEN ARITH_TAC;
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[ARITH_RULE
     `a + (e * f * g) * b:num = ((f * g) * b) * e + a`] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `((f * g) * b) + c:num = (g * b) * f + c`] THEN
    REWRITE_TAC[MOD_MULT_ADD]]);;

let READ_WNAF_BYTE = prove
 (`!a w k n j s.
        read (memory :> bytes(a,n)) s = wnaf_bytes w k n /\ j < n
        ==> read (memory :> bytes8 (word_add a (word j))) s =
            word_zx(iword(wnaf_digit w k j):int64)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP WNAF_BYTES_DIGIT th)]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_BYTES_DIV; ARITH_RULE `256 = 2 EXP (8 * 1)`] THEN
  REWRITE_TAC[READ_BYTES_MOD] THEN
  AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN ASM_ARITH_TAC);;

let READ_TABLE_ENTRY = prove
 (`!a n v i s.
        read (memory :> bytes(a,n)) s = v /\ 96 * i + 96 <= n
        ==> bignum_from_memory (word_add a (word(96 * i)),6) s =
            (v DIV 2 EXP (768 * i)) MOD 2 EXP 384 /\
            bignum_from_memory (word_add a (word(96 * i + 48)),6) s =
            (v DIV 2 EXP (768 * i + 384)) MOD 2 EXP 384`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `768 * i + 384 = 8 * (96 * i + 48)`] THEN
  REWRITE_TAC[ARITH_RULE `768 * i = 8 * (96 * i)`;
              ARITH_RULE `384 = 8 * 48`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONJ_TAC THEN AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN ASM_ARITH_TAC);;

let dmul_tabok = new_definition
 `dmul_tabok P n t <=>
        !j. j < n
            ==> represents2_p384 (group_pow p384_group P (2 * j + 1))
                 ((t DIV 2 EXP (768 * j)) MOD 2 EXP 384,
                  (t DIV 2 EXP (768 * j + 384)) MOD 2 EXP 384)`;;

let DMUL_TABOK_MEMORY = prove
 (`!a n s P.
        (!j. j < n
             ==> represents2_p384 (group_pow p384_group P (2 * j + 1))
                  (bignum_from_memory (word_add a (word(96 * j)),6) s,
                   bignum_from_memory (word_add a (word(96 * j + 48)),6) s))
        ==> dmul_tabok P n (read (memory :> bytes(a,96 * n)) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dmul_tabok] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:int64`; `96 * n`; `read (memory :> bytes(a,96 * n)) s`;
                 `j:num`; `s:armstate`] READ_TABLE_ENTRY) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Point and group lemmas for the checked addition and the main loop.        *)
(* ------------------------------------------------------------------------- *)

let REPRESENTS_P384_EQ_NONE = prove
 (`!P x y z. represents_p384 P (x,y,z) ==> (P = NONE <=> z = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[represents_p384; tripled] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[weierstrass_of_jacobian; montgomery_decode;
              INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[INT_REM_EQ_0; GSYM num_divides] THEN
  SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_P384] THEN
  SUBGOAL_THEN `~(p_384 divides inverse_mod p_384 (2 EXP 384))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[p_384] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
    CONV_TAC(RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ASM_SIMP_TAC[DIVIDES_EQ_ZERO]] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]);;

let REPRESENTS_P384_2 = prove
 (`!P x y. represents_p384 P (x,y,(2 EXP 384) MOD p_384) <=>
           represents2_p384 P (x,y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[represents2_p384; represents_p384] THEN
  REWRITE_TAC[paired; tripled; weierstrass_of_jacobian] THEN
  REWRITE_TAC[montgomery_decode; INTEGER_MOD_RING_CLAUSES; p_384] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[ring_div; RING_INV_INTEGER_MOD_RING;
              INTEGER_MOD_RING_CLAUSES; COPRIME_1] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
  REWRITE_TAC[INT_MUL_RID] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[]);;

let MONTGOMERY_DECODE_IN_CARRIER = prove
 (`!k p n. montgomery_decode (k,p) n IN ring_carrier (integer_mod_ring p)`,
  REWRITE_TAC[montgomery_decode; INTEGER_MOD_RING_CARRIER_REM]);;

let P384_MONTGOMERY_DECODE_ONE = prove
 (`montgomery_decode (384,p_384) (2 EXP 384 MOD p_384) =
   ring_1 (integer_mod_ring p_384)`,
  REWRITE_TAC[montgomery_decode; INTEGER_MOD_RING_CLAUSES; p_384] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
  CONV_TAC INT_REDUCE_CONV);;

let P384_INVERSE_R = prove
 (`(2 EXP 384 * inverse_mod p_384 (2 EXP 384) == 1) (mod p_384)`,
  REWRITE_TAC[CONG; p_384] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)));;

(* ------------------------------------------------------------------------- *)
(* Simulation tactics for the local copies of the point and field            *)
(* operations.                                                               *)
(* ------------------------------------------------------------------------- *)

let dm_mc' =
  SPECL [`pc:num`; `tables:num`] p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc;;

let LOCAL_JADD_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory]
       P384_MONTJADD_ALT_SUBROUTINE_CORRECT) in
  ARM_SUBROUTINE_SIM_TAC
   (dm_mc',P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x808,p384_montjadd_alt_mc,th)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
   `read X2 s`;
   `read(memory :> bytes(read X2 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X2 s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read X2 s) (word 96),8 * 6)) s`;
   `pc + 0x808`; `read SP s`; `read X30 s`];;

let LOCAL_JDOUBLE_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory]
       P384_MONTJDOUBLE_ALT_SUBROUTINE_CORRECT) in
  ARM_SUBROUTINE_SIM_TAC
   (dm_mc',P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x4b1c,p384_montjdouble_alt_mc,th)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
   `pc + 0x4b1c`; `read SP s`; `read X30 s`];;

let LOCAL_JMIXADD_STRONG_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory]
       P384_MONTJMIXADD_ALT_STRONG_SUBROUTINE_LEMMA) in
  ARM_SUBROUTINE_SIM_TAC
   (dm_mc',P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x6d78,p384_montjmixadd_alt_mc,th)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 48),8 * 6)) s,
    read(memory :> bytes(word_add (read X1 s) (word 96),8 * 6)) s`;
   `read X2 s`;
   `read(memory :> bytes(read X2 s,8 * 6)) s,
    read(memory :> bytes(word_add (read X2 s) (word 48),8 * 6)) s`;
   `pc + 0x6d78`; `read SP s`; `read X30 s`];;

let LOCAL_MONTINV_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dm_mc',P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x9c48,bignum_montinv_p384_mc,BIGNUM_MONTINV_P384_SUBROUTINE_CORRECT)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 6)) s`;
   `pc + 0x9c48`; `read SP s`; `read X30 s`];;

let LOCAL_MONTMUL_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dm_mc',P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0xb028,bignum_montmul_p384_alt_mc,
    BIGNUM_MONTMUL_P384_ALT_SUBROUTINE_CORRECT)
  [`read X0 s`; `read X1 s`; `read X2 s`;
   `read(memory :> bytes(read X1 s,8 * 6)) s`;
   `read(memory :> bytes(read X2 s,8 * 6)) s`;
   `pc + 0xb028`; `read SP s`; `read X30 s`];;

let WORD_JSHL_1 = prove
 (`!n. n < 64 ==> word_jshl (word 1:int64) (word n) = word(2 EXP n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_jshl; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 64 ==> n < 2 EXP 64`] THEN
  REWRITE_TAC[word_shl; VAL_WORD_1; MULT_CLAUSES]);;

let WORD_SUB_LE = prove
 (`!x y. y <= x ==> word_sub (word x) (word y):N word = word(x - y)`,
  SIMP_TAC[WORD_SUB]);;

let READ_MEMORY_BYTES_STEP = prove
 (`!a i s. read (memory :> bytes(a,i+1)) s =
           read (memory :> bytes(a,i)) s +
           2 EXP (8 * i) * val(read (memory :> bytes8 (word_add a (word i))) s)`,
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE]);;

let WORD_USHR_WORD_SMALL = prove
 (`!n k. n < 2 EXP 64 ==> word_ushr (word n:int64) k = word(n DIV 2 EXP k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN ASM_SIMP_TAC[MOD_LT] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  TRANS_TAC LET_TRANS `n:num` THEN ASM_REWRITE_TAC[DIV_LE]);;

let WORD_SHL_WORD_SMALL = prove
 (`!n k. n < 2 EXP 64 ==> word_shl (word n:int64) k = word(2 EXP k * n)`,
  SIMP_TAC[word_shl; VAL_WORD; DIMINDEX_64; MOD_LT; MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Helper lemmas for the body of the recoding loop.                          *)
(* ------------------------------------------------------------------------- *)

let DMUL_VAL_WORD_AND_1 = prove
 (`!x. val (word_and (word x) (word 1):int64) = 0 <=> ~ODD x`,
  GEN_TAC THEN REWRITE_TAC[WORD_AND_1; BIT_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0; VAL_WORD_1; ARITH_EQ]);;

let DMUL_WORD_AND_POW2_WIN = prove
 (`!w x. 1 <= w /\ w <= 64 /\ x < 2 EXP w
         ==> word_and (word x) (word (2 EXP (w - 1))):int64 =
             word(if 2 EXP (w - 1) <= x then 2 EXP (w - 1) else 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_AND_POW2; BIT_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= w /\ w <= 64 ==> w - 1 < 64`] THEN
  SUBGOAL_THEN `x DIV 2 EXP (w - 1) = if 2 EXP (w - 1) <= x then 1 else 0`
  SUBST1_TAC THENL
   [COND_CASES_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `x - 2 EXP (w - 1)` THEN
      SUBGOAL_THEN `2 EXP w = 2 * 2 EXP (w - 1)` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC];
    COND_CASES_TAC THEN REWRITE_TAC[BITVAL_CLAUSES; ARITH; MULT_CLAUSES]]);;

let DMUL_ODD_BIGDIGIT = prove
 (`!k j. ODD(bigdigit k (j DIV 64) DIV 2 EXP (j MOD 64)) <=>
         ODD(k DIV 2 EXP j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bigdigit] THEN
  MP_TAC(SPECL [`j:num`; `64`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
  SUBGOAL_THEN `2 EXP 64 = 2 EXP (j MOD 64) * 2 EXP (64 - j MOD 64)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD] THEN
  REWRITE_TAC[ODD_MOD_POW2; DIV_DIV; GSYM EXP_ADD] THEN
  ASM_SIMP_TAC[ARITH_RULE `r < 64 ==> ~(64 - r = 0)`] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let DMUL_RECODE_BIT = prove
 (`!k j. j < 2 EXP 64
         ==> word_and (word_jushr (word (bigdigit k (j DIV 64)):int64)
                                  (word j))
                      (word 1) =
             word(bitval(ODD(k DIV 2 EXP j)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_jushr; WORD_AND_1; BIT_WORD_USHR; BIT_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_LT_EQ; ARITH_EQ; DMUL_ODD_BIGDIGIT] THEN
  REWRITE_TAC[WORD_BITVAL]);;

let DMUL_RECODE_WIN = prove
 (`!w k i.
        2 <= w /\ w <= 8 /\ i < 385
        ==> word_add
             (if ~(val (word_and (word (wnaf_win w k i)) (word 1):int64) = 0)
              then word_and (word (wnaf_win w k i)) (word (2 EXP (w - 1)))
              else word_ushr (word (wnaf_win w k i)) 1)
             (word_and
               (word_sub (word 0)
                 (word_and (word_jushr (word (bigdigit k ((i + w) DIV 64)))
                                       (word (i + w)))
                           (word 1)))
               (word (2 EXP (w - 1)))) =
            word (wnaf_win w k (i + 1)):int64`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DMUL_RECODE_BIT;
               ARITH_RULE `i < 385 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
  REWRITE_TAC[WORD_SUB_LZERO; WORD_AND_MASK; DMUL_VAL_WORD_AND_1] THEN
  REWRITE_TAC[GSYM ADD1; wnaf_win; GSYM BITVAL_ODD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] WNAF_WIN_BOUND) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ODD(wnaf_win w k i)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THENL
   [ASM_SIMP_TAC[DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
                 ARITH_RULE `w <= 8 ==> w <= 64`];
    SUBGOAL_THEN `wnaf_win w k i < 2 EXP 64` ASSUME_TAC THENL
     [TRANS_TAC LET_TRANS `2 EXP w` THEN ASM_REWRITE_TAC[LT_EXP] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[WORD_USHR_WORD_SMALL; EXP_1]]] THEN
  ASM_CASES_TAC `ODD(k DIV 2 EXP (i + w))` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[WORD_ADD]);;

let DMUL_RECODE_DIGIT = prove
 (`!w k i.
        2 <= w /\ w <= 8
        ==> (if ~(val (word_and (word (wnaf_win w k i)) (word 1):int64) = 0)
             then word_sub (word (wnaf_win w k i))
                   (word_shl (word_and (word (wnaf_win w k i))
                                       (word (2 EXP (w - 1)))) 1)
             else word 0) = iword(wnaf_digit w k i):int64`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DMUL_VAL_WORD_AND_1; wnaf_digit] THEN
  ASM_CASES_TAC `ODD(wnaf_win w k i)` THEN ASM_REWRITE_TAC[GSYM WORD_IWORD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
               ARITH_RULE `w <= 8 ==> w <= 64`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `2 EXP (w - 1) < 2 EXP 64` ASSUME_TAC THENL
     [REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[WORD_SHL_WORD_SMALL] THEN REWRITE_TAC[GSYM EXP_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= w ==> 1 + (w - 1) = w`] THEN
    REWRITE_TAC[INT_OF_NUM_POW; IWORD_INT_SUB; GSYM WORD_IWORD];
    REWRITE_TAC[WORD_SHL_0; WORD_SUB_0; GSYM WORD_IWORD]]);;

let DMUL_ZF_385 = prove
 (`!i. i < 385
       ==> (val (word_add (word i) (word 18446744073709551232):int64) = 0 <=>
            i + 1 = 385)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < 385 ==> i < 18446744073709551616`] THEN
  ASM_CASES_TAC `i = 384` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `i < 385 /\ ~(i = 384) ==> i + 18446744073709551232 < 18446744073709551616`] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics for memory safety. The function is not constant-time, so as for   *)
(* the VARIABLE_TIME rejection sampling functions we prove memory safety     *)
(* alone, i.e. postconditions of the form                                    *)
(*                                                                           *)
(*   exists e2. read events s = APPEND e2 e /\ memaccess_inbounds e2 R W     *)
(*                                                                           *)
(* without the usual e2 = f_events ... part. At the end of a segment the     *)
(* event trace is a nest of CONS and APPEND ending in the initial trace e,   *)
(* each APPENDed variable coming from a subroutine with its own              *)
(* memaccess_inbounds assumption. DMUL_E2_WITNESS e tm finds the prefix of   *)
(* such a trace tm before e.                                                 *)
(* ------------------------------------------------------------------------- *)

let DMUL_E2_WITNESS =
  let rec conses t =
    if is_cons t then let h,t' = dest_cons t in let hs,r = conses t' in h::hs,r
    else [],t in
  fun e tm ->
    let ty = type_of e in
    let rec pre t =
      if t = e then mk_const("NIL",[hd(snd(dest_type ty)),aty]) else
      let hs,r = conses t in
      if hs <> [] then
        let l = mk_list(hs,type_of(hd hs)) in
        if r = e then l else list_mk_icomb "APPEND" [l; pre r]
      else
        match t with
          Comb(Comb(Const("APPEND",_),a),t') ->
            if t' = e then a else list_mk_icomb "APPEND" [a; pre t']
        | _ -> failwith "DMUL_E2_WITNESS" in
    pre tm;;

(* Discharge memaccess_inbounds for one piece of such a prefix: a variable
   from a subroutine via its own memaccess_inbounds assumption and region
   containment, or a concrete list of events. *)

let DMUL_MEMACCESS_VAR_TAC:tactic = fun (asl,w) ->
  let v = hd(snd(strip_comb w)) in
  if not (is_var v) then failwith "DMUL_MEMACCESS_VAR_TAC" else
  let th = snd(find (fun (_,th) ->
     let c = concl th in
     try let f,a = strip_comb c in
         fst(dest_const f) = "memaccess_inbounds" && hd a = v
     with Failure _ -> false) asl) in
  (MP_TAC th THEN MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
   DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) (asl,w);;

let DMUL_MEMACCESS_PIECE_TAC =
  DMUL_MEMACCESS_VAR_TAC ORELSE
  (DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) ORELSE
  (REWRITE_TAC[memaccess_inbounds; memaccess_inbounds_def;
               ALL; EX; FST; SND] THEN
   REPEAT CONJ_TAC THEN
   REPEAT ((DISJ1_TAC THEN CONTAINED_ASM_TAC) ORELSE DISJ2_TAC ORELSE
           CONTAINED_ASM_TAC) THEN NO_TAC);;

(* Prove  exists e2. E = APPEND e2 e /\ memaccess_inbounds e2 R W. *)

let DMUL_DISCHARGE_MEMSAFE_TAC:tactic =
  fun (asl,w) ->
    let v,bod = dest_exists w in
    let eqn = lhand bod in
    let etm = rand(rand eqn) and evs = lhs eqn in
    let wit = DMUL_E2_WITNESS etm evs in
    (EXISTS_TAC wit THEN CONJ_TAC THENL
      [REWRITE_TAC[APPEND; GSYM APPEND_ASSOC];
       REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
       DMUL_MEMACCESS_PIECE_TAC]) (asl,w);;

(* Prove the event-trace conjunct of a goal (e.g. of a loop invariant) on
   its own and rewrite it away. *)

let DMUL_MEMSAFE_CONJ_TAC:tactic =
  let evty = `:(uarch_event)list` in
  fun (asl,w) ->
    let x = find (fun c -> is_exists c && type_of(fst(dest_exists c)) = evty)
                 (conjuncts w) in
    (SUBGOAL_THEN x MP_TAC THENL
      [DMUL_DISCHARGE_MEMSAFE_TAC;
       DISCH_THEN(fun th -> REWRITE_TAC[th])]) (asl,w);;

(* Break up the event-trace assumption from a loop invariant. *)

let DMUL_STRIP_EVENTS_TAC =
  let evty = `:(uarch_event)list` in
  FIRST_X_ASSUM(fun th ->
    let tm = concl th in
    if is_exists tm && type_of(fst(dest_exists tm)) = evty then
      CHOOSE_THEN (CONJUNCTS_THEN ASSUME_TAC) th
    else NO_TAC);;

let DMUL_MS_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DMUL_DISCHARGE_MEMSAFE_TAC;;

let DMUL_EVENTUALLY_MONO = prove
 (`!(step:A->A->bool) P Q s.
        (!s. P s ==> Q s) ==> eventually step P s ==> eventually step Q s`,
  MESON_TAC[EVENTUALLY_MONO]);;

(* ------------------------------------------------------------------------- *)
(* The local wNAF recoding subroutine. Its functional correctness and memory *)
(* safety are proved together, since the memory safety of the table lookups  *)
(* in the main loop depends on the digits; the plain correctness form        *)
(* follows.                                                                  *)
(* ------------------------------------------------------------------------- *)

let DMUL_LOCAL_RECODE_MEMSAFE = prove
 (`!out sc w k pc tables returnaddress e.
        2 <= w /\ w <= 8 /\ k < 2 EXP 384 /\
        nonoverlapping (out,385) (word pc,0xb474) /\
        nonoverlapping (out,385) (sc,56)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
                  read PC s = word(pc + 0x604) /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,7) s = k /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,385)) s = wnaf_bytes w k 385 /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [sc,56; out,385] [out,385])
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,385)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_WHILE_PUP_TAC `385` `pc + 0x624` `pc + 0x668`
   `\i s. (read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
           read X5 s = word(2 EXP (w - 1)) /\
           read X7 s = word(wnaf_win w k i) /\ read X8 s = word i /\
           read X30 s = returnaddress /\
           read (memory :> bytes(sc,56)) s = k /\
           read (memory :> bytes(out,i)) s = wnaf_bytes w k i /\
           (exists ea. read events s = APPEND ea e /\
                       memaccess_inbounds ea [sc,56; out,385] [out,385])) /\
          (read ZF s <=> i = 385)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes64 sc) s0 = word(bigdigit k 0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `56 = 8 * 7`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; WORD_VAL];
      ALL_TAC] THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    DMUL_MEMSAFE_CONJ_TAC THEN
    ASM_SIMP_TAC[WORD_JSHL_1; ARITH_RULE `w <= 8 ==> w < 64 /\ w - 1 < 64`;
                 WORD_SUB_LE; ARITH_RULE `2 <= w ==> 1 <= w`; LE_1; EXP_EQ_0;
                 ARITH_EQ; WORD_AND_MASK_WORD; wnaf_win; VAL_WORD_BIGDIGIT] THEN
    REWRITE_TAC[wnaf_bytes; bigdigit; MULT_CLAUSES; EXP; DIV_1] THEN
    ASM_SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `w <= 8 ==> MIN 64 w = w`];

    (*** Loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[READ_MEMORY_BYTES_STEP] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--9) THEN
    SUBGOAL_THEN `read X13 s9:int64 = word((i + w) DIV 64)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
      ASM_SIMP_TAC[WORD_USHR_WORD_SMALL;
                   ARITH_RULE `i < 385 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
      CONV_TAC NUM_REDUCE_CONV;
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read X13 s9 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word((i + w) DIV 64):int64) = (i + w) DIV 64`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 385` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(i + w) DIV 64 < 7` ASSUME_TAC THENL
     [UNDISCH_TAC `i < 385` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes64 (word_add sc (word(8 * ((i + w) DIV 64))))) s9 =
      word(bigdigit k ((i + w) DIV 64))`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `56 = 8 * 7`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 385 /\ w <= 8 ==> (i + w) DIV 64 < 7`] THEN
      REWRITE_TAC[WORD_VAL];
      ALL_TAC] THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (10--10) THEN
    SUBGOAL_THEN `read X12 s10:int64 = word(i + w)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD];
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read X12 s10 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 385` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (11--17) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC THEN
    ASM_SIMP_TAC[DMUL_RECODE_WIN; DMUL_RECODE_DIGIT; DMUL_ZF_385] THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1; wnaf_bytes] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
                MOD_MOD_EXP_MIN] THEN
    CONV_TAC NUM_REDUCE_CONV;

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit ***)

    REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC]);;

let DMUL_LOCAL_RECODE_CORRECT = prove
 (`!out sc w k pc tables returnaddress.
        2 <= w /\ w <= 8 /\ k < 2 EXP 384 /\
        nonoverlapping (out,385) (word pc,0xb474) /\
        nonoverlapping (out,385) (sc,56)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
                  read PC s = word(pc + 0x604) /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,7) s = k)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,385)) s = wnaf_bytes w k 385)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,385)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`out:int64`; `sc:int64`; `w:num`; `k:num`; `pc:num`;
                `tables:num`; `returnaddress:int64`; `read events s`]
         DMUL_LOCAL_RECODE_MEMSAFE) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DMUL_EVENTUALLY_MONO THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Mathematical lemmas for the checked addition.                             *)
(* ------------------------------------------------------------------------- *)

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

let DMUL_REPRESENTS2_SIGNED = prove
 (`!E tx ty neg.
        E IN group_carrier p384_group /\ represents2_p384 E (tx,ty)
        ==> (if neg then group_inv p384_group E else E)
            IN group_carrier p384_group /\
            represents2_p384 (if neg then group_inv p384_group E else E)
                             (tx,if neg then p_384 - ty else ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BOOL_CASES_TAC `neg:bool` THEN
  ASM_SIMP_TAC[GROUP_INV] THEN MATCH_MP_TAC REPRESENTS2_P384_NEG THEN
  ASM_MESON_TAC[P384_REPRESENTS2_Y_NONZERO]);;

let DMUL_MONTMUL_DECODE = prove
 (`!a b. montgomery_decode(384,p_384)
           ((inverse_mod p_384 (2 EXP 384) * a * b) MOD p_384) =
         ring_mul (integer_mod_ring p_384)
           (montgomery_decode(384,p_384) a) (montgomery_decode(384,p_384) b)`,
  REWRITE_TAC[montgomery_decode; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let DMUL_DECODE_INJ = prove
 (`!a b. a < p_384 /\ b < p_384
         ==> (montgomery_decode(384,p_384) a = montgomery_decode(384,p_384) b <=>
              a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  REWRITE_TAC[montgomery_decode; INT_REM_EQ] THEN
  DISCH_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p_384` THEN
  ASM_REWRITE_TAC[num_congruent] THEN
  MP_TAC P384_INVERSE_R THEN REWRITE_TAC[num_congruent] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INTEGER_RULE);;

let DMUL_DECODE_EQ_0 = prove
 (`!a. a < p_384 ==> (montgomery_decode(384,p_384) a = &0 <=> a = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `0`] DMUL_DECODE_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_384] THEN ARITH_TAC;
                  DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[montgomery_decode; MULT_CLAUSES; INT_REM_ZERO]);;

let DMUL_RING_CHAR_2 = prove
 (`~(ring_char (integer_mod_ring p_384) divides 2)`,
  REWRITE_TAC[INTEGER_MOD_RING_CHAR; p_384] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let DMUL_FIELD_LEMMA_A = prove
 (`!f Y Z y':A.
        field f /\ Y IN ring_carrier f /\ Z IN ring_carrier f /\
        y' IN ring_carrier f /\ ~(Z = ring_0 f) /\
        ring_div f Y (ring_pow f Z 3) = y'
        ==> ring_mul f y' (ring_mul f (ring_mul f Z Z) Z) = Y`,
  FIELD_TAC);;

let DMUL_FIELD_LEMMA_B = prove
 (`!f Y Z y':A.
        field f /\ Y IN ring_carrier f /\ Z IN ring_carrier f /\
        y' IN ring_carrier f /\ ~(Z = ring_0 f) /\ ~(y' = ring_0 f) /\
        ~(ring_char f divides 2) /\
        ring_div f Y (ring_pow f Z 3) = ring_neg f y'
        ==> ~(ring_mul f y' (ring_mul f (ring_mul f Z Z) Z) = Y)`,
  FIELD_TAC THEN ASM_REWRITE_TAC[]);;

let DMUL_ADDCHK_COMPARE = prove
 (`!Q E x y z tx ty zz2 zz3 v.
        E IN group_carrier p384_group /\
        represents_p384 Q (x,y,z) /\ represents2_p384 E (tx,ty) /\
        zz2 = (inverse_mod p_384 (2 EXP 384) * z * z) MOD p_384 /\
        zz3 = (inverse_mod p_384 (2 EXP 384) * zz2 * z) MOD p_384 /\
        v = (inverse_mod p_384 (2 EXP 384) * ty * zz3) MOD p_384
        ==> (Q = E ==> v = y) /\
            (Q = group_inv p384_group E ==> ~(v = y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ty = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[P384_REPRESENTS2_Y_NONZERO]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[represents_p384; represents2_p384;
                              tripled; paired]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  SUBGOAL_THEN `v < p_384` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ] THEN REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`v:num`; `y:num`] DMUL_DECODE_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `~(montgomery_decode(384,p_384) ty = ring_0 (integer_mod_ring p_384))`
  MP_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; DMUL_DECODE_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[DMUL_MONTMUL_DECODE] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rand o concl))) THEN
  REWRITE_TAC[P384_GROUP; weierstrass_neg; weierstrass_of_jacobian] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  STRIP_TAC THEN CONJ_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC DMUL_FIELD_LEMMA_A; MATCH_MP_TAC DMUL_FIELD_LEMMA_B] THEN
  ASM_REWRITE_TAC[MONTGOMERY_DECODE_IN_CARRIER; FIELD_INTEGER_MOD_RING;
                  PRIME_P384; DMUL_RING_CHAR_2]);;

let DMUL_ADDCHK_EQ = prove
 (`!Q E x y z tx ty t1 t2 zz2 zz3 v.
        Q IN group_carrier p384_group /\ E IN group_carrier p384_group /\
        represents_p384 Q (x,y,z) /\ represents2_p384 E (tx,ty) /\
        (~(Q = E) ==> represents_p384 (group_mul p384_group Q E) (t1,t2,0)) /\
        zz2 = (inverse_mod p_384 (2 EXP 384) * z * z) MOD p_384 /\
        zz3 = (inverse_mod p_384 (2 EXP 384) * zz2 * z) MOD p_384 /\
        v = (inverse_mod p_384 (2 EXP 384) * ty * zz3) MOD p_384
        ==> (Q = E <=> v = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `E:(int#int)option`; `x:num`; `y:num`;
                `z:num`; `tx:num`; `ty:num`; `zz2:num`; `zz3:num`; `v:num`]
         DMUL_ADDCHK_COMPARE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> q) ==> (p ==> r) /\ (q ==> ~r) ==> (p <=> r)`) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REPRESENTS_P384_EQ_NONE) THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 P384_GROUP))] THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Word-level helper lemmas for simulating the checked addition.             *)
(* ------------------------------------------------------------------------- *)

let DMUL_ADDCHK_SIGN = prove
 (`!neg idx.
        idx < 32
        ==> (ival(word_sub (if neg then word_neg (word (2 * idx + 1))
                            else word (2 * idx + 1)) (word 0):int64) < &0 <=>
             neg)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  BOOL_CASES_TAC `neg:bool` THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let DMUL_ADDCHK_ABS = prove
 (`!neg idx.
        idx < 32
        ==> (if ~(ival(word_sub (if neg then word_neg (word (2 * idx + 1))
                                 else word (2 * idx + 1)) (word 0):int64) < &0)
             then (if neg then word_neg (word (2 * idx + 1))
                   else word (2 * idx + 1))
             else word_neg (if neg then word_neg (word (2 * idx + 1))
                            else word (2 * idx + 1))) = word(2 * idx + 1)`,
  SIMP_TAC[DMUL_ADDCHK_SIGN] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[WORD_NEG_NEG]);;

let DMUL_ADDCHK_OFFSET = prove
 (`!idx. idx < 32
         ==> word_shl (word_add (word_ushr (word(2 * idx + 1)) 1)
                                (word_shl (word_ushr (word (2 * idx + 1)) 1) 1))
                      5:int64 =
             word(96 * idx)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV);;

let DMUL_OR6_EQ_0 = prove
 (`!a b c d e f:int64.
     val(word_or (word_or (word_or a b) (word_or c d)) (word_or e f)) = 0 <=>
     bignum_of_wordlist [a;b;c;d;e;f] = 0`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
  CONV_TAC TAUT);;

let PC_REWRITE_TAC n ths =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  let pat = vsubst [s,`s:armstate`] `read PC s = a` in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE ths o
    check (can (term_match [] pat) o concl));;

let EXPAND_WL_TAC v =
  FIRST_ASSUM(SUBST1_TAC o SYM o
    check (can (term_match [v] (mk_eq(`bignum_of_wordlist l`,v))) o concl));;

let DMUL_XOR6_EQ_0 = prove
 (`!a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5:int64.
    val(word_or (word_or (word_or (word_xor a0 b0) (word_xor a1 b1))
                         (word_or (word_xor a2 b2) (word_xor a3 b3)))
                (word_or (word_xor a4 b4) (word_xor a5 b5))) = 0 <=>
    bignum_of_wordlist [a0;a1;a2;a3;a4;a5] =
    bignum_of_wordlist [b0;b1;b2;b3;b4;b5]`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; WORD_XOR_EQ_0; BIGNUM_OF_WORDLIST_EQ] THEN
  CONV_TAC TAUT);;

let DMUL_MONTMUL_BOUND = prove
 (`!a b. a <= p_384 /\ b <= p_384 ==> a * b <= 2 EXP 384 * p_384`,
  REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `p_384 * p_384` THEN
  ASM_SIMP_TAC[LE_MULT2] THEN REWRITE_TAC[LE_MULT_RCANCEL; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let DMUL_MOD_P384_LE = prove
 (`!n. n MOD p_384 <= p_384`,
  GEN_TAC THEN MATCH_MP_TAC LT_IMP_LE THEN
  REWRITE_TAC[MOD_LT_EQ; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let DMUL_ADDCHK_EQ_COND = prove
 (`!Q E x y z tx ty t1 t2 zz2 zz3 v.
        Q IN group_carrier p384_group /\ E IN group_carrier p384_group /\
        represents_p384 Q (x,y,z) /\ represents2_p384 E (tx,ty) /\
        (~(Q = E) ==> represents_p384 (group_mul p384_group Q E) (t1,t2,0)) /\
        (z * z <= 2 EXP 384 * p_384
         ==> zz2 = (inverse_mod p_384 (2 EXP 384) * z * z) MOD p_384) /\
        (zz2 * z <= 2 EXP 384 * p_384
         ==> zz3 = (inverse_mod p_384 (2 EXP 384) * zz2 * z) MOD p_384) /\
        (ty * zz3 <= 2 EXP 384 * p_384
         ==> v = (inverse_mod p_384 (2 EXP 384) * ty * zz3) MOD p_384)
        ==> (Q = E <=> v = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `z < p_384 /\ ty < p_384` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[represents_p384; represents2_p384;
                                tripled; paired]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `zz2 = (inverse_mod p_384 (2 EXP 384) * z * z) MOD p_384`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC DMUL_MONTMUL_BOUND THEN
    ASM_SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `zz3 = (inverse_mod p_384 (2 EXP 384) * zz2 * z) MOD p_384`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC DMUL_MONTMUL_BOUND THEN
    ASM_REWRITE_TAC[DMUL_MOD_P384_LE] THEN ASM_SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `v = (inverse_mod p_384 (2 EXP 384) * ty * zz3) MOD p_384`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC DMUL_MONTMUL_BOUND THEN
    ASM_REWRITE_TAC[DMUL_MOD_P384_LE] THEN ASM_SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC DMUL_ADDCHK_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `z:num`; `tx:num`; `ty:num`; `t1:num`; `t2:num`;
    `zz2:num`; `zz3:num`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local checked mixed addition subroutine. Stack convention as in the   *)
(* main correctness theorem: the region is (stackpointer,928) and the call-  *)
(* time SP is stackpointer + 448, so the accumulator is at stackpointer +    *)
(* 448 and after the push of X30 the SP is stackpointer + 432.               *)
(* ------------------------------------------------------------------------- *)

let DMUL_ADDCHK_PRELUDE_TAC =
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`Q:(int#int)option`; `E:(int#int)option`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ty < p_384` ASSUME_TAC THENL
   [UNDISCH_TAC `represents2_p384 E (tx,ty)` THEN
    SIMP_TAC[represents2_p384; paired];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o C MATCH_MP (ASSUME `ty < p_384`)) THEN
  MP_TAC(SPECL [`E:(int#int)option`; `tx:num`; `ty:num`; `neg:bool`]
         DMUL_REPRESENTS2_SIGNED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`Q:(int#int)option`; `if neg then group_inv p384_group E else E`] o
   check (fun th -> is_forall (concl th) &&
                    length(fst(strip_forall(concl th))) = 2)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let DMUL_ADDCHK_EQ_TAC =
  MP_TAC(SPECL
   [`Q:(int#int)option`; `if neg then group_inv p384_group E else E`;
    `x:num`; `y:num`; `z:num`; `tx:num`; `if neg then p_384 - ty else ty`;
    `bignum_of_wordlist [ax_0; ax_1; ax_2; ax_3; ax_4; ax_5]`;
    `bignum_of_wordlist [ay_0; ay_1; ay_2; ay_3; ay_4; ay_5]`;
    `bignum_of_wordlist [zza_0; zza_1; zza_2; zza_3; zza_4; zza_5]`;
    `bignum_of_wordlist [zzb_0; zzb_1; zzb_2; zzb_3; zzb_4; zzb_5]`;
    `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3; vv_4; vv_5]`]
   DMUL_ADDCHK_EQ_COND) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

let DMUL_LOCAL_ADDCHK_CORRECT = prove
 (`!tab d idx tx ty x y z pc tables stackpointer returnaddress.
        aligned 16 stackpointer /\ idx < 32 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,928) (word pc,0xb474) /\
        nonoverlapping (stackpointer,928) (word_add tab (word(96 * idx)),96)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
                  read PC s = word(pc + 0x670) /\
                  read SP s = word_add stackpointer (word 448) /\
                  read X30 s = returnaddress /\
                  read X0 s = tab /\ read X1 s = iword d /\
                  bignum_from_memory (word_add tab (word(96 * idx)),6) s = tx /\
                  bignum_from_memory (word_add tab (word(96 * idx + 48)),6) s = ty /\
                  bignum_triple_from_memory
                    (word_add stackpointer (word 448),6) s = (x,y,z))
             (\s. read PC s = returnaddress /\
                  !Q E. Q IN group_carrier p384_group /\
                        represents_p384 Q (x,y,z) /\
                        E IN group_carrier p384_group /\
                        represents2_p384 E (tx,ty)
                        ==> represents_p384
                              (group_mul p384_group Q
                                 (if d < &0 then group_inv p384_group E else E))
                              (bignum_triple_from_memory
                                 (word_add stackpointer (word 448),6) s))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
              MAYCHANGE [memory :> bytes(stackpointer,928)])`,

  (*** Initial normalization, SP preservation ***)

  REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `iword d:int64 =
    (if d < &0 then word_neg(word(2 * idx + 1)) else word(2 * idx + 1))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_ARITH `~(&n:int < &0)`;
                prove(`!i. --(&(2 * i + 1)):int < &0`,
                      REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT] THEN ARITH_TAC)] THEN
    REWRITE_TAC[IWORD_INT_NEG; GSYM WORD_IWORD];
    FIRST_X_ASSUM(K ALL_TAC o check (is_disj o concl))] THEN
  SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add tab (word(96 * idx + 48)):int64 =
    word_add (word_add tab (word(96 * idx))) (word 48)`] THEN
  ABBREV_TAC `ent = word_add tab (word(96 * idx)):int64` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN

  (*** Push, pointer computation, copy of x, conditional negation of y ***)

  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "tx_" `read (memory :> bytes (ent,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "ty_"
   `read (memory :> bytes (word_add ent (word 48),8 * 6)) s0` THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--6) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[DMUL_ADDCHK_ABS; DMUL_ADDCHK_OFFSET; ASSUME `idx < 32`] o
    check (can (term_match [] `read X0 s6 = a`) o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `word_add tab (word (96 * idx)) = ent`]) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (7--15) THEN
  ARM_ACCSTEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC
   [17;19;21;23;24;25] (16--25) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (26--26) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[DMUL_ADDCHK_SIGN; ASSUME `idx < 32`] o
    check (can (term_match [] `read NF s26 <=> a`) o concl)) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (27--39) THEN

  (*** The mixed addition and the test of its z coordinate ***)

  ABBREV_TAC `tyy = bignum_of_wordlist
   [if neg then sum_s17 else ty_0; if neg then sum_s19 else ty_1;
    if neg then sum_s21 else ty_2; if neg then sum_s23 else ty_3;
    if neg then sum_s24 else ty_4; if neg then sum_s25 else ty_5]` THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 736),8 * 6)) s39 = tx /\
    read (memory :> bytes (word_add stackpointer (word 784),8 * 6)) s39 = tyy`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  LOCAL_JMIXADD_STRONG_TAC 40 THEN
  BIGNUM_LDIGITIZE_TAC "ax_"
   `read (memory :> bytes (word_add stackpointer (word 592),8 * 6)) s40` THEN
  BIGNUM_LDIGITIZE_TAC "ay_"
   `read (memory :> bytes (word_add stackpointer (word 640),8 * 6)) s40` THEN
  BIGNUM_LDIGITIZE_TAC "az_"
   `read (memory :> bytes (word_add stackpointer (word 688),8 * 6)) s40` THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (41--49) THEN

  (*** Characterize the conditionally negated y coordinate ***)

  SUBGOAL_THEN `ty < p_384 ==> tyy = (if neg then p_384 - ty else ty)`
  ASSUME_TAC THENL
   [EXPAND_WL_TAC `tyy:num` THEN EXPAND_WL_TAC `ty:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `2 EXP 384` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[p_384] THEN ARITH_TAC;
      BOUNDER_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE;
      ASSUME `bignum_of_wordlist [ty_0; ty_1; ty_2; ty_3; ty_4; ty_5] < p_384`] THEN
    REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
    REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** Case split on the z coordinate of the sum ***)

  PC_REWRITE_TAC 49 [DMUL_OR6_EQ_0] THEN
  ASM_CASES_TAC `bignum_of_wordlist [az_0; az_1; az_2; az_3; az_4; az_5] = 0` THENL
   [PC_REWRITE_TAC 49
     [ASSUME `bignum_of_wordlist [az_0; az_1; az_2; az_3; az_4; az_5] = 0`] THEN

    (*** Zero z: compute y' * z^3 and compare it with y ***)

    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (50--53) THEN
    LOCAL_MONTMUL_TAC 54 THEN
    BIGNUM_LDIGITIZE_TAC "zza_"
     `read (memory :> bytes (word_add stackpointer (word 832),8 * 6)) s54` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (55--58) THEN
    SUBGOAL_THEN
     `read (memory :> bytes (word_add stackpointer (word 832),8 * 6)) s58 =
      bignum_of_wordlist [zza_0; zza_1; zza_2; zza_3; zza_4; zza_5]`
    ASSUME_TAC THENL
     [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    LOCAL_MONTMUL_TAC 59 THEN
    BIGNUM_LDIGITIZE_TAC "zzb_"
     `read (memory :> bytes (word_add stackpointer (word 880),8 * 6)) s59` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (60--63) THEN
    SUBGOAL_THEN
     `read (memory :> bytes (word_add stackpointer (word 880),8 * 6)) s63 =
      bignum_of_wordlist [zzb_0; zzb_1; zzb_2; zzb_3; zzb_4; zzb_5]`
    ASSUME_TAC THENL
     [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    LOCAL_MONTMUL_TAC 64 THEN
    BIGNUM_LDIGITIZE_TAC "vv_"
     `read (memory :> bytes (word_add stackpointer (word 832),8 * 6)) s64` THEN
    BIGNUM_LDIGITIZE_TAC "y_"
     `read (memory :> bytes (word_add stackpointer (word 496),8 * 6)) s64` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (65--82) THEN
    PC_REWRITE_TAC 82 [DMUL_XOR6_EQ_0;
      ASSUME `bignum_of_wordlist [y_0; y_1; y_2; y_3; y_4; y_5] = y`] THEN
    ASM_CASES_TAC
     `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3; vv_4; vv_5] = y` THENL
     [PC_REWRITE_TAC 82 [ASSUME
       `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3; vv_4; vv_5] = y`] THEN

      (*** Equal: the points coincide so double the accumulator ***)

      ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (83--85) THEN
      SUBGOAL_THEN
       `read (memory :> bytes (word_add stackpointer (word 496),8 * 6)) s85 = y`
      ASSUME_TAC THENL
       [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      LOCAL_JDOUBLE_TAC 86 THEN
      BIGNUM_LDIGITIZE_TAC "dx_"
       `read (memory :> bytes (word_add stackpointer (word 448),8 * 6)) s86` THEN
      BIGNUM_LDIGITIZE_TAC "dy_"
       `read (memory :> bytes (word_add stackpointer (word 496),8 * 6)) s86` THEN
      BIGNUM_LDIGITIZE_TAC "dz_"
       `read (memory :> bytes (word_add stackpointer (word 544),8 * 6)) s86` THEN
      ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (87--89) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      DMUL_ADDCHK_PRELUDE_TAC THEN DMUL_ADDCHK_EQ_TAC THEN
      SUBGOAL_THEN `Q = (if neg then group_inv p384_group E else E)`
       (SUBST1_TAC o SYM) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> is_forall (concl th) &&
                         length(fst(strip_forall(concl th))) = 1)) THEN
      ASM_REWRITE_TAC[];

      PC_REWRITE_TAC 82 [ASSUME
       `~(bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3; vv_4; vv_5] = y)`] THEN

      (*** Not equal: the points are negatives, copy the zero sum ***)

      ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (83--102) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      DMUL_ADDCHK_PRELUDE_TAC THEN DMUL_ADDCHK_EQ_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> is_imp(concl th) && is_neg(lhand(concl th)))) THEN
      ASM_REWRITE_TAC[]];

    PC_REWRITE_TAC 49
     [ASSUME `~(bignum_of_wordlist [az_0; az_1; az_2; az_3; az_4; az_5] = 0)`] THEN

    (*** Nonzero z: the points were distinct, copy the sum ***)

    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (50--69) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`Q:(int#int)option`; `E:(int#int)option`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ty < p_384` ASSUME_TAC THENL
     [UNDISCH_TAC `represents2_p384 E (tx,ty)` THEN
      SIMP_TAC[represents2_p384; paired];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o C MATCH_MP (ASSUME `ty < p_384`)) THEN
    MP_TAC(SPECL [`E:(int#int)option`; `tx:num`; `ty:num`; `neg:bool`]
           DMUL_REPRESENTS2_SIGNED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`Q:(int#int)option`; `if neg then group_inv p384_group E else E`] o
     check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Group algebra for the main loop step and the simulation tactics for the   *)
(* local recoding and checked addition subroutines.                          *)
(* ------------------------------------------------------------------------- *)

let DMUL_DOUBLE_ZPOW = prove
 (`!Q G0 a b.
        Q IN group_carrier p384_group /\ G0 IN group_carrier p384_group
        ==> group_mul p384_group
             (group_mul p384_group (group_zpow p384_group Q a)
                                   (group_zpow p384_group G0 b))
             (group_mul p384_group (group_zpow p384_group Q a)
                                   (group_zpow p384_group G0 b)) =
            group_mul p384_group (group_zpow p384_group Q (&2 * a))
                                 (group_zpow p384_group G0 (&2 * b))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL] THEN
  ASM_SIMP_TAC[GSYM ABELIAN_GROUP_MUL_ZPOW; ABELIAN_P384_GROUP; GROUP_ZPOW] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_2; GROUP_MUL; GROUP_ZPOW]);;

let DMUL_ADD_ZPOW_LEFT = prove
 (`!Q G0 a b d.
        Q IN group_carrier p384_group /\ G0 IN group_carrier p384_group
        ==> group_mul p384_group
             (group_mul p384_group (group_zpow p384_group Q a)
                                   (group_zpow p384_group G0 b))
             (group_zpow p384_group Q d) =
            group_mul p384_group (group_zpow p384_group Q (a + d))
                                 (group_zpow p384_group G0 b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  MP_TAC ABELIAN_P384_GROUP THEN REWRITE_TAC[abelian_group] THEN
  ASM_MESON_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW]);;

let DMUL_ADD_ZPOW_RIGHT = prove
 (`!Q G0 a b d.
        Q IN group_carrier p384_group /\ G0 IN group_carrier p384_group
        ==> group_mul p384_group
             (group_mul p384_group (group_zpow p384_group Q a)
                                   (group_zpow p384_group G0 b))
             (group_zpow p384_group G0 d) =
            group_mul p384_group (group_zpow p384_group Q a)
                                 (group_zpow p384_group G0 (b + d))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  ASM_MESON_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW]);;

let DMUL_SIGNED_ENTRY = prove
 (`!Q idx d.
        Q IN group_carrier p384_group /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1)))
        ==> (if d < &0
             then group_inv p384_group (group_pow p384_group Q (2 * idx + 1))
             else group_pow p384_group Q (2 * idx + 1)) =
            group_zpow p384_group Q d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[GROUP_ZPOW_POW; INT_ARITH `~(&n:int < &0)`] THEN
  REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; ARITH_RULE `0 < 2 * i + 1`]);;

(* Simulate a call to a local subroutine whose theorem is stated directly
   on the whole program (PC = word(pc + offset)), instantiating its
   universally quantified variables with the terms ilist0 (in which `s`
   stands for the state just before the call). *)

let DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 n =
  let sname = "s"^string_of_int(n-1)
  and sname' = "s"^string_of_int n in
  let svar = mk_var(sname,`:armstate`)
  and svar0 = mk_var("s",`:armstate`) in
  let ilist = map (vsubst[svar,svar0]) ilist0 in
  let subth_specl = SPECL ilist subth in
  MP_TAC subth_specl THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
  REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
  TRY(ANTS_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
    (NONOVERLAPPING_TAC ORELSE
     DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
     DISJ2_TAC THEN NONOVERLAPPING_TAC);
    ALL_TAC]) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC execth sname' THEN
  RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV));;

let LOCAL_RECODE_TAC wtm ktm =
  let th = REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] DMUL_LOCAL_RECODE_CORRECT in
  DMUL_LOCAL_SIM_TAC (P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,th)
   [`read X0 s`; `read X1 s`; wtm; ktm; `pc:num`; `tables:num`;
    `read X30 s`];;

let LOCAL_ADDCHK_TAC dtm idxtm txtm tytm =
  let th =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
     (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
       (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ]
         DMUL_LOCAL_ADDCHK_CORRECT)) in
  DMUL_LOCAL_SIM_TAC (P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,th)
   [`read X0 s`; dtm; idxtm; txtm; tytm;
    `read(memory :> bytes(read SP s,8 * 6)) s`;
    `read(memory :> bytes(word_add (read SP s) (word 48),8 * 6)) s`;
    `read(memory :> bytes(word_add (read SP s) (word 96),8 * 6)) s`;
    `pc:num`; `tables:num`; `stackpointer:int64`; `read X30 s`];;

(* ------------------------------------------------------------------------- *)
(* The main loop.                                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Small lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let DMUL_REPRESENTS_ZERO = prove
 (`!a s. read (memory :> bytes(a,144)) s = 0
         ==> represents_p384 (group_id p384_group)
               (bignum_triple_from_memory (a,6) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `bignum_triple_from_memory (a,6) s = (0,0,0)` SUBST1_TAC THENL
   [REWRITE_TAC[bignum_triple_from_memory; BIGNUM_FROM_MEMORY_BYTES; PAIR_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(AP_TERM `\n. n MOD 2 EXP (8 * 48)` th) THEN
      MP_TAC(AP_TERM `\n. (n DIV 2 EXP (8 * 48)) MOD 2 EXP (8 * 48)` th) THEN
      MP_TAC(AP_TERM `\n. (n DIV 2 EXP (8 * 96)) MOD 2 EXP (8 * 48)` th)) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    REWRITE_TAC[represents_p384; P384_GROUP; tripled; weierstrass_of_jacobian;
                montgomery_decode; INTEGER_MOD_RING_CLAUSES; MULT_CLAUSES;
                INT_REM_ZERO; INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV]);;

let DMUL_SX_ZX_IWORD = prove
 (`!d. abs d < &128 ==> word_sx(word_zx(iword d:int64):byte):int64 = iword d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `word_zx(iword d:int64):byte = iword d` SUBST1_TAC THENL
   [REWRITE_TAC[word_zx; WORD_IWORD; IWORD_EQ; DIMINDEX_8] THEN
    MP_TAC(ISPEC `d:int` (INST_TYPE [`:64`,`:N`] VAL_IWORD_CONG)) THEN
    REWRITE_TAC[DIMINDEX_64] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(m:int) divides n ==> (a == b) (mod n) ==> (a == b) (mod m)`) THEN
    REWRITE_TAC[GSYM(NUM_REDUCE_CONV `8 + 56`); INT_POW_ADD] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

let DMUL_IWORD_EQ_0 = prove
 (`!d. abs d < &128 ==> (val(iword d:int64) = 0 <=> d = &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; GSYM IVAL_EQ_0] THEN
  MATCH_MP_TAC(INT_ARITH `x:int = d ==> (x = &0 <=> d = &0)`) THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let DMUL_DIGIT_SMALL = prove
 (`!w k j. 2 <= w /\ w <= 8 ==> abs(wnaf_digit w k j) < &128`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `j:num`] WNAF_DIGIT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(INT_ARITH
   `b <= &128 ==> a < b ==> a:int < &128`) THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LE] THEN
  TRANS_TAC LE_TRANS `2 EXP 7` THEN CONJ_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]);;

let DMUL_DIGIT_ODD_CASES = prove
 (`!w k j. 2 <= w /\ w <= 8 /\ ~(wnaf_digit w k j = &0)
           ==> ?idx. idx < 2 EXP (w - 2) /\
                     (wnaf_digit w k j = &(2 * idx + 1) \/
                      wnaf_digit w k j = --(&(2 * idx + 1)))`,
  MESON_TAC[WNAF_DIGIT_CASES]);;

(* ------------------------------------------------------------------------- *)
(* Folding one doubling or one signed table addition into the invariant.    *)
(* ------------------------------------------------------------------------- *)

let DMUL_INV_DOUBLE = prove
 (`!(R:(int#int)option->bool) atv a b t t'.
     (!Q. R Q ==> Q IN group_carrier p384_group /\ dmul_tabok Q 8 atv /\
                  represents_p384
                   (group_mul p384_group (group_zpow p384_group Q a)
                                         (group_zpow p384_group G_384 b)) t) /\
     (!P. represents_p384 P t ==> represents_p384 (group_mul p384_group P P) t')
     ==> !Q. R Q ==> Q IN group_carrier p384_group /\ dmul_tabok Q 8 atv /\
                     represents_p384
                      (group_mul p384_group
                        (group_zpow p384_group Q (&2 * a))
                        (group_zpow p384_group G_384 (&2 * b))) t'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "dbl")) THEN
  X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
  REMOVE_THEN "inv" (MP_TAC o SPEC `Q:(int#int)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "dbl" (MP_TAC o SPEC
   `group_mul p384_group (group_zpow p384_group Q a)
                         (group_zpow p384_group G_384 b)`) THEN
  ASM_SIMP_TAC[DMUL_DOUBLE_ZPOW; GENERATOR_IN_GROUP_CARRIER_384]);;

let DMUL_INV_ADDQ = prove
 (`!(R:(int#int)option->bool) atv a b d idx t t'.
     idx < 8 /\ (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     (!Q. R Q ==> Q IN group_carrier p384_group /\ dmul_tabok Q 8 atv /\
                  represents_p384
                   (group_mul p384_group (group_zpow p384_group Q a)
                                         (group_zpow p384_group G_384 b)) t) /\
     (!Q E. Q IN group_carrier p384_group /\ represents_p384 Q t /\
            E IN group_carrier p384_group /\
            represents2_p384 E ((atv DIV 2 EXP (768 * idx)) MOD 2 EXP 384,
                                (atv DIV 2 EXP (768 * idx + 384)) MOD 2 EXP 384)
            ==> represents_p384
                 (group_mul p384_group Q
                    (if d < &0 then group_inv p384_group E else E)) t')
     ==> !Q. R Q ==> Q IN group_carrier p384_group /\ dmul_tabok Q 8 atv /\
                     represents_p384
                      (group_mul p384_group (group_zpow p384_group Q (a + d))
                                            (group_zpow p384_group G_384 b)) t'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "add")))) THEN
  X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
  REMOVE_THEN "inv" (MP_TAC o SPEC `Q:(int#int)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "add" (MP_TAC o SPECL
   [`group_mul p384_group (group_zpow p384_group Q a)
                          (group_zpow p384_group G_384 b)`;
    `group_pow p384_group Q (2 * idx + 1)`]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_POW;
               GENERATOR_IN_GROUP_CARRIER_384] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `dmul_tabok Q 8 atv` THEN REWRITE_TAC[dmul_tabok] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `idx:num`; `d:int`] DMUL_SIGNED_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DMUL_ADD_ZPOW_LEFT; GENERATOR_IN_GROUP_CARRIER_384]);;

let DMUL_INV_ADDG = prove
 (`!(R:(int#int)option->bool) atv gtv a b d idx t t'.
     idx < 32 /\ (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     dmul_tabok G_384 32 gtv /\
     (!Q. R Q ==> Q IN group_carrier p384_group /\ dmul_tabok Q 8 atv /\
                  represents_p384
                   (group_mul p384_group (group_zpow p384_group Q a)
                                         (group_zpow p384_group G_384 b)) t) /\
     (!Q E. Q IN group_carrier p384_group /\ represents_p384 Q t /\
            E IN group_carrier p384_group /\
            represents2_p384 E ((gtv DIV 2 EXP (768 * idx)) MOD 2 EXP 384,
                                (gtv DIV 2 EXP (768 * idx + 384)) MOD 2 EXP 384)
            ==> represents_p384
                 (group_mul p384_group Q
                    (if d < &0 then group_inv p384_group E else E)) t')
     ==> !Q. R Q ==> Q IN group_carrier p384_group /\ dmul_tabok Q 8 atv /\
                     represents_p384
                      (group_mul p384_group (group_zpow p384_group Q a)
                                            (group_zpow p384_group G_384 (b + d))) t'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "add"))))) THEN
  X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
  REMOVE_THEN "inv" (MP_TAC o SPEC `Q:(int#int)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "add" (MP_TAC o SPECL
   [`group_mul p384_group (group_zpow p384_group Q a)
                          (group_zpow p384_group G_384 b)`;
    `group_pow p384_group G_384 (2 * idx + 1)`]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_POW;
               GENERATOR_IN_GROUP_CARRIER_384] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `dmul_tabok G_384 32 gtv` THEN REWRITE_TAC[dmul_tabok] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`G_384`; `idx:num`; `d:int`] DMUL_SIGNED_ENTRY) THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DMUL_ADD_ZPOW_RIGHT; GENERATOR_IN_GROUP_CARRIER_384]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the loop body.                                                *)
(* ------------------------------------------------------------------------- *)

let is_inv_asm th =
  let tm = concl th in
  is_forall tm &&
  let v,bod = dest_forall tm in
  is_imp bod && lhand bod = mk_comb(`R:(int#int)option->bool`,v);;

let is_dbl_asm th =
  let tm = concl th in is_forall tm && name_of(fst(dest_forall tm)) = "P";;

let is_add_asm th =
  let tm = concl th in is_forall tm && is_forall(snd(dest_forall tm));;

let DMUL_FOLD_DOUBLE_TAC =
  FIRST_X_ASSUM((fun dbl ->
    FIRST_X_ASSUM((fun inv ->
      ASSUME_TAC(MATCH_MP DMUL_INV_DOUBLE (CONJ inv dbl))) o check is_inv_asm))
  o check is_dbl_asm);;

let DMUL_FOLD_ADD_TAC lemma ths =
  FIRST_X_ASSUM((fun add ->
    FIRST_X_ASSUM((fun inv ->
      ASSUME_TAC(MATCH_MP lemma (end_itlist CONJ (ths @ [inv; add]))))
    o check is_inv_asm))
  o check is_add_asm);;

let DMUL_ABBREV_ACC_TAC n names =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  EVERY (map2 (fun nm off ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [s,`s:armstate`; mk_small_numeral off,`off:num`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 6)) s`)))
   names [448;496;544]);;

let DMUL_DIGIT_X1_TAC w k n =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  let bth = prove(vsubst [w,`w:num`; k,`k:num`] `abs(wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC DMUL_DIGIT_SMALL THEN CONV_TAC NUM_REDUCE_CONV) in
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[MATCH_MP DMUL_SX_ZX_IWORD bth] o
    check (can (term_match [] (vsubst [s,`s:armstate`] `read X1 s = a`)) o
           concl)) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [n+1] THEN
  PC_REWRITE_TAC (n+1) [MATCH_MP DMUL_IWORD_EQ_0 bth];;

let DMUL_LOOP_GHOST_TAC =
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [bignum_triple_from_memory] THEN
  CONV_TAC(RATOR_CONV(LAND_CONV(ONCE_DEPTH_CONV NUM_MULT_CONV))) THEN
  CONV_TAC(RATOR_CONV(LAND_CONV
   (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
  GHOST_INTRO_TAC `atv:num`
   `read (memory :> bytes(word_add stackpointer (word 2080),768))` THEN
  GHOST_INTRO_TAC `Xa:num`
   `bignum_from_memory (word_add stackpointer (word 448),6)` THEN
  GHOST_INTRO_TAC `Ya:num`
   `bignum_from_memory (word_add stackpointer (word 496),6)` THEN
  GHOST_INTRO_TAC `Za:num`
   `bignum_from_memory (word_add stackpointer (word 544),6)` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0";;

let DMUL_LOOP_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES];;

let DMUL_GPART_PRE_TAC n =
  let s k = mk_var("s"^string_of_int k,`:armstate`) in
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [n+1] THEN
  MP_TAC(SPECL [`word_add stackpointer (word 3904):int64`; `7`; `m:num`;
                `385`; `i:num`; s(n+1)] READ_WNAF_BYTE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [n+2] THEN
  DMUL_DIGIT_X1_TAC `7` `m:num` (n+2);;

let DMUL_BODY_MATH_TAC =
  CONJ_TAC THENL
   [MP_TAC(SPECL [`5`; `nq:num`; `i:num`] WNAF_TOP_STEP) THEN
    MP_TAC(SPECL [`7`; `m:num`; `i:num`] WNAF_TOP_STEP) THEN
    ASM_REWRITE_TAC[ARITH_RULE `i <= 384 <=> i < 385`] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[INT_ADD_RID];
    ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT;
                 ARITH_RULE `i < 385 ==> i < 2 EXP 64`] THEN
    ARITH_TAC];;

let DMUL_GPART_TAC n =
  let s k = mk_var("s"^string_of_int k,`:armstate`) in
  DMUL_GPART_PRE_TAC n THEN
  ASM_CASES_TAC `wnaf_digit 7 m i = &0` THENL
   [PC_REWRITE_TAC (n+3) [ASSUME `wnaf_digit 7 m i = &0`] THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [n+4] THEN
    DMUL_LOOP_FINAL_TAC THEN DMUL_BODY_MATH_TAC;
    PC_REWRITE_TAC (n+3) [ASSUME `~(wnaf_digit 7 m i = &0)`] THEN
    MP_TAC(SPECL [`7`; `m:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `idx2:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [n+4;n+5] THEN
    MP_TAC(SPECL [`word tables:int64`; `3072`; `gtv:num`; `idx2:num`;
                  s(n+5)] READ_TABLE_ENTRY) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [UNDISCH_TAC `idx2 < 32` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
      NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    LOCAL_ADDCHK_TAC `wnaf_digit 7 m i` `idx2:num`
      `(gtv DIV 2 EXP (768 * idx2)) MOD 2 EXP 384`
      `(gtv DIV 2 EXP (768 * idx2 + 384)) MOD 2 EXP 384` (n+6) THEN
    DMUL_ABBREV_ACC_TAC (n+6) ["X4a";"Y4a";"Z4a"] THEN
    DMUL_FOLD_ADD_TAC DMUL_INV_ADDG
     [ASSUME `idx2 < 32`;
      ASSUME `wnaf_digit 7 m i = &(2 * idx2 + 1) \/
              wnaf_digit 7 m i = --(&(2 * idx2 + 1))`;
      ASSUME `dmul_tabok G_384 32 gtv`] THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [n+7] THEN
    DMUL_LOOP_FINAL_TAC THEN DMUL_BODY_MATH_TAC];;

let DMUL_QPART_NONZERO_TAC =
  PC_REWRITE_TAC 7 [ASSUME `~(wnaf_digit 5 nq i = &0)`] THEN
  MP_TAC(SPECL [`5`; `nq:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx1:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `idx1 < 32` ASSUME_TAC THENL
   [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (8--9) THEN
  MP_TAC(SPECL [`word_add stackpointer (word 2080):int64`; `768`; `atv:num`;
                `idx1:num`; `s9:armstate`] READ_TABLE_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  LOCAL_ADDCHK_TAC `wnaf_digit 5 nq i` `idx1:num`
    `(atv DIV 2 EXP (768 * idx1)) MOD 2 EXP 384`
    `(atv DIV 2 EXP (768 * idx1 + 384)) MOD 2 EXP 384` 10 THEN
  DMUL_ABBREV_ACC_TAC 10 ["X3a";"Y3a";"Z3a"] THEN
  DMUL_FOLD_ADD_TAC DMUL_INV_ADDQ
   [ASSUME `idx1 < 8`;
    ASSUME `wnaf_digit 5 nq i = &(2 * idx1 + 1) \/
            wnaf_digit 5 nq i = --(&(2 * idx1 + 1))`];;

(* ------------------------------------------------------------------------- *)
(* The main loop: 385 iterations of double, then add the P and G digits.   *)
(* ------------------------------------------------------------------------- *)

let dmul_loopinv = `\i s.
  (read SP s = word_add stackpointer (word 448) /\
   read X19 s = word tables /\
   read X24 s = word_sub (word i) (word 1) /\
   read (memory :> bytes(word tables,3072)) s = gtv /\
   read (memory :> bytes(word_add stackpointer (word 3504),385)) s =
     wnaf_bytes 5 nq 385 /\
   read (memory :> bytes(word_add stackpointer (word 3904),385)) s =
     wnaf_bytes 7 m 385 /\
   !Q. R Q
       ==> Q IN group_carrier p384_group /\
           dmul_tabok Q 8
             (read (memory :> bytes(word_add stackpointer (word 2080),768)) s) /\
           represents_p384
            (group_mul p384_group
               (group_zpow p384_group Q (wnaf_top 5 nq i))
               (group_zpow p384_group G_384 (wnaf_top 7 m i)))
            (bignum_triple_from_memory
               (word_add stackpointer (word 448),6) s)) /\
  (read CF s <=> ~(i = 0))`;;

let DMUL_MAINLOOP_CORRECT = prove
 (`!(R:(int#int)option->bool) nq m gtv tables pc stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4304) (word pc,0xb474) /\
     nonoverlapping (stackpointer,4304) (word tables,3072) /\
     nq < 2 EXP 384 /\ m < 2 EXP 384 /\ dmul_tabok G_384 32 gtv
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x568) /\
               read SP s = word_add stackpointer (word 448) /\
               read X19 s = word tables /\
               read X24 s = word 384 /\
               read (memory :> bytes(word tables,3072)) s = gtv /\
               read (memory :> bytes(word_add stackpointer (word 3504),385)) s =
                 wnaf_bytes 5 nq 385 /\
               read (memory :> bytes(word_add stackpointer (word 3904),385)) s =
                 wnaf_bytes 7 m 385 /\
               read (memory :> bytes(word_add stackpointer (word 448),144)) s =
                 0 /\
               !Q. R Q
                   ==> Q IN group_carrier p384_group /\
                       dmul_tabok Q 8
                        (read (memory :> bytes
                           (word_add stackpointer (word 2080),768)) s))
          (\s. read PC s = word(pc + 0x5a4) /\
               !Q. R Q
                   ==> represents_p384
                        (group_mul p384_group (group_pow p384_group Q nq)
                                              (group_pow p384_group G_384 m))
                        (bignum_triple_from_memory
                           (word_add stackpointer (word 448),6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X24; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,4304)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PDOWN_TAC `385` `pc + 0x568` `pc + 0x5a0` dmul_loopinv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WNAF_TOP_385; GROUP_ZPOW_0] THEN
    CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
    X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID; DMUL_REPRESENTS_ZERO];

    (*** Loop body: double, then the P digit, then the G digit ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
    DMUL_LOOP_GHOST_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--3) THEN
    LOCAL_JDOUBLE_TAC 4 THEN
    DMUL_ABBREV_ACC_TAC 4 ["X2a";"Y2a";"Z2a"] THEN
    DMUL_FOLD_DOUBLE_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (5--5) THEN
    MP_TAC(SPECL [`word_add stackpointer (word 3504):int64`; `5`; `nq:num`;
                  `385`; `i:num`; `s5:armstate`] READ_WNAF_BYTE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
      NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (6--6) THEN
    DMUL_DIGIT_X1_TAC `5` `nq:num` 6 THEN
    ASM_CASES_TAC `wnaf_digit 5 nq i = &0` THENL
     [PC_REWRITE_TAC 7 [ASSUME `wnaf_digit 5 nq i = &0`] THEN
      DMUL_GPART_TAC 7;
      DMUL_QPART_NONZERO_TAC THEN DMUL_GPART_TAC 10];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN DMUL_LOOP_GHOST_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [1] THEN
    DMUL_LOOP_FINAL_TAC;

    (*** Exit ***)

    DMUL_LOOP_GHOST_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [1] THEN
    DMUL_LOOP_FINAL_TAC THEN
    X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
    ASM_SIMP_TAC[WNAF_TOP_0; ARITH; GROUP_ZPOW_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The construction of the table of odd multiples 1, 3, ..., 15 of the       *)
(* point, its batch inversion and its conversion to affine form, from pc +   *)
(* 0x168 to pc + 0x540.                                                      *)
(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)
(* The odd multiples of a point of order n_384 are not exceptional.          *)
(* ------------------------------------------------------------------------- *)

let DMUL_POW_ODD_NE_ID = prove
 (`!Q k. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\ k < 8
         ==> ~(group_pow p384_group Q (2 * k + 1) = group_id p384_group)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p384_group`; `Q:(int#int)option`; `2 * k + 1`]
         GROUP_POW_EQ_ID) THEN
  ASM_SIMP_TAC[P384_GROUP_ELEMENT_ORDER] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  REWRITE_TAC[n_384] THEN ASM_ARITH_TAC);;

let DMUL_POW_ODD_NE_2 = prove
 (`!Q k. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\ k < 8
         ==> ~(group_pow p384_group Q (2 * k + 1) = group_pow p384_group Q 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_EQ; P384_GROUP_ELEMENT_ORDER; CONG] THEN
  SUBGOAL_THEN `2 * k + 1 < n_384 /\ 2 < n_384` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[n_384] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT] THEN DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH]]);;

let DMUL_JADD_STEP = prove
 (`!Q k e t e'.
     Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\ k < 7 /\
     represents_p384 (group_pow p384_group Q (2 * k + 1)) e /\
     represents_p384 (group_pow p384_group Q 2) t /\
     (!P1 P2. represents_p384 P1 e /\ represents_p384 P2 t /\
              (P1 = P2 ==> P2 = NONE)
              ==> represents_p384 (group_mul p384_group P1 P2) e')
     ==> represents_p384 (group_pow p384_group Q (2 * (k + 1) + 1)) e'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`group_pow p384_group Q (2 * k + 1)`; `group_pow p384_group Q 2`]) THEN
  ASM_SIMP_TAC[DMUL_POW_ODD_NE_2; ARITH_RULE `k < 7 ==> k < 8`] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(2 * k + 1) + 2 = 2 * (k + 1) + 1`]);;

(* ------------------------------------------------------------------------- *)
(* Montgomery multiplication and inversion in terms of decoded values.      *)
(* ------------------------------------------------------------------------- *)

let DMUL_P384_NDIVIDES_INVR = prove
 (`~(p_384 divides inverse_mod p_384 (2 EXP 384))`,
  REWRITE_TAC[p_384] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INVERSE_MOD_CONV)) THEN
  CONV_TAC(RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let DMUL_P384_NDIVIDES = prove
 (`!a. a < p_384 /\ ~(a = 0) ==> ~(p_384 divides a)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  ASM_ARITH_TAC);;

let DMUL_MONTMUL_DISCH = prove
 (`!a b w.
     a < p_384 /\ b < p_384 /\
     (a * b <= 2 EXP 384 * p_384
      ==> w = (inverse_mod p_384 (2 EXP 384) * a * b) MOD p_384)
     ==> w < p_384 /\
         (~(a = 0) /\ ~(b = 0) ==> ~(w = 0)) /\
         montgomery_decode(384,p_384) w =
         ring_mul (integer_mod_ring p_384)
           (montgomery_decode(384,p_384) a)
           (montgomery_decode(384,p_384) b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC DMUL_MONTMUL_BOUND THEN ASM_SIMP_TAC[LT_IMP_LE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DMUL_MONTMUL_DECODE; MOD_LT_EQ] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM DIVIDES_MOD] THEN
  SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_P384] THEN
  ASM_SIMP_TAC[DMUL_P384_NDIVIDES_INVR; DMUL_P384_NDIVIDES]);;

let DMUL_MONTINV_DECODE = prove
 (`!n. n < p_384 /\ ~(n = 0)
       ==> ring_mul (integer_mod_ring p_384)
            (montgomery_decode(384,p_384)
               ((2 EXP 768 * inverse_mod p_384 n) MOD p_384))
            (montgomery_decode(384,p_384) n) =
           ring_1 (integer_mod_ring p_384)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n * inverse_mod p_384 n == 1) (mod p_384)` MP_TAC THENL
   [MATCH_MP_TAC INVERSE_MOD_RMUL THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P384; DMUL_P384_NDIVIDES];
    ALL_TAC] THEN
  MP_TAC P384_INVERSE_R THEN
  REWRITE_TAC[montgomery_decode; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM; num_congruent] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[ARITH_RULE `768 = 384 + 384`; INT_POW_ADD] THEN
  SPEC_TAC(`&(inverse_mod p_384 (2 EXP 384)):int`,`a:int`) THEN
  SPEC_TAC(`&(inverse_mod p_384 n):int`,`c:int`) THEN
  SPEC_TAC(`(&2 pow 384):int`,`b:int`) THEN
  SPEC_TAC(`&n:int`,`d:int`) THEN SPEC_TAC(`&p_384:int`,`p:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The batch inversion step and the conversion of one entry.                *)
(* ------------------------------------------------------------------------- *)

let DMUL_BATCH_STEP_GEN = prove
 (`!r a b c:A.
     field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
     c IN ring_carrier r /\ ring_mul r a (ring_mul r b c) = ring_1 r
     ==> ring_mul r (ring_mul r a b) c = ring_1 r /\
         ring_mul r (ring_mul r a c) b = ring_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN FIELD_TAC);;

let DMUL_BATCH_STEP = prove
 (`!a q b c d e.
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) a)
       (montgomery_decode(384,p_384) q) = ring_1 (integer_mod_ring p_384) /\
     montgomery_decode(384,p_384) q =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) b)
       (montgomery_decode(384,p_384) c) /\
     montgomery_decode(384,p_384) d =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) a)
       (montgomery_decode(384,p_384) b) /\
     montgomery_decode(384,p_384) e =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) a)
       (montgomery_decode(384,p_384) c)
     ==> ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) d)
          (montgomery_decode(384,p_384) c) = ring_1 (integer_mod_ring p_384) /\
         ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) e)
          (montgomery_decode(384,p_384) b) = ring_1 (integer_mod_ring p_384)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))) THEN
  DISCH_TAC THEN MATCH_MP_TAC DMUL_BATCH_STEP_GEN THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
                  MONTGOMERY_DECODE_IN_CARRIER]);;

let DMUL_AFFINE_FIELD = prove
 (`!f x y z iz:A.
     field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
     z IN ring_carrier f /\ iz IN ring_carrier f /\
     ring_mul f iz z = ring_1 f
     ==> weierstrass_of_jacobian f (x,y,z) =
         SOME(ring_mul f x (ring_mul f iz iz),
              ring_mul f y (ring_mul f (ring_mul f iz iz) iz))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[weierstrass_of_jacobian] THEN
  SUBGOAL_THEN `~(z = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_mul f iz z = ring_1 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ]] THEN
  CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN FIELD_TAC);;

let DMUL_AFFINE_ENTRY = prove
 (`!P x y z iz iza izb ax ay.
     represents_p384 P (x,y,z) /\
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) iz)
       (montgomery_decode(384,p_384) z) = ring_1 (integer_mod_ring p_384) /\
     montgomery_decode(384,p_384) iza =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) iz)
       (montgomery_decode(384,p_384) iz) /\
     montgomery_decode(384,p_384) izb =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) iza)
       (montgomery_decode(384,p_384) iz) /\
     ax < p_384 /\
     montgomery_decode(384,p_384) ax =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) x)
       (montgomery_decode(384,p_384) iza) /\
     ay < p_384 /\
     montgomery_decode(384,p_384) ay =
     ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) y)
       (montgomery_decode(384,p_384) izb)
     ==> represents2_p384 P (ax,ay)`,
  REWRITE_TAC[represents_p384; represents2_p384; tripled; paired] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (can (term_match [] `weierstrass_of_jacobian f t = P`) o concl)) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC DMUL_AFFINE_FIELD THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
                  MONTGOMERY_DECODE_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Bounds and nonzero z coordinates from representations.                   *)
(* ------------------------------------------------------------------------- *)

let DMUL_REPRESENTS_BOUNDS = prove
 (`!P x y z. represents_p384 P (x,y,z)
             ==> x < p_384 /\ y < p_384 /\ z < p_384`,
  SIMP_TAC[represents_p384]);;

let DMUL_REP_POW_NZ = prove
 (`!Q k x y z.
     Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\ k < 8 /\
     represents_p384 (group_pow p384_group Q (2 * k + 1)) (x,y,z)
     ==> ~(z = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `k:num`] DMUL_POW_ODD_NE_ID) THEN
  ASM_REWRITE_TAC[P384_GROUP] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REPRESENTS_P384_EQ_NONE) THEN
  ASM_REWRITE_TAC[]);;

let find_asm tm asl =
  try snd(find (fun (_,th) -> aconv (concl th) tm) asl)
  with Failure _ -> failwith ("find_asm: " ^ string_of_term tm);;

let dmul_nv s = mk_var(s,`:num`);;

let dmul_trip k =
  if k = 0 then `x:num,y:num,z:num` else
  let s = string_of_int k in
  mk_pair(dmul_nv("jx"^s),mk_pair(dmul_nv("jy"^s),dmul_nv("jz"^s)));;

let dmul_rep n tr =
  vsubst [mk_small_numeral n,`n:num`; tr,`t:num#num#num`]
    `represents_p384 (group_pow p384_group Q n) t`;;

let dmul_deq w a b =
  vsubst [w,`w:num`; a,`a:num`; b,`b:num`]
   `montgomery_decode(384,p_384) w =
    ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) a)
             (montgomery_decode(384,p_384) b)`;;

let dmul_inveq a b =
  vsubst [a,`a:num`; b,`b:num`]
   `ring_mul (integer_mod_ring p_384) (montgomery_decode(384,p_384) a)
       (montgomery_decode(384,p_384) b) = ring_1 (integer_mod_ring p_384)`;;

let dmul_lt t = mk_binop `(<):num->num->bool` t `p_384`;;
let dmul_nz t = mk_neg(mk_eq(t,`0`));;

(* Discharge one conditional Montgomery multiplication whose inputs are
   known to be reduced. *)

let DMUL_MONTMUL_FWD_TAC (asl,w as gl) =
  let pat = `a * b <= 2 EXP 384 * p_384
             ==> w = (inverse_mod p_384 (2 EXP 384) * a * b) MOD p_384` in
  let has t = exists (fun (_,th) -> concl th = dmul_lt t) asl in
  let ok (_,th) =
    try let i = term_match [] pat (concl th) in
        has (instantiate i `a:num`) && has (instantiate i `b:num`)
    with Failure _ -> false in
  let _,th = try find ok asl with Failure _ -> failwith "DMUL_MONTMUL_FWD_TAC" in
  let i = term_match [] pat (concl th) in
  let a = instantiate i `a:num` and b = instantiate i `b:num` in
  let res = MATCH_MP DMUL_MONTMUL_DISCH
    (end_itlist CONJ [find_asm (dmul_lt a) asl; find_asm (dmul_lt b) asl; th]) in
  (UNDISCH_THEN (concl th) (K ALL_TAC) THEN STRIP_ASSUME_TAC res) gl;;

(* Propagate one nonzero-ness implication. *)

let DMUL_NZ_FWD_TAC (asl,w as gl) =
  let pat = `~(a = 0) /\ ~(b = 0) ==> ~(w = 0)` in
  let has t = exists (fun (_,th) -> concl th = dmul_nz t) asl in
  let ok (_,th) =
    try let i = term_match [] pat (concl th) in
        has (instantiate i `a:num`) && has (instantiate i `b:num`)
    with Failure _ -> false in
  let _,th = try find ok asl with Failure _ -> failwith "DMUL_NZ_FWD_TAC" in
  let i = term_match [] pat (concl th) in
  let a = instantiate i `a:num` and b = instantiate i `b:num` in
  let res = MP th (CONJ (find_asm (dmul_nz a) asl) (find_asm (dmul_nz b) asl)) in
  (UNDISCH_THEN (concl th) (K ALL_TAC) THEN ASSUME_TAC res) gl;;

(* The representations of the odd multiples Q^(2k+1) and of Q^2. *)

let DMUL_PTABLE_POW_TAC =
  let jstep k =
    REWRITE_RULE[] (CONV_RULE NUM_REDUCE_CONV
     (SPECL [`Q:(int#int)option`; mk_small_numeral k] DMUL_JADD_STEP)) in
  let is_add_to tr th =
    let tm = concl th in
    is_forall tm &&
    (try rand(rand(snd(strip_forall tm))) = tr with Failure _ -> false) in
  SUBGOAL_THEN `represents_p384 (group_pow p384_group Q 1) (x,y,z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p384_group`; `Q:(int#int)option`] GROUP_POW_1) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `represents_p384 (group_pow p384_group Q 2) (dx,dy,dz)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p384_group`; `Q:(int#int)option`] GROUP_POW_2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (is_add_to `dx:num,dy:num,dz:num`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EVERY (map (fun k (asl,w as gl) ->
    let qin = find_asm `Q IN group_carrier p384_group` asl
    and qne = find_asm `~(Q = group_id p384_group)` asl
    and ek = find_asm (dmul_rep (2 * k + 1) (dmul_trip k)) asl
    and t = find_asm (dmul_rep 2 `dx:num,dy:num,dz:num`) asl
    and add = try snd(find (fun (_,th) -> is_add_to (dmul_trip(k+1)) th) asl)
              with Failure _ -> failwith "DMUL_PTABLE_POW_TAC: add" in
    ASSUME_TAC (MATCH_MP (jstep k) (end_itlist CONJ [qin; qne; ek; t; add])) gl)
   (0--6));;

(* Bounds and nonzero z coordinates of the representations. *)

let DMUL_PTABLE_BOUNDS_TAC (asl,w as gl) =
  let qin = find_asm `Q IN group_carrier p384_group` asl
  and qne = find_asm `~(Q = group_id p384_group)` asl in
  let reps = map (fun k -> find_asm (dmul_rep (2 * k + 1) (dmul_trip k)) asl)
                 (0--7) in
  let nzs = map2 (fun k th ->
     let lem = REWRITE_RULE[] (CONV_RULE NUM_REDUCE_CONV
       (SPECL [`Q:(int#int)option`; mk_small_numeral k] DMUL_REP_POW_NZ)) in
     MATCH_MP lem (end_itlist CONJ [qin; qne; th])) (0--7) reps in
  let dbl = find_asm (dmul_rep 2 `dx:num,dy:num,dz:num`) asl in
  (MAP_EVERY (STRIP_ASSUME_TAC o MATCH_MP DMUL_REPRESENTS_BOUNDS) (dbl::reps) THEN
   MAP_EVERY ASSUME_TAC nzs) gl;;

(* The inverse computed by the modular inverse call. *)

let DMUL_PTABLE_IP7_TAC =
  SUBGOAL_THEN `ip7 < p_384` ASSUME_TAC THENL
   [EXPAND_TAC "ip7" THEN COND_CASES_TAC THEN REWRITE_TAC[MOD_LT_EQ] THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

let DMUL_PTABLE_IP7_INV_TAC (asl,w as gl) =
  let lt = find_asm `pz6 < p_384` asl and nz = find_asm `~(pz6 = 0)` asl in
  let nd = MATCH_MP DMUL_P384_NDIVIDES (CONJ lt nz) in
  let inv = MATCH_MP DMUL_MONTINV_DECODE (CONJ lt nz) in
  let eq = snd(find (fun (_,th) -> is_eq(concl th) && rhs(concl th) = `ip7:num`) asl) in
  let eq' = REWRITE_RULE[nd] eq in
  ASSUME_TAC (REWRITE_RULE[eq'] inv) gl;;

(* The batch inversion: walk back down from ip7 = 1 / pz6. *)

let DMUL_PTABLE_BATCH_TAC =
  let pz j = if j < 0 then `z:num` else dmul_nv("pz"^string_of_int j)
  and ip k = dmul_nv("ip"^string_of_int k)
  and iz k = dmul_nv("iz"^string_of_int k)
  and jz k = dmul_nv("jz"^string_of_int k) in
  EVERY (map (fun k (asl,w as gl) ->
    let a = ip k and q = pz (k-1) and b = pz (k-2) and c = jz k
    and d = iz k and e = ip (k-1) in
    let ths = [find_asm (dmul_inveq a q) asl; find_asm (dmul_deq q b c) asl;
               find_asm (dmul_deq d a b) asl; find_asm (dmul_deq e a c) asl] in
    STRIP_ASSUME_TAC (MATCH_MP DMUL_BATCH_STEP (end_itlist CONJ ths)) gl)
   [7;6;5;4;3;2;1]);;

(* The affine conversion of each entry. *)

let DMUL_PTABLE_AFFINE_TAC =
  EVERY (map (fun k (asl,w as gl) ->
    let sk = string_of_int k in
    let tr = dmul_trip k in
    let x,r1 = dest_pair tr in let y,z = dest_pair r1 in
    let iz = if k = 0 then dmul_nv "ip0" else dmul_nv("iz"^sk)
    and iza = dmul_nv("iza"^sk) and izb = dmul_nv("izb"^sk)
    and ax = dmul_nv("ax"^sk) and ay = dmul_nv("ay"^sk) in
    let ths = [find_asm (dmul_rep (2 * k + 1) tr) asl;
               find_asm (dmul_inveq iz z) asl;
               find_asm (dmul_deq iza iz iz) asl;
               find_asm (dmul_deq izb iza iz) asl;
               find_asm (dmul_lt ax) asl; find_asm (dmul_deq ax x iza) asl;
               find_asm (dmul_lt ay) asl; find_asm (dmul_deq ay y izb) asl] in
    ASSUME_TAC (MATCH_MP DMUL_AFFINE_ENTRY (end_itlist CONJ ths)) gl)
   (0--7));;

let DMUL_PTABLE_MATH_TAC =
  DMUL_PTABLE_POW_TAC THEN DMUL_PTABLE_BOUNDS_TAC THEN DMUL_PTABLE_IP7_TAC THEN
  REPEAT DMUL_MONTMUL_FWD_TAC THEN REPEAT DMUL_NZ_FWD_TAC THEN
  DMUL_PTABLE_IP7_INV_TAC THEN DMUL_PTABLE_BATCH_TAC THEN
  DMUL_PTABLE_AFFINE_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* The symbolic simulation of the table construction.                       *)
(* ------------------------------------------------------------------------- *)

let DMUL_ABBREV_READS_TAC n names offs =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  EVERY (map2 (fun nm off ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [s,`s:armstate`; mk_small_numeral off,`off:num`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 6)) s`)))
   names offs);;

let dmul_ptable_montmuls =
  let blk k =
    let sk = string_of_int k and sk1 = string_of_int (k-1) in
    [("iz"^sk,3232); ("ip"^sk1,3184); ("iza"^sk,3280); ("izb"^sk,3328);
     ("ax"^sk,2080 + 96 * k); ("ay"^sk,2128 + 96 * k)] in
  List.concat (map blk [7;6;5;4;3;2;1]) @
  [("iza0",3280); ("izb0",3328); ("ax0",2080); ("ay0",2128)];;

let DMUL_PTABLE_SIM_TAC =
  let EXEC = P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC in
  ARM_STEPS_TAC EXEC (1--3) THEN LOCAL_JDOUBLE_TAC 4 THEN
  DMUL_ABBREV_READS_TAC 4 ["dx";"dy";"dz"] [592;640;688] THEN
  EVERY (map (fun k ->
    let sk = string_of_int k in
    ARM_STEPS_TAC EXEC ((5*k)--(5*k+3)) THEN LOCAL_JADD_TAC (5*k+4) THEN
    DMUL_ABBREV_READS_TAC (5*k+4) ["jx"^sk;"jy"^sk;"jz"^sk]
      [928+144*k;976+144*k;1024+144*k]) (1--7)) THEN
  EVERY (map (fun j ->
    ARM_STEPS_TAC EXEC ((40+5*j)--(43+5*j)) THEN
    LOCAL_MONTMUL_TAC (44+5*j) THEN
    DMUL_ABBREV_READS_TAC (44+5*j) ["pz"^string_of_int j] [2848+48*j])
   (0--6)) THEN
  ARM_STEPS_TAC EXEC (75--77) THEN LOCAL_MONTINV_TAC 78 THEN
  DMUL_ABBREV_READS_TAC 78 ["ip7"] [3184] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `ip7:num`)) THEN
  EVERY (map2 (fun i (nm,off) ->
    ARM_STEPS_TAC EXEC ((79+5*i)--(82+5*i)) THEN
    LOCAL_MONTMUL_TAC (83+5*i) THEN
    DMUL_ABBREV_READS_TAC (83+5*i) [nm] [off])
   (0--45) dmul_ptable_montmuls);;

let DMUL_PTABLE_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q:(int#int)option` THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[ARITH_RULE `96 * 8 = 768`]
   (SPECL [`word_add stackpointer (word 2080):int64`; `8`]
     DMUL_TABOK_MEMORY)) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCARD_ASSUMPTIONS_TAC
   (fun th -> exists (fun v -> type_of v = `:armstate`) (frees(concl th)));;

(* ------------------------------------------------------------------------- *)
(* The table construction segment.                                          *)
(* ------------------------------------------------------------------------- *)

let DMUL_PTABLE_CORRECT = time prove
 (`!x y z pc tables stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4304) (word pc,0xb474)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x168) /\
               read SP s = word_add stackpointer (word 448) /\
               bignum_triple_from_memory
                 (word_add stackpointer (word 928),6) s = (x,y,z))
          (\s. read PC s = word(pc + 0x540) /\
               !Q. Q IN group_carrier p384_group /\
                   ~(Q = group_id p384_group) /\
                   represents_p384 Q (x,y,z)
                   ==> dmul_tabok Q 8
                        (read (memory :> bytes
                           (word_add stackpointer (word 2080),768)) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,3376)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  DMUL_PTABLE_SIM_TAC THEN DMUL_PTABLE_FINAL_TAC THEN DMUL_PTABLE_MATH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main correctness theorem, from pc + 0x14 (after the register saves    *)
(* and stack allocation) to pc + 0x5ec.                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The G table and other small lemmas.                                      *)
(* ------------------------------------------------------------------------- *)

let DMUL_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data <=>
   read (memory :> bytes(tab,3072)) s =
   num_of_bytelist p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num`
              p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data)]);;

let DMUL_GTABLE_THM = GENL [`wpc:int64`; `s:armstate`]
  (DMUL_GTABLE_RULE p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data);;

let DMUL_GTABLE_TABOK = prove
 (`!wpc s. read (memory :> bytes(wpc,3072)) s =
           num_of_bytelist p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data
           ==> dmul_tabok G_384 32
                (num_of_bytelist
                   p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `3072 = 96 * 32`] THEN
  MATCH_MP_TAC DMUL_TABOK_MEMORY THEN MATCH_MP_TAC DMUL_GTABLE_THM THEN
  FIRST_ASSUM ACCEPT_TAC);;

let DMUL_GTABLE_ENTRY0 = prove
 (`!wpc s. read (memory :> bytes(wpc,3072)) s =
           num_of_bytelist p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data
           ==> represents2_p384 G_384
                (read (memory :> bytes(wpc,8 * 6)) s,
                 read (memory :> bytes(word_add wpc (word 48),8 * 6)) s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[WORD_ADD_0] o CONV_RULE NUM_REDUCE_CONV o
             SPEC `0` o MATCH_MP DMUL_GTABLE_THM) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  SIMP_TAC[GROUP_POW_1; GENERATOR_IN_GROUP_CARRIER_384]);;

let DMUL_R_NONZERO = prove
 (`!x y z t.
     ~(z = 0) /\
     (!Q. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
          represents_p384 Q (x,y,z) ==> dmul_tabok Q 8 t)
     ==> !Q. Q IN group_carrier p384_group /\ represents_p384 Q (x,y,z)
             ==> Q IN group_carrier p384_group /\ dmul_tabok Q 8 t`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[P384_GROUP] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REPRESENTS_P384_EQ_NONE) THEN
  ASM_REWRITE_TAC[]);;

let DMUL_R_ZERO = prove
 (`!gx gy t.
     represents2_p384 G_384 (gx,gy) /\
     (!Q. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
          represents_p384 Q (gx,gy,2 EXP 384 MOD p_384) ==> dmul_tabok Q 8 t)
     ==> !Q. Q = G_384 ==> Q IN group_carrier p384_group /\ dmul_tabok Q 8 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REPRESENTS_P384_2; GENERATOR_IN_GROUP_CARRIER_384] THEN
  REWRITE_TAC[P384_GROUP; G_384; distinctness "option"]);;

let DMUL_FINAL_ZERO = prove
 (`!x y z n m t.
     z = 0 /\
     (!Q. Q = G_384
          ==> represents_p384
               (group_mul p384_group (group_pow p384_group Q 0)
                                     (group_pow p384_group G_384 m)) t)
     ==> !P. P IN group_carrier p384_group /\ represents_p384 P (x,y,z)
             ==> represents_p384
                  (group_mul p384_group (group_pow p384_group P n)
                                        (group_pow p384_group G_384 m)) t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `G_384`)) THEN
  REWRITE_TAC[GROUP_POW_0] THEN DISCH_TAC THEN
  X_GEN_TAC `P:(int#int)option` THEN STRIP_TAC THEN
  SUBGOAL_THEN `P = group_id p384_group` SUBST1_TAC THENL
   [REWRITE_TAC[P384_GROUP] THEN ASM_MESON_TAC[REPRESENTS_P384_EQ_NONE];
    ASM_REWRITE_TAC[GROUP_POW_ID]]);;

let DMUL_WORDLIST7_0 = prove
 (`!a b c d e f:int64.
     bignum_of_wordlist [a;b;c;d;e;f;word 0] = bignum_of_wordlist [a;b;c;d;e;f]`,
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC);;

let DMUL_MONTONE = prove
 (`bignum_of_wordlist
    [word 18446744069414584321; word 4294967295; word 1; word 0; word 0;
     word 0] = 2 EXP 384 MOD p_384`,
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the segments.                                                *)
(* ------------------------------------------------------------------------- *)

let DMUL_PTABLE_CORRECT' =
  REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
     (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
       (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ] DMUL_PTABLE_CORRECT)));;

let DMUL_ACC_ADDR_FIX = CONJ
  (WORD_RULE `word_add (word_add stackpointer (word 448)) (word (8 * 6)):int64 =
              word_add stackpointer (word 496)`)
  (WORD_RULE `word_add (word_add stackpointer (word 448)) (word (16 * 6)):int64 =
              word_add stackpointer (word 544)`);;

(* After the main loop (state s_n): copy the accumulator to the output. *)

let DMUL_OUTPUT_TAC n =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[DMUL_ACC_ADDR_FIX] o
    check (fun th -> is_forall(concl th) && free_in s (concl th))) THEN
  ABBREV_TAC(vsubst [s,`s:armstate`]
    `rx = read (memory :> bytes(word_add stackpointer (word 448),8 * 6)) s`) THEN
  ABBREV_TAC(vsubst [s,`s:armstate`]
    `ry = read (memory :> bytes(word_add stackpointer (word 496),8 * 6)) s`) THEN
  ABBREV_TAC(vsubst [s,`s:armstate`]
    `rz = read (memory :> bytes(word_add stackpointer (word 544),8 * 6)) s`) THEN
  BIGNUM_LDIGITIZE_TAC "rx_" (vsubst [s,`s:armstate`]
    `read (memory :> bytes(word_add stackpointer (word 448),8 * 6)) s`) THEN
  BIGNUM_LDIGITIZE_TAC "ry_" (vsubst [s,`s:armstate`]
    `read (memory :> bytes(word_add stackpointer (word 496),8 * 6)) s`) THEN
  BIGNUM_LDIGITIZE_TAC "rz_" (vsubst [s,`s:armstate`]
    `read (memory :> bytes(word_add stackpointer (word 544),8 * 6)) s`) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC
   ((n+1)--(n+18)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* The rest of the proof after the test of the z coordinate of the point
   (state s20), in the two cases. If z = 0 (zcase = true) the code uses the
   generator G_384 in place of the point, from the first G table entry with
   z coordinate 2^384 mod p_384 (Montgomery 1), and scalar 0. *)

let DMUL_MAIN_BRANCH_TAC zcase =
  let EXEC = P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC in
  let nq = if zcase then `0` else `n:num` in
  let jx,jy,jz =
    if zcase then `gx:num`,`gy:num`,`2 EXP 384 MOD p_384`
    else `x:num`,`y:num`,`z:num` in
  let rd off = vsubst [mk_small_numeral off,`off:num`]
    `read (memory :> bytes(word_add stackpointer (word off),8 * 6)) s87` in
  let rtm =
    if zcase then `\Q:(int#int)option. Q = G_384`
    else `\Q:(int#int)option.
             Q IN group_carrier p384_group /\ represents_p384 Q (x,y,z)` in
  let rlemma,rhyp =
    if zcase then DMUL_R_ZERO,`represents2_p384 G_384 (gx,gy)`
    else DMUL_R_NONZERO,`~(z = 0)` in
  ARM_STEPS_TAC EXEC (21--81) THEN
  SUBGOAL_THEN
   (vsubst [nq,`k:num`]
     `read (memory :> bytes(word_add stackpointer (word 3376),8 * 7)) s81 = k`)
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_WORDLIST7_0] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  LOCAL_RECODE_TAC `5` nq 82 THEN
  ARM_STEPS_TAC EXEC (83--86) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 3440),8 * 7)) s86 = m`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_WORDLIST7_0];
    ALL_TAC] THEN
  LOCAL_RECODE_TAC `7` `m:num` 87 THEN
  SUBGOAL_THEN
   (list_mk_conj [mk_eq(rd 928,jx); mk_eq(rd 976,jy); mk_eq(rd 1024,jz)])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_MONTONE];
    ALL_TAC] THEN
  DMUL_LOCAL_SIM_TAC (EXEC,DMUL_PTABLE_CORRECT')
   [jx; jy; jz; `pc:num`; `tables:num`; `stackpointer:int64`] 88 THEN
  ABBREV_TAC
   `atv = read (memory :> bytes(word_add stackpointer (word 2080),768)) s88` THEN
  ARM_STEPS_TAC EXEC (89--98) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 448),144)) s98 = 0`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `144 = 8 * 18`] THEN
    CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> ASSUME_TAC(MATCH_MP rlemma (CONJ (ASSUME rhyp) th))) o
    check (fun th -> is_forall(concl th) && free_in `atv:num` (concl th))) THEN
  DMUL_LOCAL_SIM_TAC (EXEC,DMUL_MAINLOOP_CORRECT)
   [rtm; nq; `m:num`;
    `num_of_bytelist p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data`;
    `tables:num`; `pc:num`; `stackpointer:int64`] 99 THEN
  DMUL_OUTPUT_TAC 99 THEN
  (if zcase then
     MATCH_MP_TAC DMUL_FINAL_ZERO THEN CONJ_TAC THENL
      [REFL_TAC;
       FIRST_ASSUM(MATCH_ACCEPT_TAC o check (fun th ->
         is_forall(concl th) && free_in `rx:num` (concl th)))]
   else ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main correctness theorem.                                            *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_CORRECT = time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer.
     aligned 16 stackpointer /\
     adrp_within_bounds (word tables) (word(pc + 0x18)) /\
     ALL (nonoverlapping (stackpointer,4304))
         [(word pc,0xb474); (word tables,3072); (res,144); (scalar,48);
          (point,144); (bscalar,48)] /\
     nonoverlapping (res,144) (word pc,0xb474)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x14) /\
               bytes_loaded s (word tables)
                 p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data /\
               read SP s = word_add stackpointer (word 448) /\
               C_ARGUMENTS [res; scalar; point; bscalar] s /\
               bignum_from_memory (scalar,6) s = n /\
               bignum_triple_from_memory (point,6) s = xyz /\
               bignum_from_memory (bscalar,6) s = m)
          (\s. read PC s = word(pc + 0x5ec) /\
               !P. P IN group_carrier p384_group /\ represents_p384 P xyz
                   ==> represents_p384
                        (group_mul p384_group (group_pow p384_group P n)
                                              (group_pow p384_group G_384 m))
                        (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X30] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,4304)])`,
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
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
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

  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--3) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (4--20) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] `read ZF s20 <=> a`) o concl)) THEN
  REWRITE_TAC[WORD_SUB_0; DMUL_OR6_EQ_0;
              ASSUME `bignum_of_wordlist [z_0; z_1; z_2; z_3; z_4; z_5] = z`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = 0` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV(REWRITE_CONV[th])) o
      check (can (term_match [] `read ZF s20 <=> a`) o concl)) THEN
    ASSUME_TAC th) THENL
   [DMUL_MAIN_BRANCH_TAC true; DMUL_MAIN_BRANCH_TAC false]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the standard ABI version.                                 *)
(* ------------------------------------------------------------------------- *)

let P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_SUBROUTINE_CORRECT = time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x18)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 4368),4368))
            [(word pc,0xb474); (word tables,3072); (res,144); (scalar,48);
             (point,144); (bscalar,48)] /\
        nonoverlapping (res,144) (word pc,0xb474)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar; point; bscalar] s /\
                  bignum_from_memory (scalar,6) s = n /\
                  bignum_triple_from_memory (point,6) s = xyz /\
                  bignum_from_memory (bscalar,6) s = m)
             (\s. read PC s = returnaddress /\
                  !P. P IN group_carrier p384_group /\ represents_p384 P xyz
                      ==> represents_p384
                           (group_mul p384_group (group_pow p384_group P n)
                                                 (group_pow p384_group G_384 m))
                           (bignum_triple_from_memory(res,6) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(word_sub stackpointer (word 4368),4368)])`,
  REWRITE_TAC[DMUL_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC
   (REWRITE_RULE[DMUL_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC]
      P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X30]` 4368);;

(* ------------------------------------------------------------------------- *)
(* Memory safety: the callee safety theorems without the f_events part,      *)
(* since the event trace of this function depends on the scalars.            *)
(* ------------------------------------------------------------------------- *)

let DMUL_MEMSAFE_OF_SAFE th =
  let f,body = dest_exists(concl th) in
  let vs,imp = strip_forall body in
  let ant,ens = dest_imp imp in
  let ensc,args = strip_comb ens in
  let pre = el 1 args and post = el 2 args and frame = el 3 args in
  let s,pbody = dest_abs post in
  let pcpart,expart = dest_conj pbody in
  let e2,ebody = dest_exists expart in
  let c1,rest = dest_conj ebody in
  let c2,c3 = dest_conj rest in
  let post' = mk_abs(s,mk_conj(pcpart,mk_exists(e2,mk_conj(c1,c3)))) in
  let ens' = list_mk_comb(ensc,[el 0 args;pre;post';frame]) in
  let goal = list_mk_forall(vs,mk_imp(ant,ens')) in
  prove(goal,
    X_CHOOSE_TAC f th THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun ath -> FIRST_X_ASSUM(MP_TAC o C MP ath o SPECL vs)) THEN
    DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC post THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let DMUL_JADD_MS = DMUL_MEMSAFE_OF_SAFE P384_MONTJADD_ALT_SUBROUTINE_SAFE;;
let DMUL_JDOUBLE_MS = DMUL_MEMSAFE_OF_SAFE P384_MONTJDOUBLE_ALT_SUBROUTINE_SAFE;;
let DMUL_JMIXADD_MS = DMUL_MEMSAFE_OF_SAFE P384_MONTJMIXADD_ALT_SUBROUTINE_SAFE;;
let DMUL_MONTINV_MS = DMUL_MEMSAFE_OF_SAFE BIGNUM_MONTINV_P384_SUBROUTINE_SAFE;;
let DMUL_MONTMUL_MS = DMUL_MEMSAFE_OF_SAFE BIGNUM_MONTMUL_P384_ALT_SUBROUTINE_SAFE;;

(* ------------------------------------------------------------------------- *)
(* Memory safety: simulation of the local subroutines, instantiating the     *)
(* initial trace of the subroutine theorem with the current one.             *)
(* ------------------------------------------------------------------------- *)

let LOCAL_JADD_MS_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dm_mc',P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x808,p384_montjadd_alt_mc,DMUL_JADD_MS)
  [`read events s`; `read X0 s`; `read X1 s`; `read X2 s`;
   `pc + 0x808`; `read SP s`; `read X30 s`];;

let LOCAL_JDOUBLE_MS_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dm_mc',P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x4b1c,p384_montjdouble_alt_mc,DMUL_JDOUBLE_MS)
  [`read events s`; `read X0 s`; `read X1 s`;
   `pc + 0x4b1c`; `read SP s`; `read X30 s`];;

let LOCAL_JMIXADD_MS_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dm_mc',P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x6d78,p384_montjmixadd_alt_mc,DMUL_JMIXADD_MS)
  [`read events s`; `read X0 s`; `read X1 s`; `read X2 s`;
   `pc + 0x6d78`; `read SP s`; `read X30 s`];;

let LOCAL_MONTINV_MS_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dm_mc',P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0x9c48,bignum_montinv_p384_mc,DMUL_MONTINV_MS)
  [`read events s`; `read X0 s`; `read X1 s`;
   `pc + 0x9c48`; `read SP s`; `read X30 s`];;

let LOCAL_MONTMUL_MS_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dm_mc',P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,
    0xb028,bignum_montmul_p384_alt_mc,DMUL_MONTMUL_MS)
  [`read events s`; `read X0 s`; `read X1 s`; `read X2 s`;
   `pc + 0xb028`; `read SP s`; `read X30 s`];;

(* Case split on the condition of a conditional PC at state n. *)

let DMUL_BRANCH_TAC n (tac1:tactic) (tac2:tactic) =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  let pat = vsubst [s,`s:armstate`] `read PC s = a` in
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if can (term_match [] pat) tm && is_cond (rand tm) then
      let c,_ = dest_cond(rand tm) in
      ASM_CASES_TAC c THENL
       [PC_REWRITE_TAC n [ASSUME c] THEN tac1;
        PC_REWRITE_TAC n [ASSUME (mk_neg c)] THEN tac2]
    else NO_TAC);;

(* The local subroutine theorems stated directly here are instantiated
   with `read events s`, whose addresses must first be normalized in the
   same way as those of the instantiated precondition. *)

let DMUL_NORMALIZE_EVENTS_TAC n =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  let pat = vsubst [s,`s:armstate`] `read events s = e` in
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
        aligned 16 stackpointer /\ idx < 32 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,928) (word pc,0xb474) /\
        nonoverlapping (stackpointer,928) (word_add tab (word(96 * idx)),96)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
                  read PC s = word(pc + 0x670) /\
                  read SP s = word_add stackpointer (word 448) /\
                  read X30 s = returnaddress /\
                  read X0 s = tab /\ read X1 s = iword d /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2
                      [word_add tab (word(96 * idx)),96; stackpointer,928]
                      [stackpointer,928])
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
              MAYCHANGE [memory :> bytes(stackpointer,928)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `iword d:int64 =
    (if d < &0 then word_neg(word(2 * idx + 1)) else word(2 * idx + 1))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_ARITH `~(&n:int < &0)`;
                prove(`!i. --(&(2 * i + 1)):int < &0`,
                      REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT] THEN ARITH_TAC)] THEN
    REWRITE_TAC[IWORD_INT_NEG; GSYM WORD_IWORD];
    FIRST_X_ASSUM(K ALL_TAC o check (is_disj o concl))] THEN
  SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
  ABBREV_TAC `ent = word_add tab (word(96 * idx)):int64` THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--6) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[DMUL_ADDCHK_ABS; DMUL_ADDCHK_OFFSET; ASSUME `idx < 32`] o
    check (can (term_match [] `read X0 s6 = a`) o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `word_add tab (word (96 * idx)) = ent`]) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (7--39) THEN
  LOCAL_JMIXADD_MS_TAC 40 THEN
  BIGNUM_LDIGITIZE_TAC "az_"
   `read (memory :> bytes (word_add stackpointer (word 688),8 * 6)) s40` THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (41--49) THEN
  DMUL_BRANCH_TAC 49
   (ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (50--69) THEN
    DMUL_MS_FINAL_TAC)
   (ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (50--53) THEN
    LOCAL_MONTMUL_MS_TAC 54 THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (55--58) THEN
    LOCAL_MONTMUL_MS_TAC 59 THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (60--63) THEN
    LOCAL_MONTMUL_MS_TAC 64 THEN
    BIGNUM_LDIGITIZE_TAC "vv_"
     `read (memory :> bytes (word_add stackpointer (word 832),8 * 6)) s64` THEN
    BIGNUM_LDIGITIZE_TAC "y_"
     `read (memory :> bytes (word_add stackpointer (word 496),8 * 6)) s64` THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (65--82) THEN
    DMUL_BRANCH_TAC 82
     (ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (83--102) THEN
      DMUL_MS_FINAL_TAC)
     (ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (83--85) THEN
      LOCAL_JDOUBLE_MS_TAC 86 THEN
      ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (87--89) THEN
      DMUL_MS_FINAL_TAC)));;

let LOCAL_ADDCHK_MS_TAC dtm idxtm =
  DMUL_LOCAL_MS_SIM_TAC
   (P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,DMUL_LOCAL_ADDCHK_MEMSAFE)
   [`read X0 s`; dtm; idxtm; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read X30 s`; `read events s`];;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the table construction segment.                          *)
(* ------------------------------------------------------------------------- *)

let DMUL_PTABLE_MS_SIM_TAC =
  let EXEC = P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC in
  ARM_STEPS_TAC EXEC (1--3) THEN LOCAL_JDOUBLE_MS_TAC 4 THEN
  EVERY (map (fun k ->
    ARM_STEPS_TAC EXEC ((5*k)--(5*k+3)) THEN LOCAL_JADD_MS_TAC (5*k+4))
   (1--7)) THEN
  EVERY (map (fun j ->
    ARM_STEPS_TAC EXEC ((40+5*j)--(43+5*j)) THEN LOCAL_MONTMUL_MS_TAC (44+5*j))
   (0--6)) THEN
  ARM_STEPS_TAC EXEC (75--77) THEN LOCAL_MONTINV_MS_TAC 78 THEN
  EVERY (map (fun i ->
    ARM_STEPS_TAC EXEC ((79+5*i)--(82+5*i)) THEN LOCAL_MONTMUL_MS_TAC (83+5*i))
   (0--45));;

let DMUL_PTABLE_MEMSAFE = time prove
 (`!pc tables stackpointer e.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4304) (word pc,0xb474)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x168) /\
               read SP s = word_add stackpointer (word 448) /\
               read events s = e)
          (\s. read PC s = word(pc + 0x540) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [stackpointer,3376] [stackpointer,3376])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,3376)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  DMUL_PTABLE_MS_SIM_TAC THEN DMUL_MS_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the main loop. The digit bytes are known from the        *)
(* recoding, which bounds the table indices.                                 *)
(* ------------------------------------------------------------------------- *)

let DMUL_MS_LOOP_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DMUL_MEMSAFE_CONJ_TAC THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT;
               ARITH_RULE `i < 385 ==> i < 2 EXP 64`] THEN
  ARITH_TAC;;

let DMUL_MS_GPART_TAC n =
  let EXEC = P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC in
  DMUL_GPART_PRE_TAC n THEN
  ASM_CASES_TAC `wnaf_digit 7 m i = &0` THENL
   [PC_REWRITE_TAC (n+3) [ASSUME `wnaf_digit 7 m i = &0`] THEN
    ARM_STEPS_TAC EXEC [n+4] THEN DMUL_MS_LOOP_FINAL_TAC;
    PC_REWRITE_TAC (n+3) [ASSUME `~(wnaf_digit 7 m i = &0)`] THEN
    MP_TAC(SPECL [`7`; `m:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `idx2:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    ARM_STEPS_TAC EXEC [n+4;n+5] THEN
    LOCAL_ADDCHK_MS_TAC `wnaf_digit 7 m i` `idx2:num` (n+6) THEN
    ARM_STEPS_TAC EXEC [n+7] THEN DMUL_MS_LOOP_FINAL_TAC];;

let DMUL_MS_QPART_TAC =
  PC_REWRITE_TAC 7 [ASSUME `~(wnaf_digit 5 nq i = &0)`] THEN
  MP_TAC(SPECL [`5`; `nq:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx1:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `idx1 < 32` ASSUME_TAC THENL
   [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (8--9) THEN
  LOCAL_ADDCHK_MS_TAC `wnaf_digit 5 nq i` `idx1:num` 10;;

let dmul_ms_loopinv = `\i s.
  (read SP s = word_add stackpointer (word 448) /\
   read X19 s = word tables /\
   read X24 s = word_sub (word i) (word 1) /\
   read (memory :> bytes(word_add stackpointer (word 3504),385)) s =
     wnaf_bytes 5 nq 385 /\
   read (memory :> bytes(word_add stackpointer (word 3904),385)) s =
     wnaf_bytes 7 m 385 /\
   (exists ea. read events s = APPEND ea e /\
               memaccess_inbounds ea [word tables,3072; stackpointer,4304]
                                     [stackpointer,4304])) /\
  (read CF s <=> ~(i = 0))`;;

let DMUL_MAINLOOP_MEMSAFE = time prove
 (`!nq m pc tables stackpointer e.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4304) (word pc,0xb474) /\
     nonoverlapping (stackpointer,4304) (word tables,3072)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x568) /\
               read SP s = word_add stackpointer (word 448) /\
               read X19 s = word tables /\
               read X24 s = word 384 /\
               read (memory :> bytes(word_add stackpointer (word 3504),385)) s =
                 wnaf_bytes 5 nq 385 /\
               read (memory :> bytes(word_add stackpointer (word 3904),385)) s =
                 wnaf_bytes 7 m 385 /\
               read events s = e)
          (\s. read PC s = word(pc + 0x5a4) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [word tables,3072; stackpointer,4304]
                                       [stackpointer,4304])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X24; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,4304)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PDOWN_TAC `385` `pc + 0x568` `pc + 0x5a0` dmul_ms_loopinv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN DMUL_MEMSAFE_CONJ_TAC THEN CONV_TAC WORD_REDUCE_CONV;

    (*** Loop body: double, then the P digit, then the G digit ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--3) THEN
    LOCAL_JDOUBLE_MS_TAC 4 THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (5--5) THEN
    MP_TAC(SPECL [`word_add stackpointer (word 3504):int64`; `5`; `nq:num`;
                  `385`; `i:num`; `s5:armstate`] READ_WNAF_BYTE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
      NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (6--6) THEN
    DMUL_DIGIT_X1_TAC `5` `nq:num` 6 THEN
    ASM_CASES_TAC `wnaf_digit 5 nq i = &0` THENL
     [PC_REWRITE_TAC 7 [ASSUME `wnaf_digit 5 nq i = &0`] THEN
      DMUL_MS_GPART_TAC 7;
      DMUL_MS_QPART_TAC THEN DMUL_MS_GPART_TAC 10];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit ***)

    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DMUL_MEMSAFE_CONJ_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main memory safety theorem.                                           *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECODE_MS_TAC wtm ktm =
  let th = REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] DMUL_LOCAL_RECODE_MEMSAFE in
  DMUL_LOCAL_MS_SIM_TAC (P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC,th)
   [`read X0 s`; `read X1 s`; wtm; ktm; `pc:num`; `tables:num`;
    `read X30 s`; `read events s`];;

let DMUL_MS_MAIN_BRANCH_TAC zcase =
  let EXEC = P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC in
  let nq = if zcase then `0` else `n:num` in
  ARM_STEPS_TAC EXEC (21--81) THEN
  SUBGOAL_THEN
   (vsubst [nq,`k:num`]
     `read (memory :> bytes(word_add stackpointer (word 3376),8 * 7)) s81 = k`)
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_WORDLIST7_0] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  LOCAL_RECODE_MS_TAC `5` nq 82 THEN
  ARM_STEPS_TAC EXEC (83--86) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 3440),8 * 7)) s86 = m`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[DMUL_WORDLIST7_0];
    ALL_TAC] THEN
  LOCAL_RECODE_MS_TAC `7` `m:num` 87 THEN
  DMUL_LOCAL_MS_SIM_TAC (EXEC,DMUL_PTABLE_MEMSAFE)
   [`pc:num`; `tables:num`; `stackpointer:int64`; `read events s`] 88 THEN
  ARM_STEPS_TAC EXEC (89--98) THEN
  DMUL_LOCAL_MS_SIM_TAC (EXEC,DMUL_MAINLOOP_MEMSAFE)
   [nq; `m:num`; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read events s`] 99 THEN
  ARM_STEPS_TAC EXEC (100--117) THEN
  DMUL_MS_FINAL_TAC;;

let P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_MEMSAFE = time prove
 (`!e res scalar point bscalar tables pc stackpointer.
     aligned 16 stackpointer /\
     adrp_within_bounds (word tables) (word(pc + 0x18)) /\
     ALL (nonoverlapping (stackpointer,4304))
         [(word pc,0xb474); (word tables,3072); (res,144); (scalar,48);
          (point,144); (bscalar,48)] /\
     nonoverlapping (res,144) (word pc,0xb474)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x14) /\
               bytes_loaded s (word tables)
                 p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data /\
               read SP s = word_add stackpointer (word 448) /\
               C_ARGUMENTS [res; scalar; point; bscalar] s /\
               read events s = e)
          (\s. read PC s = word(pc + 0x5ec) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [scalar,48; point,144; bscalar,48; res,144;
                    stackpointer,4304; word tables,3072]
                   [res,144; stackpointer,4304])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X30] ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(stackpointer,4304)])`,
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
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_add point (word 96),8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 6)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 6)) s0` THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--3) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (4--20) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] `read ZF s20 <=> a`) o concl)) THEN
  REWRITE_TAC[WORD_SUB_0; DMUL_OR6_EQ_0;
              ASSUME `bignum_of_wordlist [z_0; z_1; z_2; z_3; z_4; z_5] = z`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = 0` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV(REWRITE_CONV[th])) o
      check (can (term_match [] `read ZF s20 <=> a`) o concl)) THEN
    ASSUME_TAC th) THENL
   [DMUL_MS_MAIN_BRANCH_TAC true; DMUL_MS_MAIN_BRANCH_TAC false]);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the standard ABI version. ARM_ADD_RETURN_STACK_TAC       *)
(* treats a theorem without f_events like a functional correctness theorem,  *)
(* identifying the initial traces of the core and the wrapper, which fails   *)
(* because of the stores of the register saves. So we instantiate the core   *)
(* theorem with the trace after the saves by hand.                           *)
(* ------------------------------------------------------------------------- *)

let DMUL_SPEC_EVENTS_TAC n th0 rest =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  let pat = vsubst [s,`s:armstate`] `read events s = e:(uarch_event)list` in
  FIRST_ASSUM(fun th ->
    if can (term_match [s] pat) (concl th)
    then MP_TAC(SPECL (rand(concl th)::rest) th0)
    else NO_TAC);;

let P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_SUBROUTINE_SAFE = time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x18)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 4368),4368))
            [(word pc,0xb474); (word tables,3072); (res,144); (scalar,48);
             (point,144); (bscalar,48)] /\
        nonoverlapping (res,144) (word pc,0xb474)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p384_montjscalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p384_montjscalarmuldouble_VARIABLE_TIME_alt_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar; point; bscalar] s /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2
                      [scalar,48; point,144; bscalar,48; res,144;
                       word_sub stackpointer (word 4368),4368;
                       word tables,3072]
                      [res,144; word_sub stackpointer (word 4368),4368])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,144);
                      memory :> bytes(word_sub stackpointer (word 4368),4368)])`,
  REWRITE_TAC[DMUL_BYTES_LOADED_DATA;
              fst P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4368 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; PAIRWISE; ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (1--5) THEN
  DMUL_SPEC_EVENTS_TAC 5
   (REWRITE_RULE[DMUL_BYTES_LOADED_DATA;
                 fst P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC]
      P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_MEMSAFE)
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `tables:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  ASM_REWRITE_TAC[] THEN
  TRY(ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ALIGNED_WORD_TAC THEN
    TRY DISJ2_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC]) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  ARM_BIGSTEP_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC "s6" THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ARM_STEPS_TAC P384_MONTJSCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC (7--12) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DMUL_DISCHARGE_MEMSAFE_TAC);;
