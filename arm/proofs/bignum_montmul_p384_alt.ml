(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Montgomery multiplication modulo p_384.                                   *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/p384/bignum_montmul_p384_alt.o";;
 ****)

let bignum_montmul_p384_alt_mc =
  define_assert_from_elf "bignum_montmul_p384_alt_mc" "arm/p384/bignum_montmul_p384_alt.o"
[
  0xa9bb53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &80))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9036bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa90473fb;       (* arm_STP X27 X28 SP (Immediate_Offset (iword (&64))) *)
  0xa9401023;       (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  0xf9400045;       (* arm_LDR X5 X2 (Immediate_Offset (word 0)) *)
  0xf9400446;       (* arm_LDR X6 X2 (Immediate_Offset (word 8)) *)
  0xb2407fe7;       (* arm_MOV X7 (rvalue (word 4294967295)) *)
  0xd2800028;       (* arm_MOV X8 (rvalue (word 1)) *)
  0xa9412829;       (* arm_LDP X9 X10 X1 (Immediate_Offset (iword (&16))) *)
  0xa9422c21;       (* arm_LDP X1 X11 X1 (Immediate_Offset (iword (&32))) *)
  0xf940084c;       (* arm_LDR X12 X2 (Immediate_Offset (word 16)) *)
  0xf9400c4d;       (* arm_LDR X13 X2 (Immediate_Offset (word 24)) *)
  0xf940104e;       (* arm_LDR X14 X2 (Immediate_Offset (word 32)) *)
  0xf9401442;       (* arm_LDR X2 X2 (Immediate_Offset (word 40)) *)
  0x9b057c6f;       (* arm_MUL X15 X3 X5 *)
  0x9bc57c70;       (* arm_UMULH X16 X3 X5 *)
  0x9b057c91;       (* arm_MUL X17 X4 X5 *)
  0x9bc57c93;       (* arm_UMULH X19 X4 X5 *)
  0x9b057d34;       (* arm_MUL X20 X9 X5 *)
  0xd3607df5;       (* arm_LSL X21 X15 32 *)
  0x9b067c76;       (* arm_MUL X22 X3 X6 *)
  0x9bc57d37;       (* arm_UMULH X23 X9 X5 *)
  0x9b067c98;       (* arm_MUL X24 X4 X6 *)
  0xab100230;       (* arm_ADDS X16 X17 X16 *)
  0xba130291;       (* arm_ADCS X17 X20 X19 *)
  0x9b057d53;       (* arm_MUL X19 X10 X5 *)
  0xba170273;       (* arm_ADCS X19 X19 X23 *)
  0x9b057c34;       (* arm_MUL X20 X1 X5 *)
  0x9bc57d57;       (* arm_UMULH X23 X10 X5 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9b057d77;       (* arm_MUL X23 X11 X5 *)
  0x9bc57c39;       (* arm_UMULH X25 X1 X5 *)
  0xba1902f7;       (* arm_ADCS X23 X23 X25 *)
  0x9bc57d65;       (* arm_UMULH X5 X11 X5 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0xab1501ef;       (* arm_ADDS X15 X15 X21 *)
  0xd360fdf9;       (* arm_LSR X25 X15 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc67c7b;       (* arm_UMULH X27 X3 X6 *)
  0xcb15021c;       (* arm_SUB X28 X16 X21 *)
  0xeb1a02b5;       (* arm_SUBS X21 X21 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a039a;       (* arm_ADD X26 X28 X26 *)
  0xab0f0339;       (* arm_ADDS X25 X25 X15 *)
  0x9a1f03fc;       (* arm_ADC X28 XZR XZR *)
  0xeb15021f;       (* arm_CMP X16 X21 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1c0271;       (* arm_SBCS X17 X19 X28 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0xab160355;       (* arm_ADDS X21 X26 X22 *)
  0xba180210;       (* arm_ADCS X16 X16 X24 *)
  0x9b067d36;       (* arm_MUL X22 X9 X6 *)
  0xba160231;       (* arm_ADCS X17 X17 X22 *)
  0x9b067d56;       (* arm_MUL X22 X10 X6 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9b067c36;       (* arm_MUL X22 X1 X6 *)
  0xba1602f6;       (* arm_ADCS X22 X23 X22 *)
  0x9b067d77;       (* arm_MUL X23 X11 X6 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9bc67c98;       (* arm_UMULH X24 X4 X6 *)
  0x9b0c7c79;       (* arm_MUL X25 X3 X12 *)
  0xab1b0210;       (* arm_ADDS X16 X16 X27 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9bc67d38;       (* arm_UMULH X24 X9 X6 *)
  0xba180294;       (* arm_ADCS X20 X20 X24 *)
  0x9bc67d58;       (* arm_UMULH X24 X10 X6 *)
  0xba1802d6;       (* arm_ADCS X22 X22 X24 *)
  0x9bc67c38;       (* arm_UMULH X24 X1 X6 *)
  0xba1800a5;       (* arm_ADCS X5 X5 X24 *)
  0x9bc67d66;       (* arm_UMULH X6 X11 X6 *)
  0x9a0602e6;       (* arm_ADC X6 X23 X6 *)
  0x9b0c7c97;       (* arm_MUL X23 X4 X12 *)
  0xd3607eb8;       (* arm_LSL X24 X21 32 *)
  0xab1802b5;       (* arm_ADDS X21 X21 X24 *)
  0xd360feba;       (* arm_LSR X26 X21 32 *)
  0x9a9a375b;       (* arm_CINC X27 X26 Condition_CS *)
  0xcb18021c;       (* arm_SUB X28 X16 X24 *)
  0xeb1b0318;       (* arm_SUBS X24 X24 X27 *)
  0xda1f035a;       (* arm_SBC X26 X26 XZR *)
  0x8b1b039b;       (* arm_ADD X27 X28 X27 *)
  0xab15035a;       (* arm_ADDS X26 X26 X21 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa1a0230;       (* arm_SBCS X16 X17 X26 *)
  0xfa130291;       (* arm_SBCS X17 X20 X19 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0xab190374;       (* arm_ADDS X20 X27 X25 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0c7d37;       (* arm_MUL X23 X9 X12 *)
  0xba170231;       (* arm_ADCS X17 X17 X23 *)
  0x9b0c7d57;       (* arm_MUL X23 X10 X12 *)
  0xba1702d6;       (* arm_ADCS X22 X22 X23 *)
  0x9b0c7c37;       (* arm_MUL X23 X1 X12 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0c7d77;       (* arm_MUL X23 X11 X12 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e98;       (* arm_LSL X24 X20 32 *)
  0xab180294;       (* arm_ADDS X20 X20 X24 *)
  0xd360fe99;       (* arm_LSR X25 X20 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bcc7c7b;       (* arm_UMULH X27 X3 X12 *)
  0xab1b0210;       (* arm_ADDS X16 X16 X27 *)
  0x9bcc7c9b;       (* arm_UMULH X27 X4 X12 *)
  0xba1b0231;       (* arm_ADCS X17 X17 X27 *)
  0x9bcc7d3b;       (* arm_UMULH X27 X9 X12 *)
  0xba1b02d6;       (* arm_ADCS X22 X22 X27 *)
  0x9bcc7d5b;       (* arm_UMULH X27 X10 X12 *)
  0xba1b00a5;       (* arm_ADCS X5 X5 X27 *)
  0x9bcc7c3b;       (* arm_UMULH X27 X1 X12 *)
  0xba1b00c6;       (* arm_ADCS X6 X6 X27 *)
  0x9bcc7d6c;       (* arm_UMULH X12 X11 X12 *)
  0x9a0c02ec;       (* arm_ADC X12 X23 X12 *)
  0xcb180217;       (* arm_SUB X23 X16 X24 *)
  0xeb1a0318;       (* arm_SUBS X24 X24 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a02f7;       (* arm_ADD X23 X23 X26 *)
  0xab140339;       (* arm_ADDS X25 X25 X20 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1302d1;       (* arm_SBCS X17 X22 X19 *)
  0x9a9f27f3;       (* arm_CSET X19 Condition_CC *)
  0x9b0d7c76;       (* arm_MUL X22 X3 X13 *)
  0xab1602f6;       (* arm_ADDS X22 X23 X22 *)
  0x9b0d7c97;       (* arm_MUL X23 X4 X13 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0d7d37;       (* arm_MUL X23 X9 X13 *)
  0xba170231;       (* arm_ADCS X17 X17 X23 *)
  0x9b0d7d57;       (* arm_MUL X23 X10 X13 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0d7c37;       (* arm_MUL X23 X1 X13 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b0d7d77;       (* arm_MUL X23 X11 X13 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9b0e7c78;       (* arm_MUL X24 X3 X14 *)
  0x9bcd7c79;       (* arm_UMULH X25 X3 X13 *)
  0xab190210;       (* arm_ADDS X16 X16 X25 *)
  0x9bcd7c99;       (* arm_UMULH X25 X4 X13 *)
  0xba190231;       (* arm_ADCS X17 X17 X25 *)
  0x9bcd7d39;       (* arm_UMULH X25 X9 X13 *)
  0xba1900a5;       (* arm_ADCS X5 X5 X25 *)
  0x9bcd7d59;       (* arm_UMULH X25 X10 X13 *)
  0xba1900c6;       (* arm_ADCS X6 X6 X25 *)
  0x9bcd7c39;       (* arm_UMULH X25 X1 X13 *)
  0xba19018c;       (* arm_ADCS X12 X12 X25 *)
  0x9bcd7d6d;       (* arm_UMULH X13 X11 X13 *)
  0x9a0d02ed;       (* arm_ADC X13 X23 X13 *)
  0xd3607ed7;       (* arm_LSL X23 X22 32 *)
  0xab1702d6;       (* arm_ADDS X22 X22 X23 *)
  0xd360fed9;       (* arm_LSR X25 X22 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0xcb17021b;       (* arm_SUB X27 X16 X23 *)
  0xeb1a02f7;       (* arm_SUBS X23 X23 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a037a;       (* arm_ADD X26 X27 X26 *)
  0xab160339;       (* arm_ADDS X25 X25 X22 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xeb17021f;       (* arm_CMP X16 X23 *)
  0xfa190230;       (* arm_SBCS X16 X17 X25 *)
  0xfa1300a5;       (* arm_SBCS X5 X5 X19 *)
  0x9a9f27f1;       (* arm_CSET X17 Condition_CC *)
  0xab180353;       (* arm_ADDS X19 X26 X24 *)
  0x9b0e7c97;       (* arm_MUL X23 X4 X14 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b0e7d37;       (* arm_MUL X23 X9 X14 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b0e7d57;       (* arm_MUL X23 X10 X14 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b0e7c37;       (* arm_MUL X23 X1 X14 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9b0e7d77;       (* arm_MUL X23 X11 X14 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e78;       (* arm_LSL X24 X19 32 *)
  0xab180273;       (* arm_ADDS X19 X19 X24 *)
  0xd360fe79;       (* arm_LSR X25 X19 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9b027c7b;       (* arm_MUL X27 X3 X2 *)
  0x9bce7c7c;       (* arm_UMULH X28 X3 X14 *)
  0x9bc27c63;       (* arm_UMULH X3 X3 X2 *)
  0xab1c0210;       (* arm_ADDS X16 X16 X28 *)
  0x9bce7c9c;       (* arm_UMULH X28 X4 X14 *)
  0xba1c00a5;       (* arm_ADCS X5 X5 X28 *)
  0x9bce7d3c;       (* arm_UMULH X28 X9 X14 *)
  0xba1c00c6;       (* arm_ADCS X6 X6 X28 *)
  0x9bce7d5c;       (* arm_UMULH X28 X10 X14 *)
  0xba1c018c;       (* arm_ADCS X12 X12 X28 *)
  0x9bce7c3c;       (* arm_UMULH X28 X1 X14 *)
  0xba1c01ad;       (* arm_ADCS X13 X13 X28 *)
  0x9bce7d6e;       (* arm_UMULH X14 X11 X14 *)
  0x9a0e02ee;       (* arm_ADC X14 X23 X14 *)
  0xcb180217;       (* arm_SUB X23 X16 X24 *)
  0xeb1a0318;       (* arm_SUBS X24 X24 X26 *)
  0xda1f0339;       (* arm_SBC X25 X25 XZR *)
  0x8b1a02f7;       (* arm_ADD X23 X23 X26 *)
  0xab130339;       (* arm_ADDS X25 X25 X19 *)
  0x9a1f0231;       (* arm_ADC X17 X17 XZR *)
  0xeb18021f;       (* arm_CMP X16 X24 *)
  0xfa1900a5;       (* arm_SBCS X5 X5 X25 *)
  0xfa1100c6;       (* arm_SBCS X6 X6 X17 *)
  0x9a9f27f0;       (* arm_CSET X16 Condition_CC *)
  0xab1b02f1;       (* arm_ADDS X17 X23 X27 *)
  0x9b027c97;       (* arm_MUL X23 X4 X2 *)
  0xba1700a5;       (* arm_ADCS X5 X5 X23 *)
  0x9b027d37;       (* arm_MUL X23 X9 X2 *)
  0xba1700c6;       (* arm_ADCS X6 X6 X23 *)
  0x9b027d57;       (* arm_MUL X23 X10 X2 *)
  0xba17018c;       (* arm_ADCS X12 X12 X23 *)
  0x9b027c37;       (* arm_MUL X23 X1 X2 *)
  0xba1701ad;       (* arm_ADCS X13 X13 X23 *)
  0x9b027d77;       (* arm_MUL X23 X11 X2 *)
  0xba1701ce;       (* arm_ADCS X14 X14 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xd3607e38;       (* arm_LSL X24 X17 32 *)
  0xab180231;       (* arm_ADDS X17 X17 X24 *)
  0xd360fe39;       (* arm_LSR X25 X17 32 *)
  0x9a99373a;       (* arm_CINC X26 X25 Condition_CS *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0xab0300a3;       (* arm_ADDS X3 X5 X3 *)
  0xba0400c4;       (* arm_ADCS X4 X6 X4 *)
  0x9bc27d25;       (* arm_UMULH X5 X9 X2 *)
  0xba050185;       (* arm_ADCS X5 X12 X5 *)
  0x9bc27d46;       (* arm_UMULH X6 X10 X2 *)
  0xba0601a6;       (* arm_ADCS X6 X13 X6 *)
  0x9bc27c21;       (* arm_UMULH X1 X1 X2 *)
  0xba0101c1;       (* arm_ADCS X1 X14 X1 *)
  0x9bc27d62;       (* arm_UMULH X2 X11 X2 *)
  0x9a0202e2;       (* arm_ADC X2 X23 X2 *)
  0xcb180069;       (* arm_SUB X9 X3 X24 *)
  0xeb1a030a;       (* arm_SUBS X10 X24 X26 *)
  0xda1f032b;       (* arm_SBC X11 X25 XZR *)
  0x8b1a0129;       (* arm_ADD X9 X9 X26 *)
  0xab11016b;       (* arm_ADDS X11 X11 X17 *)
  0x9a1f020c;       (* arm_ADC X12 X16 XZR *)
  0xeb0a007f;       (* arm_CMP X3 X10 *)
  0xfa0b0083;       (* arm_SBCS X3 X4 X11 *)
  0xfa0c00a4;       (* arm_SBCS X4 X5 X12 *)
  0xfa1f00c5;       (* arm_SBCS X5 X6 XZR *)
  0xfa1f0021;       (* arm_SBCS X1 X1 XZR *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xda1f03e6;       (* arm_NGC X6 XZR *)
  0xab0f0129;       (* arm_ADDS X9 X9 X15 *)
  0xba150063;       (* arm_ADCS X3 X3 X21 *)
  0xba140084;       (* arm_ADCS X4 X4 X20 *)
  0xba1600a5;       (* arm_ADCS X5 X5 X22 *)
  0xba130021;       (* arm_ADCS X1 X1 X19 *)
  0xba110042;       (* arm_ADCS X2 X2 X17 *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0xeb07012a;       (* arm_SUBS X10 X9 X7 *)
  0xba070067;       (* arm_ADCS X7 X3 X7 *)
  0xba080088;       (* arm_ADCS X8 X4 X8 *)
  0xba1f00ab;       (* arm_ADCS X11 X5 XZR *)
  0xba1f002c;       (* arm_ADCS X12 X1 XZR *)
  0xba1f004d;       (* arm_ADCS X13 X2 XZR *)
  0xfa1f00df;       (* arm_SBCS XZR X6 XZR *)
  0x9a8a3126;       (* arm_CSEL X6 X9 X10 Condition_CC *)
  0x9a873063;       (* arm_CSEL X3 X3 X7 Condition_CC *)
  0x9a883084;       (* arm_CSEL X4 X4 X8 Condition_CC *)
  0x9a8b30a5;       (* arm_CSEL X5 X5 X11 Condition_CC *)
  0x9a8c3021;       (* arm_CSEL X1 X1 X12 Condition_CC *)
  0x9a8d3042;       (* arm_CSEL X2 X2 X13 Condition_CC *)
  0xa9000c06;       (* arm_STP X6 X3 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  0xa9020801;       (* arm_STP X1 X2 X0 (Immediate_Offset (iword (&32))) *)
  0xa94473fb;       (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&64))) *)
  0xa9436bf9;       (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa94263f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8c553f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&80))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_MONTMUL_P384_ALT_EXEC = ARM_MK_EXEC_RULE bignum_montmul_p384_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_384 = new_definition `p_384 = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319`;;

(* ------------------------------------------------------------------------- *)
(* Each Montgomery reduction step takes the current bottom word t, computes  *)
(* w = t + 2^32 * t mod 2^64 (so that w * p_384 == -t (mod 2^64)) and then   *)
(* subtracts (w * (2^384 - p_384) - t) / 2^64 from the next three words      *)
(* without any multiplications, the w * 2^384 terms being added at the end.  *)
(* With l = word_shl t 32, h = word_ushr w 32 and c the carry out of t + l,  *)
(* the instruction sequence is as follows (symbolic names, not registers):   *)
(*                                                                           *)
(*   lsl  l, t, #32      sub  t', a1, l       cmp  a1, v                     *)
(*   adds w, t, l        subs v, l, h'        sbcs a2', a2, u                *)
(*   lsr  h, w, #32      sbc  r, h, xzr       sbcs a3', a3, u'               *)
(*   cinc h', h, cs      add  t', t', h'      cset d, lo                     *)
(*                       adds u, r, w                                        *)
(*                       adc  u', xzr, xzr                                   *)
(*                                                                           *)
(* where the new bottom word t' = a1 - v is computed off the borrow chain,   *)
(* and d is a borrow deferred into the next step's u'. The lemmas below      *)
(* eliminate l and h in favour of w, show that the sbc never borrows, and    *)
(* justify the use of t' for the (discarded) result of the cmp. The tactic   *)
(* P384_ALT_MONTRED_TAC applies them to every such step that it finds, which *)
(* makes it independent of both register allocation and step numbers.        *)
(* ------------------------------------------------------------------------- *)

let P384_ALT_SHL_CONG = prove
 (`!e c w t k l:num.
        e * e * c + w = t + l /\ k * (e * e) + l = e * t
        ==> (e * w == e * t) (mod (e * e))`,
  NUMBER_TAC);;

let P384_ALT_SHL_WORD = prove
 (`!(t:int64) (w:int64) c.
        2 EXP 64 * bitval c + val w = val t + val(word_shl t 32)
        ==> word_shl w 32 = word_shl t 32`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; DIMINDEX_64; GSYM CONG] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`] THEN
  DISCH_TAC THEN MATCH_MP_TAC P384_ALT_SHL_CONG THEN
  MAP_EVERY EXISTS_TAC
   [`bitval c`; `(2 EXP 32 * val(t:int64)) DIV (2 EXP 32 * 2 EXP 32)`;
    `(2 EXP 32 * val(t:int64)) MOD (2 EXP 32 * 2 EXP 32)`] THEN
  REWRITE_TAC[DIVISION_SIMP] THEN
  FIRST_X_ASSUM(MP_TAC) THEN REWRITE_TAC[MULT_ASSOC]);;

let P384_ALT_SHL_LEMMA = prove
 (`!(t:int64) (w:int64) (h:int64) (m:int64) c.
        &2 pow 64 * &(bitval c) + &(val w):real =
        &(val t) + &(val(word_shl t 32)) /\
        &2 pow 64 * &(val h) + &(val m):real = &2 pow 32 * &(val w) /\
        word_shl w 32 = m
        ==> &(val(word_shl t 32)):real =
            &(val w) - &(val t) + &2 pow 64 * &(bitval c) /\
            &(val h):real =
            (&4294967295 * &(val w) + &(val t)) / &2 pow 64 - &(bitval c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM))) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP P384_ALT_SHL_WORD o
              REWRITE_RULE[REAL_OF_NUM_CLAUSES]) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

let P384_ALT_CINC_LEMMA = prove
 (`!(h:int64) (w:int64) (t:int64) c.
        &(val h):real =
        (&4294967295 * &(val w) + &(val t)) / &2 pow 64 - &(bitval c)
        ==> &(val(if c then word_add h (word 1) else h)):real =
            &(val h) + &(bitval c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(h:int64) < 2 EXP 33` ASSUME_TAC THENL
   [MAP_EVERY (MP_TAC o C ISPEC VAL_BOUND_64) [`w:int64`; `t:int64`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN
    BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REAL_ARITH_TAC;
    BOOL_CASES_TAC `c:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES; REAL_ADD_RID] THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64; REAL_OF_NUM_ADD] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `val(h:int64) < 2 EXP 33` THEN ARITH_TAC]);;

let P384_ALT_NOBORROW_LEMMA = prove
 (`!(t:int64) (w:int64) (h:int64) (v:int64) (s:int64) c b b'.
        &(val(word_shl t 32)):real =
        &(val w) - &(val t) + &2 pow 64 * &(bitval c) /\
        --(&2 pow 64) * &(bitval b) + &(val v):real =
        &(val(word_shl t 32)) - (&(val h) + &(bitval c)) /\
        --(&2 pow 64) * &(bitval b') + &(val s):real =
        &(val h) - &0 - &(bitval b)
        ==> ~b'`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (MP_TAC o C ISPEC VAL_BOUND_64)
   [`t:int64`; `v:int64`; `s:int64`] THEN
  REWRITE_TAC[ARITH_RULE `x < 2 EXP 64 <=> x + 1 <= 2 EXP 64`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  MAP_EVERY BOOL_CASES_TAC [`b':bool`; `b:bool`; `c:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

let P384_ALT_CMP_LEMMA = prove
 (`!(a:int64) (s1:int64) (s2:int64) (v:int64) (s3:int64)
    c1 c2 b c3 (l:real) (k:real).
        --(&2 pow 64) * &(bitval b) + &(val v):real = l - k /\
        --(&2 pow 64) * &(bitval c1) + &(val s1):real = &(val a) - l /\
        &2 pow 64 * &(bitval c2) + &(val s2):real = &(val s1) + k /\
        --(&2 pow 64) * &(bitval c3) + &(val s3):real = &(val a) - &(val v)
        ==> s3 = s2`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (MP_TAC o C ISPEC VAL_BOUND_64) [`s2:int64`; `s3:int64`] THEN
  REWRITE_TAC[GSYM VAL_EQ; GSYM REAL_OF_NUM_EQ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  MAP_EVERY BOOL_CASES_TAC [`c1:bool`; `c2:bool`; `b:bool`; `c3:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

let P384_ALT_TOPWORD_LEMMA = prove
 (`!(s:int64) c b c' (l:real).
        &2 pow 64 * &(bitval c') + &(val s):real =
        &(val(word_sub (word 0) (word(bitval b):int64))) + &(bitval c) /\
        &0 <= l /\ l < &2 pow 384 /\
        &0 <= l + &2 pow 384 * (&(bitval c) - &(bitval b))
        ==> &(val s):real = &(bitval c) - &(bitval b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_SUB_LZERO; REAL_VAL_WORD_MASK; DIMINDEX_64] THEN
  MP_TAC(ISPEC `s:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  MAP_EVERY BOOL_CASES_TAC [`c:bool`; `b:bool`; `c':bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Process all the Montgomery steps in the accumulated assumptions: each is  *)
(* located by its "adds w, t, l" fact, and the other facts are found from    *)
(* that by matching. Afterwards l and h are gone, w is a free atom, and the  *)
(* remaining facts are all in standard form for DESUM_RULE.                  *)
(* ------------------------------------------------------------------------- *)

let P384_ALT_MONTRED_TAC =
  let shl_th = REWRITE_RULE[IMP_CONJ] P384_ALT_SHL_LEMMA
  and nob_th = REWRITE_RULE[IMP_CONJ] P384_ALT_NOBORROW_LEMMA
  and cmp_th = REWRITE_RULE[IMP_CONJ] P384_ALT_CMP_LEMMA
  and wpat = `&2 pow 64 * &(bitval c) + &(val(w:int64)):real =
              &(val(t:int64)) + &(val(word_shl t 32))` in
  let chain th asl = tryfind (fun (_,a) -> a,MATCH_MP th a) asl in
  let rm th = UNDISCH_THEN (concl th) (K ALL_TAC) in
  let step thw (asl,g) =
    let thl,th1 = chain (MATCH_MP shl_th thw) asl in
    let thm,th2 = chain th1 asl in
    let ldef,hdef = CONJ_PAIR th2 in
    let cth = MATCH_MP P384_ALT_CINC_LEMMA hdef in
    (rm thw THEN rm thl THEN rm thm THEN
     RULE_ASSUM_TAC(REWRITE_RULE[cth]) THEN
     W(fun (asl,g) ->
       let thv,th3 = chain (MATCH_MP nob_th ldef) asl in
       let _,nob = chain th3 asl in
       let ths,th5 = chain (MATCH_MP cmp_th thv) asl in
       let thd,th6 = chain th5 asl in
       let _,eq = chain th6 asl in
       rm ths THEN rm thd THEN
       RULE_ASSUM_TAC(REWRITE_RULE[eq; EQF_INTRO nob; BITVAL_CLAUSES]) THEN
       RULE_ASSUM_TAC(REWRITE_RULE[ldef; hdef]))) (asl,g) in
  W(fun (asl,g) ->
    let thws = filter (can (term_match [] wpat) o concl) (map snd asl) in
    MAP_EVERY step thws);;

(* ------------------------------------------------------------------------- *)
(* Show that the carries out of the given steps (adc or add instructions     *)
(* that do not set flags) are zero, using DECARRY_RULE on just the facts     *)
(* that the relevant carry depends on, the sums being treated as atoms.      *)
(* ------------------------------------------------------------------------- *)

let P384_ALT_DECARRY_TAC =
  let hiof th = try rand(lhand(lhand(concl th))) with Failure _ -> `F` in
  let isatom t =
    is_comb t && rator t = `real_of_num` && is_comb(rand t) &&
    (rator(rand t) = `bitval` ||
     (try fst(dest_const(rator(rand t))) = "val" with Failure _ -> false)) in
  let cone ths a0 =
    let rec grow facts ats =
      match ats with
        [] -> facts
      | a::rest ->
          let fs = filter (fun th -> hiof th = a &&
                                     not(exists (fun f -> concl f = concl th)
                                                facts)) ths in
          grow (fs @ facts)
               (itlist (fun th l -> find_terms isatom (rand(concl th)) @ l)
                       fs rest) in
    let fs = grow [] [a0] in
    filter (fun th -> exists (fun f -> concl f = concl th) fs) ths in
  fun ns ->
    ACCUMULATOR_ASSUM_LIST
     (fun ths ->
        let zth n =
          let a0 = mk_comb(`real_of_num`,
                     mk_comb(`bitval`,
                             mk_var("carry_s"^string_of_int n,`:bool`))) in
          find (fun th -> concl th = mk_eq(a0,`&0:real`))
               (DECARRY_RULE(cone ths a0)) in
        RULE_ASSUM_TAC(REWRITE_RULE(map zth ns)));;

(* ------------------------------------------------------------------------- *)
(* Core of the proof, shared by the "Montgomery" and "almost-Montgomery"     *)
(* versions and usable for inlined instances (just pass a different EXEC     *)
(* theorem, provided the inlined code has the same instruction sequence).    *)
(* It simulates the body up to the pre-reduced 7-word result t and proves    *)
(* 2^384 * t = a * b + p_384 * w where w is formed from the six multipliers. *)
(* Everything is in terms of step numbers, not registers.                    *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MONTMUL_P384_ALT_CORE_TAC execth =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** Simulate up to the end of the addition of the w * 2^384 terms ***)

  ARM_ACCSTEPS_TAC execth
   [12; 14; 16; 18; 20; 21; 22; 23; 24; 25; 27; 28; 30; 32; 33; 34; 37; 38;
    39; 40; 41; 43; 44; 45; 47; 48; 49; 50; 51; 52; 53; 54; 55; 56; 59; 60;
    61; 63; 65; 67; 69; 70; 72; 73; 75; 76; 77; 78; 79; 80; 81; 82; 83; 85;
    86; 87; 88; 89; 90; 91; 92; 93; 94; 97; 98; 101; 103; 105; 107; 109;
    111; 112; 113; 114; 115; 116; 117; 118; 119; 120; 122; 123; 124; 125;
    126; 127; 128; 129; 130; 131; 132; 133; 135; 137; 139; 141; 143; 145;
    147; 149; 150; 152; 153; 154; 155; 156; 157; 158; 159; 160; 162; 163;
    164; 165; 166; 167; 168; 169; 170; 171; 172; 175; 176; 178; 181; 183;
    185; 187; 189; 191; 192; 193; 194; 195; 196; 197; 198; 199; 200; 202;
    203; 204; 205; 206; 207; 208; 209; 210; 211; 212; 215; 216; 219; 220;
    222; 224; 226; 228; 229; 230; 231; 232; 233; 234; 235; 236; 237; 238;
    239; 240; 242; 243; 244; 245; 246; 247; 248]
   (1--248) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; COND_SWAP; GSYM WORD_BITVAL]) THEN

  (*** Analyze the Montgomery steps and the non-flag-setting carries ***)

  P384_ALT_MONTRED_TAC THEN
  P384_ALT_DECARRY_TAC
   [32; 69; 80; 111; 117; 147; 157; 191; 197; 228; 234] THEN

  (*** The main identity, with the top word as a signed carry ***)

  SUBGOAL_THEN
   `&2 pow 384 *
    (&(bignum_of_wordlist
        [sum_s242; sum_s243; sum_s244; sum_s245; sum_s246; sum_s247]) +
     &2 pow 384 * (&(bitval carry_s247) - &(bitval carry_s240))):real =
    &a * &b +
    &p_384 * &(bignum_of_wordlist
                 [sum_s33; sum_s72; sum_s97; sum_s149; sum_s175; sum_s215])`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** Hence the top word sum_s248 is that signed carry ***)

  SUBGOAL_THEN
   `&(val(sum_s248:int64)):real =
    &(bitval carry_s247) - &(bitval carry_s240)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P384_ALT_TOPWORD_LEMMA THEN
    MAP_EVERY EXISTS_TAC
     [`carry_s248:bool`;
      `&(bignum_of_wordlist
          [sum_s242; sum_s243; sum_s244; sum_s245; sum_s246;
           sum_s247]):real`] THEN
    ASM_REWRITE_TAC[REAL_POS] THEN CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      FIRST_X_ASSUM(MP_TAC o check
       (can (term_match [] `&2 pow 384 * x:real = y`) o concl)) THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= y ==> &2 pow 384 * x:real = y ==> &0 <= x`) THEN
      REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0]];
    ALL_TAC] THEN

  (*** So we get the key identity for the full 7-word result t ***)

  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s242; sum_s243; sum_s244; sum_s245; sum_s246; sum_s247;
          sum_s248]` THEN
  SUBGOAL_THEN
   `2 EXP 384 * t =
    a * b +
    p_384 * bignum_of_wordlist
             [sum_s33; sum_s72; sum_s97; sum_s149; sum_s175; sum_s215]`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,1);
                BIGNUM_OF_WORDLIST_SING] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&(val(sum_s248:int64)):real = x`) o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&2 pow 384 * x:real = y`) o concl)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The final correction, again shared. Given the bound on t, which is used   *)
(* only in the callers, this sets up the final state with the comparison     *)
(* flag replaced by t < p_384.                                               *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MONTMUL_P384_ALT_FINAL_TAC execth =
  ARM_ACCSTEPS_TAC execth (249--255) (249--264) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM WORD_BITVAL; COND_SWAP; REAL_BITVAL_NOT]) THEN
  SUBGOAL_THEN `carry_s255 <=> t < p_384` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
    SUBGOAL_THEN
     `&2 pow 448 * &(bitval carry_s255) + &t - &p_384:real =
      &(bignum_of_wordlist
         [sum_s249; sum_s250; sum_s251; sum_s252; sum_s253; sum_s254;
          sum_s255])`
    SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[]];
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The full proof of the Montgomery version, starting after the initial      *)
(* setup of the goal.                                                        *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MONTMUL_P384_ALT_TAC execth =

  (*** Globalize the a * b <= 2 EXP 384 * p_384  assumption ***)

  ASM_CASES_TAC `a * b <= 2 EXP 384 * p_384` THENL
   [ASM_REWRITE_TAC[]; ARM_SIM_TAC execth (1--264)] THEN

  (*** The main part and the bound on t ***)

  BIGNUM_MONTMUL_P384_ALT_CORE_TAC execth THEN
  SUBGOAL_THEN `t < 2 * p_384 /\ (2 EXP 384 * t == a * b) (mod p_384)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
        `ab <= 2 EXP 384 * p
         ==> 2 EXP 384 * t < ab + 2 EXP 384 * p ==> t < 2 * p`)) THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
      REWRITE_TAC[ARITH_RULE
       `p * w < 2 EXP 384 * p <=> w * p < 2 EXP 384 * p`] THEN
      REWRITE_TAC[LT_MULT_RCANCEL; p_384; ARITH_EQ] THEN
      MATCH_MP_TAC(ARITH_RULE `x < 2 EXP (64 * 6) ==> x < 2 EXP 384`) THEN
      MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
      REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
       (NUMBER_RULE `!x y p w:num. x = y + p * w ==> (x == y) (mod p)`))];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Final correction stage ***)

  BIGNUM_MONTMUL_P384_ALT_FINAL_TAC execth THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `t MOD p_384` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == a * b) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * a * b) (mod p)`)) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`384`; `if t < p_384 then &t:real else &t - &p_384`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_CASES] THEN
    GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN
    SIMP_TAC[REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let BIGNUM_MONTMUL_P384_ALT_CORRECT = time prove
 (`!z x y a b pc.
        nonoverlapping (word pc,0x44c) (z,8 * 6)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_montmul_p384_alt_mc /\
                  read PC s = word(pc + 0x14) /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = a /\
                  bignum_from_memory (y,6) s = b)
             (\s. read PC s = word (pc + 0x434) /\
                  (a * b <= 2 EXP 384 * p_384
                   ==> bignum_from_memory (z,6) s =
                       (inverse_mod p_384 (2 EXP 384) * a * b) MOD p_384))
             (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                         X10; X11; X12; X13; X14; X15; X16; X17; X19;
                         X20; X21; X22; X23; X24; X25; X26; X27; X28] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `a:num`; `b:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_MONTMUL_P384_ALT_TAC BIGNUM_MONTMUL_P384_ALT_EXEC);;

let BIGNUM_MONTMUL_P384_ALT_SUBROUTINE_CORRECT = time prove
 (`!z x y a b pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x44c) (z,8 * 6) /\
      ALL (nonoverlapping (word_sub stackpointer (word 80),80))
          [(word pc,0x44c); (x,8 * 6); (y,8 * 6); (z,8 * 6)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_montmul_p384_alt_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x; y] s /\
                bignum_from_memory (x,6) s = a /\
                bignum_from_memory (y,6) s = b)
           (\s. read PC s = returnaddress /\
                (a * b <= 2 EXP 384 * p_384
                 ==> bignum_from_memory (z,6) s =
                     (inverse_mod p_384 (2 EXP 384) * a * b) MOD p_384))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,8 * 6);
                       memory :> bytes(word_sub stackpointer (word 80),80)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_MONTMUL_P384_ALT_EXEC BIGNUM_MONTMUL_P384_ALT_CORRECT
   `[X19;X20;X21;X22;X23;X24;X25;X26;X27;X28]` 80);;

(* ------------------------------------------------------------------------- *)
(* Show that it also works as "almost-Montgomery" if desired. That is, even  *)
(* without the further range assumption on inputs we still get a congruence. *)
(* But the output, still 384 bits, may then not be fully reduced mod p_384.  *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_AMONTMUL_P384_ALT_CORRECT = time prove
 (`!z x y a b pc.
        nonoverlapping (word pc,0x44c) (z,8 * 6)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_montmul_p384_alt_mc /\
                  read PC s = word(pc + 0x14) /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,6) s = a /\
                  bignum_from_memory (y,6) s = b)
             (\s. read PC s = word (pc + 0x434) /\
                  (bignum_from_memory (z,6) s ==
                   inverse_mod p_384 (2 EXP 384) * a * b) (mod p_384))
             (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                         X10; X11; X12; X13; X14; X15; X16; X17; X19;
                         X20; X21; X22; X23; X24; X25; X26; X27; X28] ,,
              MAYCHANGE [memory :> bytes(z,8 * 6)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `a:num`; `b:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** The main part and the bound on t ***)

  BIGNUM_MONTMUL_P384_ALT_CORE_TAC BIGNUM_MONTMUL_P384_ALT_EXEC THEN
  SUBGOAL_THEN
   `t < 2 EXP 384 + p_384 /\ (2 EXP 384 * t == a * b) (mod p_384)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE
       `2 EXP 384 * t <= (2 EXP 384 - 1) EXP 2 + (2 EXP 384 - 1) * p
        ==> t < 2 EXP 384 + p`) THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      REWRITE_TAC[bignum_of_wordlist; p_384] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
       (NUMBER_RULE `!x y p w:num. x = y + p * w ==> (x == y) (mod p)`))];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Final correction stage ***)

  BIGNUM_MONTMUL_P384_ALT_FINAL_TAC BIGNUM_MONTMUL_P384_ALT_EXEC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == ab) (mod p)
        ==> (e * i == 1) (mod p) /\ (s == t) (mod p)
            ==> (s == i * ab) (mod p)`)) THEN
  REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC(NUMBER_RULE `!b:num. x + b * p = y ==> (x == y) (mod p)`) THEN
  EXISTS_TAC `bitval(p_384 <= t)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a + b:real = c <=> c - b = a`] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN CONJ_TAC THENL
   [UNDISCH_TAC `t < 2 EXP 384 + p_384` THEN
    REWRITE_TAC[bitval; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  CONJ_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
  REWRITE_TAC[bitval; GSYM NOT_LT; COND_SWAP] THEN COND_CASES_TAC THEN
  EXPAND_TAC "t" THEN REWRITE_TAC[bignum_of_wordlist] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST (MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[BITVAL_CLAUSES; p_384] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REAL_INTEGER_TAC);;

let BIGNUM_AMONTMUL_P384_ALT_SUBROUTINE_CORRECT = time prove
 (`!z x y a b pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x44c) (z,8 * 6) /\
      ALL (nonoverlapping (word_sub stackpointer (word 80),80))
          [(word pc,0x44c); (x,8 * 6); (y,8 * 6); (z,8 * 6)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_montmul_p384_alt_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x; y] s /\
                bignum_from_memory (x,6) s = a /\
                bignum_from_memory (y,6) s = b)
           (\s. read PC s = returnaddress /\
                (bignum_from_memory (z,6) s ==
                 inverse_mod p_384 (2 EXP 384) * a * b) (mod p_384))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,8 * 6);
                       memory :> bytes(word_sub stackpointer (word 80),80)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_MONTMUL_P384_ALT_EXEC BIGNUM_AMONTMUL_P384_ALT_CORRECT
   `[X19;X20;X21;X22;X23;X24;X25;X26;X27;X28]` 80);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_montmul_p384_alt" subroutine_signatures)
    BIGNUM_MONTMUL_P384_ALT_CORRECT
    BIGNUM_MONTMUL_P384_ALT_EXEC;;

let BIGNUM_MONTMUL_P384_ALT_SAFE = time prove
 (`exists f_events.
       forall e z x y pc.
           nonoverlapping (word pc,1100) (z,8 * 6)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                    bignum_montmul_p384_alt_mc /\
                    read PC s = word (pc + 20) /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 1076) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc /\
                         memaccess_inbounds e2 [x,48; y,48; z,48] [z,48]))
               (MAYCHANGE
                [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26;
                 X27; X28] ,,
                MAYCHANGE [memory :> bytes (z,8 * 6)] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MONTMUL_P384_ALT_EXEC);;

let BIGNUM_MONTMUL_P384_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,1100) (z,8 * 6) /\
           ALL (nonoverlapping (word_sub stackpointer (word 80),80))
           [word pc,1100; x,8 * 6; y,8 * 6; z,8 * 6]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                    bignum_montmul_p384_alt_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x y z pc (word_sub stackpointer (word 80))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,48; y,48; z,48;
                          word_sub stackpointer (word 80),80]
                         [z,48; word_sub stackpointer (word 80),80]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6);
                 memory :> bytes (word_sub stackpointer (word 80),80)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_MONTMUL_P384_ALT_EXEC BIGNUM_MONTMUL_P384_ALT_SAFE
   `[X19;X20;X21;X22;X23;X24;X25;X26;X27;X28]` 80 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
