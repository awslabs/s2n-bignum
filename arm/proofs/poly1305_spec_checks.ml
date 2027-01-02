(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Checks of the Poly1305 and ChaCha20-Poly1305 specifications in            *)
(* common/poly1305.ml and common/chacha20_poly1305.ml that no proof depends  *)
(* on, run once by "make proofs" (see arm/Makefile) rather than at every     *)
(* load of the specifications: the known-answer tests of RFC 8439 in         *)
(* common/poly1305_kats.ml.                                                  *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/poly1305_kats.ml";;
