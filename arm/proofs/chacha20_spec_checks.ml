(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Checks of the ChaCha20 specification in common/chacha20.ml that no proof  *)
(* depends on, run once by "make proofs" (see arm/Makefile) rather than at   *)
(* every load of the specification: the known-answer tests of RFC 8439 in    *)
(* common/chacha20_kats.ml.                                                  *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/chacha20_kats.ml";;
