(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Checks of the MD5 specification in common/md5.ml that no proof depends    *)
(* on, run once by "make proofs" (see x86/Makefile) rather than at every     *)
(* load of the specification: the test suite of RFC 1321 Appendix A.5 in     *)
(* common/md5_kats.ml.                                                       *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/md5_kats.ml";;
