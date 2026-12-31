(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The AEAD_CHACHA20_POLY1305 construction of RFC 8439, Sections 2.6 and     *)
(* 2.8. Keys, nonces, messages and tags are byte lists.                      *)
(*                                                                           *)
(* Known-answer tests from the RFC are in common/poly1305_kats.ml.           *)
(* ========================================================================= *)

needs "common/chacha20.ml";;
needs "common/poly1305.ml";;

(*** Section 2.6: the one-time key is the first 32 bytes of block 0 ***)

let poly1305_key_gen = new_definition
 `poly1305_key_gen (key:byte list) (nonce:byte list):byte list =
    SUB_LIST(0,32)
     (chacha20_bytes_of_words
       (chacha20_block (chacha20_words_of_bytes key) (word 0)
                       (chacha20_words_of_bytes nonce)))`;;

(*** Zero padding up to a multiple of 16 bytes ***)

let poly1305_pad16 = new_definition
 `poly1305_pad16 (x:byte list):byte list =
    REPLICATE ((16 - LENGTH x MOD 16) MOD 16) (word 0)`;;

(*** The data authenticated: AAD, ciphertext and both lengths ***)

let chacha20_poly1305_mac_data = new_definition
 `chacha20_poly1305_mac_data (aad:byte list) (ct:byte list):byte list =
    APPEND aad (APPEND (poly1305_pad16 aad)
     (APPEND ct (APPEND (poly1305_pad16 ct)
      (APPEND (wordlist_of_num 8 (LENGTH aad))
              (wordlist_of_num 8 (LENGTH ct))))))`;;

(* ------------------------------------------------------------------------- *)
(* Sealing gives the ciphertext and the tag. Opening gives the plaintext and *)
(* the tag computed over the received ciphertext, which the caller compares  *)
(* with the received tag.                                                    *)
(* ------------------------------------------------------------------------- *)

let chacha20_poly1305_seal = new_definition
 `chacha20_poly1305_seal (key:byte list) (nonce:byte list) (aad:byte list)
                         (pt:byte list) =
    let ct = chacha20_encrypt key (word 1) nonce pt in
    ct,poly1305_mac (poly1305_key_gen key nonce)
                    (chacha20_poly1305_mac_data aad ct)`;;

let chacha20_poly1305_open = new_definition
 `chacha20_poly1305_open (key:byte list) (nonce:byte list) (aad:byte list)
                         (ct:byte list) =
    chacha20_encrypt key (word 1) nonce ct,
    poly1305_mac (poly1305_key_gen key nonce)
                 (chacha20_poly1305_mac_data aad ct)`;;
