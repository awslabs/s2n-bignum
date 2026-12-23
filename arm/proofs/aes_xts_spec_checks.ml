(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Checks of the AES-XTS specification files that no proof depends on, run   *)
(* once by "make proofs" (see arm/Makefile) rather than at every load of the *)
(* specification by the AES-XTS proofs.  The specifications are stated over  *)
(* the FIPS 197 cipher and inverse cipher of common/fips197.ml, whose own    *)
(* known-answer tests are in common/fips197_kats.ml and, for the generic     *)
(* inverse forms, common/fips197_inverse_kats.ml.                            *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/fips197_kats.ml";;
needs "common/fips197_inverse_kats.ml";;
needs "common/fips197_inverse.ml";;
needs "arm/proofs/utils/aes_xts_encrypt_spec.ml";;
needs "arm/proofs/utils/aes_xts_decrypt_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The key schedules of the specification files are FIPS 197 key schedules   *)
(* (aes256_key_expansion) in lane order, and the decryption key schedules    *)
(* are those of the equivalent inverse cipher, last first.                   *)
(* ------------------------------------------------------------------------- *)

(* IEEE 1619-2007 Annex B, XTS-AES-256 Vector 10: Key1 and Key2 *)

prove(`MAP (word_reversefields 8)
         (aes256_key_expansion (word 0x27182818284590452353602874713526)
                               (word 0x62497757247093699959574966967627)) =
       data_key_schedule`,
  CONV_TAC(LAND_CONV(RAND_CONV AES256_KEY_EXPANSION_CONV THENC
                     REWRITE_CONV[MAP] THENC DEPTH_CONV WORD_RED_CONV)) THEN
  REWRITE_TAC[data_key_schedule]);;

prove(`MAP (word_reversefields 8)
         (aes256_key_expansion (word 0x31415926535897932384626433832795)
                               (word 0x02884197169399375105820974944592)) =
       tweak_key_schedule`,
  CONV_TAC(LAND_CONV(RAND_CONV AES256_KEY_EXPANSION_CONV THENC
                     REWRITE_CONV[MAP] THENC DEPTH_CONV WORD_RED_CONV)) THEN
  REWRITE_TAC[tweak_key_schedule]);;

(* The decryption key schedule of the FIPS 197 key schedule ks is the        *)
(* equivalent inverse cipher's, aes256_eic_key_schedule ks, last first and   *)
(* in lane order; aes256_decrypt_fips_key_schedule takes it back to ks.       *)

let AES256_DECRYPT_FIPS_KEY_SCHEDULE_EIC = prove
 (`!ks:int128 list.
        LENGTH ks = 15
        ==> aes256_decrypt_fips_key_schedule
              (REVERSE (MAP (word_reversefields 8)
                            (aes256_eic_key_schedule ks))) = ks`,
  GEN_TAC THEN CONV_TAC(LAND_CONV(RAND_CONV(TOP_DEPTH_CONV num_CONV))) THEN
  REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  REWRITE_TAC[aes256_eic_key_schedule; aes256_decrypt_fips_key_schedule] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[MAP; REVERSE; APPEND] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[WORD_REVERSEFIELDS_REVERSEFIELDS;
              FIPS197_MIX_COLUMNS_INV_MIX_COLUMNS]);;

(* The decryption key schedule DEC_ROUND_KEYS of aes_decrypt_spec.ml, for    *)
(* the FIPS 197 Appendix C.3 key, is the equivalent inverse cipher's key     *)
(* schedule, last first and in lane order, and the FIPS 197 key schedule it  *)
(* is recovered from is the key expansion.                                   *)

let AES256_APPENDIX_C3_KEY_EXPANSION = AES256_KEY_EXPANSION_CONV
  `aes256_key_expansion (word 0x000102030405060708090a0b0c0d0e0f)
                        (word 0x101112131415161718191a1b1c1d1e1f)`;;

prove(`REVERSE (MAP (word_reversefields 8)
         (aes256_eic_key_schedule
           (aes256_key_expansion (word 0x000102030405060708090a0b0c0d0e0f)
                                 (word 0x101112131415161718191a1b1c1d1e1f)))) =
       DEC_ROUND_KEYS`,
  REWRITE_TAC[AES256_APPENDIX_C3_KEY_EXPANSION; aes256_eic_key_schedule] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV FIPS197_INV_MIX_COLUMNS_CONV) THEN
  REWRITE_TAC[MAP; REVERSE; APPEND] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[DEC_ROUND_KEYS]);;

(* The same through the generic aes_dec_key_schedule of common/fips197.ml,   *)
(* whose words are in FIPS 197 byte order: the memory format, lane order, is *)
(* MAP (word_reversefields 8) of it.                                         *)

prove(`MAP (word_reversefields 8)
         (aes_dec_key_schedule
           (aes256_key_expansion (word 0x000102030405060708090a0b0c0d0e0f)
                                 (word 0x101112131415161718191a1b1c1d1e1f))) =
       DEC_ROUND_KEYS`,
  CONV_TAC(LAND_CONV(RAND_CONV(REWR_CONV aes_dec_key_schedule THENC
                               RAND_CONV(RAND_CONV AES256_KEY_EXPANSION_CONV THENC
                                         FIPS197_EIC_SCHEDULE_CONV) THENC
                               REWRITE_CONV[REVERSE; APPEND]) THENC
                     REWRITE_CONV[MAP] THENC DEPTH_CONV WORD_RED_CONV)) THEN
  REWRITE_TAC[DEC_ROUND_KEYS]);;

prove(`aes256_decrypt_fips_key_schedule DEC_ROUND_KEYS =
       aes256_key_expansion (word 0x000102030405060708090a0b0c0d0e0f)
                            (word 0x101112131415161718191a1b1c1d1e1f)`,
  REWRITE_TAC[AES256_APPENDIX_C3_KEY_EXPANSION; DEC_ROUND_KEYS;
              aes256_decrypt_fips_key_schedule] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV FIPS197_MIX_COLUMNS_CONV) THEN REFL_TAC);;

(* The same for the decryption key schedule KEY1 of aes_xts_decrypt_spec.ml  *)
(* and the encryption key schedule key_1 of aes_xts_encrypt_spec.ml.         *)

prove(`aes256_decrypt_fips_key_schedule KEY1 = MAP (word_reversefields 8) key_1`,
  REWRITE_TAC[KEY1; key_1; aes256_decrypt_fips_key_schedule; MAP] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV FIPS197_MIX_COLUMNS_CONV) THEN REFL_TAC);;

(* The house decryption on the C.3 vector (aes_decrypt_spec.ml, in lane      *)
(* order), through AES256_DECRYPT_INV_CIPHER.                                *)

prove(`aes256_decrypt (word 0x8960494b9049fceabf456751cab7a28e) DEC_ROUND_KEYS =
       word 0xffeeddccbbaa99887766554433221100`,
  REWRITE_TAC[DEC_ROUND_KEYS] THEN
  CONV_TAC(LAND_CONV AESDEC_HELPER_CONV) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Known-answer tests of the XTS specifications.                             *)
(* ------------------------------------------------------------------------- *)

(* IEEE 1619-2007 Annex B, Vector 10, data unit sequence number 0xff: its    *)
(* first block, in lane order.                                               *)

prove(`aes256_xts_encrypt_1block
        (word 0x0F0E0D0C0B0A09080706050403020100)
        (word 0x000000000000000000000000000000FF)
        data_key_schedule tweak_key_schedule =
       word 0x9BCF70E3996C83E48603772F103A3B1C`,
  CONV_TAC(REWRITE_CONV [data_key_schedule; tweak_key_schedule] THENC
           LAND_CONV AES_XTS_ENC_1BLK_HELPER_CONV) THEN REFL_TAC);;

(* The vectors of the specification files: one block, and one block and 6   *)
(* bytes, which takes ciphertext stealing, in both directions.               *)

prove(`aes256_xts_encrypt xts_tv_ptext 16 xts_tv_iv_tweak key_1 key_2 = xts_tv_c0`,
  CONV_TAC(LAND_CONV (REWRITE_CONV [xts_tv_ptext; int128_to_bytes;
                                    xts_tv_iv_tweak; key_1; key_2] THENC
                      AES256_XTS_ENCRYPT_CONV)) THEN
  REWRITE_TAC [xts_tv_c0] THEN REFL_TAC);;

prove(`aes256_xts_encrypt xts_tv_p1 22 xts_tv_iv_tweak key_1 key_2 = xts_tv_c1`,
  CONV_TAC(LAND_CONV (REWRITE_CONV [xts_tv_p1; int128_to_bytes;
                                    xts_tv_iv_tweak; key_1; key_2] THENC
                      AES256_XTS_ENCRYPT_CONV)) THEN
  REWRITE_TAC [xts_tv_c1] THEN REFL_TAC);;

prove(`aes256_xts_decrypt xts_tv_c0 16 xts_tv_iv_tweak KEY1 KEY2 = xts_tv_p0`,
  CONV_TAC(LAND_CONV (REWRITE_CONV [xts_tv_c0; xts_tv_iv_tweak; KEY1; KEY2] THENC
                      AES256_XTS_DECRYPT_CONV)) THEN
  REWRITE_TAC [xts_tv_p0] THEN REFL_TAC);;

prove(`aes256_xts_decrypt xts_tv_c1 22 xts_tv_iv_tweak KEY1 KEY2 = xts_tv_p1`,
  CONV_TAC(LAND_CONV (REWRITE_CONV [xts_tv_c1; xts_tv_iv_tweak; KEY1; KEY2;
                                    xts_tv_p1] THENC
                      AES256_XTS_DECRYPT_CONV)) THEN
  REWRITE_TAC [xts_tv_p1] THEN REFL_TAC);;
