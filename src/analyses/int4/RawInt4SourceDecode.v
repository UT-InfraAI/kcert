(** Provenance of a raw nibble follows the current scalar execution history. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding.
From Kcert.Analyses.correspondence Require Import SourceBinaryProvenance.
From Kcert.Analyses.rewrite Require Import ScalarReplayFacts.
From Kcert.Analyses.int4 Require Import PackedInt4SourceDecode PackedInt4SourceBits PackedInt4Decode.
Import ListNotations.
Record source_raw_int4_lane := {
 raw_lane_word:nat;raw_lane_shift:nat;raw_lane_mask:nat;raw_lane_shifted:nat
}.
Definition decode_source_raw_int4 history result :=
 match decode_source_binary history And result with
 | Some (shifted,mask) => match decode_source_binary history ShiftRightU shifted with
   | Some (word,shift) => Some {|raw_lane_word:=word;raw_lane_shift:=shift;
      raw_lane_mask:=mask;raw_lane_shifted:=shifted|}
   | None => None end | None => None end.
Theorem decoded_raw_int4_fields : forall history result lane,
 decode_source_raw_int4 history result=Some lane ->
 decode_source_binary history And result=Some (raw_lane_shifted lane,raw_lane_mask lane) /\
 decode_source_binary history ShiftRightU (raw_lane_shifted lane)=Some (raw_lane_word lane,raw_lane_shift lane).
Proof.
 intros history result lane Decode;unfold decode_source_raw_int4 in Decode.
 destruct (decode_source_binary history And result) as [[shifted mask]|] eqn:Mask;[|discriminate].
 destruct (decode_source_binary history ShiftRightU shifted) as [[word shift]|] eqn:Shift;[|discriminate].
 injection Decode as <-;split;try assumption;reflexivity.
Qed.
Theorem source_raw_int4_lane_exact : forall history result lane iw env word shift,
 decode_source_raw_int4 history result=Some lane -> scalar_execution_models iw history env ->
 env (raw_lane_word lane)=Some (ScalarBinding (Bits (Integer W32) word)) ->
 env (raw_lane_shift lane)=Some (ScalarBinding (Bits (Integer W32) shift)) ->
 env (raw_lane_mask lane)=Some (ScalarBinding (Bits (Integer W32) 15)) ->
 value_well_formed iw (Bits (Integer W32) word) -> (0<=shift<32)%Z ->
 env result=Some (ScalarBinding (Bits (Integer W32) (int4_nibble word shift))).
Proof.
 intros history result lane iw env word shift Decode Models Word Shift Mask Valid Range.
 destruct (decoded_raw_int4_fields _ _ _ Decode) as [And Shr].
 pose proof (source_word_shift_exact _ _ _ _ _ _ _ _ Shr Models Word Shift Valid Range) as Bits.
 eapply source_word_mask_exact;[exact And|exact Models|exact Bits|exact Mask].
Qed.
