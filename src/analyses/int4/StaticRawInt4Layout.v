(** All raw decoder operands are bound to source loads and source bit positions. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedInt4RawPair.
From Kcert.Analyses.affine Require Import EuclideanAffine AffineScalarEvaluation AffineValueRelations.
From Kcert.Analyses.readonly Require Import ReadonlyLoadFacts.
From Kcert.Analyses.correspondence Require Import SourceLoadedBits SourceScalarState.
From Kcert.Analyses.int4 Require Import PackedInt4SourceDecode RawInt4SourceDecode.
Import ListNotations.
Definition raw_int4_layout_guard box state packet low high word_low word_high :=
 Nat.eqb (raw_int4_word packet) (raw_lane_word low) &&
 Nat.eqb (raw_int4_shift packet) (raw_lane_shift low) &&
 source_load_equalb (source_affine state) (source_aliases state)
  (load_fact_view word_low) (load_fact_indices word_low)
  (load_fact_view word_high) (load_fact_indices word_high) &&
 typed_affine_constantb (source_affine state) (raw_lane_mask low) (Integer W32) 15 &&
 typed_affine_constantb (source_affine state) (raw_lane_mask high) (Integer W32) 15 &&
 typed_affine_bit_pairb box (source_affine state) (raw_lane_shift low) (raw_lane_shift high).
Record checked_raw_int4_layout box state packet := {
 ril_low:source_raw_int4_lane;ril_high:source_raw_int4_lane;
 ril_word_low:source_load_fact;ril_word_high:source_load_fact;
 ril_decode_low:decode_source_raw_int4 (source_scalars state) (raw_int4_low_source packet)=Some ril_low;
 ril_decode_high:decode_source_raw_int4 (source_scalars state) (raw_int4_high_source packet)=Some ril_high;
 ril_find_low:find_source_load_definition (source_loads state) (raw_lane_word ril_low)=Some ril_word_low;
 ril_find_high:find_source_load_definition (source_loads state) (raw_lane_word ril_high)=Some ril_word_high;
 ril_guard:raw_int4_layout_guard box state packet ril_low ril_high ril_word_low ril_word_high=true
}.
Definition certify_raw_int4_layout box state packet : option (checked_raw_int4_layout box state packet).
Proof.
 destruct (decode_source_raw_int4 (source_scalars state) (raw_int4_low_source packet)) as [low|] eqn:Low;[|exact None].
 destruct (decode_source_raw_int4 (source_scalars state) (raw_int4_high_source packet)) as [high|] eqn:High;[|exact None].
 destruct (find_source_load_definition (source_loads state) (raw_lane_word low)) as [wl|] eqn:WL;[|exact None].
 destruct (find_source_load_definition (source_loads state) (raw_lane_word high)) as [wh|] eqn:WH;[|exact None].
 destruct (raw_int4_layout_guard box state packet low high wl wh) eqn:Guard;[|exact None].
 exact (Some {|ril_low:=low;ril_high:=high;ril_word_low:=wl;ril_word_high:=wh;
 ril_decode_low:=Low;ril_decode_high:=High;ril_find_low:=WL;ril_find_high:=WH;ril_guard:=Guard|}).
Defined.
Definition raw_int4_input_models iw packet (env:runtime_environment) := exists word shift,
 env (raw_int4_word packet)=Some (ScalarBinding (Bits (Integer W32) word)) /\
 env (raw_int4_shift packet)=Some (ScalarBinding (Bits (Integer W32) shift)) /\
 value_well_formed iw (Bits (Integer W32) word) /\ (0<=shift<16)%Z /\
 env (raw_int4_low_source packet)=Some (ScalarBinding (Bits (Integer W32) (PackedInt4Decode.int4_nibble word shift))) /\
 env (raw_int4_high_source packet)=Some (ScalarBinding (Bits (Integer W32) (PackedInt4Decode.int4_nibble word (shift+16)))).
Theorem checked_raw_int4_layout_inputs : forall iw box state packet
 (compiled:checked_raw_int4_layout box state packet) row column cfg context memory env,
 affine_box_contains box row column -> source_scalar_models iw row column cfg context state env memory ->
 raw_int4_input_models iw packet env.
Proof.
 intros iw box state packet compiled row column cfg context memory env Box [Affine [Scalars [Loads Aliases]]].
 pose proof (ril_guard _ _ _ compiled) as Guard.
 unfold raw_int4_layout_guard in Guard;repeat rewrite Bool.andb_true_iff in Guard.
 destruct Guard as [[[[[WordId ShiftId] Addresses] LowMask] HighMask] Shifts].
 apply Nat.eqb_eq in WordId,ShiftId.
 destruct (decoded_raw_int4_fields _ _ _ (ril_decode_low _ _ _ compiled)) as [LowAnd LowShr].
 destruct (decoded_raw_int4_fields _ _ _ (ril_decode_high _ _ _ compiled)) as [HighAnd HighShr].
 destruct (source_binary_first_loaded_word (source_scalars state) (source_loads state)
  (raw_lane_shifted (ril_low _ _ _ compiled)) (raw_lane_word (ril_low _ _ _ compiled))
  (raw_lane_shift (ril_low _ _ _ compiled)) (ril_word_low _ _ _ compiled)
  iw cfg context memory env ScalarOps.ShiftRightU LowShr Scalars (ril_find_low _ _ _ compiled) Loads)
  as [word [Word Valid]].
 pose proof (source_load_definitions_equal (source_loads state)
  (raw_lane_word (ril_low _ _ _ compiled)) (raw_lane_word (ril_high _ _ _ compiled))
  (ril_word_low _ _ _ compiled) (ril_word_high _ _ _ compiled) (source_affine state) (source_aliases state)
  iw cfg context memory row column env (ril_find_low _ _ _ compiled) (ril_find_high _ _ _ compiled)
  Loads Affine Aliases Addresses) as Words.
 destruct (typed_affine_bit_pairb_sound _ _ _ _ _ _ _ Shifts Box Affine) as [shift [LowShift [HighShift Range]]].
 pose proof (typed_affine_constantb_sound _ _ _ _ _ _ _ LowMask Affine) as LowMaskBits.
 pose proof (typed_affine_constantb_sound _ _ _ _ _ _ _ HighMask Affine) as HighMaskBits.
 assert (HighWord:env (raw_lane_word (ril_high _ _ _ compiled))=Some (ScalarBinding (Bits (Integer W32) word))).
 { rewrite <-Words;exact Word. }
 pose proof (source_raw_int4_lane_exact _ _ _ _ _ _ _ (ril_decode_low _ _ _ compiled)
  Scalars Word LowShift LowMaskBits Valid ltac:(lia)) as LowResult.
 pose proof (source_raw_int4_lane_exact _ _ _ _ _ _ _ (ril_decode_high _ _ _ compiled)
  Scalars HighWord HighShift HighMaskBits Valid ltac:(lia)) as HighResult.
 exists word,shift;rewrite WordId,ShiftId.
 exact (conj Word (conj LowShift (conj Valid (conj Range (conj LowResult HighResult))))).
Qed.
