(** Static checks imply the actual source operands required by packed decode. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding NormalizedInt4Pair.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import affine.EuclideanAffine affine.AffineScalarEvaluation affine.AffineValueRelations correspondence.SourceScalarState readonly.ReadonlyLoadFacts correspondence.SourceLoadedBits int4.PackedInt4Decode int4.PackedInt4SourceDecode int4.StaticInt4PairLayout.
Import ListNotations.
Open Scope Z_scope.
Definition int4_pair_input_models iw packet(env:runtime_environment):=exists word zero shift,
 env(int4_pair_word packet)=Some(ScalarBinding(Bits(Integer W32)word))/\
 env(int4_pair_zero packet)=Some(ScalarBinding(Bits(Integer W32)zero))/\
 env(int4_pair_shift packet)=Some(ScalarBinding(Bits(Integer W32)shift))/\
 value_well_formed iw(Bits(Integer W32)word)/\value_well_formed iw(Bits(Integer W32)zero)/\0<=shift<16/\
 env(int4_pair_low_source packet)=Some(ScalarBinding(make_bits iw(Integer W32)(int4_nibble word shift-int4_nibble zero shift)))/\
 env(int4_pair_high_source packet)=Some(ScalarBinding(make_bits iw(Integer W32)(int4_nibble word(shift+16)-int4_nibble zero(shift+16)))).
Section Checked.
Variable iw:index_width.
Variable box:affine_coordinate_box.
Variable state:source_scalar_state.
Variable packet:normalized_int4_pair.
Variable compiled:checked_int4_pair_layout box state packet.
Let low:=ipl_low _ _ _ compiled.
Let high:=ipl_high _ _ _ compiled.
Theorem checked_int4_pair_layout_inputs:forall row column cfg context memory env,
 affine_box_contains box row column->source_scalar_models iw row column cfg context state env memory->
 int4_pair_input_models iw packet env.
Proof.
 intros row column cfg context memory env Box[Affine[Scalars[Loads Aliases]]].
 pose proof(ipl_guard _ _ _ compiled)as Guard.
 change(int4_pair_layout_guard box state packet low high(ipl_word_low _ _ _ compiled)(ipl_word_high _ _ _ compiled)
 (ipl_zero_low _ _ _ compiled)(ipl_zero_high _ _ _ compiled)=true)in Guard.
 unfold int4_pair_layout_guard in Guard;repeat rewrite Bool.andb_true_iff in Guard.
 destruct Guard as [[[[[[[[[[[WordId ZeroId] ShiftId] WordAddresses] ZeroAddresses] WordMaskLow] ZeroMaskLow] WordMaskHigh] ZeroMaskHigh] LowShiftEqual] HighShiftEqual] Shifts].
 apply Nat.eqb_eq in WordId,ZeroId,ShiftId.
 destruct(decoded_source_int4_lane_fields _ _ _(ipl_decode_low _ _ _ compiled))as[LowSub[LowAndW[LowAndZ[LowShrW LowShrZ]]]].
 destruct(decoded_source_int4_lane_fields _ _ _(ipl_decode_high _ _ _ compiled))as[HighSub[HighAndW[HighAndZ[HighShrW HighShrZ]]]].
 destruct(source_binary_first_loaded_word(source_scalars state)(source_loads state)
 (source_int4_word_shifted low)(source_int4_word low)(source_int4_shift low)(ipl_word_low _ _ _ compiled)
 iw cfg context memory env ShiftRightU LowShrW Scalars(ipl_find_word_low _ _ _ compiled)Loads)as[word[Word WordValid]].
 destruct(source_binary_first_loaded_word(source_scalars state)(source_loads state)
 (source_int4_zero_shifted low)(source_int4_zero low)(source_int4_zero_shift low)(ipl_zero_low _ _ _ compiled)
 iw cfg context memory env ShiftRightU LowShrZ Scalars(ipl_find_zero_low _ _ _ compiled)Loads)as[zero[Zero ZeroValid]].
 pose proof(source_load_definitions_equal(source_loads state)(source_int4_word low)(source_int4_word high)
 (ipl_word_low _ _ _ compiled)(ipl_word_high _ _ _ compiled)(source_affine state)(source_aliases state)
 iw cfg context memory row column env(ipl_find_word_low _ _ _ compiled)(ipl_find_word_high _ _ _ compiled)Loads Affine Aliases WordAddresses)as Words.
 pose proof(source_load_definitions_equal(source_loads state)(source_int4_zero low)(source_int4_zero high)
 (ipl_zero_low _ _ _ compiled)(ipl_zero_high _ _ _ compiled)(source_affine state)(source_aliases state)
 iw cfg context memory row column env(ipl_find_zero_low _ _ _ compiled)(ipl_find_zero_high _ _ _ compiled)Loads Affine Aliases ZeroAddresses)as Zeros.
 destruct(typed_affine_bit_pairb_sound _ _ _ _ _ _ _ Shifts Box Affine)as[shift[LowShift[HighShift Range]]].
 pose proof(source_value_equalb_sound _ _ _ _ _ _ _ LowShiftEqual Affine Aliases)as LowShiftAlias.
 pose proof(source_value_equalb_sound _ _ _ _ _ _ _ HighShiftEqual Affine Aliases)as HighShiftAlias.
 pose proof(typed_affine_constantb_sound _ _ _ _ _ _ _ WordMaskLow Affine)as LowMaskW.
 pose proof(typed_affine_constantb_sound _ _ _ _ _ _ _ ZeroMaskLow Affine)as LowMaskZ.
 pose proof(typed_affine_constantb_sound _ _ _ _ _ _ _ WordMaskHigh Affine)as HighMaskW.
 pose proof(typed_affine_constantb_sound _ _ _ _ _ _ _ ZeroMaskHigh Affine)as HighMaskZ.
 assert(LowZeroShift:env(source_int4_zero_shift low)=Some(ScalarBinding(Bits(Integer W32)shift)))by(rewrite <-LowShiftAlias;exact LowShift).
 assert(HighZeroShift:env(source_int4_zero_shift high)=Some(ScalarBinding(Bits(Integer W32)(shift+16))))by(rewrite <-HighShiftAlias;exact HighShift).
 assert(HighWord:env(source_int4_word high)=Some(ScalarBinding(Bits(Integer W32)word)))by(rewrite <-Words;exact Word).
 assert(HighZero:env(source_int4_zero high)=Some(ScalarBinding(Bits(Integer W32)zero)))by(rewrite <-Zeros;exact Zero).
 pose proof(source_int4_lane_exact _ _ _ _ _ _ _ _(ipl_decode_low _ _ _ compiled)Scalars Word Zero LowShift LowZeroShift LowMaskW LowMaskZ
 WordValid ZeroValid ltac:(lia))as LowResult.
 pose proof(source_int4_lane_exact _ _ _ _ _ _ _ _(ipl_decode_high _ _ _ compiled)Scalars HighWord HighZero HighShift HighZeroShift HighMaskW HighMaskZ
 WordValid ZeroValid ltac:(lia))as HighResult.
 exists word,zero,shift;rewrite WordId,ZeroId,ShiftId.
 exact (conj Word (conj Zero (conj LowShift (conj WordValid (conj ZeroValid (conj Range (conj LowResult HighResult))))))).
Qed.
End Checked.
