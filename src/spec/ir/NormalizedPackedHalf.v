(** Typed paired FP16 and BF16 arithmetic with an exact scalar expansion. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMode FloatingCompute FloatingOps RuntimeBinding StructuredIR StaticTypes
 NormalizedTypes NormalizedPrimitive NormalizedFloating NormalizedVector.
Import ListNotations.
Open Scope string_scope.
Inductive normalized_half_pair_kind :=
  | NormalizedHalfPairAdd | NormalizedHalfPairMultiply
  | NormalizedBFloatPairAdd | NormalizedBFloatPairMultiply.
Definition half_pair_format kind := match kind with
  | NormalizedHalfPairAdd | NormalizedHalfPairMultiply=>Binary16
  | NormalizedBFloatPairAdd | NormalizedBFloatPairMultiply=>BFloat16
  end.
Definition normalized_half_pair_name kind:=match kind with (NormalizedHalfPairAdd | NormalizedBFloatPairAdd)=>"arith.addf"|_=>"arith.mulf"end.
Definition normalized_half_pair_operation kind:=match kind with (NormalizedHalfPairAdd | NormalizedBFloatPairAdd)=>ComputeAdd|_=>ComputeMultiply end.
Record normalized_half_pair:={
 half_pair_kind:normalized_half_pair_kind;
 half_pair_first_low:nat;half_pair_first_high:nat;
 half_pair_second_low:nat;half_pair_second_high:nat;
 half_pair_result_low:nat;half_pair_result_high:nat;
 half_pair_fresh_base:nat
}.
Definition half_pair_primitive pair first second result:normalized_primitive:={|
 primitive_name:=normalized_half_pair_name(half_pair_kind pair);
 primitive_operands:=[(first,NormalizedFloating (half_pair_format (half_pair_kind pair)));(second,NormalizedFloating (half_pair_format (half_pair_kind pair)))];
 primitive_results:=[(result,NormalizedFloating (half_pair_format (half_pair_kind pair)))];primitive_attributes:=[];
 primitive_region_count:=0;primitive_static_site:=0%N|}.
Definition half_pair_expansion pair:=[
 half_pair_primitive pair(half_pair_first_low pair)(half_pair_second_low pair)(half_pair_result_low pair);
 half_pair_primitive pair(half_pair_first_high pair)(half_pair_second_high pair)(half_pair_result_high pair)].
Definition half_pair_shapeb pair:=
 negb(Nat.eqb(half_pair_result_low pair)(half_pair_first_high pair))&&
 negb(Nat.eqb(half_pair_result_low pair)(half_pair_second_high pair)).
Definition decode_normalized_half_pair iw env pair:=if half_pair_shapeb pair then
 decode_normalized_primitive_sequence iw env(half_pair_expansion pair)else None.
Theorem decode_normalized_half_pair_sound:forall iw env pair instructions final,
 decode_normalized_half_pair iw env pair=Some(instructions,final)->
 half_pair_shapeb pair=true/\normalized_primitive_sequence_corresponds iw env(half_pair_expansion pair)instructions final.
Proof.
 intros iw env pair instructions final Decode;unfold decode_normalized_half_pair in Decode.
 destruct(half_pair_shapeb pair)eqn:Shape;[|discriminate].
 split;[reflexivity|apply decode_normalized_primitive_sequence_sound;exact Decode].
Qed.
Theorem half_pair_no_lane_dependency:forall pair,
 half_pair_shapeb pair=true->
 half_pair_result_low pair<>half_pair_first_high pair/\half_pair_result_low pair<>half_pair_second_high pair.
Proof. intros pair Shape;unfold half_pair_shapeb in Shape;rewrite Bool.andb_true_iff,!Bool.negb_true_iff,!Nat.eqb_neq in Shape;exact Shape. Qed.
