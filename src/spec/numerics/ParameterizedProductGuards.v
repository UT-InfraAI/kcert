(** Finite dyadic product caps for capacity-dependent FP32 reductions.
    The selected cap changes only the guarded fast path. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
 FloatingOps FloatingCompute FloatingConversions FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge
 FloatingConversionBridge FloatingUnits FloatingRounding HalfProducts HalfProductFma HalfDotScalar HalfDotGuards HalfDotRuntimeGuards.
Import ListNotations.
Open Scope Z_scope.
Inductive half_product_cap := ProductCap128 | ProductCap64 | ProductCap32 | ProductCap16 |
 ProductCap8 | ProductCap4 | ProductCap2 | ProductCap1.
Definition bounded_product_positive_bits (product_cap:half_product_cap):Z:=match product_cap with
 |ProductCap128=>1124073472 |ProductCap64=>1115684864 |ProductCap32=>1107296256 |ProductCap16=>1098907648
 |ProductCap8=>1090519040 |ProductCap4=>1082130432 |ProductCap2=>1073741824 |ProductCap1=>1065353216 end.
Definition bounded_product_negative_bits product_cap:=bounded_product_positive_bits product_cap+2147483648.
Definition bounded_product_units(product_cap:half_product_cap):Z:=(match product_cap with
 |ProductCap128=>128 |ProductCap64=>64 |ProductCap32=>32 |ProductCap16=>16
 |ProductCap8=>8 |ProductCap4=>4 |ProductCap2=>2 |ProductCap1=>1 end)*2^48.
Lemma bounded_product_units_positive:forall cap,0<bounded_product_units cap.
Proof. destruct cap;vm_compute;reflexivity. Qed.
Lemma bounded_negative_guard_constant_units {product_cap:half_product_cap} :
  floating_product_units Binary32 (bounded_product_negative_bits product_cap)=Some (-(bounded_product_units product_cap)).
Proof. destruct product_cap;vm_compute;reflexivity. Qed.

Lemma bounded_positive_guard_constant_units {product_cap:half_product_cap} :
  floating_product_units Binary32 (bounded_product_positive_bits product_cap)=Some (bounded_product_units product_cap).
Proof. destruct product_cap;vm_compute;reflexivity. Qed.

Lemma bounded_binary32_product_guard_finite {product_cap:half_product_cap} : forall product,
  floating_raw_valid Binary32 product ->
  floating_compute_compare Binary32 FloatOrderedLessEqual (bounded_product_negative_bits product_cap) product=Some true ->
  floating_compute_compare Binary32 FloatOrderedLessEqual product (bounded_product_positive_bits product_cap)=Some true ->
  reference_finite Binary32 (reference_from_bits Binary32 product)=true.
Proof.
  intros product Valid Lower Upper.
  destruct (product_units_reference _ _ _ (bounded_negative_guard_constant_units (product_cap:=product_cap))) as [NegativeValid _].
  destruct (product_units_reference _ _ _ (bounded_positive_guard_constant_units (product_cap:=product_cap))) as [PositiveValid _].
  rewrite compute_compare_reference in Lower by assumption.
  rewrite compute_compare_reference in Upper by assumption.
  destruct (reference_from_bits Binary32 product) as [sign|sign|sign payload checked|sign mantissa exponent checked].
  - reflexivity.
  - destruct product_cap,sign;vm_compute in Lower,Upper;discriminate.
  - destruct product_cap;vm_compute in Lower;discriminate.
  - reflexivity.
Qed.

Theorem bounded_binary32_product_guard_integer_bound {product_cap:half_product_cap} : forall product units,
  floating_product_units Binary32 product=Some units ->
  floating_compute_compare Binary32 FloatOrderedLessEqual (bounded_product_negative_bits product_cap) product=Some true ->
  floating_compute_compare Binary32 FloatOrderedLessEqual product (bounded_product_positive_bits product_cap)=Some true ->
  Z.abs units<=(bounded_product_units product_cap).
Proof.
  intros product units Units Lower Upper.
  destruct (product_units_reference _ _ _ Units) as [Valid [Finite Real]].
  destruct (product_units_reference _ _ _ (bounded_negative_guard_constant_units (product_cap:=product_cap))) as [NegativeValid [NegativeFinite NegativeReal]].
  destruct (product_units_reference _ _ _ (bounded_positive_guard_constant_units (product_cap:=product_cap))) as [PositiveValid [PositiveFinite PositiveReal]].
  rewrite compute_compare_finite in Lower by assumption.
  rewrite compute_compare_finite in Upper by assumption.
  assert (ComparedLower : (reference_real Binary32 (reference_from_bits Binary32 (bounded_product_negative_bits product_cap))<=reference_real Binary32 (reference_from_bits Binary32 product))%R).
  { apply ordered_real_compare_le;congruence. }
  assert (ComparedUpper : (reference_real Binary32 (reference_from_bits Binary32 product)<=reference_real Binary32 (reference_from_bits Binary32 (bounded_product_positive_bits product_cap)))%R).
  { apply ordered_real_compare_le;congruence. }
  rewrite Real,NegativeReal in ComparedLower;rewrite Real,PositiveReal in ComparedUpper.
  pose proof (bpow_gt_0 radix2 (-48)) as Scale.
  rewrite opp_IZR in ComparedLower.
  apply Z.abs_le;split;apply le_IZR;try rewrite opp_IZR;nra.
Qed.

Theorem bounded_compute_widened_half_product_guard {product_cap:half_product_cap} : forall left right extended_left extended_right product,
  floating_compute_format Binary16 Binary32 NearestEven left=Some extended_left ->
  floating_compute_format Binary16 Binary32 NearestEven right=Some extended_right ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply extended_left extended_right=Some product ->
  floating_compute_compare Binary32 FloatOrderedLessEqual (bounded_product_negative_bits product_cap) product=Some true ->
  floating_compute_compare Binary32 FloatOrderedLessEqual product (bounded_product_positive_bits product_cap)=Some true ->
  exists a b,floating_finite_units Binary16 left=Some a /\
    floating_finite_units Binary16 right=Some b /\
    floating_product_units Binary32 product=Some (a*b) /\ Z.abs(a*b)<=(bounded_product_units product_cap).
Proof.
  intros left right extended_left extended_right product ExtendLeft ExtendRight Multiply Lower Upper.
  pose proof (computed_format_requires_valid _ _ _ _ _ ExtendLeft) as LeftValid.
  pose proof (computed_format_requires_valid _ _ _ _ _ ExtendRight) as RightValid.
  destruct (compute_half_extension_decoded _ _ LeftValid ExtendLeft) as [ExtendedLeftValid LeftDecoded].
  destruct (compute_half_extension_decoded _ _ RightValid ExtendRight) as [ExtendedRightValid RightDecoded].
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Multiply) as ProductValid.
  pose proof ((bounded_binary32_product_guard_finite (product_cap:=product_cap)) product ProductValid Lower Upper) as ProductFinite.
  pose proof Multiply as ProductDecoded.
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in ProductDecoded.
  apply floating_binary_decoded in ProductDecoded.
  rewrite ProductDecoded in ProductFinite.
  destruct (reference_product_finite_operands _ _ _ _ ProductFinite) as [ExtendedLeftFinite ExtendedRightFinite].
  rewrite LeftDecoded in ExtendedLeftFinite;rewrite RightDecoded in ExtendedRightFinite.
  apply reference_format_finite_backward in ExtendedLeftFinite,ExtendedRightFinite.
  destruct (finite_units_complete _ _ LeftValid ExtendedLeftFinite) as [a A].
  destruct (finite_units_complete _ _ RightValid ExtendedRightFinite) as [b B].
  pose proof (compute_widened_half_product_units NearestEven _ _ _ _ _ _ _ A B ExtendLeft ExtendRight Multiply) as ProductUnits.
  exists a,b;repeat split;try assumption.
  eapply (bounded_binary32_product_guard_integer_bound (product_cap:=product_cap));eassumption.
Qed.

Theorem bounded_eval_widened_half_product_guard {product_cap:half_product_cap} : forall iw left right extended_left extended_right product,
  eval_floating iw FloatExtend [FloatingBinding (FloatBits Binary16 left)]=Returned extended_left ->
  eval_floating iw FloatExtend [FloatingBinding (FloatBits Binary16 right)]=Returned extended_right ->
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) [extended_left;extended_right]=Returned product ->
  eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
    [FloatingBinding (FloatBits Binary32 (bounded_product_negative_bits product_cap));product]=
      Returned (ScalarBinding (Bits (Integer W1) 1)) ->
  eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
    [product;FloatingBinding (FloatBits Binary32 (bounded_product_positive_bits product_cap))]=
      Returned (ScalarBinding (Bits (Integer W1) 1)) ->
  exists a b,half_binding_units (FloatingBinding (FloatBits Binary16 left))=Some a /\
    half_binding_units (FloatingBinding (FloatBits Binary16 right))=Some b /\
    float_binding_product_units product=Some (a*b) /\Z.abs(a*b)<=(bounded_product_units product_cap).
Proof.
  intros iw left right extended_left extended_right product Left Right Multiply Lower Upper.
  destruct (eval_float_extend_bits _ _ _ Left) as [l [-> L]].
  destruct (eval_float_extend_bits _ _ _ Right) as [r [-> R]].
  destruct (eval_float_binary_bits _ _ _ _ _ _ _ Multiply) as [p [-> P]].
  apply eval_float_compare_true_bits in Lower,Upper.
  destruct ((bounded_compute_widened_half_product_guard (product_cap:=product_cap)) _ _ _ _ _ L R P Lower Upper) as [a [b [A [B [Product Bound]]]]].
  exists a,b;repeat split;assumption.
Qed.

Theorem bounded_eval_half_product_guard_runtime {product_cap:half_product_cap} : forall iw left right extended_left extended_right product,
  eval_floating iw FloatExtend [left]=Returned extended_left ->
  eval_floating iw FloatExtend [right]=Returned extended_right ->
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) [extended_left;extended_right]=Returned product ->
  eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
    [FloatingBinding (FloatBits Binary32 (bounded_product_negative_bits product_cap));product]=
      Returned (ScalarBinding (Bits (Integer W1) 1)) ->
  eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
    [product;FloatingBinding (FloatBits Binary32 (bounded_product_positive_bits product_cap))]=
      Returned (ScalarBinding (Bits (Integer W1) 1)) ->
  exists a b,half_binding_units left=Some a /\half_binding_units right=Some b /\
    float_binding_product_units product=Some (a*b) /\Z.abs(a*b)<=(bounded_product_units product_cap).
Proof.
  intros iw left right extended_left extended_right product Left Right Multiply Lower Upper.
  destruct (eval_binary32_compare_true_right_input _ _ _ _ Lower) as [p ->].
  pose proof Multiply as Payload;apply eval_floating_payload_returned in Payload.
  destruct (eval_half_extension_input _ _ _ Left) as [[l [el [-> [_ [-> EL]]]]]|[-> ->]];
    destruct (eval_half_extension_input _ _ _ Right) as [[r [er [-> [_ [-> ER]]]]]|[-> ->]].
  all:try solve [cbn [eval_floating_payload floating_operation_poison floating_operation_result] in Payload;discriminate].
  exact ((bounded_eval_widened_half_product_guard (product_cap:=product_cap)) _ _ _ _ _ _ Left Right Multiply Lower Upper).
Qed.
