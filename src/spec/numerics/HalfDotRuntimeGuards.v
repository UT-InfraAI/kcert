(** Shared actual-execution laws for guarded half-input products and half FMA.
    Finiteness is a guard conclusion, never a premise of the product guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingOps FloatingCompute FloatingConversions FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge
  FloatingConversionBridge FloatingUnits FloatingRounding HalfProducts HalfProductFma
  HalfDotScalar HalfDotGuards.
Import ListNotations.
Open Scope Z_scope.

Definition half_product_guard_negative_bits : Z := 3271557120.
Definition half_product_guard_positive_bits : Z := 1124073472.
Definition half_product_guard_units : Z := 128*2^48.

Lemma negative_guard_constant_units :
  floating_product_units Binary32 half_product_guard_negative_bits=Some (-half_product_guard_units).
Proof. vm_compute;reflexivity. Qed.
Lemma positive_guard_constant_units :
  floating_product_units Binary32 half_product_guard_positive_bits=Some half_product_guard_units.
Proof. vm_compute;reflexivity. Qed.

Lemma computed_format_requires_valid : forall source destination rounding raw result,
  floating_compute_format source destination rounding raw=Some result ->floating_raw_valid source raw.
Proof.
  intros source destination rounding raw result E;unfold floating_compute_format in E.
  destruct (floating_raw_validb source raw) eqn:Valid;[apply floating_raw_validb_spec;exact Valid|discriminate].
Qed.

Lemma reference_product_finite_operands : forall format rounding
    (left right:reference_value format),
  reference_finite format (reference_binary format rounding FloatingMultiply left right)=true ->
  reference_finite format left=true /\ reference_finite format right=true.
Proof.
  intros format rounding left right Finite.
  destruct left as [ls|ls|ls lp lv|ls lm le lv],right as [rs|rs|rs rp rv|rs rm re rv].
  all:try (split;reflexivity).
  all:unfold reference_finite,reference_binary,Binary.Bmult in Finite.
  all:cbn [Binary.B2BSN BinarySingleNaN.Bmult Binary.BSN2B Binary.is_finite] in Finite;discriminate.
Qed.

Lemma reference_format_finite_backward : forall source destination rounding value,
  reference_finite destination (reference_format source destination rounding value)=true ->
  reference_finite source value=true.
Proof.
  intros source destination rounding value Finite.
  destruct (reference_finite source value) eqn:Original;[reflexivity|].
  pose proof (reference_format_nonfinite source destination rounding value Original);congruence.
Qed.

Lemma binary32_product_guard_finite : forall product,
  floating_raw_valid Binary32 product ->
  floating_compute_compare Binary32 FloatOrderedLessEqual half_product_guard_negative_bits product=Some true ->
  floating_compute_compare Binary32 FloatOrderedLessEqual product half_product_guard_positive_bits=Some true ->
  reference_finite Binary32 (reference_from_bits Binary32 product)=true.
Proof.
  intros product Valid Lower Upper.
  destruct (product_units_reference _ _ _ negative_guard_constant_units) as [NegativeValid _].
  destruct (product_units_reference _ _ _ positive_guard_constant_units) as [PositiveValid _].
  rewrite compute_compare_reference in Lower by assumption.
  rewrite compute_compare_reference in Upper by assumption.
  destruct (reference_from_bits Binary32 product) as [sign|sign|sign payload checked|sign mantissa exponent checked].
  - reflexivity.
  - destruct sign;vm_compute in Lower,Upper;discriminate.
  - vm_compute in Lower;discriminate.
  - reflexivity.
Qed.

Lemma ordered_real_compare_le : forall first second,
  floating_compare_result FloatOrderedLessEqual (Some (Rcompare first second))=true ->(first<=second)%R.
Proof.
  intros first second Compared;destruct (Rcompare first second) eqn:Comparison;cbn in Compared;try discriminate.
  - apply Rcompare_Eq_inv in Comparison;lra.
  - apply Rcompare_Lt_inv in Comparison;lra.
Qed.

Theorem binary32_product_guard_integer_bound : forall product units,
  floating_product_units Binary32 product=Some units ->
  floating_compute_compare Binary32 FloatOrderedLessEqual half_product_guard_negative_bits product=Some true ->
  floating_compute_compare Binary32 FloatOrderedLessEqual product half_product_guard_positive_bits=Some true ->
  Z.abs units<=half_product_guard_units.
Proof.
  intros product units Units Lower Upper.
  destruct (product_units_reference _ _ _ Units) as [Valid [Finite Real]].
  destruct (product_units_reference _ _ _ negative_guard_constant_units) as [NegativeValid [NegativeFinite NegativeReal]].
  destruct (product_units_reference _ _ _ positive_guard_constant_units) as [PositiveValid [PositiveFinite PositiveReal]].
  rewrite compute_compare_finite in Lower by assumption.
  rewrite compute_compare_finite in Upper by assumption.
  assert (ComparedLower : (reference_real Binary32 (reference_from_bits Binary32 half_product_guard_negative_bits)<=reference_real Binary32 (reference_from_bits Binary32 product))%R).
  { apply ordered_real_compare_le;congruence. }
  assert (ComparedUpper : (reference_real Binary32 (reference_from_bits Binary32 product)<=reference_real Binary32 (reference_from_bits Binary32 half_product_guard_positive_bits))%R).
  { apply ordered_real_compare_le;congruence. }
  rewrite Real,NegativeReal in ComparedLower;rewrite Real,PositiveReal in ComparedUpper.
  pose proof (bpow_gt_0 radix2 (-48)) as Scale.
  rewrite opp_IZR in ComparedLower.
  apply Z.abs_le;split;apply le_IZR;try rewrite opp_IZR;nra.
Qed.

Theorem compute_widened_half_product_guard : forall left right extended_left extended_right product,
  floating_compute_format Binary16 Binary32 NearestEven left=Some extended_left ->
  floating_compute_format Binary16 Binary32 NearestEven right=Some extended_right ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply extended_left extended_right=Some product ->
  floating_compute_compare Binary32 FloatOrderedLessEqual half_product_guard_negative_bits product=Some true ->
  floating_compute_compare Binary32 FloatOrderedLessEqual product half_product_guard_positive_bits=Some true ->
  exists a b,floating_finite_units Binary16 left=Some a /\
    floating_finite_units Binary16 right=Some b /\
    floating_product_units Binary32 product=Some (a*b) /\ Z.abs(a*b)<=half_product_guard_units.
Proof.
  intros left right extended_left extended_right product ExtendLeft ExtendRight Multiply Lower Upper.
  pose proof (computed_format_requires_valid _ _ _ _ _ ExtendLeft) as LeftValid.
  pose proof (computed_format_requires_valid _ _ _ _ _ ExtendRight) as RightValid.
  destruct (compute_half_extension_decoded _ _ LeftValid ExtendLeft) as [ExtendedLeftValid LeftDecoded].
  destruct (compute_half_extension_decoded _ _ RightValid ExtendRight) as [ExtendedRightValid RightDecoded].
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Multiply) as ProductValid.
  pose proof (binary32_product_guard_finite product ProductValid Lower Upper) as ProductFinite.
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
  eapply binary32_product_guard_integer_bound;eassumption.
Qed.

Lemma eval_float_compare_true_bits : forall iw format predicate left right,
  eval_floating iw (FloatCompare format predicate)
    [FloatingBinding (FloatBits format left);FloatingBinding (FloatBits format right)]=
      Returned (ScalarBinding (Bits (Integer W1) 1)) ->
  floating_compute_compare format predicate left right=Some true.
Proof.
  intros iw format predicate left right E;apply eval_floating_payload_returned in E.
  cbn [eval_floating_payload] in E.
  destruct (floating_compute_compare format predicate left right) as [value|] eqn:Compared;[|discriminate].
  destruct value;[reflexivity|].
  change (Returned (ScalarBinding (Bits (Integer W1) 0))=Returned (ScalarBinding (Bits (Integer W1) 1))) in E.
  discriminate.
Qed.

Theorem eval_widened_half_product_guard : forall iw left right extended_left extended_right product,
  eval_floating iw FloatExtend [FloatingBinding (FloatBits Binary16 left)]=Returned extended_left ->
  eval_floating iw FloatExtend [FloatingBinding (FloatBits Binary16 right)]=Returned extended_right ->
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) [extended_left;extended_right]=Returned product ->
  eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
    [FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits);product]=
      Returned (ScalarBinding (Bits (Integer W1) 1)) ->
  eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
    [product;FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)]=
      Returned (ScalarBinding (Bits (Integer W1) 1)) ->
  exists a b,half_binding_units (FloatingBinding (FloatBits Binary16 left))=Some a /\
    half_binding_units (FloatingBinding (FloatBits Binary16 right))=Some b /\
    float_binding_product_units product=Some (a*b) /\Z.abs(a*b)<=half_product_guard_units.
Proof.
  intros iw left right extended_left extended_right product Left Right Multiply Lower Upper.
  destruct (eval_float_extend_bits _ _ _ Left) as [l [-> L]].
  destruct (eval_float_extend_bits _ _ _ Right) as [r [-> R]].
  destruct (eval_float_binary_bits _ _ _ _ _ _ _ Multiply) as [p [-> P]].
  apply eval_float_compare_true_bits in Lower,Upper.
  destruct (compute_widened_half_product_guard _ _ _ _ _ L R P Lower Upper) as [a [b [A [B [Product Bound]]]]].
  exists a,b;repeat split;assumption.
Qed.

(** This variant accepts the runtime bindings themselves. A successful ordered
    guard excludes poison and derives the operand bit shapes as well. *)
Lemma eval_binary32_compare_true_right_input : forall iw predicate left right,
  eval_floating iw (FloatCompare Binary32 predicate)
    [FloatingBinding (FloatBits Binary32 left);right]=Returned (ScalarBinding (Bits (Integer W1) 1)) ->
  exists raw,right=FloatingBinding (FloatBits Binary32 raw).
Proof.
  intros iw predicate left right E.
  destruct (eval_floating_requires_checked_inputs _ _ _ _ E) as [_ Checked].
  apply (proj2 (runtime_arguments_check_spec _ _ _)) in Checked.
  cbn [floating_operation_operands runtime_arguments_check] in Checked.
  rewrite Bool.andb_true_r in Checked;apply Bool.andb_true_iff in Checked as [_ Checked].
  destruct right as [integer|descriptor|[format raw|format]|format descriptor];
    cbn [runtime_binding_check floating_value_format floating_value_validb floating_format_eqb] in Checked;
    try discriminate.
  - destruct format;cbn in Checked;try discriminate;exists raw;reflexivity.
  - apply eval_floating_payload_returned in E.
    cbn [eval_floating_payload floating_operation_poison floating_operation_result] in E;discriminate.
Qed.

Theorem eval_half_product_guard_runtime : forall iw left right extended_left extended_right product,
  eval_floating iw FloatExtend [left]=Returned extended_left ->
  eval_floating iw FloatExtend [right]=Returned extended_right ->
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) [extended_left;extended_right]=Returned product ->
  eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
    [FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits);product]=
      Returned (ScalarBinding (Bits (Integer W1) 1)) ->
  eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
    [product;FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)]=
      Returned (ScalarBinding (Bits (Integer W1) 1)) ->
  exists a b,half_binding_units left=Some a /\half_binding_units right=Some b /\
    float_binding_product_units product=Some (a*b) /\Z.abs(a*b)<=half_product_guard_units.
Proof.
  intros iw left right extended_left extended_right product Left Right Multiply Lower Upper.
  destruct (eval_binary32_compare_true_right_input _ _ _ _ Lower) as [p ->].
  pose proof Multiply as Payload;apply eval_floating_payload_returned in Payload.
  destruct (eval_half_extension_input _ _ _ Left) as [[l [el [-> [_ [-> EL]]]]]|[-> ->]];
    destruct (eval_half_extension_input _ _ _ Right) as [[r [er [-> [_ [-> ER]]]]]|[-> ->]].
  all:try solve [cbn [eval_floating_payload floating_operation_poison floating_operation_result] in Payload;discriminate].
  exact (eval_widened_half_product_guard _ _ _ _ _ _ Left Right Multiply Lower Upper).
Qed.

Lemma eval_float_fma_bits : forall iw format rounding left right carry result,
  eval_floating iw (FloatFMA format rounding)
    [FloatingBinding (FloatBits format left);FloatingBinding (FloatBits format right);
      FloatingBinding (FloatBits format carry)]=Returned result ->
  exists bits,result=FloatingBinding (FloatBits format bits) /\
    floating_compute_fma format rounding left right carry=Some bits.
Proof.
  intros iw format rounding left right carry result E;apply eval_floating_payload_returned in E.
  cbn [eval_floating_payload] in E;unfold floating_raw_outcome in E.
  destruct (floating_compute_fma _ _ _ _ _) as [bits|] eqn:Compute;[|discriminate].
  inversion E;subst;exists bits;auto.
Qed.

Theorem eval_half_fma_product_error : forall iw left right carry result a b c,
  half_binding_units left=Some a ->half_binding_units right=Some b ->half_binding_units carry=Some c ->
  reference_below_overflow Binary16 NearestEven
    (numerical_binding_real left*numerical_binding_real right+numerical_binding_real carry)%R=true ->
  eval_floating iw (FloatFMA Binary16 NearestEven) [left;right;carry]=Returned result ->
  exists next,half_binding_units result=Some next /\
    2048*Z.abs(16777216*next-(a*b+16777216*c))<=Z.abs(a*b+16777216*c)+2048*8388608.
Proof.
  intros iw left right carry result a b c A B C Head Execute.
  destruct (half_binding_units_invert _ _ A) as [l [-> L]].
  destruct (half_binding_units_invert _ _ B) as [r [-> R]].
  destruct (half_binding_units_invert _ _ C) as [z [-> Z]].
  destruct (eval_float_fma_bits _ _ _ _ _ _ _ Execute) as [bits [-> Compute]].
  cbn [numerical_binding_real] in Head.
  exact (compute_half_fma_product_error _ _ _ _ _ _ _ L R Z Head Compute).
Qed.

Theorem eval_guarded_half_fma_product_error : forall iw left right carry result a b c,
  half_binding_units left=Some a ->half_binding_units right=Some b ->half_binding_units carry=Some c ->
  product_grid_guardb Binary16 (a*b+16777216*c)=true ->
  eval_floating iw (FloatFMA Binary16 NearestEven) [left;right;carry]=Returned result ->
  exists next,half_binding_units result=Some next /\
    2048*Z.abs(16777216*next-(a*b+16777216*c))<=Z.abs(a*b+16777216*c)+2048*8388608.
Proof.
  intros iw left right carry result a b c A B C Guard Execute.
  apply (eval_half_fma_product_error iw left right carry result a b c A B C);[|exact Execute].
  destruct (half_binding_units_invert _ _ A) as [l [-> L]].
  destruct (half_binding_units_invert _ _ B) as [r [-> R]].
  destruct (half_binding_units_invert _ _ C) as [z [-> Z]].
  cbn [numerical_binding_real];eapply half_fma_guard_headroom;eassumption.
Qed.
