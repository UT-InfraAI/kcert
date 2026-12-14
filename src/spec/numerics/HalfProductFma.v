(** * Exact FP32 fusion for widened half-input products.
    This module concerns the deterministic scalar reference operations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingOps
  FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic
  FloatingComputeBridge FloatingConversionBridge FloatingOutput HalfProducts HalfDotScalar.
Open Scope Z_scope.
Import ListNotations.

Lemma single_real_sign : forall precision maximum
    (value : BinarySingleNaN.binary_float precision maximum),
  (BinarySingleNaN.Bsign value=true -> (BinarySingleNaN.B2R value<=0)%R) /\
  (BinarySingleNaN.Bsign value=false -> (0<=BinarySingleNaN.B2R value)%R).
Proof.
  intros precision maximum [sign|sign| |sign mantissa exponent valid]; cbn.
  all: try (split; intros; lra).
  destruct sign; cbn; split; intros; try discriminate.
  - apply F2R_le_0; cbn; lia.
  - apply F2R_ge_0; cbn; lia.
Qed.

Lemma single_same_sign_sum : forall precision maximum
    (left right : BinarySingleNaN.binary_float precision maximum),
  BinarySingleNaN.Bsign left=BinarySingleNaN.Bsign right ->
  (BinarySingleNaN.B2R left+BinarySingleNaN.B2R right)%R<>0%R ->
  Rlt_bool (BinarySingleNaN.B2R left+BinarySingleNaN.B2R right) 0=
    BinarySingleNaN.Bsign left.
Proof.
  intros precision maximum left right Sign Nonzero.
  destruct (single_real_sign _ _ left) as [Lnegative Lpositive].
  destruct (single_real_sign _ _ right) as [Rnegative Rpositive].
  destruct (BinarySingleNaN.Bsign left) eqn:LeftSign.
  - apply Rlt_bool_true; assert (RightSign : BinarySingleNaN.Bsign right=true) by congruence.
    specialize (Lnegative eq_refl); specialize (Rnegative RightSign); lra.
  - apply Rlt_bool_false; assert (RightSign : BinarySingleNaN.Bsign right=false) by congruence.
    specialize (Lpositive eq_refl); specialize (Rpositive RightSign); lra.
Qed.

Lemma single_exact_product_fma_finite_carry : forall precision maximum
    (Positive : 0<precision) (Bounded : precision<maximum)
    (left right carry : BinarySingleNaN.binary_float precision maximum),
  BinarySingleNaN.is_finite left=true ->
  BinarySingleNaN.is_finite right=true ->
  BinarySingleNaN.is_finite carry=true ->
  round radix2 (SpecFloat.fexp precision maximum) (round_mode mode_NE)
    (BinarySingleNaN.B2R left*BinarySingleNaN.B2R right)%R=
    (BinarySingleNaN.B2R left*BinarySingleNaN.B2R right)%R ->
  Rlt_bool (Rabs (BinarySingleNaN.B2R left*BinarySingleNaN.B2R right))
    (bpow radix2 maximum)=true ->
  @BinarySingleNaN.Bfma precision maximum Positive Bounded mode_NE left right carry=
    @BinarySingleNaN.Bplus precision maximum Positive Bounded mode_NE
      (@BinarySingleNaN.Bmult precision maximum Positive Bounded mode_NE left right) carry.
Proof.
  intros precision maximum Positive Bounded left right carry LeftFinite RightFinite CarryFinite Exact Head.
  pose proof (BinarySingleNaN.Bmult_correct precision maximum Positive Bounded mode_NE left right) as Product.
  rewrite Exact,Head in Product.
  destruct Product as [ProductReal [ProductFinite ProductSign]].
  rewrite LeftFinite,RightFinite in ProductFinite.
  assert (ProductNan : BinarySingleNaN.is_nan
    (@BinarySingleNaN.Bmult precision maximum Positive Bounded mode_NE left right)=false).
  { destruct (@BinarySingleNaN.Bmult precision maximum Positive Bounded mode_NE left right);
      cbn in *; try discriminate; reflexivity. }
  specialize (ProductSign ProductNan).
  pose proof (BinarySingleNaN.Bplus_correct precision maximum Positive Bounded mode_NE
    (@BinarySingleNaN.Bmult precision maximum Positive Bounded mode_NE left right) carry
    ProductFinite CarryFinite) as Sum.
  pose proof (BinarySingleNaN.Bfma_correct precision maximum Positive Bounded mode_NE
    left right carry LeftFinite RightFinite CarryFinite) as Fused.
  cbn zeta in Fused.
  rewrite ProductReal in Sum.
  destruct (Rlt_bool
    (Rabs (round radix2 (SpecFloat.fexp precision maximum) (round_mode mode_NE)
      (BinarySingleNaN.B2R left*BinarySingleNaN.B2R right+BinarySingleNaN.B2R carry)))
    (bpow radix2 maximum)) eqn:ResultHead.
  - destruct Sum as [SumReal [SumFinite SumSign]].
    destruct Fused as [FusedReal [FusedFinite FusedSign]].
    apply BinarySingleNaN.B2R_Bsign_inj; try assumption.
    + rewrite FusedReal,SumReal; reflexivity.
    + rewrite FusedSign,SumSign.
      destruct (Rcompare
        (BinarySingleNaN.B2R left*BinarySingleNaN.B2R right+BinarySingleNaN.B2R carry) 0);
        try reflexivity.
      unfold BinarySingleNaN.Bfma_szero; rewrite <- ProductSign.
      destruct (BinarySingleNaN.Bsign (@BinarySingleNaN.Bmult precision maximum Positive Bounded mode_NE left right)),
        (BinarySingleNaN.Bsign carry); reflexivity.
  - destruct Sum as [SumOverflow SameSign].
    assert (Nonzero : (BinarySingleNaN.B2R left*BinarySingleNaN.B2R right+
      BinarySingleNaN.B2R carry)%R<>0%R).
    { intro Zero; rewrite Zero,round_0,Rabs_R0 in ResultHead.
      - rewrite Rlt_bool_true in ResultHead by apply bpow_gt_0; discriminate.
      - apply BinarySingleNaN.valid_rnd_round_mode. }
    pose proof (single_same_sign_sum _ _ _ _ SameSign) as OverflowSign.
    rewrite ProductReal in OverflowSign; specialize (OverflowSign Nonzero).
    apply BinarySingleNaN.B2SF_inj.
    rewrite Fused,SumOverflow,OverflowSign; reflexivity.
Qed.

Theorem single_exact_product_fma : forall precision maximum
    (Positive : 0<precision) (Bounded : precision<maximum)
    (left right carry : BinarySingleNaN.binary_float precision maximum),
  BinarySingleNaN.is_finite left=true ->
  BinarySingleNaN.is_finite right=true ->
  round radix2 (SpecFloat.fexp precision maximum) (round_mode mode_NE)
    (BinarySingleNaN.B2R left*BinarySingleNaN.B2R right)%R=
    (BinarySingleNaN.B2R left*BinarySingleNaN.B2R right)%R ->
  Rlt_bool (Rabs (BinarySingleNaN.B2R left*BinarySingleNaN.B2R right))
    (bpow radix2 maximum)=true ->
  @BinarySingleNaN.Bfma precision maximum Positive Bounded mode_NE left right carry=
    @BinarySingleNaN.Bplus precision maximum Positive Bounded mode_NE
      (@BinarySingleNaN.Bmult precision maximum Positive Bounded mode_NE left right) carry.
Proof.
  intros precision maximum Positive Bounded left right carry LeftFinite RightFinite Exact Head.
  destruct (BinarySingleNaN.is_finite carry) eqn:CarryFinite.
  - apply single_exact_product_fma_finite_carry; assumption.
  - pose proof (BinarySingleNaN.Bmult_correct precision maximum Positive Bounded mode_NE left right) as Product.
    rewrite Exact,Head in Product.
    destruct Product as [_ [ProductFinite _]].
    rewrite LeftFinite,RightFinite in ProductFinite.
    destruct carry as [cs|cs| |cs cm ce cv]; cbn in CarryFinite; try discriminate.
    all: destruct left as [ls|ls| |ls lm le lv], right as [rs|rs| |rs rm re rv];
      cbn in LeftFinite,RightFinite; try discriminate.
    all: cbn [BinarySingleNaN.Bfma].
    all: destruct (@BinarySingleNaN.Bmult precision maximum Positive Bounded mode_NE _ _) as [ps|ps| |ps pm pe pv];
      cbn in ProductFinite; try discriminate; reflexivity.
Qed.

Lemma single_exceptional_product_fma : forall precision maximum
    (Positive : 0<precision) (Bounded : precision<maximum)
    (left right carry : BinarySingleNaN.binary_float precision maximum),
  (BinarySingleNaN.is_finite left=false \/ BinarySingleNaN.is_finite right=false) ->
  @BinarySingleNaN.Bfma precision maximum Positive Bounded mode_NE left right carry=
    @BinarySingleNaN.Bplus precision maximum Positive Bounded mode_NE
      (@BinarySingleNaN.Bmult precision maximum Positive Bounded mode_NE left right) carry.
Proof.
  intros precision maximum Positive Bounded left right carry Exceptional.
  destruct Exceptional as [Exceptional|Exceptional].
  all: destruct left as [ls|ls| |ls lm le lv], right as [rs|rs| |rs rm re rv],
    carry as [cs|cs| |cs cm ce cv]; cbn in Exceptional; try discriminate.
  all: cbn [BinarySingleNaN.Bfma BinarySingleNaN.Bplus BinarySingleNaN.Bmult].
  all: repeat match goal with sign : bool |- _ => destruct sign end; reflexivity.
Qed.

Lemma reference_format_nonfinite : forall source destination rounding (value : reference_value source),
  reference_finite source value=false ->
  reference_finite destination (reference_format source destination rounding value)=false.
Proof.
  intros source destination rounding [sign|sign|sign payload valid|sign mantissa exponent valid] Nonfinite;
    cbn in Nonfinite; try discriminate.
  all: unfold reference_format,reference_finite; cbn [Binary.B2BSN reference_format_single Binary.BSN2B]; reflexivity.
Qed.

Theorem reference_half_product_fma : forall (left right : reference_value Binary16)
    (carry : reference_value Binary32),
  reference_fma Binary32 NearestEven
    (reference_format Binary16 Binary32 NearestEven left)
    (reference_format Binary16 Binary32 NearestEven right) carry=
  reference_binary Binary32 NearestEven FloatingAdd
    (reference_binary Binary32 NearestEven FloatingMultiply
      (reference_format Binary16 Binary32 NearestEven left)
      (reference_format Binary16 Binary32 NearestEven right)) carry.
Proof.
  intros left right carry.
  assert (Single : @BinarySingleNaN.Bfma 24 128
    (reference_precision_positive Binary32) (reference_precision_bounded Binary32) mode_NE
    (Binary.B2BSN _ _ (reference_format Binary16 Binary32 NearestEven left))
    (Binary.B2BSN _ _ (reference_format Binary16 Binary32 NearestEven right))
    (Binary.B2BSN _ _ carry)=
    @BinarySingleNaN.Bplus 24 128
    (reference_precision_positive Binary32) (reference_precision_bounded Binary32) mode_NE
    (@BinarySingleNaN.Bmult 24 128
      (reference_precision_positive Binary32) (reference_precision_bounded Binary32) mode_NE
      (Binary.B2BSN _ _ (reference_format Binary16 Binary32 NearestEven left))
      (Binary.B2BSN _ _ (reference_format Binary16 Binary32 NearestEven right)))
    (Binary.B2BSN _ _ carry)).
  { destruct (reference_finite Binary16 left) eqn:LeftFinite,
      (reference_finite Binary16 right) eqn:RightFinite.
    - destruct (reference_format_finite Binary16 Binary32 NearestEven left LeftFinite
        (half_widen_headroom NearestEven left)) as [LeftReal ExtendedLeftFinite].
      destruct (reference_format_finite Binary16 Binary32 NearestEven right RightFinite
        (half_widen_headroom NearestEven right)) as [RightReal ExtendedRightFinite].
      rewrite half_real_fp32_round in LeftReal,RightReal.
      apply single_exact_product_fma.
      + rewrite Binary.is_finite_B2BSN; exact ExtendedLeftFinite.
      + rewrite Binary.is_finite_B2BSN; exact ExtendedRightFinite.
      + rewrite !Binary.B2R_B2BSN.
        change (reference_round Binary32 NearestEven
          (reference_real Binary32 (reference_format Binary16 Binary32 NearestEven left)*
           reference_real Binary32 (reference_format Binary16 Binary32 NearestEven right))%R=
          (reference_real Binary32 (reference_format Binary16 Binary32 NearestEven left)*
           reference_real Binary32 (reference_format Binary16 Binary32 NearestEven right))%R).
        rewrite LeftReal,RightReal; apply half_product_fp32_round.
      + rewrite !Binary.B2R_B2BSN.
        change (Rlt_bool (Rabs (reference_real Binary32 (reference_format Binary16 Binary32 NearestEven left)*
          reference_real Binary32 (reference_format Binary16 Binary32 NearestEven right)))
          (bpow radix2 128)=true).
        rewrite LeftReal,RightReal.
        pose proof (half_product_headroom NearestEven left right) as Head.
        unfold reference_below_overflow in Head; rewrite half_product_fp32_round in Head; exact Head.
    - apply single_exceptional_product_fma; right; rewrite Binary.is_finite_B2BSN.
      apply reference_format_nonfinite; exact RightFinite.
    - apply single_exceptional_product_fma; left; rewrite Binary.is_finite_B2BSN.
      apply reference_format_nonfinite; exact LeftFinite.
    - apply single_exceptional_product_fma; left; rewrite Binary.is_finite_B2BSN.
      apply reference_format_nonfinite; exact LeftFinite. }
  unfold reference_fma,reference_binary,Binary.Bfma,Binary.Bplus,Binary.Bmult.
  rewrite Binary.B2BSN_BSN2B; cbn [reference_mode].
  change (reference_precision Binary32) with 24 in *.
  change (reference_emax Binary32) with 128 in *.
  rewrite Single; reflexivity.
Qed.

Lemma compute_half_extension_decoded : forall raw result,
  floating_raw_valid Binary16 raw ->
  floating_compute_format Binary16 Binary32 NearestEven raw=Some result ->
  floating_raw_valid Binary32 result /\
  reference_from_bits Binary32 result=
    reference_format Binary16 Binary32 NearestEven (reference_from_bits Binary16 raw).
Proof.
  intros raw result Valid Extend; rewrite compute_format_reference in Extend by exact Valid.
  inversion Extend; subst; split; [apply reference_bits_valid|apply reference_value_roundtrip].
Qed.

Theorem compute_half_product_fma : forall left right extended_left extended_right carry product,
  floating_raw_valid Binary16 left -> floating_raw_valid Binary16 right ->
  floating_raw_valid Binary32 carry ->
  floating_compute_format Binary16 Binary32 NearestEven left=Some extended_left ->
  floating_compute_format Binary16 Binary32 NearestEven right=Some extended_right ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply extended_left extended_right=Some product ->
  floating_compute_fma Binary32 NearestEven extended_left extended_right carry=
    floating_compute_binary Binary32 NearestEven ComputeAdd product carry.
Proof.
  intros left right extended_left extended_right carry product
    LeftValid RightValid CarryValid ExtendLeft ExtendRight Multiply.
  destruct (compute_half_extension_decoded _ _ LeftValid ExtendLeft) as [ExtendedLeftValid LeftDecoded].
  destruct (compute_half_extension_decoded _ _ RightValid ExtendRight) as [ExtendedRightValid RightDecoded].
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Multiply.
  pose proof (floating_binary_valid _ _ _ _ _ _ Multiply) as ProductValid.
  apply floating_binary_decoded in Multiply.
  rewrite floating_compute_fma_reference,
    (floating_compute_binary_reference Binary32 NearestEven FloatingAdd).
  apply floating_raw_validb_spec in ExtendedLeftValid,ExtendedRightValid,CarryValid,ProductValid.
  unfold floating_fma,floating_binary.
  rewrite ExtendedLeftValid,ExtendedRightValid,CarryValid,ProductValid; cbn.
  rewrite Multiply,LeftDecoded,RightDecoded,reference_half_product_fma; reflexivity.
Qed.

Lemma compute_add_value_commutative : forall format mode left right,
  floating_compute_add format mode left right=floating_compute_add format mode right left.
Proof.
  intros format mode [ls|ls| |ls lm le] [rs|rs| |rs rm re];
    cbn [floating_compute_add]; try reflexivity.
  all: try (destruct ls,rs; reflexivity).
  rewrite Z.min_comm.
  unfold BinarySingleNaN.Fplus_naive.
  rewrite Z.add_comm; reflexivity.
Qed.

Theorem compute_add_commutative : forall format rounding left right,
  floating_compute_binary format rounding ComputeAdd left right=
    floating_compute_binary format rounding ComputeAdd right left.
Proof.
  intros; unfold floating_compute_binary.
  rewrite Bool.andb_comm.
  destruct (floating_raw_validb format right && floating_raw_validb format left); try reflexivity.
  rewrite compute_add_value_commutative; reflexivity.
Qed.

Theorem compute_half_product_fma_carry_first : forall left right extended_left extended_right carry product,
  floating_raw_valid Binary16 left -> floating_raw_valid Binary16 right ->
  floating_raw_valid Binary32 carry ->
  floating_compute_format Binary16 Binary32 NearestEven left=Some extended_left ->
  floating_compute_format Binary16 Binary32 NearestEven right=Some extended_right ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply extended_left extended_right=Some product ->
  floating_compute_fma Binary32 NearestEven extended_left extended_right carry=
    floating_compute_binary Binary32 NearestEven ComputeAdd carry product.
Proof.
  intros left right extended_left extended_right carry product Left Right Carry ExtendLeft ExtendRight Multiply.
  rewrite compute_add_commutative.
  apply (compute_half_product_fma left right extended_left extended_right carry product); assumption.
Qed.

Theorem eval_half_product_fma_bits : forall iw left right extended_left extended_right carry product,
  floating_raw_valid Binary16 left -> floating_raw_valid Binary16 right ->
  floating_raw_valid Binary32 carry ->
  floating_compute_format Binary16 Binary32 NearestEven left=Some extended_left ->
  floating_compute_format Binary16 Binary32 NearestEven right=Some extended_right ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply extended_left extended_right=Some product ->
  eval_floating iw (FloatFMA Binary32 NearestEven)
    [FloatingBinding (FloatBits Binary32 extended_left);FloatingBinding (FloatBits Binary32 extended_right);
      FloatingBinding (FloatBits Binary32 carry)]=
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd)
    [FloatingBinding (FloatBits Binary32 product);FloatingBinding (FloatBits Binary32 carry)].
Proof.
  intros iw left right extended_left extended_right carry product LeftValid RightValid CarryValid
    ExtendLeft ExtendRight Multiply.
  pose proof (compute_half_product_fma _ _ _ _ _ _ LeftValid RightValid CarryValid
    ExtendLeft ExtendRight Multiply) as Fused.
  destruct (compute_half_extension_decoded _ _ LeftValid ExtendLeft) as [ExtendedLeftValid _].
  destruct (compute_half_extension_decoded _ _ RightValid ExtendRight) as [ExtendedRightValid _].
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Multiply) as ProductValid.
  apply floating_raw_validb_spec in ExtendedLeftValid,ExtendedRightValid,CarryValid,ProductValid.
  unfold eval_floating.
  cbn [floating_operation_check floating_operation_operands runtime_arguments_check runtime_binding_check
    floating_value_format floating_value_validb floating_format_eqb repeat].
  rewrite ExtendedLeftValid,ExtendedRightValid,CarryValid,ProductValid.
  cbn [eval_floating_payload]; rewrite Fused; reflexivity.
Qed.

Theorem eval_half_product_fma_carry_first_bits : forall iw left right extended_left extended_right carry product,
  floating_raw_valid Binary16 left -> floating_raw_valid Binary16 right ->
  floating_raw_valid Binary32 carry ->
  floating_compute_format Binary16 Binary32 NearestEven left=Some extended_left ->
  floating_compute_format Binary16 Binary32 NearestEven right=Some extended_right ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply extended_left extended_right=Some product ->
  eval_floating iw (FloatFMA Binary32 NearestEven)
    [FloatingBinding (FloatBits Binary32 extended_left);FloatingBinding (FloatBits Binary32 extended_right);
      FloatingBinding (FloatBits Binary32 carry)]=
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd)
    [FloatingBinding (FloatBits Binary32 carry);FloatingBinding (FloatBits Binary32 product)].
Proof.
  intros iw left right extended_left extended_right carry product LeftValid RightValid CarryValid
    ExtendLeft ExtendRight Multiply.
  pose proof (compute_half_product_fma_carry_first _ _ _ _ _ _ LeftValid RightValid CarryValid
    ExtendLeft ExtendRight Multiply) as Fused.
  destruct (compute_half_extension_decoded _ _ LeftValid ExtendLeft) as [ExtendedLeftValid _].
  destruct (compute_half_extension_decoded _ _ RightValid ExtendRight) as [ExtendedRightValid _].
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Multiply) as ProductValid.
  apply floating_raw_validb_spec in ExtendedLeftValid,ExtendedRightValid,CarryValid,ProductValid.
  unfold eval_floating.
  cbn [floating_operation_check floating_operation_operands runtime_arguments_check runtime_binding_check
    floating_value_format floating_value_validb floating_format_eqb repeat].
  rewrite ExtendedLeftValid,ExtendedRightValid,CarryValid,ProductValid.
  cbn [eval_floating_payload]; rewrite Fused; reflexivity.
Qed.

Lemma eval_add_payload_commutative : forall iw format rounding left right,
  eval_floating_payload iw (FloatBinary format rounding ComputeAdd) [left;right]=
    eval_floating_payload iw (FloatBinary format rounding ComputeAdd) [right;left].
Proof.
  intros iw format rounding [integer|descriptor|[lf lr|lf]|lf descriptor]
    [integer'|descriptor'|[rf rr|rf]|rf descriptor']; cbn [eval_floating_payload]; try reflexivity.
  rewrite compute_add_commutative; reflexivity.
Qed.

Theorem eval_add_commutative : forall iw format rounding left right,
  eval_floating iw (FloatBinary format rounding ComputeAdd) [left;right]=
    eval_floating iw (FloatBinary format rounding ComputeAdd) [right;left].
Proof.
  intros; unfold eval_floating.
  cbn [floating_operation_check floating_operation_operands runtime_arguments_check].
  rewrite !Bool.andb_true_r,!Bool.andb_true_l.
  rewrite (Bool.andb_comm (runtime_binding_check iw (FloatingType format) left)
    (runtime_binding_check iw (FloatingType format) right)),eval_add_payload_commutative; reflexivity.
Qed.

Theorem eval_half_product_fma_any_carry_bits : forall iw left right extended_left extended_right product carry,
  floating_raw_valid Binary16 left -> floating_raw_valid Binary16 right ->
  floating_compute_format Binary16 Binary32 NearestEven left=Some extended_left ->
  floating_compute_format Binary16 Binary32 NearestEven right=Some extended_right ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply extended_left extended_right=Some product ->
  eval_floating iw (FloatFMA Binary32 NearestEven)
    [FloatingBinding (FloatBits Binary32 extended_left);FloatingBinding (FloatBits Binary32 extended_right);carry]=
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd)
    [FloatingBinding (FloatBits Binary32 product);carry].
Proof.
  intros iw left right extended_left extended_right product carry LeftValid RightValid ExtendLeft ExtendRight Multiply.
  destruct (compute_half_extension_decoded _ _ LeftValid ExtendLeft) as [ExtendedLeftValid _].
  destruct (compute_half_extension_decoded _ _ RightValid ExtendRight) as [ExtendedRightValid _].
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Multiply) as ProductValid.
  pose proof (proj2 (floating_raw_validb_spec _ _) ExtendedLeftValid) as XL.
  pose proof (proj2 (floating_raw_validb_spec _ _) ExtendedRightValid) as XR.
  pose proof (proj2 (floating_raw_validb_spec _ _) ProductValid) as P.
  destruct carry as [integer|descriptor|[format raw|format]|format descriptor].
  all: try solve [unfold eval_floating;
    cbn [floating_operation_check floating_operation_operands runtime_arguments_check runtime_binding_check
      floating_value_format floating_value_validb floating_format_eqb repeat]; rewrite XL,XR,P; reflexivity].
  - destruct format; try solve [unfold eval_floating;
      cbn [floating_operation_check floating_operation_operands runtime_arguments_check runtime_binding_check
        floating_value_format floating_value_validb floating_format_eqb repeat];
      rewrite XL,XR,P; reflexivity].
    destruct (floating_raw_validb Binary32 raw) eqn:V.
    + apply (eval_half_product_fma_bits iw left right extended_left extended_right raw product);
        try assumption; apply floating_raw_validb_spec; exact V.
    + unfold eval_floating.
      cbn [floating_operation_check floating_operation_operands runtime_arguments_check runtime_binding_check
        floating_value_format floating_value_validb floating_format_eqb repeat].
      rewrite XL,XR,P,V; reflexivity.
Qed.

Lemma eval_half_extension_input : forall iw input result,
  eval_floating iw FloatExtend [input]=Returned result ->
  (exists raw bits, input=FloatingBinding (FloatBits Binary16 raw) /\
    floating_raw_valid Binary16 raw /\ result=FloatingBinding (FloatBits Binary32 bits) /\
    floating_compute_format Binary16 Binary32 NearestEven raw=Some bits) \/
  (input=FloatingBinding (FloatPoison Binary16) /\ result=FloatingBinding (FloatPoison Binary32)).
Proof.
  intros iw input result E.
  destruct (eval_floating_requires_checked_inputs _ _ _ _ E) as [_ Checked].
  apply (proj2 (runtime_arguments_check_spec _ _ _)) in Checked.
  cbn [floating_operation_operands runtime_arguments_check] in Checked.
  rewrite Bool.andb_true_r in Checked.
  destruct input as [integer|descriptor|[format raw|format]|format descriptor];
    cbn [runtime_binding_check floating_value_format floating_value_validb floating_format_eqb] in Checked;
    try discriminate.
  - destruct format; cbn in Checked; try discriminate.
    left; destruct (eval_float_extend_bits _ _ _ E) as [bits [Result Compute]].
    exists raw,bits; split; [reflexivity|].
    split; [apply floating_raw_validb_spec; exact Checked|].
    split; assumption.
  - destruct format; cbn in Checked; try discriminate.
    apply eval_floating_payload_returned in E; inversion E; subst; right; auto.
Qed.

Lemma eval_fma_poison_left : forall iw other carry,
  runtime_binding_check iw (FloatingType Binary32) other=true ->
  eval_floating iw (FloatFMA Binary32 NearestEven)
    [FloatingBinding (FloatPoison Binary32);other;carry]=
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd)
    [FloatingBinding (FloatPoison Binary32);carry].
Proof.
  intros iw other carry Checked; unfold eval_floating.
  cbn [runtime_binding_check floating_value_format floating_value_validb floating_format_eqb] in Checked.
  cbn [floating_operation_check floating_operation_operands runtime_arguments_check runtime_binding_check
    floating_value_format floating_value_validb floating_format_eqb repeat].
  rewrite Checked; reflexivity.
Qed.

Lemma eval_fma_poison_right_payload : forall iw other carry,
  eval_floating_payload iw (FloatFMA Binary32 NearestEven)
    [other;FloatingBinding (FloatPoison Binary32);carry]=
  Returned (FloatingBinding (FloatPoison Binary32)).
Proof.
  intros iw [integer|descriptor|[format raw|format]|format descriptor] carry; reflexivity.
Qed.

Lemma eval_fma_poison_right : forall iw other carry,
  runtime_binding_check iw (FloatingType Binary32) other=true ->
  eval_floating iw (FloatFMA Binary32 NearestEven)
    [other;FloatingBinding (FloatPoison Binary32);carry]=
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd)
    [FloatingBinding (FloatPoison Binary32);carry].
Proof.
  intros iw other carry Checked; unfold eval_floating.
  cbn [runtime_binding_check floating_value_format floating_value_validb floating_format_eqb] in Checked.
  cbn [floating_operation_check floating_operation_operands runtime_arguments_check runtime_binding_check
    floating_value_format floating_value_validb floating_format_eqb repeat].
  rewrite Checked,eval_fma_poison_right_payload; reflexivity.
Qed.

Theorem eval_half_product_fma_runtime : forall iw left right extended_left extended_right product carry multiply_args add_args,
  eval_floating iw FloatExtend [left]=Returned extended_left ->
  eval_floating iw FloatExtend [right]=Returned extended_right ->
  binding_pair multiply_args extended_left extended_right ->
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) multiply_args=Returned product ->
  binding_pair add_args carry product ->
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd) add_args=
    eval_floating iw (FloatFMA Binary32 NearestEven) (multiply_args++[carry]).
Proof.
  intros iw left right extended_left extended_right product carry multiply_args add_args
    ExtendLeft ExtendRight Pair Multiply AddPair.
  pose proof (eval_floating_return_typed _ _ _ _ ExtendLeft) as LeftTyped.
  pose proof (eval_floating_return_typed _ _ _ _ ExtendRight) as RightTyped.
  destruct (eval_half_extension_input _ _ _ ExtendLeft) as [[lraw [lbits [Left [LValid [ExtendedLeft LCompute]]]]]|[Left ExtendedLeft]];
    destruct (eval_half_extension_input _ _ _ ExtendRight) as [[rraw [rbits [Right [RValid [ExtendedRight RCompute]]]]]|[Right ExtendedRight]];
    subst left right extended_left extended_right.
  - destruct Pair as [-> | ->]; cbn [app].
    + destruct (eval_float_binary_bits _ _ _ _ _ _ _ Multiply) as [bits [-> Compute]].
      destruct AddPair as [-> | ->]; [rewrite eval_add_commutative|]; symmetry;
        apply (eval_half_product_fma_any_carry_bits iw lraw rraw lbits rbits bits carry); assumption.
    + destruct (eval_float_binary_bits _ _ _ _ _ _ _ Multiply) as [bits [-> Compute]].
      destruct AddPair as [-> | ->]; [rewrite eval_add_commutative|]; symmetry;
        apply (eval_half_product_fma_any_carry_bits iw rraw lraw rbits lbits bits carry); assumption.
  - destruct Pair as [-> | ->]; cbn [app];
      apply eval_floating_payload_returned in Multiply;
      cbn [eval_floating_payload floating_operation_poison floating_operation_result] in Multiply;
      inversion Multiply; subst product;
      destruct AddPair as [-> | ->]; symmetry.
    + rewrite eval_add_commutative; apply eval_fma_poison_right; exact LeftTyped.
    + apply eval_fma_poison_right; exact LeftTyped.
    + rewrite eval_add_commutative; apply eval_fma_poison_left; exact LeftTyped.
    + apply eval_fma_poison_left; exact LeftTyped.
  - destruct Pair as [-> | ->]; cbn [app];
      apply eval_floating_payload_returned in Multiply;
      cbn [eval_floating_payload floating_operation_poison floating_operation_result] in Multiply;
      inversion Multiply; subst product;
      destruct AddPair as [-> | ->]; symmetry.
    + rewrite eval_add_commutative; apply eval_fma_poison_left; exact RightTyped.
    + apply eval_fma_poison_left; exact RightTyped.
    + rewrite eval_add_commutative; apply eval_fma_poison_right; exact RightTyped.
    + apply eval_fma_poison_right; exact RightTyped.
  - destruct Pair as [-> | ->]; cbn [app];
      apply eval_floating_payload_returned in Multiply;
      cbn [eval_floating_payload floating_operation_poison floating_operation_result] in Multiply;
      inversion Multiply; subst product;
      destruct AddPair as [-> | ->]; symmetry.
    + rewrite eval_add_commutative; apply eval_fma_poison_left; exact RightTyped.
    + apply eval_fma_poison_left; exact RightTyped.
    + rewrite eval_add_commutative; apply eval_fma_poison_left; exact RightTyped.
    + apply eval_fma_poison_left; exact RightTyped.
Qed.
