(** * Executable finite headroom guards for scalar dot arithmetic.
    Integer bounds use product units (2^-48). The conservative maximum-finite
    limits establish headroom before the scalar operation is executed. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingUnits FloatingRounding.
Open Scope Z_scope.

Definition product_grid_maximum f : Z :=
  (2^reference_precision f-1)*2^(reference_emax f-reference_precision f+48).
Definition product_grid_guardb f integer := Z.abs integer <=? product_grid_maximum f.

Lemma product_grid_maximum_positive : forall f,0<product_grid_maximum f.
Proof. destruct f;vm_compute;reflexivity. Qed.

Lemma product_grid_maximum_scale : forall f,
  (IZR (product_grid_maximum f)*bpow radix2 (-48)=
    IZR (2^reference_precision f-1)*bpow radix2 (reference_emax f-reference_precision f))%R.
Proof.
  intros f;unfold product_grid_maximum.
  replace (reference_emax f-reference_precision f+48) with
    ((reference_emax f-reference_precision f)-(-48)) by ring.
  apply integer_lattice_rescale;destruct f;cbn;lia.
Qed.

Lemma product_grid_maximum_format : forall f,
  generic_format radix2 (SpecFloat.fexp (reference_precision f) (reference_emax f))
    (IZR (product_grid_maximum f)*bpow radix2 (-48))%R.
Proof.
  intros f;rewrite product_grid_maximum_scale.
  apply generic_format_FLT.
  econstructor 1 with (f:=Float radix2 (2^reference_precision f-1)
    (reference_emax f-reference_precision f));cbn.
  - reflexivity.
  - destruct f;vm_compute;reflexivity.
  - destruct f;cbn;lia.
Qed.

Lemma product_grid_maximum_below_overflow : forall f,
  (IZR (product_grid_maximum f)*bpow radix2 (-48)<bpow radix2 (reference_emax f))%R.
Proof.
  intros f;rewrite product_grid_maximum_scale.
  replace (reference_emax f) with
    (reference_precision f+(reference_emax f-reference_precision f)) by ring.
  rewrite bpow_plus.
  rewrite <-(IZR_Zpower radix2 (reference_precision f)) by
    (pose proof (reference_precision_positive f);lia).
  rewrite minus_IZR.
  replace (reference_precision f+(reference_emax f-reference_precision f)-reference_precision f)
    with (reference_emax f-reference_precision f) by ring.
  change ((IZR (2^reference_precision f)-1)*bpow radix2 (reference_emax f-reference_precision f)<
    IZR (2^reference_precision f)*bpow radix2 (reference_emax f-reference_precision f))%R.
  pose proof (bpow_gt_0 radix2 (reference_emax f-reference_precision f));nra.
Qed.

Theorem product_grid_guard_headroom : forall f integer,
  product_grid_guardb f integer=true ->
  reference_below_overflow f NearestEven (IZR integer*bpow radix2 (-48))%R=true.
Proof.
  intros f integer Guard;unfold product_grid_guardb in Guard;apply Z.leb_le in Guard.
  assert (Magnitude:(Rabs (IZR integer*bpow radix2 (-48))<=
    IZR (product_grid_maximum f)*bpow radix2 (-48))%R).
  { rewrite Rabs_mult,(Rabs_right (bpow radix2 (-48))) by
      (left;apply bpow_gt_0).
    rewrite <-abs_IZR;apply Rmult_le_compat_r;[left;apply bpow_gt_0|apply IZR_le;exact Guard]. }
  pose proof (product_grid_maximum_format f) as Format.
  assert (ValidExponent:Valid_exp (SpecFloat.fexp (reference_precision f) (reference_emax f))).
  { change (Valid_exp (FLT_exp (floating_unit_exponent f) (reference_precision f))).
    apply FLT_exp_valid;apply reference_precision_positive. }
  pose proof (generic_format_opp radix2
    (SpecFloat.fexp (reference_precision f) (reference_emax f))
    (IZR (product_grid_maximum f)*bpow radix2 (-48)) Format) as NegativeFormat.
  assert (Bounds:(-(IZR (product_grid_maximum f)*bpow radix2 (-48))<=
    reference_round f NearestEven (IZR integer*bpow radix2 (-48))<=
    IZR (product_grid_maximum f)*bpow radix2 (-48))%R).
  { unfold reference_round.
    split.
    - eapply round_ge_generic;try exact ValidExponent;try exact NegativeFormat;
        try apply BinarySingleNaN.valid_rnd_round_mode.
      unfold Rabs in Magnitude;destruct (Rcase_abs (IZR integer*bpow radix2 (-48)));lra.
    - eapply round_le_generic;try exact ValidExponent;try exact Format;
        try apply BinarySingleNaN.valid_rnd_round_mode.
      unfold Rabs in Magnitude;destruct (Rcase_abs (IZR integer*bpow radix2 (-48)));lra. }
  unfold reference_below_overflow;apply Rlt_bool_true.
  apply Rle_lt_trans with (IZR (product_grid_maximum f)*bpow radix2 (-48))%R.
  - apply Rabs_le;exact Bounds.
  - apply product_grid_maximum_below_overflow.
Qed.

Theorem add_product_guard_headroom : forall x y a b,
  floating_product_units Binary32 x=Some a ->
  floating_product_units Binary32 y=Some b ->
  product_grid_guardb Binary32 (a+b)=true ->
  reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 x)+
      reference_real Binary32 (reference_from_bits Binary32 y))%R=true.
Proof.
  intros x y a b X Y Guard.
  destruct (product_units_reference _ _ _ X) as [_ [_ Rx]].
  destruct (product_units_reference _ _ _ Y) as [_ [_ Ry]].
  rewrite Rx,Ry.
  replace (IZR a*bpow radix2 (-48)+IZR b*bpow radix2 (-48))%R with
    (IZR (a+b)*bpow radix2 (-48))%R by (rewrite plus_IZR;ring).
  apply product_grid_guard_headroom;exact Guard.
Qed.

Theorem half_output_guard_headroom : forall source raw input,
  floating_product_units source raw=Some input ->
  product_grid_guardb Binary16 input=true ->
  reference_below_overflow Binary16 NearestEven
    (reference_real source (reference_from_bits source raw))=true.
Proof.
  intros source raw input Input Guard.
  destruct (product_units_reference _ _ _ Input) as [_ [_ Real]].
  rewrite Real;apply product_grid_guard_headroom;exact Guard.
Qed.

Theorem half_fma_guard_headroom : forall x y z a b c,
  floating_finite_units Binary16 x=Some a ->
  floating_finite_units Binary16 y=Some b ->
  floating_finite_units Binary16 z=Some c ->
  product_grid_guardb Binary16 (a*b+16777216*c)=true ->
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary16 (reference_from_bits Binary16 x)*
      reference_real Binary16 (reference_from_bits Binary16 y)+
      reference_real Binary16 (reference_from_bits Binary16 z))%R=true.
Proof.
  intros x y z a b c X Y Z Guard.
  destruct (finite_units_reference _ _ _ X) as [_ Rx].
  destruct (finite_units_reference _ _ _ Y) as [_ Ry].
  destruct (finite_units_reference _ _ _ Z) as [_ Rz].
  rewrite Rx,Ry,Rz.
  change (floating_unit_exponent Binary16) with (-24).
  rewrite <-(half_units_product_scale c).
  replace ((IZR a*bpow radix2 (-24))*(IZR b*bpow radix2 (-24))+
    IZR (16777216*c)*bpow radix2 (-48))%R with
    (IZR (a*b+16777216*c)*bpow radix2 (-48))%R.
  - apply product_grid_guard_headroom;exact Guard.
  - rewrite plus_IZR,mult_IZR.
    replace (-48) with ((-24)+(-24)) by ring;rewrite bpow_plus;ring.
Qed.

Lemma accumulation_budget_count_monotone : forall denominator noise norm first second,
  0<denominator ->0<=noise ->0<=norm ->(first<=second)%nat ->
  accumulation_error_budget first denominator noise norm<=
    accumulation_error_budget second denominator noise norm.
Proof.
  intros denominator noise norm first second Denominator Noise Norm Count.
  induction Count;[lia|].
  cbn [accumulation_error_budget].
  pose proof (accumulation_error_nonnegative m denominator noise norm Denominator Noise Norm).
  pose proof (budget_ceil_nonnegative
    (norm+accumulation_error_budget m denominator noise norm) denominator ltac:(lia) Denominator);lia.
Qed.

Lemma dot_accumulation_budget_count_monotone : forall profile norm first second,
  0<=norm ->(first<=second)%nat ->
  dot_accumulation_budget profile first norm<=dot_accumulation_budget profile second norm.
Proof.
  intros profile norm first second Norm Count;unfold dot_accumulation_budget.
  apply accumulation_budget_count_monotone;try assumption;destruct profile;cbn;lia.
Qed.

Definition dot_trace_guardb format profile total norm :=
  (0<=?norm) && (norm+dot_accumulation_budget profile total norm<=?product_grid_maximum format).

Theorem dot_trace_guard_step : forall format profile total norm count ideal actual term,
  dot_trace_guardb format profile total norm=true ->(count<=total)%nat ->
  Z.abs(ideal+term)<=norm ->
  Z.abs(actual-ideal)<=dot_accumulation_budget profile count norm ->
  product_grid_guardb format (actual+term)=true.
Proof.
  intros format profile total norm count ideal actual term Guard Count Ideal Error.
  unfold dot_trace_guardb in Guard;apply Bool.andb_true_iff in Guard as [Norm Limit].
  apply Z.leb_le in Norm;apply Z.leb_le in Limit.
  pose proof (dot_accumulation_budget_count_monotone profile norm count total Norm Count).
  unfold product_grid_guardb;apply Z.leb_le.
  replace (actual+term) with ((actual-ideal)+(ideal+term)) by ring.
  pose proof (Z.abs_triangle (actual-ideal) (ideal+term));lia.
Qed.

Theorem dot_trace_guard_output : forall format profile total norm count ideal actual,
  dot_trace_guardb format profile total norm=true ->(count<=total)%nat ->
  Z.abs ideal<=norm ->Z.abs(actual-ideal)<=dot_accumulation_budget profile count norm ->
  product_grid_guardb format actual=true.
Proof.
  intros format profile total norm count ideal actual Guard Count Ideal Error.
  replace actual with (actual+0) by ring.
  apply (dot_trace_guard_step format profile total norm count ideal actual 0);
    rewrite ?Z.add_0_r;assumption.
Qed.

Theorem dot_trace_guard_accumulation_output : forall format profile total norm count ideal raw source actual,
  dot_trace_guardb format profile total norm=true ->(count<=total)%nat ->Z.abs ideal<=norm ->
  rounded_accumulation (dot_rounding_denominator profile) (dot_rounding_noise profile)
    norm count ideal actual ->
  floating_product_units source raw=Some actual ->
  reference_below_overflow format NearestEven
    (reference_real source (reference_from_bits source raw))=true.
Proof.
  intros format profile total norm count ideal raw source actual Guard Count Ideal Trace Input.
  assert (Norm:0<=norm).
  { unfold dot_trace_guardb in Guard;apply Bool.andb_true_iff in Guard as [Norm _];apply Z.leb_le;exact Norm. }
  assert (Error:Z.abs(actual-ideal)<=dot_accumulation_budget profile count norm).
  { unfold dot_accumulation_budget;eapply rounded_accumulation_error;try exact Norm;try exact Trace;
      destruct profile;cbn;lia. }
  destruct (product_units_reference _ _ _ Input) as [_ [_ Real]].
  rewrite Real;apply product_grid_guard_headroom.
  eapply dot_trace_guard_output;eassumption.
Qed.
