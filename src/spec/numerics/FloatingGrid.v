(** * Integer grids preserved by scalar rounding and FP32 accumulation.
    Product units have scale 2^-48. Overflow headroom applies to the actual
    scalar computation; the grid property itself applies to every real input
    on the grid. *)
From Stdlib Require Import ZArith.ZArith Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import FloatingCompute AccumulationBudget FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge FloatingUnits FloatingRounding.
Open Scope Z_scope.

Theorem integer_round_lattice : forall exponent_function rounding scale integer,
  Valid_rnd rounding ->
  exists next, round radix2 exponent_function rounding (IZR integer*bpow radix2 scale) =
    (IZR next*bpow radix2 scale)%R.
Proof.
  intros exponent_function rounding scale integer Valid.
  destruct (Z_le_gt_dec (cexp radix2 exponent_function (IZR integer*bpow radix2 scale)) scale) as [Fine|Coarse].
  - exists integer; apply round_generic; [exact Valid|].
    change (generic_format radix2 exponent_function (F2R (Float radix2 integer scale))).
    apply generic_format_F2R; intros _; exact Fine.
  - exists (rounding (scaled_mantissa radix2 exponent_function
      (IZR integer*bpow radix2 scale))*
      2^(cexp radix2 exponent_function (IZR integer*bpow radix2 scale)-scale)).
    unfold round, F2R; cbn.
    symmetry; apply integer_lattice_rescale; lia.
Qed.

Theorem reference_nearest_grid : forall f scale integer,
  exists next, reference_round f NearestEven (IZR integer*bpow radix2 scale) =
    (IZR next*bpow radix2 scale)%R.
Proof.
  intros; unfold reference_round; apply integer_round_lattice.
  typeclasses eauto.
Qed.

Theorem product_units_complete : forall raw integer,
  floating_raw_valid Binary32 raw ->
  reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
  reference_real Binary32 (reference_from_bits Binary32 raw)=
    (IZR integer*bpow radix2 (-48))%R ->
  floating_product_units Binary32 raw=Some integer.
Proof.
  intros raw integer Valid Finite Real.
  destruct (finite_units_complete Binary32 raw Valid Finite) as [units Units].
  destruct (finite_units_reference _ _ _ Units) as [_ Value].
  change (reference_real Binary32 (reference_from_bits Binary32 raw)=
    IZR units*bpow radix2 (-149))%R in Value.
  assert (Integer : units=integer*2^101).
  { apply eq_IZR; apply (Rmult_eq_reg_r (bpow radix2 (-149))).
    - rewrite <- Value, Real.
      change (IZR integer*bpow radix2 (-48)=IZR (integer*2^((-48)-(-149)))*bpow radix2 (-149))%R.
      symmetry; apply integer_lattice_rescale; lia.
    - apply Rgt_not_eq; apply bpow_gt_0. }
  unfold floating_product_units; rewrite Units, Integer.
  rewrite Z.mod_mul by discriminate; cbn.
  rewrite Z.div_mul by discriminate; reflexivity.
Qed.

Theorem compute_add_product_grid : forall x y result a b,
  floating_product_units Binary32 x=Some a ->
  floating_product_units Binary32 y=Some b ->
  reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 x)+
      reference_real Binary32 (reference_from_bits Binary32 y))%R=true ->
  floating_compute_binary Binary32 NearestEven ComputeAdd x y=Some result ->
  exists next, floating_product_units Binary32 result=Some next /\
    16777216*Z.abs(next-(a+b))<=Z.abs(a+b).
Proof.
  intros x y result a b Ax By Head Compute.
  destruct (product_units_reference _ _ _ Ax) as [_ [Fx Rx]].
  destruct (product_units_reference _ _ _ By) as [_ [Fy Ry]].
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingAdd) in Compute.
  pose proof (floating_binary_valid _ _ _ _ _ _ Compute) as Valid.
  pose proof (floating_binary_decoded _ _ _ _ _ _ Compute) as Decoded.
  destruct (reference_add_finite Binary32 NearestEven _ _ Fx Fy Head) as [Round Finite].
  rewrite <- Decoded in Round, Finite.
  rewrite Rx,Ry in Round.
  assert (Sum : (IZR a*bpow radix2 (-48)+IZR b*bpow radix2 (-48)=
      IZR (a+b)*bpow radix2 (-48))%R) by (rewrite plus_IZR; ring).
  rewrite Sum in Round.
  destruct (reference_nearest_grid Binary32 (-48) (a+b)) as [next Grid].
  rewrite Grid in Round.
  pose proof (product_units_complete result next Valid Finite Round) as Next.
  exists next; split; [exact Next|].
  eapply compute_add_product_error; [exact Ax|exact By|exact Next|exact Head|].
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingAdd); exact Compute.
Qed.

Theorem float_add_accumulation_step : forall norm count ideal x y result carry term,
  rounded_accumulation 16777216 0 norm count ideal carry ->
  Z.abs(ideal+term)<=norm ->
  floating_product_units Binary32 x=Some carry ->
  floating_product_units Binary32 y=Some term ->
  reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 x)+
      reference_real Binary32 (reference_from_bits Binary32 y))%R=true ->
  floating_compute_binary Binary32 NearestEven ComputeAdd x y=Some result ->
  exists next, floating_product_units Binary32 result=Some next /\
    rounded_accumulation 16777216 0 norm (S count) (ideal+term) next.
Proof.
  intros norm count ideal x y result carry term Trace Norm Carry Term Head Compute.
  destruct (compute_add_product_grid _ _ _ _ _ Carry Term Head Compute) as [next [Next Error]].
  exists next; split; [exact Next|].
  apply RoundedAccumulationStep with (actual:=carry) (term:=term);
    [exact Trace|exact Norm|lia].
Qed.
