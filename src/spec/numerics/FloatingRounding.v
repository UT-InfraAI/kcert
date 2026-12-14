(** * Shared nearest-even error laws for the existing scalar engine.
    Gradual underflow is explicit. Finite arithmetic additionally requires
    overflow headroom; exceptional inputs remain in the exact source domain. *)
From Stdlib Require Import ZArith.ZArith Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.Prop Require Import Relative.
From Kcert.Spec.ir Require Import FloatingCompute AccumulationBudget FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge FloatingUnits.
Open Scope Z_scope.

Lemma nearest_precision_factor : forall precision,
  (/2 * bpow radix2 (-precision + 1) = bpow radix2 (-precision))%R.
Proof.
  intros; rewrite bpow_plus; change (bpow radix2 1) with 2%R; field.
Qed.

Lemma nearest_underflow_factor : forall exponent,
  (/2 * bpow radix2 exponent = bpow radix2 (exponent-1))%R.
Proof.
  intros; replace (exponent-1) with (exponent + (-1)) by ring.
  rewrite bpow_plus; change (bpow radix2 (-1)) with (/2)%R; ring.
Qed.

Theorem reference_nearest_error : forall f value,
  (Rabs (reference_round f NearestEven value - value) <=
    bpow radix2 (-reference_precision f) * Rabs value +
    bpow radix2 (floating_unit_exponent f-1))%R.
Proof.
  intros f value.
  destruct (error_N_FLT radix2 (floating_unit_exponent f) (reference_precision f)
    (reference_precision_positive f) (fun x => negb (Z.even x)) value)
    as [relative [absolute [Hr [Ha [_ He]]]]].
  change (reference_round f NearestEven value = value*(1+relative)+absolute)%R in He.
  rewrite nearest_precision_factor in Hr; rewrite nearest_underflow_factor in Ha.
  rewrite He; replace (value*(1+relative)+absolute-value)%R with (relative*value+absolute)%R by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  rewrite Rabs_mult; pose proof (Rabs_pos value).
  pose proof (Rmult_le_compat_r (Rabs value) _ _ H Hr); nra.
Qed.

Theorem reference_nearest_lattice_error : forall f integer,
  (Rabs (reference_round f NearestEven
      (IZR integer*bpow radix2 (floating_unit_exponent f)) -
      IZR integer*bpow radix2 (floating_unit_exponent f)) <=
    bpow radix2 (-reference_precision f) *
      Rabs (IZR integer*bpow radix2 (floating_unit_exponent f)))%R.
Proof.
  intros f integer.
  pose proof (relative_error_N_FLT_F2R_emin radix2 (floating_unit_exponent f)
    (reference_precision f) (reference_precision_positive f) (fun x => negb (Z.even x)) integer) as H.
  rewrite nearest_precision_factor in H; exact H.
Qed.

Theorem compute_add_nearest_error : forall f x y result,
  floating_raw_valid f x -> floating_raw_valid f y ->
  reference_finite f (reference_from_bits f x)=true ->
  reference_finite f (reference_from_bits f y)=true ->
  reference_below_overflow f NearestEven
    (reference_real f (reference_from_bits f x)+reference_real f (reference_from_bits f y))%R=true ->
  floating_compute_binary f NearestEven ComputeAdd x y=Some result ->
  reference_finite f (reference_from_bits f result)=true /\
  (Rabs (reference_real f (reference_from_bits f result)-
    (reference_real f (reference_from_bits f x)+reference_real f (reference_from_bits f y))) <=
    bpow radix2 (-reference_precision f)*
      Rabs (reference_real f (reference_from_bits f x)+reference_real f (reference_from_bits f y)) +
    bpow radix2 (floating_unit_exponent f-1))%R.
Proof.
  intros f x y result Vx Vy Fx Fy Head E.
  rewrite (floating_compute_binary_reference f NearestEven FloatingAdd) in E.
  apply floating_binary_decoded in E; rewrite E.
  destruct (reference_add_finite f NearestEven _ _ Fx Fy Head) as [Value Finite].
  split; [exact Finite|rewrite Value; apply reference_nearest_error].
Qed.

Theorem compute_multiply_nearest_error : forall f x y result,
  floating_raw_valid f x -> floating_raw_valid f y ->
  reference_finite f (reference_from_bits f x)=true ->
  reference_finite f (reference_from_bits f y)=true ->
  reference_below_overflow f NearestEven
    (reference_real f (reference_from_bits f x)*reference_real f (reference_from_bits f y))%R=true ->
  floating_compute_binary f NearestEven ComputeMultiply x y=Some result ->
  reference_finite f (reference_from_bits f result)=true /\
  (Rabs (reference_real f (reference_from_bits f result)-
    (reference_real f (reference_from_bits f x)*reference_real f (reference_from_bits f y))) <=
    bpow radix2 (-reference_precision f)*
      Rabs (reference_real f (reference_from_bits f x)*reference_real f (reference_from_bits f y)) +
    bpow radix2 (floating_unit_exponent f-1))%R.
Proof.
  intros f x y result Vx Vy Fx Fy Head E.
  rewrite (floating_compute_binary_reference f NearestEven FloatingMultiply) in E.
  apply floating_binary_decoded in E; rewrite E.
  destruct (reference_multiply_finite f NearestEven _ _ Fx Fy Head) as [Value Finite].
  split; [exact Finite|rewrite Value; apply reference_nearest_error].
Qed.

Theorem compute_fma_nearest_error : forall f x y z result,
  reference_finite f (reference_from_bits f x)=true ->
  reference_finite f (reference_from_bits f y)=true ->
  reference_finite f (reference_from_bits f z)=true ->
  reference_below_overflow f NearestEven
    (reference_real f (reference_from_bits f x)*reference_real f (reference_from_bits f y)+
      reference_real f (reference_from_bits f z))%R=true ->
  floating_compute_fma f NearestEven x y z=Some result ->
  reference_finite f (reference_from_bits f result)=true /\
  (Rabs (reference_real f (reference_from_bits f result)-
    (reference_real f (reference_from_bits f x)*reference_real f (reference_from_bits f y)+
      reference_real f (reference_from_bits f z))) <=
    bpow radix2 (-reference_precision f)*
      Rabs (reference_real f (reference_from_bits f x)*reference_real f (reference_from_bits f y)+
        reference_real f (reference_from_bits f z)) +
    bpow radix2 (floating_unit_exponent f-1))%R.
Proof.
  intros f x y z result Fx Fy Fz Head E.
  rewrite floating_compute_fma_reference in E.
  apply floating_fma_decoded in E; rewrite E.
  destruct (reference_fma_finite f NearestEven _ _ _ Fx Fy Fz Head) as [Value Finite].
  split; [exact Finite|rewrite Value; apply reference_nearest_error].
Qed.

Definition nearest_integer_denominator f := 2^reference_precision f.

Lemma nearest_denominator_positive : forall f, 0<nearest_integer_denominator f.
Proof. destruct f; reflexivity. Qed.

Lemma nearest_denominator_real : forall f,
  IZR (nearest_integer_denominator f) = bpow radix2 (reference_precision f).
Proof.
  intros; unfold nearest_integer_denominator; apply (IZR_Zpower radix2).
  pose proof (reference_precision_positive f); lia.
Qed.

Lemma rounding_error_integer : forall f scale input result noise,
  (Rabs (IZR result*bpow radix2 scale - IZR input*bpow radix2 scale) <=
    bpow radix2 (-reference_precision f)*Rabs (IZR input*bpow radix2 scale)+
    IZR noise*bpow radix2 scale)%R ->
  nearest_integer_denominator f*Z.abs(result-input) <=
    Z.abs input+nearest_integer_denominator f*noise.
Proof.
  intros f scale input result noise H.
  replace (IZR result*bpow radix2 scale - IZR input*bpow radix2 scale)%R
    with (IZR(result-input)*bpow radix2 scale)%R in H by (rewrite minus_IZR; ring).
  rewrite !Rabs_mult, (Rabs_right (bpow radix2 scale)) in H by
    (left; apply bpow_gt_0).
  rewrite <- !abs_IZR, bpow_opp in H.
  apply le_IZR; rewrite plus_IZR, !mult_IZR, nearest_denominator_real.
  apply (Rmult_le_reg_r (bpow radix2 scale)); [apply bpow_gt_0|].
  replace ((bpow radix2 (reference_precision f)*IZR (Z.abs (result-input)))*
    bpow radix2 scale)%R with
    (bpow radix2 (reference_precision f)*(IZR (Z.abs (result-input))*bpow radix2 scale))%R by ring.
  replace ((IZR (Z.abs input)+bpow radix2 (reference_precision f)*IZR noise)*
    bpow radix2 scale)%R with
    (bpow radix2 (reference_precision f)*
      (/bpow radix2 (reference_precision f)*IZR (Z.abs input)*bpow radix2 scale+
       IZR noise*bpow radix2 scale))%R by
    (field; apply Rgt_not_eq; apply bpow_gt_0).
  apply Rmult_le_compat_l; [left; apply bpow_gt_0|nra].
Qed.

Theorem reference_nearest_scaled_lattice_error : forall f scale integer,
  floating_unit_exponent f <= scale ->
  (Rabs (reference_round f NearestEven (IZR integer*bpow radix2 scale)-
      IZR integer*bpow radix2 scale) <=
    bpow radix2 (-reference_precision f)*Rabs (IZR integer*bpow radix2 scale))%R.
Proof.
  intros f scale integer H.
  rewrite <- (integer_lattice_rescale integer (floating_unit_exponent f) scale H).
  apply reference_nearest_lattice_error.
Qed.

Theorem reference_nearest_integer_relative : forall f scale input result,
  floating_unit_exponent f<=scale ->
  reference_round f NearestEven (IZR input*bpow radix2 scale)=
    (IZR result*bpow radix2 scale)%R ->
  nearest_integer_denominator f*Z.abs(result-input)<=Z.abs input.
Proof.
  intros f scale input result L E.
  pose proof (reference_nearest_scaled_lattice_error f scale input L) as H.
  rewrite E in H.
  pose proof (rounding_error_integer f scale input result 0 ltac:(simpl; rewrite Rmult_0_l, Rplus_0_r; exact H)).
  lia.
Qed.

Theorem reference_nearest_integer_underflow : forall f scale input result noise,
  (bpow radix2 (floating_unit_exponent f-1)<=IZR noise*bpow radix2 scale)%R ->
  reference_round f NearestEven (IZR input*bpow radix2 scale)=
    (IZR result*bpow radix2 scale)%R ->
  nearest_integer_denominator f*Z.abs(result-input)<=
    Z.abs input+nearest_integer_denominator f*noise.
Proof.
  intros f scale input result noise Noise E.
  apply (rounding_error_integer f scale input result noise).
  pose proof (reference_nearest_error f (IZR input*bpow radix2 scale)) as H.
  rewrite E in H; lra.
Qed.

Theorem compute_add_units_error : forall f `{Hieee : floating_ieee f} x y result a b,
  floating_finite_units f x=Some a -> floating_finite_units f y=Some b ->
  reference_below_overflow f NearestEven
    (reference_real f (reference_from_bits f x)+reference_real f (reference_from_bits f y))%R=true ->
  floating_compute_binary f NearestEven ComputeAdd x y=Some result ->
  exists next, floating_finite_units f result=Some next /\
    nearest_integer_denominator f*Z.abs(next-(a+b))<=Z.abs(a+b).
Proof.
  intros f Hieee x y result a b Ax By Head E.
  destruct (finite_units_reference _ _ _ Ax) as [Fx Rx].
  destruct (finite_units_reference _ _ _ By) as [Fy Ry].
  rewrite (floating_compute_binary_reference f NearestEven FloatingAdd) in E.
  pose proof (floating_binary_valid _ _ _ _ _ _ E) as Valid.
  apply floating_binary_decoded in E.
  destruct (reference_add_finite f NearestEven _ _ Fx Fy Head) as [Round Finite].
  rewrite <- E in Round,Finite.
  destruct (finite_units_complete _ _ Valid Finite) as [next Next].
  exists next; split; [exact Next|].
  apply (reference_nearest_integer_relative f (floating_unit_exponent f)); [lia|].
  destruct (finite_units_reference _ _ _ Next) as [_ Rnext].
  rewrite Rx,Ry,Rnext in Round.
  rewrite plus_IZR; replace ((IZR a+IZR b)*bpow radix2 (floating_unit_exponent f))%R
    with (IZR a*bpow radix2 (floating_unit_exponent f)+IZR b*bpow radix2 (floating_unit_exponent f))%R by ring.
  symmetry; exact Round.
Qed.

Theorem compute_add_product_error : forall x y result a b next,
  floating_product_units Binary32 x=Some a -> floating_product_units Binary32 y=Some b ->
  floating_product_units Binary32 result=Some next ->
  reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 x)+
     reference_real Binary32 (reference_from_bits Binary32 y))%R=true ->
  floating_compute_binary Binary32 NearestEven ComputeAdd x y=Some result ->
  16777216*Z.abs(next-(a+b))<=Z.abs(a+b).
Proof.
  intros x y result a b next Ax By Next Head E.
  destruct (product_units_reference _ _ _ Ax) as [_ [Fx Rx]].
  destruct (product_units_reference _ _ _ By) as [_ [Fy Ry]].
  destruct (product_units_reference _ _ _ Next) as [_ [_ Rnext]].
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingAdd) in E.
  apply floating_binary_decoded in E.
  destruct (reference_add_finite Binary32 NearestEven _ _ Fx Fy Head) as [Round _].
  rewrite <- E,Rx,Ry,Rnext in Round.
  apply (reference_nearest_integer_relative Binary32 (-48)); [change (-149<=-48); lia|].
  rewrite plus_IZR; replace ((IZR a+IZR b)*bpow radix2 (-48))%R
    with (IZR a*bpow radix2 (-48)+IZR b*bpow radix2 (-48))%R by ring.
  symmetry; exact Round.
Qed.

Theorem compute_half_fma_product_error : forall x y z result a b c,
  floating_finite_units Binary16 x=Some a -> floating_finite_units Binary16 y=Some b ->
  floating_finite_units Binary16 z=Some c ->
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary16 (reference_from_bits Binary16 x)*
     reference_real Binary16 (reference_from_bits Binary16 y)+
     reference_real Binary16 (reference_from_bits Binary16 z))%R=true ->
  floating_compute_fma Binary16 NearestEven x y z=Some result ->
  exists next, floating_finite_units Binary16 result=Some next /\
    2048*Z.abs(16777216*next-(a*b+16777216*c)) <=
      Z.abs(a*b+16777216*c)+2048*8388608.
Proof.
  intros x y z result a b c Ax By Cz Head E.
  destruct (finite_units_reference _ _ _ Ax) as [Fx Rx].
  destruct (finite_units_reference _ _ _ By) as [Fy Ry].
  destruct (finite_units_reference _ _ _ Cz) as [Fz Rz].
  rewrite floating_compute_fma_reference in E.
  pose proof (floating_fma_valid _ _ _ _ _ _ E) as Valid.
  apply floating_fma_decoded in E.
  destruct (reference_fma_finite Binary16 NearestEven _ _ _ Fx Fy Fz Head) as [Round Finite].
  rewrite <- E in Round,Finite.
  destruct (finite_units_complete _ _ Valid Finite) as [next Next].
  exists next; split; [exact Next|].
  destruct (finite_units_reference _ _ _ Next) as [_ Rnext].
  rewrite Rx,Ry,Rz,Rnext in Round.
  change (floating_unit_exponent Binary16) with (-24) in Round.
  rewrite <- (half_units_product_scale c), <- (half_units_product_scale next) in Round.
  assert (Product : (IZR a*bpow radix2 (-24)*(IZR b*bpow radix2 (-24))=
      IZR (a*b)*bpow radix2 (-48))%R).
  { rewrite mult_IZR; replace (-48) with ((-24)+(-24)) by reflexivity; rewrite bpow_plus; ring. }
  rewrite Product in Round.
  apply (reference_nearest_integer_underflow Binary16 (-48)
    (a*b+16777216*c) (16777216*next) 8388608).
  - change (bpow radix2 (-25)<=IZR 8388608*bpow radix2 (-48))%R.
    pose proof (integer_lattice_rescale 1 (-48) (-25) ltac:(lia)) as Scale.
    change (IZR 8388608*bpow radix2 (-48)=1*bpow radix2 (-25))%R in Scale.
    rewrite Rmult_1_l in Scale.
    rewrite Scale; right; reflexivity.
  - rewrite plus_IZR; replace ((IZR (a*b)+IZR (16777216*c))*bpow radix2 (-48))%R
      with (IZR (a*b)*bpow radix2 (-48)+IZR (16777216*c)*bpow radix2 (-48))%R by ring.
    symmetry; exact Round.
Qed.

Theorem half_fma_accumulation_step : forall norm count ideal x y z result a b c,
  rounded_accumulation 2048 8388608 norm count ideal (16777216*c) ->
  Z.abs(ideal+a*b)<=norm ->
  floating_finite_units Binary16 x=Some a -> floating_finite_units Binary16 y=Some b ->
  floating_finite_units Binary16 z=Some c ->
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary16 (reference_from_bits Binary16 x)*
     reference_real Binary16 (reference_from_bits Binary16 y)+
     reference_real Binary16 (reference_from_bits Binary16 z))%R=true ->
  floating_compute_fma Binary16 NearestEven x y z=Some result ->
  exists next, floating_finite_units Binary16 result=Some next /\
    rounded_accumulation 2048 8388608 norm (S count) (ideal+a*b) (16777216*next).
Proof.
  intros norm count ideal x y z result a b c Trace Norm Ax By Cz Head E.
  destruct (compute_half_fma_product_error _ _ _ _ _ _ _ Ax By Cz Head E) as [next [Next Error]].
  exists next; split; [exact Next|].
  apply RoundedAccumulationStep with (actual:=16777216*c) (term:=a*b); [exact Trace|exact Norm|].
  replace (16777216*c+a*b) with (a*b+16777216*c) by ring; exact Error.
Qed.
