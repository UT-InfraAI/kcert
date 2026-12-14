(** * Real values of the exact word pieces used by the declared hardware sets (#370).
    The permitted sets of spec/ir/FloatingHardware.v are stated with integer
    magnitudes, scales and powers of two. This module relates them to the
    reference real value [fp32_word_real] and to [2^t = exp (t * ln 2)]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingResult FloatingNumericalBudget FloatingHardware.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingExpInput FloatingExpApproximation.
Local Open Scope R_scope.

Definition fp32_hw_sign_real raw := if fp32_hw_negative raw then -1 else 1.
Lemma fp32_hw_fields_bounds : forall raw,
  (0<=floating_exponent (floating_unpack Binary32 raw)<256)%Z /\
  (0<=floating_fraction (floating_unpack Binary32 raw)<8388608)%Z.
Proof. intros raw;exact (floating_unpack_valid Binary32 raw). Qed.
Lemma fp32_hw_finite_exponent : forall raw,
  fp32_hw_class raw<>FloatingNaN -> fp32_hw_class raw<>FloatingInfinity ->
  (floating_exponent (floating_unpack Binary32 raw)<255)%Z.
Proof.
  intros raw NotNaN NotInfinity;destruct (fp32_hw_fields_bounds raw) as [Exponent _].
  unfold fp32_hw_class,floating_classify in NotNaN,NotInfinity.
  destruct (floating_exponent (floating_unpack Binary32 raw)=?0) eqn:Zero;[apply Z.eqb_eq in Zero;lia|].
  destruct (floating_exponent (floating_unpack Binary32 raw)=?floating_exponent_capacity Binary32-1) eqn:Top.
  - destruct (floating_fraction (floating_unpack Binary32 raw)=?0);contradiction.
  - apply Z.eqb_neq in Top;change (floating_exponent_capacity Binary32-1)%Z with 255%Z in Top;lia.
Qed.
Lemma fp32_hw_finite_units : forall raw,
  floating_raw_valid Binary32 raw -> (floating_exponent (floating_unpack Binary32 raw)<255)%Z ->
  floating_finite_units Binary32 raw=Some (if fp32_hw_negative raw then -fp32_hw_units raw else fp32_hw_units raw)%Z.
Proof.
  intros raw Valid Exponent;destruct (fp32_hw_fields_bounds raw) as [Range _].
  rewrite (floating_finite_units_ieee Binary32 eq_refl),(proj2 (floating_raw_validb_spec _ _) Valid).
  change (floating_exponent_capacity Binary32-1)%Z with 255%Z.
  rewrite (proj2 (Z.eqb_neq (floating_exponent (floating_unpack Binary32 raw)) 255) ltac:(lia)).
  unfold fp32_hw_negative,fp32_hw_units,fp32_hw_magnitude,fp32_hw_scale.
  destruct (floating_exponent (floating_unpack Binary32 raw)=?0) eqn:Zero.
  - change (-149+149)%Z with 0%Z;rewrite Z.pow_0_r,Z.mul_1_r;reflexivity.
  - change (floating_fraction_capacity Binary32) with (2^23)%Z.
    replace (floating_exponent (floating_unpack Binary32 raw)-150+149)%Z
      with (floating_exponent (floating_unpack Binary32 raw)-1)%Z by lia.
    rewrite (Z.add_comm (2^23)%Z);reflexivity.
Qed.
Lemma fp32_hw_scale_range : forall raw,
  (floating_exponent (floating_unpack Binary32 raw)<255)%Z -> (-149<=fp32_hw_scale raw<=104)%Z.
Proof.
  intros raw Exponent;destruct (fp32_hw_fields_bounds raw) as [Range _].
  unfold fp32_hw_scale;destruct (floating_exponent (floating_unpack Binary32 raw)=?0) eqn:Zero;
    [lia|apply Z.eqb_neq in Zero;lia].
Qed.
Lemma fp32_hw_magnitude_range : forall raw,(0<=fp32_hw_magnitude raw<16777216)%Z.
Proof.
  intros raw;destruct (fp32_hw_fields_bounds raw) as [_ Fraction].
  unfold fp32_hw_magnitude;destruct (_=?0);lia.
Qed.
(** The real value of a finite word. *)
Theorem fp32_hw_finite_value : forall raw,
  floating_raw_valid Binary32 raw -> fp32_hw_class raw<>FloatingNaN -> fp32_hw_class raw<>FloatingInfinity ->
  reference_finite Binary32 (reference_from_bits Binary32 raw)=true /\
  fp32_word_real raw=fp32_hw_sign_real raw*(IZR (fp32_hw_magnitude raw)*bpow radix2 (fp32_hw_scale raw)).
Proof.
  intros raw Valid NotNaN NotInfinity.
  pose proof (fp32_hw_finite_exponent raw NotNaN NotInfinity) as Exponent.
  pose proof (fp32_hw_scale_range raw Exponent) as Scale.
  destruct (finite_units_reference Binary32 raw _ (fp32_hw_finite_units raw Valid Exponent)) as [Finite Value].
  split;[exact Finite|unfold fp32_word_real;rewrite Value].
  change (floating_unit_exponent Binary32) with (-149)%Z.
  unfold fp32_hw_units,fp32_hw_sign_real.
  assert (Units:IZR (fp32_hw_magnitude raw*2^(fp32_hw_scale raw+149))*bpow radix2 (-149)=
    IZR (fp32_hw_magnitude raw)*bpow radix2 (fp32_hw_scale raw)).
  { rewrite mult_IZR,(IZR_Zpower radix2) by lia;rewrite Rmult_assoc,<-bpow_plus.
    replace (fp32_hw_scale raw+149+-149)%Z with (fp32_hw_scale raw) by lia;reflexivity. }
  destruct (fp32_hw_negative raw);[rewrite opp_IZR,<-Units|rewrite Units];ring.
Qed.
Theorem fp32_hw_finite_units_value : forall raw,
  floating_raw_valid Binary32 raw -> fp32_hw_class raw<>FloatingNaN -> fp32_hw_class raw<>FloatingInfinity ->
  Rabs (fp32_word_real raw)=IZR (fp32_hw_units raw)*bpow radix2 (-149).
Proof.
  intros raw Valid NotNaN NotInfinity.
  pose proof (fp32_hw_finite_exponent raw NotNaN NotInfinity) as Exponent.
  pose proof (fp32_hw_scale_range raw Exponent) as Scale.
  destruct (fp32_hw_finite_value raw Valid NotNaN NotInfinity) as [_ Value].
  pose proof (fp32_hw_magnitude_range raw) as Magnitude.
  rewrite Value;unfold fp32_hw_units,fp32_hw_sign_real.
  rewrite mult_IZR,(IZR_Zpower radix2) by lia;rewrite Rmult_assoc,<-bpow_plus.
  replace (fp32_hw_scale raw+149+-149)%Z with (fp32_hw_scale raw) by lia.
  assert (0<=IZR (fp32_hw_magnitude raw)*bpow radix2 (fp32_hw_scale raw)).
  { apply Rmult_le_pos;[apply IZR_le;lia|apply bpow_ge_0]. }
  destruct (fp32_hw_negative raw);
    [replace (-1*(IZR (fp32_hw_magnitude raw)*bpow radix2 (fp32_hw_scale raw)))
       with (-(IZR (fp32_hw_magnitude raw)*bpow radix2 (fp32_hw_scale raw))) by ring;rewrite Rabs_Ropp
    |rewrite Rmult_1_l];apply Rabs_pos_eq;exact H.
Qed.
Lemma fp32_hw_class_ranges : forall raw,
  (fp32_hw_class raw=FloatingNormal -> 8388608<=fp32_hw_magnitude raw)%Z /\
  (fp32_hw_class raw=FloatingSubnormal -> fp32_hw_scale raw= -149 /\ 0<fp32_hw_magnitude raw<8388608)%Z /\
  (fp32_hw_class raw=FloatingZero -> fp32_hw_magnitude raw=0)%Z.
Proof.
  intros raw;destruct (fp32_hw_fields_bounds raw) as [_ Fraction].
  unfold fp32_hw_class,floating_classify,fp32_hw_magnitude,fp32_hw_scale.
  change (2^23)%Z with 8388608%Z.
  destruct (floating_exponent (floating_unpack Binary32 raw)=?0) eqn:Zero.
  - destruct (floating_fraction (floating_unpack Binary32 raw)=?0) eqn:F;
      [apply Z.eqb_eq in F|apply Z.eqb_neq in F];repeat split;intros;try discriminate;lia.
  - destruct (floating_exponent (floating_unpack Binary32 raw)=?floating_exponent_capacity Binary32-1);
      [destruct (floating_fraction (floating_unpack Binary32 raw)=?0)|];repeat split;intros;try discriminate;lia.
Qed.

(** [2^t] for a real [t]. *)
Definition hw_pow2 (t:R) := exp (t*ln 2).
Lemma hw_pow2_bpow : forall power,hw_pow2 (IZR power)=bpow radix2 power.
Proof. intros power;unfold hw_pow2;rewrite (bpow_exp radix2 power);reflexivity. Qed.
Lemma hw_pow2_positive : forall t,0<hw_pow2 t.
Proof. intros;apply exp_pos. Qed.
(** A finite word [t] equals [power / 2^root]. *)
Theorem fp32_hw_power_value : forall raw,
  floating_raw_valid Binary32 raw -> fp32_hw_class raw<>FloatingNaN -> fp32_hw_class raw<>FloatingInfinity ->
  fp32_word_real raw=IZR (fp32_hw_power raw)*bpow radix2 (-fp32_hw_root raw).
Proof.
  intros raw Valid NotNaN NotInfinity.
  destruct (fp32_hw_finite_value raw Valid NotNaN NotInfinity) as [_ Value].
  rewrite Value;unfold fp32_hw_power,fp32_hw_root,fp32_hw_signed,fp32_hw_sign_real.
  assert (Split:bpow radix2 (fp32_hw_scale raw)=IZR (2^Z.max 0 (fp32_hw_scale raw))*bpow radix2 (-Z.max 0 (-fp32_hw_scale raw))).
  { rewrite (IZR_Zpower radix2) by lia;rewrite <-bpow_plus;f_equal;lia. }
  rewrite Split.
  destruct (fp32_hw_negative raw);[rewrite mult_IZR,opp_IZR|rewrite mult_IZR];ring.
Qed.
Lemma hw_pow_strict : forall u v n,0<v -> v<u -> (0<n)%nat -> v^n<u^n.
Proof.
  intros u v n V Less N;induction n as [|n IH];[lia|].
  destruct n as [|n];[cbn;lra|].
  change (v^(S (S n))) with (v*v^(S n));change (u^(S (S n))) with (u*u^(S n)).
  assert (0<v^(S n)) by (apply pow_lt;lra).
  specialize (IH ltac:(lia));nra.
Qed.
Lemma hw_pow_monotone_converse : forall u v n,0<u -> 0<v -> (0<n)%nat -> u^n<=v^n -> u<=v.
Proof.
  intros u v n U V N Power;destruct (Rle_or_lt u v) as [Done|Greater];[exact Done|exfalso].
  pose proof (hw_pow_strict u v n V Greater N);lra.
Qed.
Lemma hw_pow_root : forall root t,
  (0<=root)%Z -> (hw_pow2 (t*bpow radix2 (-root)))^(Z.to_nat (2^root))=hw_pow2 t.
Proof.
  intros root t Root;unfold hw_pow2.
  rewrite <-exp_natural_multiple;f_equal.
  rewrite INR_IZR_INZ,Z2Nat.id by (apply Z.pow_nonneg;lia).
  rewrite (IZR_Zpower radix2) by lia.
  replace (bpow radix2 root*(t*bpow radix2 (-root)*ln 2)) with (t*ln 2*(bpow radix2 root*bpow radix2 (-root))) by ring.
  rewrite <-bpow_plus,Z.add_opp_diag_r;cbn [bpow];ring.
Qed.
Lemma hw_two_power_positive : forall root,(0<=root)%Z -> (0<Z.to_nat (2^root))%nat.
Proof. intros root Root;pose proof (Z.pow_pos_nonneg 2 root ltac:(lia) Root);lia. Qed.
Lemma hw_scaled_power : forall n d root power,
  0<IZR d -> (0<=root)%Z ->
  (IZR (n^(2^root)*2^Z.max 0 (-power))<=IZR (d^(2^root)*2^Z.max 0 power) <->
   (IZR n/IZR d)^(Z.to_nat (2^root))<=bpow radix2 power).
Proof.
  intros n d root power D Root.
  set (N:=Z.to_nat (2^root)).
  assert (Exponent:(2^root)%Z=Z.of_nat N) by (unfold N;rewrite Z2Nat.id by (apply Z.pow_nonneg;lia);reflexivity).
  rewrite !mult_IZR,Exponent,<-!pow_IZR.
  rewrite !(IZR_Zpower radix2) by lia.
  assert (Dn:0<IZR d^N) by (apply pow_lt;exact D).
  assert (Pos:0<bpow radix2 (Z.max 0 (-power))) by apply bpow_gt_0.
  assert (Ratio:(IZR n/IZR d)^N=IZR n^N/IZR d^N) by (unfold Rdiv;rewrite Rpow_mult_distr,pow_inv;reflexivity).
  assert (Power:bpow radix2 power=bpow radix2 (Z.max 0 power)/bpow radix2 (Z.max 0 (-power))).
  { unfold Rdiv;rewrite <-bpow_opp,<-bpow_plus;f_equal;lia. }
  rewrite Ratio,Power;split;intros H.
  - apply Rmult_le_reg_r with (IZR d^N*bpow radix2 (Z.max 0 (-power)));[nra|].
    replace (IZR n^N/IZR d^N*(IZR d^N*bpow radix2 (Z.max 0 (-power)))) with (IZR n^N*bpow radix2 (Z.max 0 (-power))) by (field;lra).
    replace (bpow radix2 (Z.max 0 power)/bpow radix2 (Z.max 0 (-power))*(IZR d^N*bpow radix2 (Z.max 0 (-power))))
      with (IZR d^N*bpow radix2 (Z.max 0 power)) by (field;lra).
    exact H.
  - apply Rmult_le_compat_r with (r:=IZR d^N*bpow radix2 (Z.max 0 (-power))) in H;[|nra].
    replace (IZR n^N/IZR d^N*(IZR d^N*bpow radix2 (Z.max 0 (-power)))) with (IZR n^N*bpow radix2 (Z.max 0 (-power))) in H by (field;lra).
    replace (bpow radix2 (Z.max 0 power)/bpow radix2 (Z.max 0 (-power))*(IZR d^N*bpow radix2 (Z.max 0 (-power))))
      with (IZR d^N*bpow radix2 (Z.max 0 power)) in H by (field;lra).
    exact H.
Qed.
(** [hw_pow2_at_least power root n d] is exactly [n/d <= 2^(power/2^root)]. *)
Theorem hw_pow2_at_least_real : forall power root n d,
  (0<d)%Z -> (0<=root)%Z ->
  (hw_pow2_at_least power root n d <-> IZR n/IZR d<=hw_pow2 (IZR power*bpow radix2 (-root))).
Proof.
  intros power root n d D Root.
  assert (DR:0<IZR d) by (apply IZR_lt;exact D).
  pose proof (hw_pow2_positive (IZR power*bpow radix2 (-root))) as Positive.
  unfold hw_pow2_at_least;split.
  - intros [Nonpositive|Scaled].
    + assert (IZR n<=0) by (apply IZR_le;exact Nonpositive).
      assert (IZR n/IZR d<=0) by (unfold Rdiv;assert (0</IZR d) by (apply Rinv_0_lt_compat;exact DR);nra).
      lra.
    + destruct (Z_le_gt_dec n 0) as [Nonpositive|Positive'].
      * assert (IZR n<=0) by (apply IZR_le;exact Nonpositive).
        assert (IZR n/IZR d<=0) by (unfold Rdiv;assert (0</IZR d) by (apply Rinv_0_lt_compat;exact DR);nra).
        lra.
      * apply IZR_le in Scaled;apply (proj1 (hw_scaled_power n d root power DR Root)) in Scaled.
        rewrite <-hw_pow2_bpow,<-(hw_pow_root root (IZR power) Root) in Scaled.
        apply hw_pow_monotone_converse with (n:=Z.to_nat (2^root));[|exact Positive|apply hw_two_power_positive;exact Root|exact Scaled].
        apply Rdiv_lt_0_compat;[apply IZR_lt;lia|exact DR].
  - intros Bound;destruct (Z_le_gt_dec n 0) as [Nonpositive|Positive'];[left;exact Nonpositive|right].
    apply le_IZR;apply (proj2 (hw_scaled_power n d root power DR Root)).
    rewrite <-hw_pow2_bpow,<-(hw_pow_root root (IZR power) Root).
    apply pow_incr;split;[|exact Bound].
    left;apply Rdiv_lt_0_compat;[apply IZR_lt;lia|exact DR].
Qed.
(** [hw_pow2_at_most power root n d] is exactly [2^(power/2^root) <= n/d]. *)
Theorem hw_pow2_at_most_real : forall power root n d,
  (0<d)%Z -> (0<=root)%Z ->
  (hw_pow2_at_most power root n d <-> hw_pow2 (IZR power*bpow radix2 (-root))<=IZR n/IZR d).
Proof.
  intros power root n d D Root.
  assert (DR:0<IZR d) by (apply IZR_lt;exact D).
  pose proof (hw_pow2_positive (IZR power*bpow radix2 (-root))) as Positive.
  assert (Swap:forall a b,0<a -> 0<b -> (b^(Z.to_nat (2^root))<=a^(Z.to_nat (2^root)) -> b<=a) /\
     (b<=a -> b^(Z.to_nat (2^root))<=a^(Z.to_nat (2^root)))).
  { intros a b A B;split;intros H;
      [apply hw_pow_monotone_converse with (n:=Z.to_nat (2^root));try assumption;apply hw_two_power_positive;exact Root
      |apply pow_incr;lra]. }
  set (N:=Z.to_nat (2^root)).
  assert (Exponent:(2^root)%Z=Z.of_nat N) by (unfold N;rewrite Z2Nat.id by (apply Z.pow_nonneg;lia);reflexivity).
  assert (Dn:0<IZR d^N) by (apply pow_lt;exact DR).
  assert (Pos:0<bpow radix2 (Z.max 0 (-power))) by apply bpow_gt_0.
  assert (Power:bpow radix2 power=bpow radix2 (Z.max 0 power)/bpow radix2 (Z.max 0 (-power))).
  { unfold Rdiv;rewrite <-bpow_opp,<-bpow_plus;f_equal;lia. }
  unfold hw_pow2_at_most;split.
  - intros [Numerator Scaled].
    assert (NR:0<IZR n) by (apply IZR_lt;exact Numerator).
    apply IZR_le in Scaled;rewrite !mult_IZR,Exponent,<-!pow_IZR,!(IZR_Zpower radix2) in Scaled by lia.
    apply (proj1 (Swap (IZR n/IZR d) _ (Rdiv_lt_0_compat _ _ NR DR) Positive)).
    unfold N;rewrite (hw_pow_root root (IZR power) Root),hw_pow2_bpow,Power;fold N.
    assert (Ratio:(IZR n/IZR d)^N=IZR n^N/IZR d^N) by (unfold Rdiv;rewrite Rpow_mult_distr,pow_inv;reflexivity).
    rewrite Ratio.
    apply Rmult_le_reg_r with (IZR d^N*bpow radix2 (Z.max 0 (-power)));[nra|].
    replace (IZR n^N/IZR d^N*(IZR d^N*bpow radix2 (Z.max 0 (-power)))) with (IZR n^N*bpow radix2 (Z.max 0 (-power))) by (field;lra).
    replace (bpow radix2 (Z.max 0 power)/bpow radix2 (Z.max 0 (-power))*(IZR d^N*bpow radix2 (Z.max 0 (-power))))
      with (IZR d^N*bpow radix2 (Z.max 0 power)) by (field;lra).
    lra.
  - intros Bound.
    assert (Ratio0:0<IZR n/IZR d) by lra.
    assert (NR:0<IZR n).
    { destruct (Rle_or_lt (IZR n) 0) as [Neg|Done];[|exact Done].
      assert (IZR n/IZR d<=0) by (unfold Rdiv;assert (0</IZR d) by (apply Rinv_0_lt_compat;exact DR);nra);lra. }
    split;[apply lt_IZR;exact NR|].
    apply le_IZR;rewrite !mult_IZR,Exponent,<-!pow_IZR,!(IZR_Zpower radix2) by lia.
    pose proof (proj2 (Swap (IZR n/IZR d) _ Ratio0 Positive) Bound) as Raised.
    unfold N in Raised;rewrite (hw_pow_root root (IZR power) Root),hw_pow2_bpow,Power in Raised;fold N in Raised.
    assert (Ratio:(IZR n/IZR d)^N=IZR n^N/IZR d^N) by (unfold Rdiv;rewrite Rpow_mult_distr,pow_inv;reflexivity).
    rewrite Ratio in Raised.
    apply Rmult_le_compat_r with (r:=IZR d^N*bpow radix2 (Z.max 0 (-power))) in Raised;[|nra].
    replace (IZR n^N/IZR d^N*(IZR d^N*bpow radix2 (Z.max 0 (-power)))) with (IZR n^N*bpow radix2 (Z.max 0 (-power))) in Raised by (field;lra).
    replace (bpow radix2 (Z.max 0 power)/bpow radix2 (Z.max 0 (-power))*(IZR d^N*bpow radix2 (Z.max 0 (-power))))
      with (IZR d^N*bpow radix2 (Z.max 0 power)) in Raised by (field;lra).
    lra.
Qed.

(** Words from their fields. *)
Lemma fp32_hw_word_fields : forall raw,floating_raw_valid Binary32 raw ->
  raw=((if fp32_hw_negative raw then 2147483648 else 0)+
    floating_exponent (floating_unpack Binary32 raw)*8388608+floating_fraction (floating_unpack Binary32 raw))%Z.
Proof.
  intros raw Valid;rewrite <-(floating_pack_unpack Binary32 raw Valid) at 1.
  unfold floating_pack,fp32_hw_negative;reflexivity.
Qed.
Lemma fp32_hw_infinity_word : forall raw,floating_raw_valid Binary32 raw ->
  fp32_hw_class raw=FloatingInfinity ->
  raw=(if fp32_hw_negative raw then fp32_hw_negative_infinity else fp32_hw_positive_infinity).
Proof.
  intros raw Valid Class;rewrite (fp32_hw_word_fields raw Valid) at 1.
  unfold fp32_hw_class,floating_classify in Class.
  destruct (floating_exponent (floating_unpack Binary32 raw)=?0);
    [destruct (floating_fraction (floating_unpack Binary32 raw)=?0);discriminate|].
  destruct (floating_exponent (floating_unpack Binary32 raw)=?floating_exponent_capacity Binary32-1) eqn:Top;
    [|discriminate].
  destruct (floating_fraction (floating_unpack Binary32 raw)=?0) eqn:Fraction;[|discriminate].
  apply Z.eqb_eq in Top,Fraction;rewrite Top,Fraction.
  unfold fp32_hw_negative_infinity,fp32_hw_positive_infinity;destruct (fp32_hw_negative raw);reflexivity.
Qed.
Lemma fp32_hw_zero_word : forall raw,floating_raw_valid Binary32 raw ->
  fp32_hw_class raw=FloatingZero -> raw=(if fp32_hw_negative raw then fp32_hw_negative_zero else 0%Z).
Proof.
  intros raw Valid Class;rewrite (fp32_hw_word_fields raw Valid) at 1.
  unfold fp32_hw_class,floating_classify in Class.
  destruct (floating_exponent (floating_unpack Binary32 raw)=?0) eqn:Zero;
    [|destruct (floating_exponent (floating_unpack Binary32 raw)=?floating_exponent_capacity Binary32-1);
      [destruct (floating_fraction (floating_unpack Binary32 raw)=?0)|];discriminate].
  destruct (floating_fraction (floating_unpack Binary32 raw)=?0) eqn:Fraction;[|discriminate].
  apply Z.eqb_eq in Zero,Fraction;rewrite Zero,Fraction.
  unfold fp32_hw_negative_zero;destruct (fp32_hw_negative raw);reflexivity.
Qed.
