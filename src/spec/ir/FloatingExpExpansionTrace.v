(** Exact eager software trace. Both pure branches execute before selection. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingCompute FloatingResult FloatingExpSoftware FloatingExpGuarded.
Open Scope Z_scope.
Definition fp32_exp_eager_core magnitude : option (Z*Z) :=
 match floating_compute_binary Binary32 NearestEven ComputeMultiply magnitude 1006632960 with
 | None=>None | Some reduced=>match fp32_exp_horner reduced fp32_exp_coefficients with
 | None=>None | Some polynomial=>match fp32_exp_squares 6 polynomial with
 | None=>None | Some power=>
 match floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 power with
 | None=>None | Some inverse=>
 match floating_compute_binary Binary32 NearestEven ComputeMultiply inverse inverse with
 | None=>None | Some negative=>
 match floating_compute_binary Binary32 NearestEven ComputeMultiply power power with
 | None=>None | Some positive=>Some(negative,positive)
 end end end end end end.

Theorem fp32_exp_eager_core_defined : forall magnitude,
 floating_raw_valid Binary32 magnitude -> exists negative positive,
 fp32_exp_eager_core magnitude=Some(negative,positive) /\
 floating_raw_valid Binary32 negative /\ floating_raw_valid Binary32 positive /\
 fp32_exp_core true magnitude=Some negative /\ fp32_exp_core false magnitude=Some positive.
Proof.
 intros magnitude Valid.
 assert (Scale:floating_raw_valid Binary32 1006632960) by (vm_compute;intuition discriminate).
 assert (One:floating_raw_valid Binary32 1065353216) by (vm_compute;intuition discriminate).
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply magnitude 1006632960 Valid Scale)
  as [reduced Reduced].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Reduced) as RValid.
 destruct (fp32_exp_horner_defined _ _ RValid fp32_exp_coefficients_valid) as [polynomial [Polynomial PValid]].
 destruct (fp32_exp_squares_defined 6 _ PValid) as [power [Power PowerValid]].
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeDivide 1065353216 power One PowerValid)
  as [inverse Inverse].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Inverse) as IValid.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply inverse inverse IValid IValid)
  as [negative Negative].
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply power power PowerValid PowerValid)
  as [positive Positive].
 exists negative,positive;split.
 - unfold fp32_exp_eager_core;rewrite Reduced,Polynomial,Power,Inverse,Negative,Positive;reflexivity.
 - split;[eapply floating_compute_binary_valid;exact Negative|].
   split;[eapply floating_compute_binary_valid;exact Positive|].
   split;unfold fp32_exp_core;rewrite Reduced,Polynomial,Power.
   + rewrite Inverse;exact Negative.
   + exact Positive.
Qed.

Definition fp32_exp_eager raw :=
 if floating_raw_validb Binary32 raw then
 match fp32_exp_eager_core (fp32_exp_magnitude raw) with
 | None=>None | Some(negative,positive)=>
 Some (if floating_nanb Binary32 raw then floating_compute_nan Binary32 else
  if Z.leb (fp32_exp_magnitude raw) fp32_exp_tiny_cutoff then 1065353216 else
  if Z.leb 2147483648 raw then
    if Z.leb 1120927744 (fp32_exp_magnitude raw) then 0 else negative
  else if Z.leb 1118961664 (fp32_exp_magnitude raw) then 2139095040 else positive)
 end else None.
Theorem fp32_exp_eager_correct : forall raw,fp32_exp_eager raw=fp32_exp_guarded raw.
Proof.
 intros raw;unfold fp32_exp_eager,fp32_exp_guarded.
 destruct (floating_raw_validb Binary32 raw) eqn:Valid;[|reflexivity].
 destruct (fp32_exp_eager_core_defined (fp32_exp_magnitude raw) (fp32_exp_magnitude_valid raw))
  as [negative [positive [Eager [NValid [PValid [Negative Positive]]]]]].
 rewrite Eager;destruct (floating_nanb Binary32 raw) eqn:NaN;[reflexivity|].
 destruct (Z.leb (fp32_exp_magnitude raw) fp32_exp_tiny_cutoff) eqn:Tiny;[reflexivity|].
 unfold fp32_exp_software;rewrite Valid,NaN.
 assert (Nonzero:Z.eqb (fp32_exp_magnitude raw) 0=false).
 { apply Z.leb_gt in Tiny;unfold fp32_exp_tiny_cutoff in Tiny;apply Z.eqb_neq;lia. }
 rewrite Nonzero.
 change (floating_sign_place Binary32) with 2147483648.
 destruct (Z.leb 2147483648 raw).
 - destruct (Z.leb 1120927744 (fp32_exp_magnitude raw));[reflexivity|symmetry;exact Negative].
 - destruct (Z.leb 1118961664 (fp32_exp_magnitude raw));[reflexivity|symmetry;exact Positive].
Qed.

(** Unsigned bit guards for the native software-exp expansion. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingResult FloatingPositiveBits.
Open Scope Z_scope.
Lemma fp32_exp_sign_mask : forall raw,
 Z.land raw 2147483647=raw mod 2147483648.
Proof.
 intros raw;change (Z.land raw (Z.ones 31)=raw mod (2^31)).
 apply Z.land_ones;lia.
Qed.
Theorem fp32_exp_unsigned_nan_guard : forall raw,
 floating_raw_valid Binary32 raw ->
 floating_nanb Binary32 raw=Z.ltb 2139095040 (raw mod 2147483648).
Proof.
 intros raw Valid;destruct (floating_nanb Binary32 raw) eqn:NaN.
 - symmetry;apply Z.ltb_lt.
   unfold floating_nanb in NaN;apply Bool.andb_true_iff in NaN as [Exponent Fraction].
   apply Z.eqb_eq in Exponent;apply Bool.negb_true_iff in Fraction;apply Z.eqb_neq in Fraction.
   change ((raw/8388608) mod 256=255) in Exponent.
   change (raw mod 8388608<>0) in Fraction.
   destruct (fp32_sign_clear_fields raw) as [Cleared F].
   pose proof (Z.div_mod (raw mod 2147483648) 8388608 ltac:(lia)) as Decomposition.
   pose proof (Z.mod_pos_bound raw 8388608 ltac:(lia)) as Bounds.
   rewrite Cleared,F,Exponent in Decomposition;lia.
 - symmetry;apply Z.ltb_ge.
   destruct (fp32_valid_non_nan_classification raw Valid NaN) as [Finite|[Positive|Negative]].
   + lia.
   + subst raw;vm_compute;intuition discriminate.
   + subst raw;vm_compute;intuition discriminate.
Qed.
