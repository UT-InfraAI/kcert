(** * Finite-input numerical coupling for the versioned software exponential.
    The alternative overflow outcome is explicit. This scalar theorem does not
    assert a numerical error bound for arbitrary programs containing exp. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lra Lia.
From Kcert.Spec.ir Require Import FloatingCompute FloatingResult FloatingExpSoftware FloatingExpGuarded FloatingPositiveBits.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingExpComposition FloatingExpClipping
 FloatingExpSmall FloatingExpBudget FloatingExpFinal FloatingExpCoefficients
 FloatingArithmetic FloatingUnits FlocqBridge.
Open Scope R_scope.

Definition fp32_exp_scalar_bound raw result : Prop :=
 (reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  Rabs (fp32_word_real result-exp(fp32_word_real raw))<=
    fp32_exp_relative_budget*exp(fp32_word_real raw)+fp32_exp_subnormal_error) \/
 (result=2139095040%Z /\
  340282366920938463463374607431768211456*fp32_exp_factor_lower<=exp(fp32_word_real raw)).

Theorem fp32_exp_negative_core_accuracy : forall magnitude result,
 (897581056<=magnitude<1120927744)%Z -> fp32_exp_core true magnitude=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 Rabs (fp32_word_real result-exp(-fp32_word_real magnitude))<=
 fp32_exp_relative_budget*exp(-fp32_word_real magnitude)+fp32_exp_subnormal_error.
Proof.
 intros magnitude result Range Computed;unfold fp32_exp_core in Computed.
 destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply magnitude 1006632960)
   as [argument|] eqn:Scale;[|discriminate].
 destruct (fp32_exp_horner argument fp32_exp_coefficients) as [polynomial|] eqn:Horner;[|discriminate].
 destruct (fp32_exp_squares 6 polynomial) as [power|] eqn:Squares;[|discriminate].
 destruct (floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 power)
   as [inverse|] eqn:Divide;[|discriminate].
 destruct (fp32_exp_seventh_scale magnitude argument Range Scale) as [Finite [Exact Bounds]].
 pose proof (fp32_exp_negative_trace_accuracy argument polynomial power inverse result
   Finite Bounds Horner Squares Divide Computed) as Accuracy.
 change (reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 Rabs (fp32_word_real result-exp(-128*fp32_word_real argument))<=
 fp32_exp_relative_budget*exp(-128*fp32_word_real argument)+fp32_exp_subnormal_error) in Accuracy.
 replace (-128*fp32_word_real argument) with (-fp32_word_real magnitude) in Accuracy by lra;exact Accuracy.
Qed.

Theorem fp32_exp_positive_core_accuracy : forall magnitude result,
 (897581056<=magnitude<1120927744)%Z -> fp32_exp_core false magnitude=Some result ->
 (reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  Rabs (fp32_word_real result-exp(fp32_word_real magnitude))<=
   fp32_exp_relative_budget*exp(fp32_word_real magnitude)) \/
 (result=2139095040%Z /\
  340282366920938463463374607431768211456*fp32_exp_factor_lower<=exp(fp32_word_real magnitude)).
Proof.
 intros magnitude result Range Computed;unfold fp32_exp_core in Computed.
 destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply magnitude 1006632960)
   as [argument|] eqn:Scale;[|discriminate].
 destruct (fp32_exp_horner argument fp32_exp_coefficients) as [polynomial|] eqn:Horner;[|discriminate].
 destruct (fp32_exp_squares 6 polynomial) as [power|] eqn:Squares;[|discriminate].
 destruct (fp32_exp_seventh_scale magnitude argument Range Scale) as [Finite [Exact Bounds]].
 pose proof (fp32_exp_positive_trace_accuracy argument polynomial power result
   Finite Bounds Horner Squares Computed) as Accuracy.
 change ((reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 Rabs (fp32_word_real result-exp(128*fp32_word_real argument))<=
 fp32_exp_relative_budget*exp(128*fp32_word_real argument)) \/
 (result=2139095040%Z /\
 340282366920938463463374607431768211456*fp32_exp_factor_lower<=exp(128*fp32_word_real argument))) in Accuracy.
 replace (128*fp32_word_real argument) with (fp32_word_real magnitude) in Accuracy by lra;exact Accuracy.
Qed.

Theorem fp32_exp_guarded_finite_accuracy : forall raw result,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 fp32_exp_guarded raw=Some result -> fp32_exp_scalar_bound raw result.
Proof.
 intros raw result Valid Finite Computed.
 destruct (fp32_signed_magnitude_reference raw Valid Finite) as [MagnitudeRange [MagnitudeFinite [Signed MagnitudeReal]]].
 pose proof (fp32_exp_finite_not_nan raw Valid Finite) as NaN.
 assert (ValidB:floating_raw_validb Binary32 raw=true) by (apply floating_raw_validb_spec;assumption).
 change (0<=raw mod 2147483648<2139095040)%Z in MagnitudeRange.
 unfold fp32_exp_guarded in Computed;rewrite ValidB,NaN in Computed.
 change (fp32_exp_magnitude raw) with (raw mod 2147483648)%Z in Computed.
 unfold fp32_exp_tiny_cutoff in Computed.
 destruct (Z.leb (raw mod 2147483648) 897581056) eqn:Tiny.
 - inversion Computed;subst result;left;split;[vm_compute;reflexivity|].
   assert (Small:Rabs (fp32_word_real raw)<=fp32_exp_tiny_radius).
   { rewrite <-MagnitudeReal;unfold fp32_exp_tiny_radius;rewrite <-fp32_exp_tiny_value.
     apply fp32_positive_real_nondecreasing;apply Z.leb_le in Tiny;lia. }
   pose proof (fp32_exp_tiny_relative (fp32_word_real raw) Small) as Accuracy.
   assert (One:fp32_word_real 1065353216%Z=1).
   { unfold fp32_word_real;rewrite exp_coefficient_value_0;field. }
   rewrite One;pose proof fp32_exp_subnormal_error_bounds;lra.
 - apply Z.leb_gt in Tiny.
   unfold fp32_exp_software in Computed;rewrite ValidB,NaN in Computed.
   change (fp32_exp_magnitude raw) with (raw mod 2147483648)%Z in Computed.
   assert (Zero:Z.eqb (raw mod 2147483648) 0=false) by (apply Z.eqb_neq;lia).
   rewrite Zero in Computed.
   change (floating_sign_place Binary32) with 2147483648%Z in Computed.
   destruct (Z.leb 2147483648 raw) eqn:Negative.
   + destruct (Z.leb 1120927744 (raw mod 2147483648)) eqn:Clip.
     * inversion Computed;subst result;left;split;[vm_compute;reflexivity|].
       assert (Lower:104<=fp32_word_real (raw mod 2147483648)).
       { rewrite <-fp32_exp_negative_cutoff_value;apply fp32_positive_real_nondecreasing.
         apply Z.leb_le in Clip;lia. }
       pose proof (fp32_exp_negative_clip (fp32_word_real raw) ltac:(lra)) as Accuracy.
       change (fp32_word_real 0%Z) with 0.
       assert (Positive:0<=fp32_exp_relative_budget*exp(fp32_word_real raw)).
       { apply Rmult_le_pos;[unfold fp32_exp_relative_budget;lra|left;apply exp_pos]. }
       lra.
     * apply Z.leb_gt in Clip;left;rewrite Signed.
       apply fp32_exp_negative_core_accuracy;[lia|assumption].
   + destruct (Z.leb 1118961664 (raw mod 2147483648)) eqn:Clip.
     * inversion Computed;subst result;right;split;[reflexivity|].
       apply fp32_exp_positive_clip;rewrite Signed,<-fp32_exp_positive_cutoff_value.
       apply fp32_positive_real_nondecreasing;apply Z.leb_le in Clip;lia.
     * apply Z.leb_gt in Clip.
       destruct (fp32_exp_positive_core_accuracy (raw mod 2147483648) result ltac:(lia) Computed)
         as [[ResultFinite Accuracy]|[Infinity Overflow]].
       -- left;split;[assumption|rewrite Signed].
          pose proof fp32_exp_subnormal_error_bounds;lra.
       -- right;split;[assumption|rewrite Signed;assumption].
Qed.

(** Complete value partition, retaining exact special outcomes. *)
Theorem fp32_exp_guarded_accuracy : forall raw result,
 floating_raw_valid Binary32 raw -> fp32_exp_guarded raw=Some result ->
 (reference_finite Binary32 (reference_from_bits Binary32 raw)=true /\ fp32_exp_scalar_bound raw result) \/
 (floating_is_nan Binary32 raw /\ result=floating_compute_nan Binary32) \/
 (raw=2139095040%Z /\ result=2139095040%Z) \/ (raw=4286578688%Z /\ result=0%Z).
Proof.
 intros raw result Valid Computed.
 destruct (floating_nanb Binary32 raw) eqn:NaN.
 - right;left;apply floating_nanb_spec in NaN;split;[assumption|].
   pose proof (fp32_exp_guarded_nan raw Valid NaN) as Expected;congruence.
 - destruct (fp32_valid_non_nan_classification raw Valid NaN) as [Finite|[Positive|Negative]].
   + left;pose proof (fp32_finite_magnitude_reference raw Valid Finite) as F;split;[assumption|].
     eapply fp32_exp_guarded_finite_accuracy;eassumption.
   + subst raw;right;right;left;split;[reflexivity|].
     rewrite fp32_exp_guarded_positive_infinity in Computed;congruence.
   + subst raw;right;right;right;split;[reflexivity|].
     rewrite fp32_exp_guarded_negative_infinity in Computed;congruence.
Qed.

(** The native observation relation permits NaN encodings, and is exact for
    all non-NaN outcomes. No finite tolerance is added at that boundary. *)
Theorem fp32_exp_scalar_bound_native : forall raw reference actual,
 fp32_exp_scalar_bound raw reference -> floating_result_equiv Binary32 reference actual ->
 fp32_exp_scalar_bound raw actual.
Proof.
 intros raw reference actual Bound Related.
 assert (NotNaN:~floating_is_nan Binary32 reference).
 { destruct Bound as [[Finite Error]|[Infinity Window]].
   - pose proof (proj1 (floating_result_equiv_valid _ _ _ Related)) as Valid.
     pose proof (fp32_exp_finite_not_nan reference Valid Finite) as No.
     intro Yes;apply floating_nanb_spec in Yes;congruence.
   - subst reference;vm_compute;discriminate. }
 pose proof (floating_result_equiv_non_nan_exact _ _ _ Related NotNaN) as Equal;subst;assumption.
Qed.

