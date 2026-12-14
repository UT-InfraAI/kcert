(** * Exp expansion robustness under existing per-instruction NaN alternatives.
    All reached core intermediates are proved non-NaN; outer exact guards mask
    unrestricted arithmetic results outside that core. *)
From Stdlib Require Import Lists.List ZArith.ZArith Reals.Reals Lia Lra.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices
 FloatingExpSoftware FloatingExpGuarded FloatingExpExpansionTrace FloatingExpChoices.
From Kcert.Spec.numerics Require Import FloatingArithmetic FloatingUnits FlocqBridge FloatingExpInput
 FloatingExpHorner FloatingExpSquares FloatingExpReciprocal FloatingExpFinal FloatingExpComposition.
Import ListNotations.
Open Scope R_scope.
Lemma fp32_horner_result_valid : forall argument coefficients result,
 floating_raw_valid Binary32 argument -> Forall (floating_raw_valid Binary32) coefficients ->
 fp32_exp_horner argument coefficients=Some result -> floating_raw_valid Binary32 result.
Proof.
 intros argument coefficients result Argument Coefficients Computed.
 destruct (fp32_exp_horner_defined argument coefficients Argument Coefficients) as [actual [Expected Valid]].
 rewrite Computed in Expected;injection Expected as <-;assumption.
Qed.
Lemma fp32_squares_result_valid : forall count value result,
 floating_raw_valid Binary32 value -> fp32_exp_squares count value=Some result -> floating_raw_valid Binary32 result.
Proof.
 intros count value result Valid Computed.
 destruct (fp32_exp_squares_defined count value Valid) as [actual [Expected ActualValid]].
 rewrite Computed in Expected;injection Expected as <-;assumption.
Qed.
Lemma fp32_finite_not_nan : forall raw,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 ~floating_is_nan Binary32 raw.
Proof.
 intros raw Valid Finite NaN;apply floating_nanb_spec in NaN.
 pose proof (fp32_exp_finite_not_nan raw Valid Finite);congruence.
Qed.
Theorem fp32_exp_choice_horner_exact : forall choices argument coefficients result,
 floating_raw_valid Binary32 argument -> reference_finite Binary32 (reference_from_bits Binary32 argument)=true ->
 0<=fp32_word_real argument<=13/16 -> Forall (floating_raw_valid Binary32) coefficients ->
 Forall fp32_exp_coefficient_domain coefficients -> fp32_exp_horner argument coefficients=Some result ->
 fp32_exp_choice_horner choices argument coefficients=result.
Proof.
 intros choices argument coefficients;induction coefficients as [|coefficient tail IH];
  intros result Argument ArgumentFinite Range Valids Domains Computed.
 - cbn [fp32_exp_horner fp32_exp_choice_horner] in *;injection Computed as <-;reflexivity.
 - inversion Valids as [|? ? CoefficientValid TailValid];subst.
   inversion Domains as [|? ? CoefficientDomain TailDomain];subst.
   destruct tail as [|next rest].
   + cbn [fp32_exp_horner fp32_exp_choice_horner] in *;injection Computed as <-;reflexivity.
   + pose proof Computed as Whole.
     change ((match fp32_exp_horner argument (next::rest) with
       | Some previous=>floating_compute_fma Binary32 NearestEven argument previous coefficient
       | None=>None end)=Some result) in Computed.
     remember (fp32_exp_horner argument (next::rest)) as previous_result eqn:Previous in Computed.
     destruct previous_result as [previous|];[|discriminate];symmetry in Previous.
     pose proof (fp32_horner_result_valid argument (next::rest) previous Argument TailValid Previous) as PreviousValid.
     pose proof (fp32_horner_result_valid argument (coefficient::next::rest) result Argument Valids Whole) as ResultValid.
     destruct (fp32_exp_horner_instantiation argument (coefficient::next::rest) ArgumentFinite Range Domains
        result ltac:(discriminate) Whole) as [ResultFinite _].
     change (fp32_choice_fma choices (6+2*length (coefficient::next::rest))%nat argument
       (fp32_exp_choice_horner choices argument (next::rest)) coefficient=result).
     rewrite (IH previous Argument ArgumentFinite Range TailValid TailDomain Previous).
     apply fp32_choice_fma_non_nan_exact;try assumption.
     apply fp32_finite_not_nan;assumption.
Qed.
Theorem fp32_exp_choice_squares_exact : forall choices count value result,
 (count<=6)%nat -> floating_raw_valid Binary32 value ->
 reference_finite Binary32 (reference_from_bits Binary32 value)=true ->
 1-fp32_exp_unit<=fp32_word_real value<=7/2 -> fp32_exp_squares count value=Some result ->
 fp32_exp_choice_squares choices count value=result.
Proof.
 intros choices count;induction count as [|count IH];intros value result Count Valid Finite Range Computed.
 - cbn [fp32_exp_squares fp32_exp_choice_squares] in *;injection Computed as <-;reflexivity.
 - pose proof Computed as Whole.
   change ((match fp32_exp_squares count value with Some previous=>
     floating_compute_binary Binary32 NearestEven ComputeMultiply previous previous | None=>None end)=Some result) in Computed.
   remember (fp32_exp_squares count value) as previous_result eqn:Previous in Computed.
   destruct previous_result as [previous|];[|discriminate];symmetry in Previous.
   pose proof (fp32_squares_result_valid count value previous Valid Previous) as PreviousValid.
   pose proof (fp32_squares_result_valid (S count) value result Valid Whole) as ResultValid.
   destruct (fp32_exp_squares_instantiation (S count) value result Count Finite Range Whole) as [ResultFinite _].
   change (fp32_choice_binary choices (28+S count)%nat ComputeMultiply
    (fp32_exp_choice_squares choices count value) (fp32_exp_choice_squares choices count value)=result).
   rewrite (IH value previous ltac:(lia) Valid Finite Range Previous).
   apply fp32_choice_binary_non_nan_exact;try assumption.
   apply fp32_finite_not_nan;assumption.
Qed.
Theorem fp32_exp_choice_core_exact : forall choices magnitude negative positive,
 (897581056<=magnitude<1120927744)%Z -> fp32_exp_eager_core magnitude=Some(negative,positive) ->
 fp32_exp_choice_core choices magnitude=(negative,positive).
Proof.
 intros choices magnitude negative positive Range Computed.
 unfold fp32_exp_eager_core in Computed.
 destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply magnitude 1006632960)
   as [argument|] eqn:Scale;[|discriminate].
 destruct (fp32_exp_horner argument fp32_exp_coefficients) as [polynomial|] eqn:Horner;[|discriminate].
 destruct (fp32_exp_squares 6 polynomial) as [power|] eqn:Squares;[|discriminate].
 destruct (floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 power)
   as [inverse|] eqn:Divide;[|discriminate].
 destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply inverse inverse)
   as [negative_result|] eqn:Negative;[|discriminate].
 destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply power power)
   as [positive_result|] eqn:Positive;[|discriminate].
 injection Computed as <- <-.
 assert (Magnitude:floating_raw_valid Binary32 magnitude) by (change (0<=magnitude<4294967296)%Z;lia).
 assert (ScaleValid:floating_raw_valid Binary32 1006632960) by (vm_compute;intuition discriminate).
 assert (OneValid:floating_raw_valid Binary32 1065353216) by (vm_compute;intuition discriminate).
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Scale) as Argument.
 destruct (fp32_exp_seventh_scale magnitude argument Range Scale) as [ArgumentFinite [Exact ArgumentRange]].
 assert (NativeScale:fp32_choice_binary choices 7 ComputeMultiply magnitude 1006632960=argument).
 { apply fp32_choice_binary_non_nan_exact;try assumption;apply fp32_finite_not_nan;assumption. }
 pose proof (fp32_horner_result_valid argument fp32_exp_coefficients polynomial Argument
   fp32_exp_coefficients_valid Horner) as Polynomial.
 destruct (fp32_exp_horner_accuracy argument polynomial ArgumentFinite ArgumentRange Horner)
  as [PolynomialFinite [_ PolynomialRange]].
 assert (NativeHorner:fp32_exp_choice_horner choices argument fp32_exp_coefficients=polynomial).
 { apply fp32_exp_choice_horner_exact;try assumption;[apply fp32_exp_coefficients_valid|apply fp32_exp_coefficient_domains]. }
 pose proof (fp32_squares_result_valid 6 polynomial power Polynomial Squares) as Power.
 assert (NativeSquares:fp32_exp_choice_squares choices 6 polynomial=power).
 { apply fp32_exp_choice_squares_exact;try assumption;lia. }
 destruct (fp32_exp_six_power_profile argument polynomial power ArgumentFinite ArgumentRange Horner Squares)
  as [PowerFinite [_ PowerRange]].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Divide) as Inverse.
 destruct (fp32_exp_reciprocal_instantiation power inverse PowerRange Divide)
  as [InverseFinite [_ [InverseRange _]]].
 assert (NativeDivide:fp32_choice_binary choices 36 ComputeDivide 1065353216 power=inverse).
 { apply fp32_choice_binary_non_nan_exact;try assumption;apply fp32_finite_not_nan;assumption. }
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Negative) as NegativeValid.
 destruct (fp32_exp_final_small_square inverse negative_result InverseFinite
  ltac:(clear -InverseRange;unfold fp32_exp_inverse_floor in InverseRange;lra) Negative) as [NegativeFinite _].
 assert (NativeNegative:fp32_choice_binary choices 37 ComputeMultiply inverse inverse=negative_result).
 { apply fp32_choice_binary_non_nan_exact;try assumption;apply fp32_finite_not_nan;assumption. }
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Positive) as PositiveValid.
 assert (PositiveNotNaN:~floating_is_nan Binary32 positive_result).
 { destruct (fp32_exp_final_large_square power positive_result PowerFinite ltac:(clear -PowerRange;lra) Positive)
    as [[Finite _]|[Infinity _]].
   - apply fp32_finite_not_nan;assumption.
   - subst positive_result;vm_compute;discriminate. }
 assert (NativePositive:fp32_choice_binary choices 38 ComputeMultiply power power=positive_result).
 { apply fp32_choice_binary_non_nan_exact;assumption. }
 unfold fp32_exp_choice_core;rewrite NativeScale,NativeHorner,NativeSquares,NativeDivide,NativeNegative,NativePositive;reflexivity.
Qed.
Theorem fp32_exp_choice_eager_exact : forall choices raw,
 fp32_exp_choice_eager choices raw=fp32_exp_guarded raw.
Proof.
 intros choices raw;rewrite <-fp32_exp_eager_correct.
 unfold fp32_exp_choice_eager,fp32_exp_eager.
 destruct (floating_raw_validb Binary32 raw) eqn:Valid;[|reflexivity].
 apply floating_raw_validb_spec in Valid.
 destruct (fp32_exp_eager_core_defined (fp32_exp_magnitude raw) (fp32_exp_magnitude_valid raw))
  as [negative [positive [Core _]]];rewrite Core.
 destruct (fp32_exp_choice_core choices (fp32_exp_magnitude raw)) as [native_negative native_positive] eqn:NativeCore.
 assert (Guard:Z.ltb 2139095040 (fp32_exp_magnitude raw)=floating_nanb Binary32 raw).
 { unfold fp32_exp_magnitude;symmetry;apply fp32_exp_unsigned_nan_guard;assumption. }
 rewrite Guard.
 destruct (floating_nanb Binary32 raw) eqn:NaN;[reflexivity|].
 destruct (Z.leb (fp32_exp_magnitude raw) fp32_exp_tiny_cutoff) eqn:Tiny;[reflexivity|].
 apply Z.leb_gt in Tiny;unfold fp32_exp_tiny_cutoff in Tiny.
 destruct (Z.leb 2147483648 raw).
 - destruct (Z.leb 1120927744 (fp32_exp_magnitude raw)) eqn:Clip;[reflexivity|].
   apply Z.leb_gt in Clip.
   pose proof (fp32_exp_choice_core_exact choices (fp32_exp_magnitude raw) negative positive ltac:(lia) Core) as Equal.
   rewrite NativeCore in Equal;injection Equal as <- <-;reflexivity.
 - destruct (Z.leb 1118961664 (fp32_exp_magnitude raw)) eqn:Clip;[reflexivity|].
   apply Z.leb_gt in Clip.
   pose proof (fp32_exp_choice_core_exact choices (fp32_exp_magnitude raw) negative positive ltac:(lia) Core) as Equal.
   rewrite NativeCore in Equal;injection Equal as <- <-;reflexivity.
Qed.
