(** * Mathematical soundness of compiled first-order software-profile data. *)
From Stdlib Require Import Reals.Reals Lists.List ZArith.ZArith Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingSoftware FloatingExpGuarded.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingExpCoupling
 FloatingExpBudget FloatingExpSmall FloatingExpFinal FloatingExpHorner FloatingExpApproxBound FloatingDivApproxBound
 FloatingApproxRounding FloatingLogAccuracy FloatingErfFunction FloatingErfAccuracy.
Import ListNotations.
Open Scope R_scope.
Definition software_error_factor_real factor :=
 (IZR (software_factor_numerator factor)/IZR (software_factor_denominator factor))^(software_factor_power factor).
Definition software_overflow_factor_real contract :=
 fold_right Rmult 1 (map software_error_factor_real (software_contract_overflow_factors contract)).
Definition software_scalar_contract_relative contract :=
 IZR (software_contract_relative_numerator contract)/IZR (software_contract_relative_denominator contract).
(** Exponential contracts: the finite outcome with an additive term, or the
    overflow class. Logarithm contracts: on the open domain, a finite result
    within the relative error and no additive term. Error function contracts:
    for every finite input, a finite result within the relative error of
    [|erf x|] plus the additive term. *)
Definition software_scalar_contract_bound contract raw result : Prop :=
 match software_contract_reference contract with
 | SoftwareReferenceExp=>
 (reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  Rabs (fp32_word_real result-exp(fp32_word_real raw))<=
   (IZR (software_contract_relative_numerator contract)/IZR (software_contract_relative_denominator contract))*
    exp(fp32_word_real raw)+bpow radix2 (software_contract_absolute_power contract)) \/
 (result=2139095040%Z /\ bpow radix2 (software_contract_overflow_power contract)*
    software_overflow_factor_real contract<=exp(fp32_word_real raw))
 | SoftwareReferenceLog=>0<fp32_word_real raw ->
  reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  Rabs (fp32_word_real result-ln (fp32_word_real raw))<=
   software_scalar_contract_relative contract*Rabs (ln (fp32_word_real raw))
 | SoftwareReferenceLog1p=> -1<fp32_word_real raw ->
  reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  Rabs (fp32_word_real result-ln (1+fp32_word_real raw))<=
   software_scalar_contract_relative contract*Rabs (ln (1+fp32_word_real raw))
 | SoftwareReferenceErf=>
  reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  Rabs (fp32_word_real result-erf (fp32_word_real raw))<=
   software_scalar_contract_relative contract*Rabs (erf (fp32_word_real raw))+
   bpow radix2 (software_contract_absolute_power contract) end.
Lemma software_exp_contract_factor :
 software_overflow_factor_real (declared_software_scalar_contract SoftwareFP32ExpV2)=fp32_exp_factor_lower.
Proof.
 change ((16777215/16777216)^1537*((49999999/50000000)^128*1)=fp32_exp_factor_lower).
 replace (16777215/16777216) with (1-fp32_exp_unit) by (unfold fp32_exp_unit;field).
 replace (49999999/50000000) with (1-fp32_exp_taylor_budget) by (unfold fp32_exp_taylor_budget;field).
 rewrite Rmult_1_r;reflexivity.
Qed.
Lemma software_exp_contract_bound : forall raw result,
 software_scalar_contract_bound (declared_software_scalar_contract SoftwareFP32ExpV2) raw result <->
 fp32_exp_scalar_bound raw result.
Proof.
 intros raw result;unfold software_scalar_contract_bound.
 rewrite software_exp_contract_factor.
 change (fp32_exp_scalar_bound raw result<->fp32_exp_scalar_bound raw result);tauto.
Qed.
Lemma software_exp_approx_contract_bound : forall raw result,
 software_scalar_contract_bound (declared_software_scalar_contract SoftwareFP32ExpApproxV1) raw result <->
 ((reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
   Rabs (fp32_word_real result-exp (fp32_word_real raw))<=
    /1048576*exp (fp32_word_real raw)+bpow radix2 (-125)%Z) \/
  (result=2139095040%Z /\ 340282366920938463463374607431768211456<=exp (fp32_word_real raw))).
Proof.
 intros raw result;unfold software_scalar_contract_bound,software_overflow_factor_real.
 cbn [declared_software_scalar_contract software_contract_relative_numerator software_contract_relative_denominator
  software_contract_absolute_power software_contract_overflow_power software_contract_overflow_factors map fold_right
  software_contract_reference].
 replace (IZR 1/IZR 1048576) with (/1048576) by (cbn;field).
 change (bpow radix2 128) with 340282366920938463463374607431768211456.
 rewrite Rmult_1_r;tauto.
Qed.
Theorem declared_software_scalar_contract_sound : forall algorithm raw result,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 floating_software_compute algorithm raw=Some result ->
 software_scalar_contract_bound (declared_software_scalar_contract algorithm) raw result.
Proof.
 intros [] raw result Valid Finite Computed.
 - apply software_exp_contract_bound;apply fp32_exp_guarded_finite_accuracy;assumption.
 - apply software_exp_approx_contract_bound;apply fp32_exp_approx_finite_accuracy;assumption.
 - intros Positive;unfold software_scalar_contract_relative;cbn [declared_software_scalar_contract
    software_contract_relative_numerator software_contract_relative_denominator].
   replace (IZR 1/IZR 2097152) with (/2097152) by (cbn;field).
   apply fp32_log_approx_finite_accuracy;assumption.
 - intros Above;unfold software_scalar_contract_relative;cbn [declared_software_scalar_contract
    software_contract_relative_numerator software_contract_relative_denominator].
   replace (IZR 1/IZR 1048576) with (/1048576) by (cbn;field).
   apply fp32_log1p_approx_finite_accuracy;assumption.
 - unfold software_scalar_contract_bound,software_scalar_contract_relative;cbn [declared_software_scalar_contract
    software_contract_reference software_contract_relative_numerator software_contract_relative_denominator
    software_contract_absolute_power].
   replace (IZR 1/IZR 4194304) with (/4194304) by (cbn;field).
   apply fp32_erf_approx_finite_accuracy;assumption.
Qed.

(** Binary declared arithmetic: the scalar outcome on the stated operand domain. *)
Definition software_binary_overflow_factor_real contract :=
 fold_right Rmult 1 (map software_error_factor_real (software_binary_overflow_factors contract)).
Definition software_binary_contract_bound contract numerator divisor result : Prop :=
 reference_finite Binary32 (reference_from_bits Binary32 numerator)=true ->
 reference_finite Binary32 (reference_from_bits Binary32 divisor)=true ->
 bpow radix2 (software_binary_divisor_lower_power contract)<=Rabs (fp32_word_real divisor)<
  bpow radix2 (software_binary_divisor_upper_power contract) ->
 (reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  Rabs (fp32_word_real result-fp32_word_real numerator/fp32_word_real divisor)<=
   (IZR (software_binary_relative_numerator contract)/IZR (software_binary_relative_denominator contract))*
    Rabs (fp32_word_real numerator/fp32_word_real divisor)+bpow radix2 (software_binary_absolute_power contract)) \/
 ((result=2139095040%Z \/ result=4286578688%Z) /\
  bpow radix2 (software_binary_overflow_power contract)*software_binary_overflow_factor_real contract<=
   Rabs (fp32_word_real numerator/fp32_word_real divisor)).
Lemma software_div_divisor_range : forall divisor,
 floating_raw_valid Binary32 divisor -> reference_finite Binary32 (reference_from_bits Binary32 divisor)=true ->
 bpow radix2 (-126)<=Rabs (fp32_word_real divisor)<bpow radix2 125 -> diva_in_range divisor.
Proof.
 intros divisor Valid Finite Range;unfold diva_in_range.
 destruct (fp32_signed_magnitude_reference divisor Valid Finite) as [Magnitude [_ [_ Absolute]]].
 rewrite <-Absolute in Range.
 destruct (fp32_normal_word_real 1 0 ltac:(lia) ltac:(lia)) as [_ Low].
 destruct (fp32_normal_word_real 252 0 ltac:(lia) ltac:(lia)) as [_ High].
 change (IZR (8388608+0)*bpow radix2 (1-150)) with (bpow radix2 23*bpow radix2 (1-150)) in Low.
 change (IZR (8388608+0)*bpow radix2 (252-150)) with (bpow radix2 23*bpow radix2 (252-150)) in High.
 rewrite <-bpow_plus in Low,High.
 replace (23+(1-150))%Z with (-126)%Z in Low by lia;replace (23+(252-150))%Z with 125%Z in High by lia.
 split.
 - destruct (Z_lt_le_dec (divisor mod 2147483648) 8388608) as [Less|Done];[exfalso|exact Done].
   pose proof (fp32_positive_real_increasing (divisor mod 2147483648) (1*8388608+0) ltac:(lia)) as Order.
   rewrite Low in Order;lra.
 - destruct (Z_lt_le_dec (divisor mod 2147483648) 2113929216) as [Done|More];[exact Done|exfalso].
   pose proof (fp32_positive_real_nondecreasing (252*8388608+0) (divisor mod 2147483648) ltac:(lia)) as Order.
   rewrite High in Order;lra.
Qed.
Theorem declared_software_binary_contract_sound : forall algorithm numerator divisor result,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 floating_software_binary_compute algorithm numerator divisor=Some result ->
 software_binary_contract_bound (declared_software_binary_contract algorithm) numerator divisor result.
Proof.
 intros [] numerator divisor result Numerator Divisor Computed NumeratorFinite DivisorFinite Range.
 cbn [declared_software_binary_contract software_binary_divisor_lower_power software_binary_divisor_upper_power] in Range.
 pose proof (fp32_div_approx_finite_accuracy numerator divisor result Numerator Divisor NumeratorFinite
  (software_div_divisor_range divisor Divisor DivisorFinite Range) Computed) as Bound.
 unfold fp32_div_scalar_bound in Bound.
 unfold software_binary_overflow_factor_real,software_error_factor_real.
 cbn [declared_software_binary_contract software_binary_relative_numerator software_binary_relative_denominator
  software_binary_absolute_power software_binary_overflow_power software_binary_overflow_factors map fold_right
  software_factor_numerator software_factor_denominator software_factor_power].
 replace (IZR 1/IZR 2097152) with (/2097152) by (cbn;field).
 change (bpow radix2 128) with 340282366920938463463374607431768211456.
 replace ((IZR 2097151/IZR 2097152)^1*1) with (2097151/2097152) by (cbn;field).
 exact Bound.
Qed.
