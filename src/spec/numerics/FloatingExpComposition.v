(** * Symmetric composition of the actual software exponential error factors. *)
From Stdlib Require Import Reals.Reals Lia Lra.
From Kcert.Spec.ir Require Import FloatingExpSoftware FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingExpApproximation FloatingExpCoefficients
 FloatingExpHorner FloatingExpSmall FloatingExpSquares FloatingExpReciprocal FloatingExpFinal FloatingExpBudget
 FloatingArithmetic FlocqBridge.
Open Scope R_scope.
Definition fp32_exp_round_lower:R := 1-fp32_exp_unit.
Definition fp32_exp_horner_factor:R := fp32_exp_round_lower^11*(1-fp32_exp_taylor_budget).
Lemma fp32_exp_round_lower_positive : 0<fp32_exp_round_lower.
Proof. unfold fp32_exp_round_lower;pose proof fp32_exp_unit_bounds;lra. Qed.
Lemma fp32_exp_symmetric_round_factors : 1+fp32_exp_unit<=/fp32_exp_round_lower.
Proof.
 pose proof fp32_exp_round_lower_positive as Positive.
 apply (Rmult_le_reg_r fp32_exp_round_lower);[assumption|rewrite Rinv_l by lra].
 unfold fp32_exp_round_lower;pose proof fp32_exp_unit_bounds;nra.
Qed.
Lemma fp32_exp_clipped_symmetric : forall value,0<=value ->
 fp32_exp_round_lower*value<=fp32_exp_clipped_round value<=value/fp32_exp_round_lower.
Proof.
 intros value Positive;pose proof (fp32_exp_clipped_round_relative _ Positive) as Bounds.
 split;[exact (proj1 Bounds)|].
 eapply Rle_trans;[exact (proj2 Bounds)|].
 unfold Rdiv;rewrite (Rmult_comm value (/fp32_exp_round_lower));apply Rmult_le_compat_r;[assumption|apply fp32_exp_symmetric_round_factors].
Qed.
Lemma paired_unit_powers : forall unit count,0<=unit<=1 ->
 0<=(1-unit)^count*(1+unit)^count<=1.
Proof.
 intros unit count Range;rewrite <-Rpow_mult_distr;apply unit_power_bounds;nra.
Qed.
Lemma fp32_exp_horner_factor_positive : 0<fp32_exp_horner_factor.
Proof.
 unfold fp32_exp_horner_factor;apply Rmult_lt_0_compat;
 [apply pow_lt;apply fp32_exp_round_lower_positive|unfold fp32_exp_taylor_budget;lra].
Qed.
Lemma fp32_exp_horner_upper_factor :
 (1+fp32_exp_unit)^11*(1+fp32_exp_taylor_budget)<=/fp32_exp_horner_factor.
Proof.
 pose proof fp32_exp_horner_factor_positive as Positive.
 apply (Rmult_le_reg_r fp32_exp_horner_factor);[assumption|rewrite Rinv_l by lra].
 unfold fp32_exp_horner_factor,fp32_exp_round_lower.
 replace ((1+fp32_exp_unit)^11*(1+fp32_exp_taylor_budget)*
   ((1-fp32_exp_unit)^11*(1-fp32_exp_taylor_budget))) with
   (((1-fp32_exp_unit)^11*(1+fp32_exp_unit)^11)*
    ((1-fp32_exp_taylor_budget)*(1+fp32_exp_taylor_budget))) by ring.
 pose proof (paired_unit_powers fp32_exp_unit 11 ltac:(clear;unfold fp32_exp_unit;lra)) as Pair.
 assert (Taylor:0<=(1-fp32_exp_taylor_budget)*(1+fp32_exp_taylor_budget)<=1)
   by (unfold fp32_exp_taylor_budget;lra).
 eapply Rle_trans with (1*((1-fp32_exp_taylor_budget)*(1+fp32_exp_taylor_budget))).
 - apply Rmult_le_compat_r;lra.
 - rewrite Rmult_1_l;apply Taylor.
Qed.
Theorem fp32_exp_horner_symmetric : forall argument result,
 reference_finite Binary32 (reference_from_bits Binary32 argument)=true ->
 0<=reference_real Binary32 (reference_from_bits Binary32 argument)<=13/16 ->
 fp32_exp_horner argument fp32_exp_coefficients=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 fp32_exp_horner_factor*exp (reference_real Binary32 (reference_from_bits Binary32 argument))<=
   reference_real Binary32 (reference_from_bits Binary32 result)<=
 exp (reference_real Binary32 (reference_from_bits Binary32 argument))/fp32_exp_horner_factor /\
 fp32_exp_round_lower<=reference_real Binary32 (reference_from_bits Binary32 result)<=7/2.
Proof.
 intros argument result Finite Range Computed.
 destruct (fp32_exp_horner_accuracy _ _ Finite Range Computed) as [Result [Envelope Static]].
 split;[assumption|split;[split;[exact (proj1 Envelope)|]|assumption]].
 eapply Rle_trans;[exact (proj2 Envelope)|].
 unfold Rdiv;rewrite (Rmult_comm
   (exp (reference_real Binary32 (reference_from_bits Binary32 argument))) (/fp32_exp_horner_factor));
 apply Rmult_le_compat_r;[left;apply exp_pos|].
 apply fp32_exp_horner_upper_factor.
Qed.
Lemma squaring_envelope_positive : forall factor count value,
 0<factor -> 0<value -> 0<squaring_envelope factor count value.
Proof.
 intros factor count;induction count;intros value Factor Value;[assumption|].
 cbn [squaring_envelope];repeat apply Rmult_lt_0_compat;auto.
Qed.
Lemma squaring_envelope_homogeneous : forall count factor value scale,
 squaring_envelope factor count (value*scale)=
 squaring_envelope factor count value*scale^(2^count)%nat.
Proof. intros;rewrite !squaring_envelope_closed,Rpow_mult_distr;ring. Qed.
Lemma squaring_envelope_inverse : forall count factor value,
 0<factor -> 0<value ->
 squaring_envelope (/factor) count (/value)=/squaring_envelope factor count value.
Proof.
 intros count;induction count;intros factor value Factor Value;[reflexivity|].
 cbn [squaring_envelope];rewrite IHcount by assumption.
 pose proof (squaring_envelope_positive factor count value Factor Value) as Previous.
 field;repeat split;lra.
Qed.
Theorem two_factor_squares_envelope : forall round lower upper count value initial_lower initial_upper,
 0<=lower -> 0<=upper -> 0<=initial_lower -> initial_lower<=value<=initial_upper ->
 (forall x,0<=x -> lower*x<=round x<=upper*x) ->
 0<=squaring_envelope lower count initial_lower /\
 squaring_envelope lower count initial_lower<=rounded_squares round count value<=
 squaring_envelope upper count initial_upper.
Proof.
 intros round lower upper count;induction count;intros value initial_lower initial_upper Lower Upper Positive Initial Rounding.
 - cbn;auto.
 - destruct (IHcount _ _ _ Lower Upper Positive Initial Rounding) as [PreviousPositive [PreviousLower PreviousUpper]].
   assert (ActualPositive:0<=rounded_squares round count value) by lra.
   assert (MaximumPositive:0<=squaring_envelope upper count initial_upper) by lra.
   assert (ProductPositive:0<=rounded_squares round count value*rounded_squares round count value)
     by (apply Rmult_le_pos;assumption).
   specialize (Rounding _ ProductPositive).
   assert (ProductLower:squaring_envelope lower count initial_lower*squaring_envelope lower count initial_lower<=
     rounded_squares round count value*rounded_squares round count value) by nra.
   assert (ProductUpper:rounded_squares round count value*rounded_squares round count value<=
     squaring_envelope upper count initial_upper*squaring_envelope upper count initial_upper) by nra.
   cbn [squaring_envelope rounded_squares];split;[apply Rmult_le_pos;[assumption|nra]|split].
   + eapply Rle_trans;[apply Rmult_le_compat_l;[assumption|exact ProductLower]|exact (proj1 Rounding)].
   + eapply Rle_trans;[exact (proj2 Rounding)|apply Rmult_le_compat_l;[assumption|exact ProductUpper]].
Qed.
Theorem fp32_exp_squares_symmetric : forall count value ideal factor,
 0<factor -> 0<=ideal -> factor*ideal<=value<=ideal/factor ->
 squaring_envelope fp32_exp_round_lower count factor*ideal^(2^count)%nat<=
   rounded_squares fp32_exp_clipped_round count value<=
 ideal^(2^count)%nat/squaring_envelope fp32_exp_round_lower count factor.
Proof.
 intros count value ideal factor Factor Ideal Initial.
 pose proof fp32_exp_round_lower_positive as Lower.
 assert (Rounding:forall x,0<=x -> fp32_exp_round_lower*x<=fp32_exp_clipped_round x<=
   (/fp32_exp_round_lower)*x).
 { intros x Positive;pose proof (fp32_exp_clipped_symmetric _ Positive) as Bound.
   destruct Bound as [Lo Hi];split;[assumption|].
   unfold Rdiv in Hi;rewrite (Rmult_comm x (/fp32_exp_round_lower)) in Hi;assumption. }
 destruct (two_factor_squares_envelope fp32_exp_clipped_round fp32_exp_round_lower
   (/fp32_exp_round_lower) count value (factor*ideal) (ideal/factor)
   ltac:(lra) ltac:(left;apply Rinv_0_lt_compat;assumption)
   ltac:(apply Rmult_le_pos;lra) Initial Rounding) as [Positive [Lo Hi]].
 rewrite squaring_envelope_homogeneous in Lo.
 replace (ideal/factor) with ((/factor)*ideal) in Hi by (unfold Rdiv;ring).
 rewrite squaring_envelope_homogeneous,squaring_envelope_inverse in Hi by assumption.
 split;[assumption|unfold Rdiv;rewrite Rmult_comm;assumption].
Qed.
Definition fp32_exp_six_factor:R := squaring_envelope fp32_exp_round_lower 6 fp32_exp_horner_factor.
Lemma fp32_exp_six_factor_positive : 0<fp32_exp_six_factor.
Proof.
 unfold fp32_exp_six_factor;apply squaring_envelope_positive;
 [apply fp32_exp_round_lower_positive|apply fp32_exp_horner_factor_positive].
Qed.
Lemma fp32_exp_six_factor_closed : fp32_exp_six_factor=
 fp32_exp_round_lower^767*(1-fp32_exp_taylor_budget)^64.
Proof.
 unfold fp32_exp_six_factor,fp32_exp_horner_factor;rewrite squaring_envelope_closed.
 change (fp32_exp_round_lower^63*((fp32_exp_round_lower^11*(1-fp32_exp_taylor_budget))^64)=
   fp32_exp_round_lower^767*(1-fp32_exp_taylor_budget)^64).
 rewrite Rpow_mult_distr,<-pow_mult,<-Rmult_assoc,<-pow_add;reflexivity.
Qed.
Lemma symmetric_final_factor : forall lower factor,
 lower*(lower*factor)^2=lower^3*factor^2.
Proof. intros;cbn [pow];ring. Qed.
Lemma fp32_exp_negative_factor_exact :
 fp32_exp_round_lower*(fp32_exp_round_lower*fp32_exp_six_factor)^2=fp32_exp_factor_lower.
Proof.
 rewrite symmetric_final_factor,fp32_exp_six_factor_closed,Rpow_mult_distr,<-!pow_mult.
 rewrite <-Rmult_assoc,<-pow_add.
 unfold fp32_exp_factor_lower,fp32_exp_round_lower;reflexivity.
Qed.
Lemma fp32_exp_positive_factor_covers :
 fp32_exp_factor_lower<=fp32_exp_round_lower*fp32_exp_six_factor^2.
Proof.
 rewrite <-fp32_exp_negative_factor_exact,symmetric_final_factor.
 apply Rmult_le_compat_r;[apply pow_le;left;apply fp32_exp_six_factor_positive|].
 pose proof fp32_exp_unit_bounds;unfold fp32_exp_round_lower;cbn [pow];nra.
Qed.
Theorem fp32_exp_six_power_profile : forall argument polynomial power,
 reference_finite Binary32 (reference_from_bits Binary32 argument)=true ->
 0<=reference_real Binary32 (reference_from_bits Binary32 argument)<=13/16 ->
 fp32_exp_horner argument fp32_exp_coefficients=Some polynomial ->
 fp32_exp_squares 6 polynomial=Some power ->
 reference_finite Binary32 (reference_from_bits Binary32 power)=true /\
 fp32_exp_six_factor*(exp (reference_real Binary32 (reference_from_bits Binary32 argument)))^64<=
  reference_real Binary32 (reference_from_bits Binary32 power)<=
 (exp (reference_real Binary32 (reference_from_bits Binary32 argument)))^64/fp32_exp_six_factor /\
 1/2<=reference_real Binary32 (reference_from_bits Binary32 power)<=fp32_exp_power_ceiling.
Proof.
 intros argument polynomial power Finite Range Horner Squares.
 destruct (fp32_exp_horner_symmetric _ _ Finite Range Horner) as [PolynomialFinite [PolynomialAccuracy PolynomialRange]].
 destruct (fp32_exp_squares_instantiation 6 polynomial power ltac:(lia) PolynomialFinite PolynomialRange Squares)
  as [PowerFinite [PowerExact PowerRange]].
 pose proof (fp32_exp_squares_symmetric 6
   (reference_real Binary32 (reference_from_bits Binary32 polynomial))
   (exp (reference_real Binary32 (reference_from_bits Binary32 argument))) fp32_exp_horner_factor
   fp32_exp_horner_factor_positive ltac:(left;apply exp_pos) PolynomialAccuracy) as Accuracy.
 rewrite <-PowerExact in Accuracy.
 change (fp32_exp_six_factor*(exp (reference_real Binary32 (reference_from_bits Binary32 argument)))^64<=
  reference_real Binary32 (reference_from_bits Binary32 power)<=
  (exp (reference_real Binary32 (reference_from_bits Binary32 argument)))^64/fp32_exp_six_factor) in Accuracy.
 auto.
Qed.
Lemma symmetric_square_interval : forall factor ideal value,
 0<factor -> 0<=ideal -> factor*ideal<=value<=ideal/factor ->
 factor^2*ideal^2<=value*value<=ideal^2/factor^2.
Proof.
 intros factor ideal value Factor Ideal Range.
 assert (ValuePositive:0<=value) by (assert (0<=factor*ideal) by (apply Rmult_le_pos;lra);lra).
 assert (MaximumPositive:0<=ideal/factor) by (unfold Rdiv;apply Rmult_le_pos;[assumption|left;apply Rinv_0_lt_compat;assumption]).
 pose proof (pow_incr (factor*ideal) value 2 ltac:(split;[apply Rmult_le_pos;lra|lra])) as Lower.
 pose proof (pow_incr value (ideal/factor) 2 ltac:(lra)) as Upper.
 rewrite Rpow_mult_distr in Lower.
 unfold Rdiv in Upper;rewrite Rpow_mult_distr,pow_inv in Upper.
 replace (value*value) with (value^2) by (cbn [pow];ring);split;assumption.
Qed.
Lemma fp32_exp_round_symmetric_absolute : forall value actual absolute,
 0<=value -> Rabs (actual-value)<=fp32_exp_unit*value+absolute ->
 fp32_exp_round_lower*value-absolute<=actual<=value/fp32_exp_round_lower+absolute.
Proof.
 intros value actual absolute Positive Error.
 assert (Difference: -(fp32_exp_unit*value+absolute)<=actual-value<=fp32_exp_unit*value+absolute).
 { destruct (Rcase_abs (actual-value));rewrite ?Rabs_left,?Rabs_right in Error by lra;lra. }
 split;[unfold fp32_exp_round_lower;nra|].
 assert (Scale:(1+fp32_exp_unit)*value<=value/fp32_exp_round_lower).
 { unfold Rdiv;rewrite (Rmult_comm value (/fp32_exp_round_lower));apply Rmult_le_compat_r;
   [assumption|apply fp32_exp_symmetric_round_factors]. }
 lra.
Qed.
Theorem fp32_exp_final_symmetric_envelope : forall factor ideal value actual absolute,
 0<factor -> 0<=ideal -> factor*ideal<=value<=ideal/factor ->
 Rabs (actual-value*value)<=fp32_exp_unit*(value*value)+absolute ->
 (fp32_exp_round_lower*factor^2)*ideal^2-absolute<=actual<=
 ideal^2/(fp32_exp_round_lower*factor^2)+absolute.
Proof.
 intros factor ideal value actual absolute Factor Ideal Initial Error.
 destruct (symmetric_square_interval factor ideal value Factor Ideal Initial) as [ProductLower ProductUpper].
 assert (ProductPositive:0<=value*value) by nra.
 destruct (fp32_exp_round_symmetric_absolute _ _ _ ProductPositive Error) as [RoundedLower RoundedUpper].
 pose proof fp32_exp_round_lower_positive as Lower.
 assert (Lo:fp32_exp_round_lower*(factor^2*ideal^2)<=fp32_exp_round_lower*(value*value))
  by (apply Rmult_le_compat_l;lra).
 assert (Hi:(value*value)/fp32_exp_round_lower<=(ideal^2/factor^2)/fp32_exp_round_lower).
 { unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;assumption|assumption]. }
 replace ((ideal^2/factor^2)/fp32_exp_round_lower) with
   (ideal^2/(fp32_exp_round_lower*factor^2)) in Hi by (field;split;lra).
 split;[nra|lra].
Qed.
Lemma weaken_symmetric_envelope : forall weaker stronger ideal actual absolute,
 0<weaker -> weaker<=stronger -> 0<=ideal ->
 stronger*ideal-absolute<=actual<=ideal/stronger+absolute ->
 weaker*ideal-absolute<=actual<=ideal/weaker+absolute.
Proof.
 intros weaker stronger ideal actual absolute Positive Order Ideal Range.
 assert (Lo:weaker*ideal<=stronger*ideal) by (apply Rmult_le_compat_r;assumption).
 assert (Hi:ideal/stronger<=ideal/weaker).
 { unfold Rdiv;apply Rmult_le_compat_l;[assumption|apply Rinv_le_contravar;assumption]. }
 lra.
Qed.
Lemma reciprocal_symmetric_interval : forall lower factor ideal value actual,
 0<lower -> 0<factor -> 0<ideal -> factor*ideal<=value<=ideal/factor ->
 lower/value<=actual<=(/lower)/value ->
 (lower*factor)*(/ideal)<=actual<= (/ideal)/(lower*factor).
Proof.
 intros lower factor ideal value actual Lower Factor Ideal Range Rounded.
 assert (ValuePositive:0<value) by (assert (0<factor*ideal) by (apply Rmult_lt_0_compat;assumption);lra).
 assert (Lo:factor/ideal<=/value).
 { replace (factor/ideal) with (/(ideal/factor)) by (field;lra).
   apply Rinv_le_contravar;lra. }
 assert (Hi:/value<=/(factor*ideal)).
 { apply Rinv_le_contravar;[apply Rmult_lt_0_compat;assumption|lra]. }
 assert (LoScaled:lower*(factor/ideal)<=lower* /value) by (apply Rmult_le_compat_l;lra).
 assert (HiScaled:(/lower)* /value<=(/lower)* /(factor*ideal))
   by (apply Rmult_le_compat_l;[left;apply Rinv_0_lt_compat;assumption|assumption]).
 unfold Rdiv in Rounded.
 replace (lower*(factor/ideal)) with ((lower*factor)* /ideal) in LoScaled by (unfold Rdiv;ring).
 replace ((/lower)* /(factor*ideal)) with ((/ideal)/(lower*factor)) in HiScaled by (field;repeat split;lra).
 lra.
Qed.
Lemma inverse_square_exp : forall value,(/((exp value)^64))^2=exp(-128*value).
Proof.
 intros value;rewrite pow_inv,<-pow_mult.
 change (/((exp value)^128)=exp(-128*value)).
 rewrite <-(exp_natural_multiple value 128).
 replace (INR 128) with (128:R) by (cbn;ring).
 replace (-128*value) with (-(128*value)) by ring;rewrite exp_Ropp;reflexivity.
Qed.
Theorem fp32_exp_negative_trace_accuracy : forall argument polynomial power inverse result,
 reference_finite Binary32 (reference_from_bits Binary32 argument)=true ->
 0<=reference_real Binary32 (reference_from_bits Binary32 argument)<=13/16 ->
 fp32_exp_horner argument fp32_exp_coefficients=Some polynomial ->
 fp32_exp_squares 6 polynomial=Some power ->
 floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 power=Some inverse ->
 floating_compute_binary Binary32 NearestEven ComputeMultiply inverse inverse=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 Rabs (reference_real Binary32 (reference_from_bits Binary32 result)-
   exp(-128*reference_real Binary32 (reference_from_bits Binary32 argument)))<=
 fp32_exp_relative_budget*exp(-128*reference_real Binary32 (reference_from_bits Binary32 argument))+
 fp32_exp_subnormal_error.
Proof.
 intros argument polynomial power inverse result Finite Range Horner Squares Divide Multiply.
 destruct (fp32_exp_six_power_profile _ _ _ Finite Range Horner Squares)
   as [PowerFinite [PowerAccuracy PowerRange]].
 destruct (fp32_exp_reciprocal_instantiation _ _ PowerRange Divide)
   as [InverseFinite [InverseExact [InverseRange InverseAccuracy]]].
 assert (InversePositive:0<=reference_real Binary32 (reference_from_bits Binary32 inverse)).
 { clear -InverseRange;unfold fp32_exp_inverse_floor in InverseRange;lra. }
 destruct (fp32_exp_final_small_square inverse result InverseFinite ltac:(clear -InversePositive InverseRange;lra) Multiply)
   as [ResultFinite [ResultExact ResultError]].
 assert (Rounded:(fp32_exp_round_lower)/reference_real Binary32 (reference_from_bits Binary32 power)<=
     reference_real Binary32 (reference_from_bits Binary32 inverse)<=
     (/fp32_exp_round_lower)/reference_real Binary32 (reference_from_bits Binary32 power)).
 { split;[exact (proj1 InverseAccuracy)|].
   eapply Rle_trans;[exact (proj2 InverseAccuracy)|].
   unfold Rdiv;apply Rmult_le_compat_r;
   [left;apply Rinv_0_lt_compat;clear -PowerRange;lra|apply fp32_exp_symmetric_round_factors]. }
 pose proof (reciprocal_symmetric_interval fp32_exp_round_lower fp32_exp_six_factor
   ((exp (reference_real Binary32 (reference_from_bits Binary32 argument)))^64)
   (reference_real Binary32 (reference_from_bits Binary32 power))
   (reference_real Binary32 (reference_from_bits Binary32 inverse))
   fp32_exp_round_lower_positive fp32_exp_six_factor_positive
   ltac:(apply pow_lt;apply exp_pos) PowerAccuracy Rounded) as InverseProfile.
 assert (Factor:0<fp32_exp_round_lower*fp32_exp_six_factor)
   by (apply Rmult_lt_0_compat;[apply fp32_exp_round_lower_positive|apply fp32_exp_six_factor_positive]).
 pose proof (fp32_exp_final_symmetric_envelope (fp32_exp_round_lower*fp32_exp_six_factor)
   (/((exp (reference_real Binary32 (reference_from_bits Binary32 argument)))^64))
   (reference_real Binary32 (reference_from_bits Binary32 inverse))
   (reference_real Binary32 (reference_from_bits Binary32 result)) fp32_exp_subnormal_error
   Factor ltac:(left;apply Rinv_0_lt_compat;apply pow_lt;apply exp_pos) InverseProfile ResultError) as Envelope.
 rewrite fp32_exp_negative_factor_exact,inverse_square_exp in Envelope.
 split;[assumption|apply fp32_exp_envelope_error;[left;apply exp_pos|assumption]].
Qed.
Lemma positive_square_exp : forall value,((exp value)^64)^2=exp(128*value).
Proof.
 intros value;rewrite <-pow_mult.
 change ((exp value)^128=exp(128*value)).
 rewrite <-(exp_natural_multiple value 128).
 replace (INR 128) with (128:R) by (cbn;ring);reflexivity.
Qed.
Lemma symmetric_overflow_window : forall factor threshold ideal actual,
 0<factor -> threshold<=actual -> actual<=ideal/factor -> threshold*factor<=ideal.
Proof.
 intros factor threshold ideal actual Positive Lower Upper.
 assert (Scaled:actual*factor<=(ideal/factor)*factor) by (apply Rmult_le_compat_r;lra).
 replace ((ideal/factor)*factor) with ideal in Scaled by (field;lra).
 eapply Rle_trans;[apply Rmult_le_compat_r;[lra|exact Lower]|exact Scaled].
Qed.
Theorem fp32_exp_positive_trace_accuracy : forall argument polynomial power result,
 reference_finite Binary32 (reference_from_bits Binary32 argument)=true ->
 0<=reference_real Binary32 (reference_from_bits Binary32 argument)<=13/16 ->
 fp32_exp_horner argument fp32_exp_coefficients=Some polynomial ->
 fp32_exp_squares 6 polynomial=Some power ->
 floating_compute_binary Binary32 NearestEven ComputeMultiply power power=Some result ->
 (reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  Rabs (reference_real Binary32 (reference_from_bits Binary32 result)-
    exp(128*reference_real Binary32 (reference_from_bits Binary32 argument)))<=
  fp32_exp_relative_budget*exp(128*reference_real Binary32 (reference_from_bits Binary32 argument))) \/
 (result=2139095040%Z /\ 340282366920938463463374607431768211456*fp32_exp_factor_lower<=
    exp(128*reference_real Binary32 (reference_from_bits Binary32 argument))).
Proof.
 intros argument polynomial power result Finite Range Horner Squares Multiply.
 destruct (fp32_exp_six_power_profile _ _ _ Finite Range Horner Squares)
   as [PowerFinite [PowerAccuracy PowerRange]].
 pose proof (fp32_exp_final_normal_error (reference_real Binary32 (reference_from_bits Binary32 power))
   ltac:(clear -PowerRange;lra)) as RoundedError.
 pose proof (fp32_exp_final_symmetric_envelope fp32_exp_six_factor
   ((exp (reference_real Binary32 (reference_from_bits Binary32 argument)))^64)
   (reference_real Binary32 (reference_from_bits Binary32 power))
   (reference_round Binary32 NearestEven
     (reference_real Binary32 (reference_from_bits Binary32 power)*
      reference_real Binary32 (reference_from_bits Binary32 power))) 0
   fp32_exp_six_factor_positive ltac:(left;apply pow_lt;apply exp_pos) PowerAccuracy
   ltac:(rewrite Rplus_0_r;exact RoundedError)) as Envelope.
 rewrite positive_square_exp in Envelope;rewrite Rminus_0_r,Rplus_0_r in Envelope.
 assert (Weakened:fp32_exp_factor_lower*
   exp(128*reference_real Binary32 (reference_from_bits Binary32 argument))<=
   reference_round Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 power)*
     reference_real Binary32 (reference_from_bits Binary32 power))<=
   exp(128*reference_real Binary32 (reference_from_bits Binary32 argument))/fp32_exp_factor_lower).
 { pose proof (weaken_symmetric_envelope fp32_exp_factor_lower
    (fp32_exp_round_lower*fp32_exp_six_factor^2)
    (exp(128*reference_real Binary32 (reference_from_bits Binary32 argument)))
    (reference_round Binary32 NearestEven
     (reference_real Binary32 (reference_from_bits Binary32 power)*
      reference_real Binary32 (reference_from_bits Binary32 power))) 0
    fp32_exp_factor_positive fp32_exp_positive_factor_covers ltac:(left;apply exp_pos)) as Weak.
   repeat rewrite Rminus_0_r in Weak;repeat rewrite Rplus_0_r in Weak;apply Weak;exact Envelope. }
 destruct (fp32_exp_final_large_square power result PowerFinite ltac:(clear -PowerRange;lra) Multiply)
   as [[ResultFinite [Exact Error]]|[Infinity Overflow]].
 - left;split;[assumption|rewrite Exact].
   pose proof (fp32_exp_envelope_error
    (exp(128*reference_real Binary32 (reference_from_bits Binary32 argument)))
    (reference_round Binary32 NearestEven
     (reference_real Binary32 (reference_from_bits Binary32 power)*
      reference_real Binary32 (reference_from_bits Binary32 power))) 0
    ltac:(left;apply exp_pos)) as Accuracy.
   repeat rewrite Rminus_0_r in Accuracy;repeat rewrite Rplus_0_r in Accuracy;apply Accuracy;assumption.
 - right;split;[assumption|].
   eapply symmetric_overflow_window;[apply fp32_exp_factor_positive|exact Overflow|apply Weakened].
Qed.
