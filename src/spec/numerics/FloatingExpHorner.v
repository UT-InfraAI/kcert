(** * Actual FP32 Horner instantiation for the software exponential.
    Clipped mathematical rounding is used only for analysis. Equality with the
    real FP32 arithmetic is proved on every reached normal intermediate. *)
From Stdlib Require Import Reals.Reals Lists.List Arith.Factorial Lra.
From Kcert.Spec.ir Require Import FloatingExpSoftware FloatingCompute.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpApproximation FloatingExpCoefficients
 FloatingRounding FloatingArithmetic FloatingComputeBridge FloatingUnits FlocqBridge.
Import ListNotations.
Open Scope R_scope.
Theorem exact_horner_is_taylor : forall x,
 positive_horner x fp32_exp_exact_coefficients=exp_polynomial x 10.
Proof.
 intros x;unfold fp32_exp_exact_coefficients,exp_polynomial,exp_term.
 cbn [map seq positive_horner sum_f_R0 pow];ring.
Qed.
Theorem candidate_horner_exp_envelope : forall round reduced,
 0<=reduced<=13/16 ->
 (forall value,0<=value -> (1-1/16777216)*value<=round value<=(1+1/16777216)*value) ->
 (1-1/16777216)^11*(1-1/50000000)*exp reduced<=
 rounded_horner round reduced fp32_exp_reference_coefficients<=
 (1+1/16777216)^11*(1+1/50000000)*exp reduced.
Proof.
 intros round reduced Range Rounding.
 pose proof (positive_rounded_horner_envelope round (1/16777216) reduced
  fp32_exp_exact_coefficients fp32_exp_reference_coefficients
  ltac:(lra) ltac:(lra) Rounding fp32_exp_coefficients_coupled) as Envelope.
 rewrite exact_horner_is_taylor in Envelope.
 change ((1-1/16777216)^11*exp_polynomial reduced 10<=
  rounded_horner round reduced fp32_exp_reference_coefficients<=
  (1+1/16777216)^11*exp_polynomial reduced 10) in Envelope.
 pose proof (exp_degree_ten_reduced_remainder reduced Range) as Error.
 assert (Difference: -1/50000000<=exp reduced-exp_polynomial reduced 10<=1/50000000).
 { destruct (Rcase_abs (exp reduced-exp_polynomial reduced 10)) as [Negative|Positive];
   rewrite ?Rabs_left,?Rabs_right in Error by lra;lra. }
 pose proof (exp_ineq1_le reduced) as Exponential.
 assert (LowerPositive:0<=(1-1/16777216)^11) by (apply pow_le;lra).
 assert (UpperPositive:0<=(1+1/16777216)^11) by (apply pow_le;lra).
 assert (PolynomialLower:(1-1/50000000)*exp reduced<=exp_polynomial reduced 10) by nra.
 assert (PolynomialUpper:exp_polynomial reduced 10<=(1+1/50000000)*exp reduced) by nra.
 split.
 - replace ((1-1/16777216)^11*(1-1/50000000)*exp reduced)
    with ((1-1/16777216)^11*((1-1/50000000)*exp reduced)) by ring.
   eapply Rle_trans with ((1-1/16777216)^11*exp_polynomial reduced 10);
    [apply Rmult_le_compat_l;assumption|exact (proj1 Envelope)].
 - replace ((1+1/16777216)^11*(1+1/50000000)*exp reduced)
    with ((1+1/16777216)^11*((1+1/50000000)*exp reduced)) by ring.
   eapply Rle_trans with ((1+1/16777216)^11*exp_polynomial reduced 10);
    [exact (proj2 Envelope)|apply Rmult_le_compat_l;assumption].
Qed.
Lemma one_minus_power_lower : forall unit count,0<=unit<=1 ->
 1-INR count*unit<=(1-unit)^count.
Proof.
 intros unit count Range;induction count.
 - cbn;lra.
 - rewrite S_INR;cbn [pow].
   pose proof (pos_INR count) as Count.
   assert (Mult:(1-unit)*(1-INR count*unit)<=(1-unit)*(1-unit)^count)
    by (apply Rmult_le_compat_l;[lra|assumption]).
   assert (Square:0<=INR count*unit*unit) by (repeat apply Rmult_le_pos;lra).
   nra.
Qed.
Lemma one_plus_power_upper : forall unit count,0<=unit -> INR count*unit<1 ->
 (1+unit)^count<=/(1-INR count*unit).
Proof.
 intros unit count Positive;induction count;intros Small.
 - cbn;replace (1-0*unit) with 1 by ring;rewrite Rinv_1;lra.
 - rewrite S_INR in Small;cbn [pow];rewrite S_INR.
   pose proof (pos_INR count) as Count.
   assert (Previous:INR count*unit<1) by nra.
   assert (D:0<1-INR count*unit) by lra.
   assert (Next:0<1-(INR count+1)*unit) by lra.
   eapply Rle_trans;[apply Rmult_le_compat_l;[lra|apply IHcount;assumption]|].
   apply (Rmult_le_reg_r ((1-INR count*unit)*(1-(INR count+1)*unit))).
   + apply Rmult_lt_0_compat;assumption.
   + replace ((1+unit)*/(1-INR count*unit)*((1-INR count*unit)*(1-(INR count+1)*unit)))
      with ((1+unit)*(1-(INR count+1)*unit)) by (field;lra).
     replace (/(1-(INR count+1)*unit)*((1-INR count*unit)*(1-(INR count+1)*unit)))
      with (1-INR count*unit) by (field;lra).
     assert (Square:0<=(INR count+1)*unit*unit) by (repeat apply Rmult_le_pos;lra).
     nra.
Qed.
Definition fp32_exp_unit:R := 1/16777216.
Definition fp32_exp_normal_floor:R := bpow radix2 (-126)%Z.
Definition fp32_exp_clipped_round value :=
 if Rle_dec fp32_exp_normal_floor value then reference_round Binary32 NearestEven value else value.
Lemma fp32_exp_unit_bounds : 0<=fp32_exp_unit<1/2.
Proof. unfold fp32_exp_unit;lra. Qed.
Lemma fp32_exp_unit_bpow : fp32_exp_unit=bpow radix2 (-24)%Z.
Proof. unfold fp32_exp_unit,Rdiv;rewrite Rmult_1_l;reflexivity. Qed.
Lemma fp32_exp_normal_floor_bounds : 0<fp32_exp_normal_floor /\ fp32_exp_normal_floor<=1/8388608.
Proof.
 unfold fp32_exp_normal_floor.
 change (0</85070591730234615865843651857942052864 /\
 /85070591730234615865843651857942052864<=1/8388608);lra.
Qed.
Lemma fp32_exp_round_normal_bounds : forall value,
 fp32_exp_normal_floor<=value ->
 (1-fp32_exp_unit)*value<=reference_round Binary32 NearestEven value<=(1+fp32_exp_unit)*value.
Proof.
 intros value Normal.
 pose proof fp32_exp_normal_floor_bounds as [Positive Small].
 assert (Nonnegative:0<=value) by lra.
 pose proof (reference_nearest_normal_error Binary32 value) as Error.
 change (fp32_exp_normal_floor<=Rabs value ->
 Rabs (reference_round Binary32 NearestEven value-value)<=bpow radix2 (-24)%Z*Rabs value) in Error.
 rewrite <-fp32_exp_unit_bpow in Error.
 rewrite Rabs_pos_eq in Error by assumption;specialize (Error Normal).
 destruct (Rcase_abs (reference_round Binary32 NearestEven value-value)) as [Negative|PositiveResult];
 rewrite ?Rabs_left,?Rabs_right in Error by lra;nra.
Qed.
Lemma fp32_exp_clipped_round_relative : forall value,0<=value ->
 (1-fp32_exp_unit)*value<=fp32_exp_clipped_round value<=(1+fp32_exp_unit)*value.
Proof.
 intros value Positive;unfold fp32_exp_clipped_round;destruct (Rle_dec fp32_exp_normal_floor value).
 - apply fp32_exp_round_normal_bounds;assumption.
 - pose proof fp32_exp_unit_bounds;nra.
Qed.
Lemma fp32_exp_clipped_round_normal : forall value,fp32_exp_normal_floor<=value ->
 fp32_exp_clipped_round value=reference_round Binary32 NearestEven value.
Proof. intros;unfold fp32_exp_clipped_round;destruct Rle_dec;[reflexivity|contradiction]. Qed.
Definition fp32_exp_coefficient_domain raw :=
 reference_finite Binary32 (reference_from_bits Binary32 raw)=true /\
 1/8388608<=reference_real Binary32 (reference_from_bits Binary32 raw)<=1.
Lemma fp32_exp_coefficient_domains : Forall fp32_exp_coefficient_domain fp32_exp_coefficients.
Proof.
 unfold fp32_exp_coefficients.
 apply Forall_cons;[unfold fp32_exp_coefficient_domain;split;[vm_compute;reflexivity|rewrite exp_coefficient_value_0;lra]|].
 apply Forall_cons;[unfold fp32_exp_coefficient_domain;split;[vm_compute;reflexivity|rewrite exp_coefficient_value_1;lra]|].
 apply Forall_cons;[unfold fp32_exp_coefficient_domain;split;[vm_compute;reflexivity|rewrite exp_coefficient_value_2;lra]|].
 apply Forall_cons;[unfold fp32_exp_coefficient_domain;split;[vm_compute;reflexivity|rewrite exp_coefficient_value_3;lra]|].
 apply Forall_cons;[unfold fp32_exp_coefficient_domain;split;[vm_compute;reflexivity|rewrite exp_coefficient_value_4;lra]|].
 apply Forall_cons;[unfold fp32_exp_coefficient_domain;split;[vm_compute;reflexivity|rewrite exp_coefficient_value_5;lra]|].
 apply Forall_cons;[unfold fp32_exp_coefficient_domain;split;[vm_compute;reflexivity|rewrite exp_coefficient_value_6;lra]|].
 apply Forall_cons;[unfold fp32_exp_coefficient_domain;split;[vm_compute;reflexivity|rewrite exp_coefficient_value_7;lra]|].
 apply Forall_cons;[unfold fp32_exp_coefficient_domain;split;[vm_compute;reflexivity|rewrite exp_coefficient_value_8;lra]|].
 apply Forall_cons;[unfold fp32_exp_coefficient_domain;split;[vm_compute;reflexivity|rewrite exp_coefficient_value_9;lra]|].
 apply Forall_cons;[unfold fp32_exp_coefficient_domain;split;[vm_compute;reflexivity|rewrite exp_coefficient_value_10;lra]|].
 constructor.
Qed.
Lemma fp32_exp_round_horner_bounds : forall value,1/8388608<=value<=47/8 ->
 fp32_exp_normal_floor<=value /\
 1/16777216<=reference_round Binary32 NearestEven value<=6 /\
 reference_below_overflow Binary32 NearestEven value=true.
Proof.
 intros value Range.
 pose proof fp32_exp_normal_floor_bounds as [FloorPositive FloorSmall].
 assert (Normal:fp32_exp_normal_floor<=value) by lra.
 pose proof (fp32_exp_round_normal_bounds value Normal) as Bounds.
 unfold fp32_exp_unit in Bounds.
 assert (Result:1/16777216<=reference_round Binary32 NearestEven value<=6) by nra.
 split;[assumption|split;[assumption|]].
 unfold reference_below_overflow;apply Rlt_bool_true.
 rewrite Rabs_pos_eq by lra.
 change (reference_round Binary32 NearestEven value<340282366920938463463374607431768211456);lra.
Qed.
Theorem fp32_exp_horner_instantiation : forall argument coefficients,
 reference_finite Binary32 (reference_from_bits Binary32 argument)=true ->
 0<=reference_real Binary32 (reference_from_bits Binary32 argument)<=13/16 ->
 Forall fp32_exp_coefficient_domain coefficients -> forall result,
 coefficients<>[] -> fp32_exp_horner argument coefficients=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 reference_real Binary32 (reference_from_bits Binary32 result)=
   rounded_horner fp32_exp_clipped_round
     (reference_real Binary32 (reference_from_bits Binary32 argument))
     (map (fun raw=>reference_real Binary32 (reference_from_bits Binary32 raw)) coefficients) /\
 1/16777216<=reference_real Binary32 (reference_from_bits Binary32 result)<=6.
Proof.
 intros argument coefficients ArgumentFinite ArgumentRange Domains.
 induction Domains as [|coefficient tail Domain Tail IH];intros result Nonempty Computed.
 - contradiction.
 - destruct Domain as [CoefficientFinite CoefficientRange].
   destruct tail as [|next rest].
   + cbn [fp32_exp_horner] in Computed;inversion Computed;subst result.
     split;[assumption|split;[reflexivity|lra]].
   + change ((match fp32_exp_horner argument (next::rest) with
       | Some value=>floating_compute_fma Binary32 NearestEven argument value coefficient
       | None=>None end)=Some result) in Computed.
     destruct (fp32_exp_horner argument (next::rest)) as [previous|] eqn:Previous;[|discriminate].
     destruct (IH previous ltac:(discriminate) eq_refl) as [PreviousFinite [PreviousExact PreviousRange]].
     assert (Product:0<=reference_real Binary32 (reference_from_bits Binary32 argument)*
       reference_real Binary32 (reference_from_bits Binary32 previous)<=39/8).
     { split;[apply Rmult_le_pos;lra|].
       eapply Rle_trans with ((13/16)*reference_real Binary32 (reference_from_bits Binary32 previous)).
       - apply Rmult_le_compat_r;lra.
       - eapply Rle_trans with ((13/16)*6);[apply Rmult_le_compat_l;lra|lra]. }
     assert (PreRange:1/8388608<=
       reference_real Binary32 (reference_from_bits Binary32 argument)*
       reference_real Binary32 (reference_from_bits Binary32 previous)+
       reference_real Binary32 (reference_from_bits Binary32 coefficient)<=47/8) by lra.
     destruct (fp32_exp_round_horner_bounds _ PreRange) as [Normal [ResultRange Headroom]].
     rewrite floating_compute_fma_reference in Computed;apply floating_fma_decoded in Computed.
     pose proof (reference_fma_finite Binary32 NearestEven
       (reference_from_bits Binary32 argument) (reference_from_bits Binary32 previous)
       (reference_from_bits Binary32 coefficient) ArgumentFinite PreviousFinite CoefficientFinite Headroom)
       as [Value Finite].
     rewrite <-Computed in Value,Finite.
     split;[assumption|split].
     * change (reference_real Binary32 (reference_from_bits Binary32 result)=
         fp32_exp_clipped_round (reference_real Binary32 (reference_from_bits Binary32 coefficient)+
         reference_real Binary32 (reference_from_bits Binary32 argument)*
         rounded_horner fp32_exp_clipped_round
           (reference_real Binary32 (reference_from_bits Binary32 argument))
           (map (fun raw=>reference_real Binary32 (reference_from_bits Binary32 raw)) (next::rest)))).
       rewrite <-PreviousExact.
       replace (reference_real Binary32 (reference_from_bits Binary32 coefficient)+
         reference_real Binary32 (reference_from_bits Binary32 argument)*
         reference_real Binary32 (reference_from_bits Binary32 previous)) with
         (reference_real Binary32 (reference_from_bits Binary32 argument)*
         reference_real Binary32 (reference_from_bits Binary32 previous)+
         reference_real Binary32 (reference_from_bits Binary32 coefficient)) by ring.
       rewrite fp32_exp_clipped_round_normal by assumption;assumption.
     * rewrite Value;assumption.
Qed.
Theorem fp32_exp_horner_actual : forall argument result,
 reference_finite Binary32 (reference_from_bits Binary32 argument)=true ->
 0<=reference_real Binary32 (reference_from_bits Binary32 argument)<=13/16 ->
 fp32_exp_horner argument fp32_exp_coefficients=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 reference_real Binary32 (reference_from_bits Binary32 result)=
   rounded_horner fp32_exp_clipped_round
     (reference_real Binary32 (reference_from_bits Binary32 argument)) fp32_exp_reference_coefficients /\
 1/16777216<=reference_real Binary32 (reference_from_bits Binary32 result)<=6.
Proof.
 intros;apply (fp32_exp_horner_instantiation argument fp32_exp_coefficients);
 [assumption|assumption|apply fp32_exp_coefficient_domains|discriminate|assumption].
Qed.
Lemma fp32_exp_clipped_horner_nonnegative : forall argument coefficients,
 0<=argument -> Forall (fun value:R=>0<=value) coefficients ->
 0<=rounded_horner fp32_exp_clipped_round argument coefficients.
Proof.
 intros argument coefficients Argument Domains;induction Domains.
 - cbn;lra.
 - destruct l as [|next rest];[cbn;assumption|].
   change (0<=fp32_exp_clipped_round (x+argument*rounded_horner fp32_exp_clipped_round argument (next::rest))).
   assert (Positive:0<=x+argument*rounded_horner fp32_exp_clipped_round argument (next::rest)) by nra.
   pose proof (fp32_exp_clipped_round_relative _ Positive) as Bound.
   pose proof fp32_exp_unit_bounds;nra.
Qed.
Lemma fp32_exp_reference_coefficients_nonnegative :
 Forall (fun value:R=>0<=value) fp32_exp_reference_coefficients.
Proof.
 unfold fp32_exp_reference_coefficients;rewrite Forall_map.
 eapply Forall_impl;[|apply fp32_exp_coefficient_domains].
 intros raw [Finite Range];lra.
Qed.
Lemma fp32_exp_horner_constant_lower : forall argument,0<=argument ->
 1-fp32_exp_unit<=rounded_horner fp32_exp_clipped_round argument fp32_exp_reference_coefficients.
Proof.
 intros argument Argument.
 pose proof fp32_exp_reference_coefficients_nonnegative as Positive.
 change (Forall (fun value:R=>0<=value)
   (reference_real Binary32 (reference_from_bits Binary32 1065353216%Z)::
    tl fp32_exp_reference_coefficients)) in Positive.
 inversion Positive as [|head tail Head Tail];subst.
 pose proof (fp32_exp_clipped_horner_nonnegative _ _ Argument Tail) as Nonnegative.
 change (0<=rounded_horner fp32_exp_clipped_round argument (tl fp32_exp_reference_coefficients)) in Nonnegative.
 change (1-fp32_exp_unit<=fp32_exp_clipped_round
   (reference_real Binary32 (reference_from_bits Binary32 1065353216%Z)+
    argument*rounded_horner fp32_exp_clipped_round argument (tl fp32_exp_reference_coefficients))).
 rewrite exp_coefficient_value_0.
 replace (8388608/8388608) with 1 by field.
 assert (Pre:0<=1+argument*rounded_horner fp32_exp_clipped_round argument (tl fp32_exp_reference_coefficients)) by nra.
 pose proof (fp32_exp_clipped_round_relative _ Pre) as Bound.
 pose proof fp32_exp_unit_bounds as Unit.
 assert (Product:0<=argument*rounded_horner fp32_exp_clipped_round argument (tl fp32_exp_reference_coefficients))
  by (apply Rmult_le_pos;assumption).
 assert (Scaled:0<=(1-fp32_exp_unit)*(argument*rounded_horner fp32_exp_clipped_round argument (tl fp32_exp_reference_coefficients)))
  by (apply Rmult_le_pos;lra).
 nra.
Qed.
Theorem fp32_exp_horner_accuracy : forall argument result,
 reference_finite Binary32 (reference_from_bits Binary32 argument)=true ->
 0<=reference_real Binary32 (reference_from_bits Binary32 argument)<=13/16 ->
 fp32_exp_horner argument fp32_exp_coefficients=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 (1-fp32_exp_unit)^11*(1-1/50000000)*
   exp (reference_real Binary32 (reference_from_bits Binary32 argument))<=
   reference_real Binary32 (reference_from_bits Binary32 result)<=
 (1+fp32_exp_unit)^11*(1+1/50000000)*
   exp (reference_real Binary32 (reference_from_bits Binary32 argument)) /\
 1-fp32_exp_unit<=reference_real Binary32 (reference_from_bits Binary32 result)<=7/2.
Proof.
 intros argument result Finite Range Computed.
 destruct (fp32_exp_horner_actual _ _ Finite Range Computed) as [ResultFinite [Exact StaticRange]].
 pose proof (candidate_horner_exp_envelope fp32_exp_clipped_round
  (reference_real Binary32 (reference_from_bits Binary32 argument)) Range) as Envelope.
 assert (Rounding:forall value,0<=value ->
  (1-1/16777216)*value<=fp32_exp_clipped_round value<=(1+1/16777216)*value).
 { change (forall value,0<=value -> (1-fp32_exp_unit)*value<=fp32_exp_clipped_round value<=
   (1+fp32_exp_unit)*value);apply fp32_exp_clipped_round_relative. }
 specialize (Envelope Rounding);rewrite <-Exact in Envelope.
 change ((1-fp32_exp_unit)^11*(1-1/50000000)*
   exp (reference_real Binary32 (reference_from_bits Binary32 argument))<=
   reference_real Binary32 (reference_from_bits Binary32 result)<=
   (1+fp32_exp_unit)^11*(1+1/50000000)*
   exp (reference_real Binary32 (reference_from_bits Binary32 argument))) in Envelope.
 split;[assumption|split;[assumption|split]].
 - rewrite Exact;apply fp32_exp_horner_constant_lower;lra.
 - pose proof (one_plus_power_upper fp32_exp_unit 11 ltac:(unfold fp32_exp_unit;lra)
    ltac:(unfold fp32_exp_unit;cbn [INR];lra)) as Gamma.
   replace (INR 11) with (11:R) in Gamma by (cbn;ring).
   assert (Factor:(1+fp32_exp_unit)^11*(1+1/50000000)<=7/6).
   { unfold fp32_exp_unit in Gamma |- *;nra. }
   pose proof (exp_increasing (reference_real Binary32 (reference_from_bits Binary32 argument)) 1 ltac:(lra)) as Increasing.
   pose proof exp_le_3.
   pose proof (exp_pos (reference_real Binary32 (reference_from_bits Binary32 argument))) as Positive.
   assert (Upper:(1+fp32_exp_unit)^11*(1+1/50000000)*
     exp (reference_real Binary32 (reference_from_bits Binary32 argument))<=
     (7/6)*exp (reference_real Binary32 (reference_from_bits Binary32 argument)))
     by (apply Rmult_le_compat_r;lra).
   lra.
Qed.
