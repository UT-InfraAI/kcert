(** * The final software-exp square with explicit gradual underflow. *)
From Stdlib Require Import Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingExpSoftware FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingExpApproximation FloatingExpHorner FloatingExpSquares FloatingExpReciprocal
 FloatingRounding FloatingArithmetic FloatingComputeBridge FloatingUnits FlocqBridge.
Open Scope R_scope.
Definition fp32_exp_subnormal_error:R := bpow radix2 (-150)%Z.
Lemma fp32_exp_subnormal_error_bounds : 0<=fp32_exp_subnormal_error<=1.
Proof.
 unfold fp32_exp_subnormal_error.
 change (0<=/1427247692705959881058285969449495136382746624<=1);lra.
Qed.
Lemma fp32_exp_nearest_absolute : forall value,
 Rabs (reference_round Binary32 NearestEven value-value)<=
 fp32_exp_unit*Rabs value+fp32_exp_subnormal_error.
Proof.
 intros value;pose proof (reference_nearest_error Binary32 value) as Error.
 change (Rabs (reference_round Binary32 NearestEven value-value)<=
 bpow radix2 (-24)%Z*Rabs value+fp32_exp_subnormal_error) in Error.
 rewrite <-fp32_exp_unit_bpow in Error;assumption.
Qed.
Lemma fp32_exp_small_product_headroom : forall value,0<=value<=9 ->
 reference_below_overflow Binary32 NearestEven value=true.
Proof.
 intros value Range;pose proof (fp32_exp_nearest_absolute value) as Error.
 rewrite (Rabs_pos_eq value) in Error by lra.
 assert (Difference: - (fp32_exp_unit*value+fp32_exp_subnormal_error)<=
 reference_round Binary32 NearestEven value-value<=fp32_exp_unit*value+fp32_exp_subnormal_error).
 { destruct (Rcase_abs (reference_round Binary32 NearestEven value-value));
   rewrite ?Rabs_left,?Rabs_right in Error by lra;lra. }
 pose proof fp32_exp_unit_bounds;pose proof fp32_exp_subnormal_error_bounds.
 assert (Bound:Rabs (reference_round Binary32 NearestEven value)<=16).
 { apply Rabs_le;split;nra. }
 unfold reference_below_overflow;apply Rlt_bool_true.
 change (Rabs (reference_round Binary32 NearestEven value)<340282366920938463463374607431768211456);lra.
Qed.
Theorem fp32_exp_final_small_square : forall value result,
 reference_finite Binary32 (reference_from_bits Binary32 value)=true ->
 0<=reference_real Binary32 (reference_from_bits Binary32 value)<=3 ->
 floating_compute_binary Binary32 NearestEven ComputeMultiply value value=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 reference_real Binary32 (reference_from_bits Binary32 result)=reference_round Binary32 NearestEven
   (reference_real Binary32 (reference_from_bits Binary32 value)*
    reference_real Binary32 (reference_from_bits Binary32 value)) /\
 Rabs (reference_real Binary32 (reference_from_bits Binary32 result)-
   reference_real Binary32 (reference_from_bits Binary32 value)*
   reference_real Binary32 (reference_from_bits Binary32 value))<=
 fp32_exp_unit*(reference_real Binary32 (reference_from_bits Binary32 value)*
   reference_real Binary32 (reference_from_bits Binary32 value))+fp32_exp_subnormal_error.
Proof.
 intros value result Finite Range Computed.
 assert (Product:0<=reference_real Binary32 (reference_from_bits Binary32 value)*
   reference_real Binary32 (reference_from_bits Binary32 value)<=9) by nra.
 pose proof (fp32_exp_small_product_headroom _ Product) as Headroom.
 rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Computed.
 apply floating_binary_decoded in Computed.
 pose proof (reference_multiply_finite Binary32 NearestEven
   (reference_from_bits Binary32 value) (reference_from_bits Binary32 value) Finite Finite Headroom)
   as [Exact ResultFinite].
 rewrite <-Computed in Exact,ResultFinite;split;[assumption|split;[assumption|]].
 rewrite Exact;pose proof (fp32_exp_nearest_absolute
   (reference_real Binary32 (reference_from_bits Binary32 value)*
    reference_real Binary32 (reference_from_bits Binary32 value))) as Error.
 rewrite (Rabs_pos_eq (reference_real Binary32 (reference_from_bits Binary32 value)*
    reference_real Binary32 (reference_from_bits Binary32 value))) in Error by lra;assumption.
Qed.
Theorem fp32_exp_final_large_square : forall value result,
 reference_finite Binary32 (reference_from_bits Binary32 value)=true ->
 1/2<=reference_real Binary32 (reference_from_bits Binary32 value) ->
 floating_compute_binary Binary32 NearestEven ComputeMultiply value value=Some result ->
 (reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  reference_real Binary32 (reference_from_bits Binary32 result)=reference_round Binary32 NearestEven
   (reference_real Binary32 (reference_from_bits Binary32 value)*
    reference_real Binary32 (reference_from_bits Binary32 value)) /\
  Rabs (reference_real Binary32 (reference_from_bits Binary32 result)-
   reference_real Binary32 (reference_from_bits Binary32 value)*
   reference_real Binary32 (reference_from_bits Binary32 value))<=
   fp32_exp_unit*(reference_real Binary32 (reference_from_bits Binary32 value)*
   reference_real Binary32 (reference_from_bits Binary32 value))) \/
 (result=2139095040%Z /\ 340282366920938463463374607431768211456<=
   reference_round Binary32 NearestEven
   (reference_real Binary32 (reference_from_bits Binary32 value)*
    reference_real Binary32 (reference_from_bits Binary32 value))).
Proof.
 intros value result Finite Lower Computed.
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Computed) as ResultValid.
 assert (Normal:fp32_exp_normal_floor<=reference_real Binary32 (reference_from_bits Binary32 value)*
    reference_real Binary32 (reference_from_bits Binary32 value)).
 { pose proof fp32_exp_normal_floor_bounds as [Positive Small];nra. }
 pose proof (fp32_exp_round_normal_bounds _ Normal) as Rounded.
 rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Computed.
 apply floating_binary_decoded in Computed.
 destruct (reference_below_overflow Binary32 NearestEven
   (reference_real Binary32 (reference_from_bits Binary32 value)*
    reference_real Binary32 (reference_from_bits Binary32 value))) eqn:Headroom.
 - left;pose proof (reference_multiply_finite Binary32 NearestEven
    (reference_from_bits Binary32 value) (reference_from_bits Binary32 value) Finite Finite Headroom)
    as [Exact ResultFinite].
   rewrite <-Computed in Exact,ResultFinite;split;[assumption|split;[assumption|]].
   rewrite Exact.
   pose proof (reference_nearest_normal_error Binary32
    (reference_real Binary32 (reference_from_bits Binary32 value)*
     reference_real Binary32 (reference_from_bits Binary32 value))) as Error.
   assert (ProductPositive:0<=reference_real Binary32 (reference_from_bits Binary32 value)*
     reference_real Binary32 (reference_from_bits Binary32 value)) by nra.
   rewrite (Rabs_pos_eq _ ProductPositive) in Error.
   specialize (Error Normal).
   change (Rabs (reference_round Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 value)*reference_real Binary32 (reference_from_bits Binary32 value))-
    reference_real Binary32 (reference_from_bits Binary32 value)*reference_real Binary32 (reference_from_bits Binary32 value))<=
    bpow radix2 (-24)%Z*(reference_real Binary32 (reference_from_bits Binary32 value)*
    reference_real Binary32 (reference_from_bits Binary32 value))) in Error.
   rewrite <-fp32_exp_unit_bpow in Error;assumption.
 - right;pose proof (reference_multiply_overflow Binary32 NearestEven
    (reference_from_bits Binary32 value) (reference_from_bits Binary32 value) Finite Finite Headroom) as Overflow.
   rewrite <-Computed in Overflow.
   destruct (Binary.Bsign _ _ (reference_from_bits Binary32 value));
     change (Binary.B2FF _ _ (reference_from_bits Binary32 result)=Binary.F754_infinity false) in Overflow.
   all: assert (Bits:result=2139095040%Z).
   all: try (assert (Value:reference_from_bits Binary32 result=Binary.B754_infinity _ _ false)
     by (apply Binary.B2FF_inj;exact Overflow);
     pose proof (reference_bits_roundtrip _ _ ResultValid) as Roundtrip;
     rewrite Value in Roundtrip;change (2139095040%Z=result) in Roundtrip;symmetry;exact Roundtrip).
   all: split;[assumption|].
   all: unfold reference_below_overflow in Headroom.
   all: assert (Limit:bpow radix2 (reference_emax Binary32)<=Rabs (reference_round Binary32 NearestEven
     (reference_real Binary32 (reference_from_bits Binary32 value)*
      reference_real Binary32 (reference_from_bits Binary32 value)))).
   all: try (apply Rnot_lt_le;intro Less;apply Rlt_bool_true in Less;congruence).
   all: assert (RoundPositive:0<=reference_round Binary32 NearestEven
     (reference_real Binary32 (reference_from_bits Binary32 value)*
      reference_real Binary32 (reference_from_bits Binary32 value)))
      by (pose proof fp32_exp_unit_bounds;nra).
   all: rewrite (Rabs_pos_eq _ RoundPositive) in Limit.
   all: change (340282366920938463463374607431768211456<=reference_round Binary32 NearestEven
     (reference_real Binary32 (reference_from_bits Binary32 value)*
      reference_real Binary32 (reference_from_bits Binary32 value))) in Limit;assumption.
Qed.
Lemma fp32_exp_final_normal_error : forall value,1/2<=value ->
 Rabs (reference_round Binary32 NearestEven (value*value)-value*value)<=fp32_exp_unit*(value*value).
Proof.
 intros value Lower;pose proof fp32_exp_normal_floor_bounds as [Positive Small].
 assert (Normal:fp32_exp_normal_floor<=value*value) by nra.
 pose proof (fp32_exp_round_normal_bounds _ Normal) as Bounds.
 apply Rabs_le;nra.
Qed.
