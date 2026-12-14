(** * Finite FP32 squaring trace for the candidate exponential.
    Every one of the six reached products is normal and below overflow. *)
From Stdlib Require Import Reals.Reals Lists.List Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingExpSoftware FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingExpApproximation FloatingExpHorner
 FloatingRounding FloatingArithmetic FloatingComputeBridge FloatingUnits FlocqBridge.
Open Scope R_scope.
Definition fp32_exp_power_ceiling:R := 2658455991569831745807614120560689152.
Lemma positive_power_monotone : forall base first last,
 1<=base -> (first<=last)%nat -> base^first<=base^last.
Proof.
 intros base first last Base Order;induction Order;[lra|].
 cbn [pow];pose proof (pow_le base m ltac:(lra));nra.
Qed.
Lemma fp32_exp_base_power_bound : (7/2)^64<=1329227995784915872903807060280344576.
Proof.
 assert (Small:0<=(7/2)^8<=32768) by (split;[apply pow_le;lra|cbn [pow];lra]).
 pose proof (pow_incr ((7/2)^8) 32768 8 Small) as Bound.
 rewrite <-pow_mult in Bound.
 change ((7/2)^64<=32768^8) in Bound.
 replace (32768^8) with 1329227995784915872903807060280344576 in Bound by (cbn [pow];ring).
 assumption.
Qed.
Lemma fp32_exp_square_count_bound : forall count,(count<=6)%nat ->
 (1<=(2^count) /\ 2^count<=64)%nat.
Proof.
 intros count Small;split.
 - assert (2^count<>0)%nat by (apply Nat.pow_nonzero;lia);lia.
 - change (2^count<=2^6)%nat;apply Nat.pow_le_mono_r;lia.
Qed.
Lemma fp32_exp_square_lower : forall count,(count<=6)%nat ->
 1/2<=squaring_envelope (1-fp32_exp_unit) count (1-fp32_exp_unit).
Proof.
 intros count Small;rewrite squaring_envelope_closed,<-pow_add.
 pose proof (fp32_exp_square_count_bound _ Small) as Counts.
 pose proof fp32_exp_unit_bounds as Unit.
 pose proof (one_minus_power_lower fp32_exp_unit (2^count-1+2^count)%nat ltac:(lra)) as Bound.
 assert (CountReal:INR (2^count-1+2^count)<=127).
 { eapply Rle_trans with (INR 127);[apply le_INR;lia|cbn [INR];lra]. }
 assert (Product:INR (2^count-1+2^count)*fp32_exp_unit<=127*fp32_exp_unit)
  by (apply Rmult_le_compat_r;lra).
 unfold fp32_exp_unit in Product,Bound |- *;lra.
Qed.
Lemma fp32_exp_square_upper : forall count,(count<=6)%nat ->
 squaring_envelope (1+fp32_exp_unit) count (7/2)<=fp32_exp_power_ceiling.
Proof.
 intros count Small;rewrite squaring_envelope_closed.
 pose proof (fp32_exp_square_count_bound _ Small) as Counts.
 pose proof fp32_exp_unit_bounds as Unit.
 assert (Factor:(1+fp32_exp_unit)^(2^count-1)<=2).
 { eapply Rle_trans with ((1+fp32_exp_unit)^63).
   - apply positive_power_monotone;[lra|lia].
   - pose proof (one_plus_power_upper fp32_exp_unit 63 ltac:(lra)
      ltac:(unfold fp32_exp_unit;cbn [INR];lra)) as Gamma.
     replace (INR 63) with (63:R) in Gamma by (cbn;ring).
     unfold fp32_exp_unit in Gamma |- *;lra. }
 assert (Base:(7/2)^(2^count)<=1329227995784915872903807060280344576).
 { eapply Rle_trans;[apply positive_power_monotone;[lra|apply Counts]|apply fp32_exp_base_power_bound]. }
 pose proof (pow_le (1+fp32_exp_unit) (2^count-1)%nat ltac:(lra)) as FactorPositive.
 pose proof (pow_le (7/2) (2^count)%nat ltac:(lra)) as BasePositive.
 unfold fp32_exp_power_ceiling;nra.
Qed.
Theorem fp32_exp_clipped_squares_bounds : forall count value,(count<=6)%nat ->
 1-fp32_exp_unit<=value<=7/2 ->
 1/2<=rounded_squares fp32_exp_clipped_round count value<=fp32_exp_power_ceiling.
Proof.
 intros count value Small Range;pose proof fp32_exp_unit_bounds as Unit.
 destruct (rounded_squares_envelope fp32_exp_clipped_round fp32_exp_unit count value
  (1-fp32_exp_unit) (7/2) ltac:(lra) ltac:(lra) Range fp32_exp_clipped_round_relative)
  as [Positive [Lower Upper]].
 pose proof (fp32_exp_square_lower _ Small);pose proof (fp32_exp_square_upper _ Small);lra.
Qed.
Lemma fp32_exp_square_headroom : forall value,
 0<=reference_round Binary32 NearestEven value<=fp32_exp_power_ceiling ->
 reference_below_overflow Binary32 NearestEven value=true.
Proof.
 intros value Bound;unfold reference_below_overflow;apply Rlt_bool_true.
 rewrite Rabs_pos_eq by lra.
 change (reference_round Binary32 NearestEven value<340282366920938463463374607431768211456).
 unfold fp32_exp_power_ceiling in Bound;lra.
Qed.
Theorem fp32_exp_squares_instantiation : forall count value result,
 (count<=6)%nat ->
 reference_finite Binary32 (reference_from_bits Binary32 value)=true ->
 1-fp32_exp_unit<=reference_real Binary32 (reference_from_bits Binary32 value)<=7/2 ->
 fp32_exp_squares count value=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 reference_real Binary32 (reference_from_bits Binary32 result)=
   rounded_squares fp32_exp_clipped_round count
     (reference_real Binary32 (reference_from_bits Binary32 value)) /\
 1/2<=reference_real Binary32 (reference_from_bits Binary32 result)<=fp32_exp_power_ceiling.
Proof.
 intros count;induction count;intros value result Small Finite Range Computed.
 - cbn [fp32_exp_squares] in Computed;inversion Computed;subst result.
   split;[assumption|split;[reflexivity|]].
   pose proof fp32_exp_unit_bounds;unfold fp32_exp_power_ceiling;lra.
 - change ((match fp32_exp_squares count value with
     | Some previous=>floating_compute_binary Binary32 NearestEven ComputeMultiply previous previous
     | None=>None end)=Some result) in Computed.
   destruct (fp32_exp_squares count value) as [previous|] eqn:Previous;[|discriminate].
   destruct (IHcount value previous ltac:(lia) Finite Range Previous)
     as [PreviousFinite [PreviousExact PreviousRange]].
   assert (Normal:fp32_exp_normal_floor<=
     reference_real Binary32 (reference_from_bits Binary32 previous)*
     reference_real Binary32 (reference_from_bits Binary32 previous)).
   { pose proof fp32_exp_normal_floor_bounds as [FloorPositive FloorSmall];nra. }
   pose proof (fp32_exp_clipped_squares_bounds (S count)
     (reference_real Binary32 (reference_from_bits Binary32 value)) Small Range) as Bounds.
   change (1/2<=fp32_exp_clipped_round
     (rounded_squares fp32_exp_clipped_round count (reference_real Binary32 (reference_from_bits Binary32 value))*
      rounded_squares fp32_exp_clipped_round count (reference_real Binary32 (reference_from_bits Binary32 value)))
      <=fp32_exp_power_ceiling) in Bounds.
   rewrite <-PreviousExact,fp32_exp_clipped_round_normal in Bounds by assumption.
   assert (Headroom:reference_below_overflow Binary32 NearestEven
     (reference_real Binary32 (reference_from_bits Binary32 previous)*
      reference_real Binary32 (reference_from_bits Binary32 previous))=true)
     by (apply fp32_exp_square_headroom;lra).
   rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Computed.
   apply floating_binary_decoded in Computed.
   pose proof (reference_multiply_finite Binary32 NearestEven
     (reference_from_bits Binary32 previous) (reference_from_bits Binary32 previous)
     PreviousFinite PreviousFinite Headroom) as [Value ResultFinite].
   rewrite <-Computed in Value,ResultFinite.
   split;[assumption|split].
   + change (reference_real Binary32 (reference_from_bits Binary32 result)=fp32_exp_clipped_round
       (rounded_squares fp32_exp_clipped_round count (reference_real Binary32 (reference_from_bits Binary32 value))*
        rounded_squares fp32_exp_clipped_round count (reference_real Binary32 (reference_from_bits Binary32 value)))).
     rewrite <-PreviousExact,fp32_exp_clipped_round_normal by assumption;assumption.
   + rewrite Value;assumption.
Qed.
