(** * The actual normal reciprocal after six FP32 exponential squarings. *)
From Stdlib Require Import Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingExpSoftware FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingExpApproximation FloatingExpCoefficients FloatingExpHorner FloatingExpSquares
 FloatingDivision FloatingArithmetic FloatingComputeBridge FloatingUnits FlocqBridge.
Open Scope R_scope.
Definition fp32_exp_inverse_floor:R := /5316911983139663491615228241121378304.
Lemma fp32_exp_inverse_normal : fp32_exp_normal_floor<=/fp32_exp_power_ceiling.
Proof.
 unfold fp32_exp_normal_floor,fp32_exp_power_ceiling.
 change (/85070591730234615865843651857942052864<=/2658455991569831745807614120560689152);lra.
Qed.
Lemma fp32_exp_reciprocal_bounds : forall value,1/2<=value<=fp32_exp_power_ceiling ->
 fp32_exp_normal_floor<=/value /\
 fp32_exp_inverse_floor<=reference_round Binary32 NearestEven (/value)<=3 /\
 (1-fp32_exp_unit)/value<=reference_round Binary32 NearestEven (/value)<=(1+fp32_exp_unit)/value.
Proof.
 intros value Range.
 assert (Inverse:/fp32_exp_power_ceiling<=/value<=2).
 { split;[apply Rinv_le_contravar;lra|].
   apply (Rmult_le_reg_r value);[lra|rewrite Rinv_l by lra;lra]. }
 assert (Normal:fp32_exp_normal_floor<=/value) by (pose proof fp32_exp_inverse_normal;lra).
 pose proof (fp32_exp_round_normal_bounds _ Normal) as Rounded.
 pose proof fp32_exp_unit_bounds as Unit.
 assert (Lower:fp32_exp_inverse_floor<=(1-fp32_exp_unit)* /value).
 { assert (Scaled:(1-fp32_exp_unit)* /fp32_exp_power_ceiling<=(1-fp32_exp_unit)* /value)
    by (apply Rmult_le_compat_l;lra).
   unfold fp32_exp_power_ceiling,fp32_exp_inverse_floor,fp32_exp_unit in Scaled |- *;nra. }
 assert (Upper:(1+fp32_exp_unit)* /value<=3).
 { assert (Scaled:(1+fp32_exp_unit)* /value<=(1+fp32_exp_unit)*2)
    by (apply Rmult_le_compat_l;lra).
   unfold fp32_exp_unit in Scaled |- *;lra. }
 split;[assumption|split;[lra|]].
 unfold Rdiv;assumption.
Qed.
Theorem fp32_exp_reciprocal_instantiation : forall value result,
 1/2<=reference_real Binary32 (reference_from_bits Binary32 value)<=fp32_exp_power_ceiling ->
 floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 value=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 reference_real Binary32 (reference_from_bits Binary32 result)=
   fp32_exp_clipped_round (/reference_real Binary32 (reference_from_bits Binary32 value)) /\
 fp32_exp_inverse_floor<=reference_real Binary32 (reference_from_bits Binary32 result)<=3 /\
 (1-fp32_exp_unit)/reference_real Binary32 (reference_from_bits Binary32 value)<=
   reference_real Binary32 (reference_from_bits Binary32 result)<=
 (1+fp32_exp_unit)/reference_real Binary32 (reference_from_bits Binary32 value).
Proof.
 intros value result Range Computed.
 destruct (fp32_exp_reciprocal_bounds _ Range) as [Normal [Bounds Relative]].
 assert (Head:reference_below_overflow Binary32 NearestEven
   (/reference_real Binary32 (reference_from_bits Binary32 value))=true).
 { apply fp32_exp_square_headroom;unfold fp32_exp_inverse_floor,fp32_exp_power_ceiling in *;lra. }
 assert (OneFinite:reference_finite Binary32 (reference_from_bits Binary32 1065353216)=true)
   by (vm_compute;reflexivity).
 assert (One:reference_real Binary32 (reference_from_bits Binary32 1065353216)=1).
 { rewrite exp_coefficient_value_0;field. }
 pose proof (compute_divide_finite_rounded Binary32 NearestEven 1065353216 value result
   OneFinite ltac:(lra)) as Exact.
 rewrite One,Rdiv_1_l in Exact.
 destruct (Exact Head Computed) as [Result [Finite Sign]].
 split;[assumption|split;[rewrite fp32_exp_clipped_round_normal by assumption;assumption|]].
 rewrite Result;auto.
Qed.
