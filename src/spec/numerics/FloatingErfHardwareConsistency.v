(** The existing function model supplies the sole hardware result in erf. *)
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingBits FloatingErfSoftware FloatingErfHardware FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingHardwareConsistency.

Theorem fp32_erf_hw_witness : forall x, floating_raw_valid Binary32 x ->
 exists y, fp32_erf_hw_compute fp32_witness_hardware x=Some y /\ fp32_erf_hw_permitted x y.
Proof.
 intros x X. destruct (floating_hardware_defined fp32_witness_hardware HardwareFP32ErfV1 x X) as [y [H _]].
 exists y;split;[exact H|exact (floating_hardware_compute_permitted _ fp32_witness_hardware_documented HardwareFP32ErfV1 x y X H)].
Qed.
