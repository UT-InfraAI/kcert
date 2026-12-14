(** The model read by a scalar epilogue and the single Hopper instruction
    it prints. Model documentation and device agreement remain explicit premises. *)
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingBits FloatingResult FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.profiles.h100_v0 Require Import Tanh Rsqrt.

Definition h100_scalar_epilogue_unary_permitted instruction x y :=
  match instruction with
  | HopperFP32Tanh=>h100_tanh_fp32_permitted x y
  | HopperFP32Rsqrt=>h100_rsqrt_fp32_normal x -> h100_rsqrt_fp32_permitted x y
  end.

Definition h100_scalar_epilogue_unary_documented hw instruction :=
  forall x y,floating_raw_valid Binary32 x -> fp32_hopper_unary_compute hw instruction x=Some y ->
    h100_scalar_epilogue_unary_permitted instruction x y.

Definition h100_scalar_epilogue_unary_device hw instruction (native:Z->Z->Prop) :=
  forall x y actual,fp32_hopper_unary_compute hw instruction x=Some y ->
    native x actual -> floating_result_equiv Binary32 y actual.

Definition h100_scalar_epilogue_unary_conformance hw instruction native :=
  h100_scalar_epilogue_unary_documented hw instruction /\
  h100_scalar_epilogue_unary_device hw instruction native.

Theorem h100_scalar_epilogue_unary_refines : forall hw instruction native x actual,
  h100_scalar_epilogue_unary_conformance hw instruction native ->
  floating_raw_valid Binary32 x -> native x actual ->
  exists y,fp32_hopper_unary_compute hw instruction x=Some y /\
    floating_result_equiv Binary32 y actual /\ h100_scalar_epilogue_unary_permitted instruction x y.
Proof.
  intros hw instruction native x actual [Documented Device] Valid Native.
  destruct (fp32_hopper_unary_compute_defined hw instruction x Valid) as [y [Computed _]].
  exists y;split;[exact Computed|split;[eapply Device|eapply Documented];eassumption].
Qed.
