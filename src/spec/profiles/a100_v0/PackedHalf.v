(** The reviewed A100 paired FP16 add and multiply capability. *)
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.target Require Import PackedHalf.
From Kcert.Spec.ir Require Import FloatingCompute FloatingBits FloatingResult FloatingMode.
From Kcert.Spec.target Require Import PackedHalfLanes.
Definition a100_packed_half_capabilities:packed_half_capabilities:={|
 packed_half_add_supported:=true;packed_half_multiply_supported:=true|}.
Definition a100_packed_half_contract native:=supported_packed_half_native_contract a100_packed_half_capabilities native.
Theorem a100_packed_half_supported:forall operation,
 packed_half_operation_supported a100_packed_half_capabilities operation=true.
Proof. destruct operation;reflexivity. Qed.
Theorem a100_packed_half_lanes:forall native,
 a100_packed_half_contract native->forall operation first second actual low high,
 half2_valid first->half2_valid second->native operation first second actual->
 floating_compute_binary Binary16 NearestEven(packed_half_reference_kind operation)(half2_low first)(half2_low second)=Some low->
 floating_compute_binary Binary16 NearestEven(packed_half_reference_kind operation)(half2_high first)(half2_high second)=Some high->
 floating_result_equiv Binary16 low(half2_low actual)/\floating_result_equiv Binary16 high(half2_high actual).
Proof.
 intros native Contract;eapply packed_half_native_lane_law.
 apply(packed_half_complete_support a100_packed_half_capabilities native);try reflexivity;exact Contract.
Qed.
