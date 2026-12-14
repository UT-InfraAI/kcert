(** Approved per-target conformance for paired binary16 add and multiply.
    The native implementation supplies this explicit premise. *)
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingMode.
From Kcert.Spec.target Require Import PackedHalfLanes.
Inductive packed_half_binary_kind:=PackedHalfAdd|PackedHalfMultiply.
Definition packed_half_reference_kind operation:=match operation with PackedHalfAdd=>ComputeAdd|PackedHalfMultiply=>ComputeMultiply end.
Definition packed_half_native_contract(native:packed_half_binary_kind->Z->Z->Z->Prop):Prop:=
 forall operation first second actual,
 half2_valid first->half2_valid second->native operation first second actual->
 half2_binary_outcome NearestEven(packed_half_reference_kind operation)first second actual.
Theorem packed_half_native_lane_law:forall native,
 packed_half_native_contract native->forall operation first second actual reference_low reference_high,
 half2_valid first->half2_valid second->native operation first second actual->
 floating_compute_binary Binary16 NearestEven(packed_half_reference_kind operation)(half2_low first)(half2_low second)=Some reference_low->
 floating_compute_binary Binary16 NearestEven(packed_half_reference_kind operation)(half2_high first)(half2_high second)=Some reference_high->
 floating_result_equiv Binary16 reference_low(half2_low actual)/\
 floating_result_equiv Binary16 reference_high(half2_high actual).
Proof.
 intros native Contract operation first second actual reference_low reference_high First Second Native Low High.
 apply(proj1(half2_binary_outcome_lanes _ _ _ _ _ _ _ Low High)).
 eapply Contract;eassumption.
Qed.

Record packed_half_capabilities:={packed_half_add_supported:bool;packed_half_multiply_supported:bool}.
Definition packed_half_operation_supported capabilities operation:=match operation with
 |PackedHalfAdd=>packed_half_add_supported capabilities
 |PackedHalfMultiply=>packed_half_multiply_supported capabilities end.
Definition supported_packed_half_native_contract capabilities(native:packed_half_binary_kind->Z->Z->Z->Prop):Prop:=
 forall operation first second actual,
 packed_half_operation_supported capabilities operation=true->
 half2_valid first->half2_valid second->native operation first second actual->
 half2_binary_outcome NearestEven(packed_half_reference_kind operation)first second actual.
Theorem packed_half_complete_support:forall capabilities native,
 packed_half_add_supported capabilities=true->packed_half_multiply_supported capabilities=true->
 supported_packed_half_native_contract capabilities native->packed_half_native_contract native.
Proof.
 intros capabilities native Add Multiply Contract operation first second actual First Second Native.
 apply(Contract operation first second actual);try assumption;destruct operation;assumption.
Qed.
