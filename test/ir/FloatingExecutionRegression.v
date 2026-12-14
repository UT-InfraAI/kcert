(** Scalar FMA execution, typed NaN output choices, and exact framing. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingBits FloatingResult FloatingValue.
From Kcert.Spec.target Require Import Baseline Resources.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.machine Require Import NormalizedInvocation
 ByteEncoding ByteMemory TypedStorage Barrier Trace Progress FloatingExecution.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Policies.fma_scalar Require Import Model Coupling Normalized Family.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Example fma_fp16_known_result : fma_reference Binary16 15872 16384 14336=17152.
Proof. vm_compute;reflexivity. Qed.
Example fma_fp32_known_result : fma_reference Binary32 1069547520 1073741824 1056964608=1080033280.
Proof. vm_compute;reflexivity. Qed.
Example fma_fp16_invalid_product_nan : fma_reference Binary16 31744 0 0=32256.
Proof. vm_compute;reflexivity. Qed.
Example fma_fp32_invalid_product_nan : fma_reference Binary32 2139095040 0 0=2143289344.
Proof. vm_compute;reflexivity. Qed.
Example fma_fp16_signed_zero : fma_reference Binary16 32768 15360 32768=32768.
Proof. vm_compute;reflexivity. Qed.
Example fma_fp32_subnormal : fma_reference Binary32 1 1065353216 0=1.
Proof. vm_compute;reflexivity. Qed.
Example fma_fp16_complete : exists events,numerical_maximal (fma_initial Binary16 15872 16384 14336) (fma_finished Binary16 17152) events.
Proof. apply fma_permitted_result_execution;[unfold fma_input_valid;repeat split;vm_compute;congruence|apply floating_result_equivb_spec;vm_compute;reflexivity]. Qed.
Example fma_fp32_complete : exists events,numerical_maximal (fma_initial Binary32 1069547520 1073741824 1056964608) (fma_finished Binary32 1080033280) events.
Proof. apply fma_permitted_result_execution;[unfold fma_input_valid;repeat split;vm_compute;congruence|apply floating_result_equivb_spec;vm_compute;reflexivity]. Qed.
Example fma_fp16_noncanonical_nan_execution : exists events,numerical_maximal (fma_initial Binary16 31744 0 0) (fma_finished Binary16 65109) events.
Proof. apply fma_permitted_result_execution;[unfold fma_input_valid;repeat split;vm_compute;congruence|apply floating_result_equivb_spec;vm_compute;reflexivity]. Qed.
Example fma_fp32_noncanonical_nan_execution : exists events,numerical_maximal (fma_initial Binary32 2139095040 0 0) (fma_finished Binary32 4290777652) events.
Proof. apply fma_permitted_result_execution;[unfold fma_input_valid;repeat split;vm_compute;congruence|apply floating_result_equivb_spec;vm_compute;reflexivity]. Qed.
Example fma_fp16_actual_nan_bits_stored :
  floating_slot_value LittleEndian (fma_output Binary16 65109) {|output_format:=Binary16;output_allocation:=0;output_offset:=0|}=Some 65109.
Proof. apply floating_written_slot_value;vm_compute;split;congruence. Qed.
Example fma_fp32_actual_nan_bits_stored :
  floating_slot_value LittleEndian (fma_output Binary32 4290777652) {|output_format:=Binary32;output_allocation:=0;output_offset:=0|}=Some 4290777652.
Proof. apply floating_written_slot_value;vm_compute;split;congruence. Qed.
Example fma_fp16_nan_observation : floating_memory_observation LittleEndian (fma_slots Binary16) (fma_output Binary16 32256) (fma_output Binary16 65109).
Proof. apply floating_writes_observation;apply floating_result_equivb_spec;vm_compute;reflexivity. Qed.
Example fma_fp32_nan_observation : floating_memory_observation LittleEndian (fma_slots Binary32) (fma_output Binary32 2143289344) (fma_output Binary32 4290777652).
Proof. apply floating_writes_observation;apply floating_result_equivb_spec;vm_compute;reflexivity. Qed.
Example fma_exact_output_has_no_nan_exception : ~floating_memory_observation LittleEndian [] (fma_output Binary16 32256) (fma_output Binary16 65109).
Proof.
  intros [_ [Hframe _]];specialize (Hframe 0%nat 0).
  assert (Hout:~floating_output_byte [] 0 0) by (intros [slot [Hin rest]];inversion Hin).
  specialize (Hframe Hout);vm_compute in Hframe;discriminate.
Qed.
Definition fma_changed_tail := floating_write_memory LittleEndian (fma_output Binary32 4290777652) 0
  (with_cells (fma_allocation Binary32) (fun address=>if Z.eqb address 4 then Some 255 else
    match fma_output Binary32 4290777652 0%nat with Some allocation=>allocation_cells allocation address | None=>None end))
  0 Binary32 4290777652.
Example fma_changed_nonoutput_byte_rejected :
  ~floating_memory_observation LittleEndian (fma_slots Binary32) (fma_output Binary32 2143289344) fma_changed_tail.
Proof.
  intros [_ [Hframe _]];specialize (Hframe 0%nat 4).
  assert (Hout:~floating_output_byte (fma_slots Binary32) 0 4).
  { intros [slot [[<-|[]] [Eid Hrange]]];cbn in Hrange;lia. }
  specialize (Hframe Hout);vm_compute in Hframe;discriminate.
Qed.
Example fma_zero_sign_must_match : ~floating_result_equiv Binary16 0 32768.
Proof. intros [_ [_ [Heq|[Hnan _]]]].
  - discriminate.
  - vm_compute in Hnan;discriminate.
Qed.
Example fma_finite_bits_must_match : ~floating_result_equiv Binary32 1065353216 1065353217.
Proof. intros [_ [_ [Heq|[Hnan _]]]].
  - discriminate.
  - vm_compute in Hnan;discriminate.
Qed.
Example fma_invalid_raw_rejected : ~floating_result_equiv Binary16 32256 65536.
Proof. intros [_ [Hvalid _]];apply floating_raw_validb_spec in Hvalid;vm_compute in Hvalid;discriminate. Qed.
Example fma_source_families_nonempty : forall format,exists input,fma_family_contract format input.
Proof. apply fma_family_nonempty. Qed.

Definition fma_test_receipt : resource_receipt :=
  {|receipt_selection:=a100_floating_selection "formal-test";receipt_function:="fma_scalar";receipt_binary_digest:="formal-fixture";
    receipt_usage:={|binary_registers_thread:=8;binary_allocated_registers_block:=256;binary_static_workgroup_bytes:=0;
      binary_local_bytes_thread:=0;binary_stack_bytes_thread:=0;binary_maximum_block_threads:=32|}|}.
Lemma fma_test_request : check_target_request (a100_floating_default_target "formal-test") fma_shape [] 0 "fma_scalar" "formal-fixture" fma_test_receipt=true.
Proof. vm_compute;reflexivity. Qed.
Example fma_checked_family_complete : forall format `{floating_arithmetic_format format},exists prepared final events,
  prepare_normalized_invocation (a100_floating_default_target "formal-test") (fma_module format) fma_selector (fma_input format 0 0 0)
    0 "formal-fixture" fma_test_receipt=Returned prepared /\ numerical_maximal (prepared_initial prepared) final events /\
    collective_finished final.
Proof.
  intros format Harith;apply (fma_family_complete "formal-test" format);[exact fma_test_request|].
  exists 0,0,0;split;[destruct format;try (vm_compute in Harith;discriminate Harith);
    vm_compute;repeat split;congruence|reflexivity].
Qed.
