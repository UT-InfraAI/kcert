From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality MemoryEquivalence.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop.
From Kcert.Domains.halfdot Require Import ProcessedOutputInitialization.
From Kcert.Test.ir Require Import PairedOutputFramingRegression.
Import ListNotations.
Open Scope Z_scope.

Example processed_original_output_preserves_initialization:
 memory_initialized_extension paired_memory(paired_after 0).
Proof. eapply processed_source_preserves_initialization;exact paired_first_processed. Qed.
Example processed_approximate_output_preserves_initialization:
 memory_initialized_extension paired_memory(paired_after 1).
Proof. eapply processed_candidate_preserves_initialization;exact paired_first_processed. Qed.
Example initially_undefined_output_needs_no_new_premise:
 floating_slot_value LittleEndian paired_memory(ordered_output_slot Binary16 0 0 0)=None.
Proof. vm_compute;reflexivity. Qed.
Example remaining_undefined_output_is_allowed:
 floating_slot_value LittleEndian(paired_after 1)(ordered_output_slot Binary16 0 0 1)=None.
Proof. vm_compute;reflexivity. Qed.
Example empty_processed_source_keeps_initialization:
 memory_initialized_extension paired_memory paired_memory.
Proof.
 apply(processed_source_preserves_initialization LittleEndian(fun _=>1)paired_memory paired_memory[]paired_memory paired_memory).
 apply processed_output_memory_empty;apply byte_memory_equiv_refl.
Qed.
Example empty_processed_candidate_keeps_initialization:
 memory_initialized_extension paired_memory paired_memory.
Proof.
 apply(processed_candidate_preserves_initialization LittleEndian(fun _=>1)paired_memory paired_memory[]paired_memory paired_memory).
 apply processed_output_memory_empty;apply byte_memory_equiv_refl.
Qed.
Example first_processed_byte_is_covered:
 floating_output_byteb[ordered_output_slot Binary16 0 0 0]0 0=true.
Proof. vm_compute;reflexivity. Qed.
Example last_processed_byte_is_covered:
 floating_output_byteb[ordered_output_slot Binary16 0 0 0]0 1=true.
Proof. vm_compute;reflexivity. Qed.
Example next_output_byte_remains_outside:
 floating_output_byteb[ordered_output_slot Binary16 0 0 0]0 2=false.
Proof. vm_compute;reflexivity. Qed.
Example negative_byte_remains_outside:
 floating_output_byteb[ordered_output_slot Binary16 0 0 0]0(-1)=false.
Proof. vm_compute;reflexivity. Qed.
Example original_input_allocation_remains_outside:
 floating_output_byteb[ordered_output_slot Binary16 0 0 0]1 0=false.
Proof. vm_compute;reflexivity. Qed.
