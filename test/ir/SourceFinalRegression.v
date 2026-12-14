(** Executed immutable AWQ serial empty-output source and reached source prefix loop traces.
    These fixtures test shared memory-chain proofs; shared modules contain no
    AWQ imports or caller-supplied meaning functions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingResult RuntimeBinding RuntimeStructured RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory Memref LaunchContext SerialInvocation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import prefix.PrefixExecution halfdot.SerialOutputFoldSourceFocus.
From Kcert.Test.ir Require Import ParallelOutputProvenanceRegression.
From Kcert.Test.ir Require Import OriginalOperandCouplingRegression.
From Kcert.Domains.halfdot Require Import SourceEntryMemoryChain.
From Kcert.Analyses Require Import correspondence.ActualFloatingStoreFrames.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Domains.halfdot Require Import OriginalSerialFinalFrames.
From Kcert.Domains.halfdot Require Import OriginalSerialFinalValues.
Import ListNotations.
Open Scope Z_scope.
Definition final_original_context:=PhysicalContext a100_launch_limits serial_launch_context.
Definition final_original_environment count vectors:runtime_environment:=fun id=>
 if Nat.eqb id 6 then Some(ScalarBinding(Bits Index vectors))else operand_initial count id.
Definition final_original_run count vectors x initialized:=eval_region_in_context 512 Index64 a100_byte_memory_config final_original_context
 ReturnExit[]operand_original_body(final_original_environment count vectors)(operand_memory x initialized).
Definition final_all_half_slots_are raw memory:=forallb(fun index=>
 match floating_slot_value LittleEndian memory {|output_format:=Binary16;output_allocation:=4%nat;output_offset:=2*Z.of_nat index|}with
 |Some actual=>Z.eqb actual raw|None=>false end)(seq 0 2).
Example actual_original_zero_vectors_has_no_store_and_keeps_input_bytes:
 match final_original_run 256 0 operand_x_raw false with Returned([],memory)=>
 output_cell memory 4%nat 0=None /\ output_cell memory 4%nat 30=None /\ output_cell memory 3%nat 0=Some 0
 |_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example actual_original_zero_vectors_preserves_preinitialized_bytes:
 match final_original_run 1 0 operand_nan_x true with Returned([],memory)=>
 output_cell memory 4%nat 0=Some 99 /\ output_cell memory 4%nat 30=Some 99 /\ output_cell memory 3%nat 0=Some 0
 |_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition final_original_row_body:=match output_drop_prefix 13 operand_original_body with
 |RegionDo(ForInstruction _ _ _ _ _ _ _ _ body)_=>body|_=>RegionEnd YieldExit[]end.
Definition final_original_column_body:=match output_drop_prefix 2 final_original_row_body with
 |RegionDo(ForInstruction _ _ _ _ _ _ _ _ body)_=>body|_=>RegionEnd YieldExit[]end.
Definition final_original_root:=match eval_instruction_prefix 13 Index64 a100_byte_memory_config final_original_context
 (output_take_prefix 13 operand_original_body)(operand_initial 2)(operand_memory operand_x_raw false)with
 |Returned(_, (environment,_))=>environment|_=>operand_initial 2 end.
Definition final_original_row_environment:=match bind_runtime_values final_original_root[20%nat][ScalarBinding(Bits Index 0)]with
 |Returned environment=>environment|_=>final_original_root end.
Definition final_original_setup:=match eval_instruction_prefix 2 Index64 a100_byte_memory_config final_original_context
 (output_take_prefix 2 final_original_row_body)final_original_row_environment(operand_memory operand_x_raw false)with
 |Returned(_,(environment,_))=>environment|_=>final_original_row_environment end.
Definition final_original_column_callback:=empty_source_region_body 64 Index64 a100_byte_memory_config final_original_context final_original_setup 23 final_original_column_body.
Definition final_original_columns:=collect_empty_source_loop 2 Index64 final_original_column_callback 0 2(operand_memory operand_x_raw false).
Definition final_original_entries:=source_collection_entries final_original_columns.
Definition final_original_final_memory:=source_collection_final(operand_memory operand_x_raw false)final_original_columns.
Example actual_original_column_collection_returns_two_entries:
 match final_original_columns with Returned(entries,_)=>Nat.eqb(List.length entries)2|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Opaque final_original_columns.
Theorem actual_original_column_collection_executes_two_reached_source_prefix_stores:
 final_original_columns=Returned(final_original_entries,final_original_final_memory)/\List.length final_original_entries=2%nat.
Proof. exact(actual_source_collection_projection_complete 2 (operand_memory operand_x_raw false) final_original_columns actual_original_column_collection_returns_two_entries).
Qed.
Transparent final_original_columns.
Example actual_original_collected_final_outputs_have_actual_source_prefix_values:
 final_all_half_slots_are 16416 final_original_final_memory=true.
Proof. vm_compute;reflexivity. Qed.
Definition final_original_selected_entry:=nth 1 final_original_entries {|source_entry_index:=1;source_entry_before:=operand_memory operand_x_raw false;source_entry_after:=operand_memory operand_x_raw false|}.
Definition final_original_selected_slot:={|output_format:=Binary16;output_allocation:=4%nat;output_offset:=2|}.
Definition source_option_raw_eqb first second:=match first,second with
 |Some first,Some second=>Z.eqb first second|None,None=>true|_,_=>false end.
Lemma source_option_raw_eqb_spec:forall first second,source_option_raw_eqb first second=true<->first=second.
Proof. intros[first|][second|];cbn;try rewrite Z.eqb_eq;intuition congruence. Qed.
Definition source_column_preservationb entry:=
 if Z.eqb(source_entry_index entry)(source_entry_index final_original_selected_entry)then true else
 source_option_raw_eqb(floating_slot_value LittleEndian(source_entry_after entry)final_original_selected_slot)
 (floating_slot_value LittleEndian(source_entry_before entry)final_original_selected_slot).
Example actual_other_column_store_preservation_checks:
 forallb source_column_preservationb final_original_entries=true.
Proof. vm_compute;reflexivity. Qed.

Example actual_unwritten_original_output_slot_remains_uninitialized:
 output_cell final_original_final_memory 4%nat 4=None /\ output_cell final_original_final_memory 4%nat 30=None.
Proof. vm_compute;split;reflexivity. Qed.
Definition final_original_prefix_with x initialized:=collect_empty_source_loop 2 Index64 final_original_column_callback 0 2(operand_memory x initialized).
Example actual_original_source_prefix_preserves_preinitialized_other_outputs:
 match final_original_prefix_with operand_x_raw true with Returned(_,memory)=>
 floating_slot_value LittleEndian memory final_original_selected_slot=Some 16416 /\ output_cell memory 4%nat 4=Some 99 /\ output_cell memory 4%nat 30=Some 99|_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example actual_original_source_prefix_stores_infinity:
 match final_original_prefix_with(fun _=>31744)false with Returned(_,memory)=>
 floating_slot_value LittleEndian memory final_original_selected_slot=Some 31744|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example actual_original_source_prefix_stores_arithmetic_nan:
 match final_original_prefix_with(fun _=>32273)true with Returned(_,memory)=>
 floating_slot_value LittleEndian memory final_original_selected_slot=Some 32256|_=>False end.
Proof. vm_compute;reflexivity. Qed.

Example selected_original_half_was_stored_at_selected_entry:
 floating_slot_value LittleEndian(source_entry_after final_original_selected_entry)final_original_selected_slot=Some 16416.
Proof. vm_compute;reflexivity. Qed.

Opaque final_original_columns final_original_entries final_original_final_memory final_original_column_callback final_original_setup final_original_root final_original_row_environment final_original_selected_entry final_original_selected_slot.
Example actual_original_column_collection_has_complete_unique_indices:
 NoDup(map source_entry_index final_original_entries).
Proof. eapply collected_source_entries_unique;exact(proj1 actual_original_column_collection_executes_two_reached_source_prefix_stores). Qed.

Example actual_original_column_collection_supplies_actual_memory_trace:
 empty_source_loop_trace Index64 final_original_column_callback 0 2(operand_memory operand_x_raw false)final_original_entries final_original_final_memory.
Proof. exact(proj1(proj2(collect_empty_source_loop_sound _ _ _ _ _ _ _ _(proj1 actual_original_column_collection_executes_two_reached_source_prefix_stores)))). Qed.

Transparent final_original_selected_entry.
Example actual_original_selected_entry_is_reached:
 In final_original_selected_entry final_original_entries.
Proof.
 unfold final_original_selected_entry.
 apply(@nth_In source_loop_entry 1 final_original_entries {|source_entry_index:=1;source_entry_before:=operand_memory operand_x_raw false;source_entry_after:=operand_memory operand_x_raw false|}).
 rewrite(proj2 actual_original_column_collection_executes_two_reached_source_prefix_stores);lia.
Qed.

Theorem actual_other_column_store_steps_preserve_selected_half:
 Forall(fun entry=>source_entry_index entry<>source_entry_index final_original_selected_entry->
 floating_slot_value LittleEndian(source_entry_after entry)final_original_selected_slot=
 floating_slot_value LittleEndian(source_entry_before entry)final_original_selected_slot)final_original_entries.
Proof.
 apply Forall_forall;intros entry Member Different.
 pose proof actual_other_column_store_preservation_checks as Checked;rewrite forallb_forall in Checked;specialize(Checked entry Member).
 unfold source_column_preservationb in Checked;rewrite(proj2(Z.eqb_neq _ _)Different)in Checked.
 apply source_option_raw_eqb_spec;exact Checked.
Qed.

Example generic_selected_entry_theorem_derives_final_source_slot:
 floating_slot_value LittleEndian final_original_final_memory final_original_selected_slot=
 floating_slot_value LittleEndian(source_entry_after final_original_selected_entry)final_original_selected_slot.
Proof.
 exact(actual_empty_source_loop_retains_selected_entry_slot Index64 final_original_column_callback 0 2
 (operand_memory operand_x_raw false)final_original_entries final_original_final_memory LittleEndian
 final_original_selected_slot final_original_selected_entry actual_original_column_collection_supplies_actual_memory_trace
 actual_original_column_collection_has_complete_unique_indices actual_original_selected_entry_is_reached
 actual_other_column_store_steps_preserve_selected_half).
Qed.

Example selected_original_half_is_observed_in_complete_source_final_memory:
 floating_slot_value LittleEndian final_original_final_memory final_original_selected_slot=Some 16416.
Proof. rewrite generic_selected_entry_theorem_derives_final_source_slot;exact selected_original_half_was_stored_at_selected_entry. Qed.
