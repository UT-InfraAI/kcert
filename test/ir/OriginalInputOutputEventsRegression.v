From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext FiniteMemory MemoryEquivalence AccessEvents AddressBinding Ordering.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport prefix.PrefixExecution memory.DirectParameterReadFraming.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop.
From Kcert.Analyses Require Import collective.BlockPhaseConflicts.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots.
From Kcert.Analyses Require Import correspondence.OriginalInputOutputEvents.
From Kcert.Test.ir Require Import ReadonlyGlobalPrefixContextRegression.
From Kcert.Test.ir Require Import OriginalPrefixCallerProjectionRegression.
From Kcert.Analyses Require Import readonly.ReadonlyGlobalPrefixContext.
From Kcert.Analyses Require Import correspondence.OriginalPrefixCallerProjection.
From Kcert.Test.ir Require Import HalfDotSourceContextTraceRegression PairedOutputFramingRegression.
Import ListNotations.
Open Scope Z_scope.

Example original_input_allocations_are_computed_from_arguments:
 original_input_allocation_ids paired_parameters paired_values paired_prefix=[1%nat].
Proof. reflexivity. Qed.
Example checked_original_output_is_absent_from_computed_inputs:
 ~In 0%nat(original_input_allocation_ids paired_parameters paired_values paired_prefix).
Proof.
 exact(checked_original_input_output_allocations_separated Index64 paired_cfg(map snd paired_parameters)paired_schema paired_values paired_entries
 paired_parameters 1(paired_view 0)paired_prefix checked_contract_with_undefined_outputs eq_refl checked_direct_read_separation).
Qed.
Example no_input_ids_for_an_empty_prefix:
 original_input_allocation_ids paired_parameters paired_values[]=[].
Proof. reflexivity. Qed.
Example repeated_input_loads_keep_the_same_original_allocation:
 original_input_allocation_ids paired_parameters paired_values(paired_prefix++paired_prefix)=[1%nat;1%nat].
Proof. reflexivity. Qed.
Example missing_source_parameter_provenance_yields_no_input_id:
 original_input_allocation_ids paired_parameters paired_values[LoadInstruction 12 99[13%nat]]=[].
Proof. reflexivity. Qed.
Example missing_parameter_provenance_is_rejected_by_the_checker:
 direct_parameter_reads_separatedb paired_parameters paired_schema 1[LoadInstruction 12 99[13%nat]]=false.
Proof. reflexivity. Qed.
Example output_as_an_input_is_rejected_by_the_same_existing_contract:
 direct_parameter_reads_separatedb paired_parameters paired_schema 1[LoadInstruction 12 11[13%nat]]=false.
Proof. reflexivity. Qed.

Definition io_write_physical:launch_context:=
 {|context_launch:=transport_shape;context_block_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|};
 context_thread_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|}|}.
Definition io_write_context:=PhysicalContext a100_launch_limits io_write_physical.
Definition io_native_before:=owned_read_native(paired_after 1).
Definition io_read_event:=access_event(execution_access_context transport_context)ReadAccess 1 paired_input_allocation 0 Store16(Bits (Integer W16) 0)[0;0].
Definition io_write_event:=access_event(execution_access_context io_write_context)WriteAccess 0 paired_output_allocation 2 Store16(Bits (Integer W16) 31745)[1;124].
Definition io_native_after:=match traced_runtime_memref_store Index64 paired_cfg(execution_access_context io_write_context)io_native_before
 (FloatingMemrefBinding Binary16(paired_view 0))[Bits Index 1](FloatingBinding(FloatBits Binary16 31745))with
 |Returned(final,_)=>final|_=>io_native_before end.
Definition io_prefix_local:=match eval_instruction_prefix 2 Index64 paired_cfg transport_context paired_prefix paired_env io_native_before with
 |Returned(_, (local,_))=>local|_=>paired_env end.

Example actual_unreleased_cta_original_input_load:
 traced_runtime_memref_load Index64 paired_cfg(execution_access_context transport_context)io_native_before
 (FloatingMemrefBinding Binary16(paired_view 1))[Bits Index 0]=Returned(FloatingBinding(FloatBits Binary16 0),io_read_event).
Proof. vm_compute;reflexivity. Qed.
Example actual_released_cta_original_output_store:
 traced_runtime_memref_store Index64 paired_cfg(execution_access_context io_write_context)io_native_before
 (FloatingMemrefBinding Binary16(paired_view 0))[Bits Index 1](FloatingBinding(FloatBits Binary16 31745))=Returned(io_native_after,io_write_event).
Proof. vm_compute;reflexivity. Qed.
Example read_event_membership_and_global_class_are_derived:
 global_read_event io_read_event /\In(event_allocation io_read_event)(original_input_allocation_ids paired_parameters paired_values paired_prefix).
Proof.
 eapply checked_original_load_input_event with(iw:=Index64)(cfg:=paired_cfg)(signature:=map snd paired_parameters)(schema:=paired_schema)
 (entries:=paired_entries)(environment:=paired_env)(id:=10%nat)(binding:=FloatingMemrefBinding Binary16(paired_view 1))
 (args:=[Bits Index 0])(value:=FloatingBinding(FloatBits Binary16 0))(context:=execution_access_context transport_context)(memory:=io_native_before).
 - exact checked_contract_with_undefined_outputs.
 - exact paired_parameter_environment.
 - reflexivity.
 - cbn;auto.
 - reflexivity.
 - exact actual_unreleased_cta_original_input_load.
Qed.
Example actual_output_event_class_is_derived:
 event_domain io_write_event=GlobalDomain /\event_mode io_write_event=WriteAccess /\
 event_allocation io_write_event=0%nat /\event_width io_write_event=Store16.
Proof.
 eapply original_runtime_output_store_event with(iw:=Index64)(cfg:=paired_cfg)(signature:=map snd paired_parameters)(schema:=paired_schema)
 (values:=paired_values)(entries:=paired_entries)(output:=1%nat)(view:=paired_view 0)(binding:=FloatingMemrefBinding Binary16(paired_view 0))
 (args:=[Bits Index 1])(value:=FloatingBinding(FloatBits Binary16 31745))(final:=io_native_after)
 (context:=execution_access_context io_write_context)(memory:=io_native_before).
 - exact checked_contract_with_undefined_outputs.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact actual_released_cta_original_output_store.
Qed.
Lemma io_original_headers:
 memory_headers_equiv(listed_memory paired_entries)(owned_caller_projection paired_entries io_native_before).
Proof.
 eapply original_caller_headers_from_budget with(order:=LittleEndian)(slots:=[ordered_output_slot Binary16 0 0 0])(budget:=fun _=>1)(source:=paired_after 0).
 - exact(proj1(proj2(proj2 paired_first_processed))).
 - exact owned_read_prior_budget.
Qed.
Example actual_distinct_cta_original_read_and_output_write_do_not_conflict:
 ByteMemory.context_block(event_owner io_read_event)<>ByteMemory.context_block(event_owner io_write_event) /\~byte_conflict io_read_event io_write_event.
Proof.
 split;[vm_compute;discriminate|].
 eapply checked_original_input_output_events_nonconflicting with(iw:=Index64)(cfg:=paired_cfg)(signature:=map snd paired_parameters)(schema:=paired_schema)
 (values:=paired_values)(entries:=paired_entries)(parameters:=paired_parameters)(environment:=paired_env)(instructions:=paired_prefix)
 (output:=1%nat)(output_view:=paired_view 0)(id:=10%nat)(read_binding:=FloatingMemrefBinding Binary16(paired_view 1))
 (read_args:=[Bits Index 0])(read_value:=FloatingBinding(FloatBits Binary16 0))(read_context:=execution_access_context transport_context)(read_memory:=io_native_before)
 (write_binding:=FloatingMemrefBinding Binary16(paired_view 0))(write_args:=[Bits Index 1])(write_value:=FloatingBinding(FloatBits Binary16 31745))
 (write_context:=execution_access_context io_write_context)(write_memory:=io_native_before)(write_final:=io_native_after).
 - exact checked_contract_with_undefined_outputs.
 - exact paired_parameter_environment.
 - reflexivity.
 - exact checked_direct_read_separation.
 - cbn;auto.
 - reflexivity.
 - exact actual_unreleased_cta_original_input_load.
 - reflexivity.
 - exact actual_released_cta_original_output_store.
 - exact io_original_headers.
 - exact io_original_headers.
Qed.
Example actual_original_prefix_before_released_output_store:
 eval_instruction_prefix 2 Index64 paired_cfg transport_context paired_prefix paired_env io_native_before=Returned(1%nat,(io_prefix_local,io_native_before)).
Proof. vm_compute;reflexivity. Qed.
Example released_output_store_preserves_unreleased_original_input_prefix:
 io_native_before=io_native_before /\eval_instruction_prefix 2 Index64 paired_cfg transport_context paired_prefix paired_env io_native_after=
 Returned(1%nat,(io_prefix_local,io_native_after)).
Proof.
 eapply checked_original_prefix_preserved_after_output_store with(signature:=map snd paired_parameters)(schema:=paired_schema)
 (values:=paired_values)(entries:=paired_entries)(parameters:=paired_parameters)(output:=1%nat)(output_view:=paired_view 0)
 (output_binding:=FloatingMemrefBinding Binary16(paired_view 0))(output_args:=[Bits Index 1])(output_value:=FloatingBinding(FloatBits Binary16 31745))
 (event:=io_write_event)(write_context:=execution_access_context io_write_context).
 - exact checked_contract_with_undefined_outputs.
 - exact paired_parameter_environment.
 - reflexivity.
 - exact checked_direct_read_separation.
 - reflexivity.
 - reflexivity.
 - exact actual_released_cta_original_output_store.
 - exact actual_original_prefix_before_released_output_store.
Qed.
Example native_future_output_slot_was_uninitialized:
 floating_slot_value LittleEndian io_native_before(ordered_output_slot Binary16 0 0 1)=None.
Proof. vm_compute;reflexivity. Qed.
Example actual_store_defines_the_future_slot_and_keeps_raw_nan_bits:
 floating_slot_value LittleEndian io_native_after(ordered_output_slot Binary16 0 0 1)=Some 31745.
Proof. vm_compute;reflexivity. Qed.
Example unrelated_native_scratch_remains_after_output_store:io_native_after 99%nat=Some transport_scratch.
Proof. vm_compute;reflexivity. Qed.
Example prior_approximate_output_byte_remains_after_the_new_store:
 option_map(fun allocation=>allocation_cells allocation 0)(io_native_after 0%nat)=Some(Some 1).
Proof. vm_compute;reflexivity. Qed.
Example leader_output_offset_is_the_slot_address:event_offset io_write_event=2*(Z.of_N(ByteMemory.context_block(event_owner io_write_event))+1).
Proof. reflexivity. Qed.

Definition io_alias_read:=access_event{|ByteMemory.context_block:=1;ByteMemory.context_thread:=17|}ReadAccess 1
 {|allocation_domain:=GlobalDomain;allocation_base:=4096;allocation_size:=32;allocation_live:=true;
 allocation_readable:=true;allocation_writable:=false;allocation_cells:=fun _=>Some 0|}2 Store16(Bits (Integer W16) 0)[0;0].
Example different_ids_without_canonical_physical_ranges_are_insufficient:
 event_allocation io_alias_read<>event_allocation io_write_event /\byte_conflict io_alias_read io_write_event.
Proof. vm_compute;split;[discriminate|unfold byte_conflict,intervals_overlap,event_address,event_end;cbn;repeat split;auto;lia]. Qed.
