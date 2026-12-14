(** The immutable reached-column source frame supplies exact input allocations.
    Its output allocation is derived from the admitted original parameter. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref FiniteMemory MemoryEquivalence NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import execution.IterationControl execution.IterationFootprints.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Analyses Require Import correspondence.OriginalInputOutputEvents memory.DirectParameterReadFraming mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus memory.NumericalOutputStore.
From Kcert.Framework Require Import SourceFamily SourceApi.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Domains.halfdot Require Import ActualSourcePrefixMemoryFrames.
From Kcert.Analyses Require Import readonly.ReadonlyInputAllocationTransport correspondence.ActualInputAllocationFrames.
Import ListNotations.
Theorem actual_original_focus_derives_output_argument:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input),
 argument_view(input_values input)(admitted_source_output_position _ _ _ _ _ _ _ controls)=Some(ordinary_source_view focus).
Proof.
 intros target source selector schema bound checked site controls input focus.
 pose proof(admitted_focus_original_parameters _ _ _ _ _ _ _ _ _ focus)as Parameters.
 pose proof(nested_source_parameter_checked _ _ _ _ _ _ _ (admitted_source_output_checked _ _ _ _ _ _ _ controls))as ParameterAt.
 destruct(Parameters _ _ _ ParameterAt)as[value[Known Binding]].
 rewrite(ordinary_source_initial_view focus)in Binding;inversion Binding;subst value.
 unfold argument_view;rewrite Known;reflexivity.
Qed.
Theorem actual_original_active_slot_has_output_allocation:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)slot,
 In slot(admitted_nested_active_slots focus)->output_allocation slot=view_allocation(ordinary_source_view focus).
Proof.
 intros target source selector schema bound checked site controls input focus slot Member.
 unfold admitted_nested_active_slots,rectangular_source_slots in Member;apply in_map_iff in Member as[coordinate[<- Member]].
 reflexivity.
Qed.
Theorem actual_reached_original_column_has_exact_input_allocations:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column instructions,
 serial_source_contract _ _ _ _ checked input->
 direct_parameter_reads_separatedb(decoded_function_parameters(nested_source_kernel _ _ _ _ site))schema
 (admitted_source_output_position _ _ _ _ _ _ _ controls)instructions=true->
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 input_allocations_agree(original_input_allocation_ids(decoded_function_parameters(nested_source_kernel _ _ _ _ site))(input_values input)instructions)
 (listed_memory(input_caller input))(source_entry_before column).
Proof.
 intros target source selector schema bound checked site controls stores input focus row column instructions Caller Separated Row Column.
 destruct(actual_original_before_column_headers_frame _ _ _ _ _ _ _ _ stores _ focus row column Row Column)as[Headers Frame].
 assert(Contract:input_contract_valid(source_contract_index target)(source_contract_memory target)
 (map snd(decoded_function_parameters(nested_source_kernel _ _ _ _ site)))schema(input_values input)(input_caller input)).
 { destruct Caller as(values&entries&Same&Contract&Globals);subst input.
   rewrite <- (admitted_nested_selected_kernel _ _ _ _ bound checked site);exact Contract. }
 eapply checked_original_source_frame_preserves_inputs;[exact Contract|apply actual_original_focus_derives_output_argument|exact Separated|exact Headers|exact Frame|].
 intros slot Member;apply actual_original_active_slot_has_output_allocation;exact Member.
Qed.
