(** Internal assembly from actual source stores and candidate traced stores.
    The pass factory must derive these finite witnesses from checked programs,
    actual execution and the proved numerical fold laws. They are not public
    caller arguments or a numerical meaning callback. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingResult FloatingNumericalBudget RuntimeBinding RuntimeMemory ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory Memref MemoryEquivalence Trace AccessEvents LaunchContext NormalizedInvocation Invocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Analyses Require Import halfdot.SerialOutputFoldSourceFocus.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames.
From Kcert.Analyses Require Import correspondence.ActualOutputEventValues.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Domains.halfdot Require Import OriginalSerialFinalFrames.
From Kcert.Domains.halfdot Require Import OriginalSerialFinalValues.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
Import ListNotations.
Open Scope Z_scope.
Definition actual_final_half_slot_witness {target source selector schema bound checked site controls input}
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)
 first events final(budget:floating_output_slot->Z)slot:Prop:=
 exists row column reference actual before after event earlier later,
 In row(ordinary_source_foci focus)/\In column(focused_source_column_entries row)/\
 slot=original_reached_column_slot focus row column/\floating_raw_valid Binary16 reference/\
 resolve_memref_access(source_contract_index target)(ordinary_source_view focus)
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]=Returned(output_offset slot)/\
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (source_entry_before column)(FloatingMemrefBinding Binary16(ordinary_source_view focus))
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]
 (FloatingBinding(FloatBits Binary16 reference))=Returned(source_entry_after column)/\
 events=earlier++MemoryEvent event::later/\
 reference_trace(source_contract_index target)(source_contract_memory target)first earlier before/\
 write_event_effect(source_contract_memory target)before after event/\event_width event=Store16/\
 event_value event=Bits(Integer W16)actual/\floating_raw_valid Binary16 actual/\
 event_allocation event=output_allocation slot/\event_offset event=output_offset slot/\
 reference_trace(source_contract_index target)(source_contract_memory target)after later final/\
 Forall(machine_event_disjoint_floating_slot slot)later/\
 floating_budget_equiv Binary16(budget slot)reference actual.
Lemma original_observed_slot_is_original_caller_identity:forall caller memory order slot raw,
 memory_headers_equiv(listed_memory caller)memory->floating_slot_value order memory slot=Some raw->
 caller_identityb caller(output_allocation slot)=true.
Proof.
 intros caller memory order slot raw Headers Value;unfold floating_slot_value in Value.
 destruct(memory(output_allocation slot))as[allocation|]eqn:Memory;[|discriminate].
 specialize(Headers(output_allocation slot));rewrite Memory in Headers.
 destruct(listed_memory caller(output_allocation slot))as[original|]eqn:Original;[|contradiction].
 destruct(lookup_allocation_entry _ _ _ Original)as[entry[Member[Identity Equal]]].
 unfold caller_identityb;apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;symmetry;exact Identity].
Qed.
Theorem actual_final_half_slot_witness_derives_observed_values:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)first events final budget slot,
 actual_final_half_slot_witness focus first events final budget slot->exists reference actual,
 floating_slot_value(config_byte_order(source_contract_memory target))(ordinary_source_final focus)slot=Some reference/\
 floating_slot_value(config_byte_order(source_contract_memory target))(owned_caller_projection(input_caller input)final)slot=Some actual/\
 floating_budget_equiv(output_format slot)(budget slot)reference actual.
Proof.
 intros target source selector schema bound checked site controls stores input focus first events final budget slot Witness.
 destruct Witness as[row [column [reference [actual [before [after [event [earlier [later Facts]]]]]]]]].
 destruct Facts as[Row [Column [Slot [ReferenceValid [Resolve [Store [Events [Prefix [Write [Width [Value [ActualValid [Allocation [Offset [Suffix [Disjoint Budget]]]]]]]]]]]]]]]].
 assert(Source:floating_slot_value(config_byte_order(source_contract_memory target))(ordinary_source_final focus)slot=Some reference).
 { rewrite Slot;eapply actual_original_stored_half_is_the_final_observed_half;
   [exact stores|exact Row|exact Column|exact ReferenceValid|rewrite <-Slot;exact Resolve|exact Store]. }
 assert(Format:output_format slot=Binary16)by(rewrite Slot;reflexivity).
 assert(EventSlot:{|output_format:=Binary16;output_allocation:=event_allocation event;output_offset:=event_offset event|}=slot).
 { destruct slot as[format allocation offset];cbn in Allocation,Offset,Format;subst;reflexivity. }
 assert(Candidate:floating_slot_value(config_byte_order(source_contract_memory target))final slot=Some actual).
 { rewrite <-EventSlot;eapply (actual_store16_with_later_disjoint_events_defines_final_half_slot (output_profile:=Kcert.Analyses.collective.OwnedOutputProfile.half_output_profile));
   [exact Write|exact Width|exact Value|exact ActualValid|exact Suffix|cbn[Kcert.Analyses.collective.OwnedOutputProfile.owned_output_format Kcert.Analyses.collective.OwnedOutputProfile.half_output_profile];rewrite EventSlot;exact Disjoint]. }
 assert(Caller:caller_identityb(input_caller input)(output_allocation slot)=true).
 { eapply original_observed_slot_is_original_caller_identity;
   [exact(proj1(actual_immutable_original_final_headers_frame _ _ _ _ _ _ _ _ stores _ focus))|exact Source]. }
 exists reference,actual;split;[exact Source|].
 split;[rewrite(projected_floating_slot_is_actual _ _ _ _ Caller);exact Candidate|rewrite Format;exact Budget].
Qed.
Theorem actual_complete_source_and_candidate_derive_numerical_observation:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)first events final budget,
 caller_globalsb(input_caller input)=true->
 (forall id,owned_caller_projection(input_caller input)first id=listed_memory(input_caller input)id)->
 reference_trace(source_contract_index target)(source_contract_memory target)first events final->
 Forall(machine_event_output_coverage(admitted_nested_active_slots focus))events->
 Forall(actual_final_half_slot_witness focus first events final budget)(admitted_nested_active_slots focus)->
 numerical_memory_observation(config_byte_order(source_contract_memory target))(admitted_nested_active_slots focus)budget
 (ordinary_source_final focus)(owned_caller_projection(input_caller input)final).
Proof.
 intros target source selector schema bound checked site controls stores input focus first events final budget Global Initial Trace Coverage Witnesses.
 destruct(actual_original_and_collective_completed_headers_frame _ _ _ _ _ _ _ _ stores _ focus _ _ _ _ _ Global Initial Trace Coverage)as[Headers Frame].
 split;[exact Headers|]. split;[exact Frame|].
 intros slot Member;rewrite Forall_forall in Witnesses.
 eapply actual_final_half_slot_witness_derives_observed_values;[exact stores|apply Witnesses;exact Member].
Qed.
