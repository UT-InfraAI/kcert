(** Per-slot original observer outcomes share one immutable source semantics.
    Exact serial outcome uniqueness transports their raw source halves to
    one complete reference. Canonical candidate schedules use confluence. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory MemoryEquivalence AccessEvents Trace NormalizedInvocation Invocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Domains.halfdot Require Import OriginalSerialFinalFrames.
From Kcert.Domains.halfdot Require Import OriginalSerialOutcomeBridge.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames.
From Kcert.Analyses Require Import correspondence.ActualOutputEventValues.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
From Kcert.Domains.halfdot Require Import ActualFinalHalfSlotCoupling.
Import ListNotations.
Open Scope Z_scope.
Definition actual_observed_canonical_half_slot_witness target source selector schema
 (checked:checked_serial_source target source selector schema)input first final(budget:floating_output_slot->Z)slot:Prop:=
 exists reference source_raw actual canonical_events canonical_final before after event earlier later,
 source_stage_outcome _ _ _ _(SerialSourceStage checked)input reference/\
 floating_slot_value(config_byte_order(source_contract_memory target))reference slot=Some source_raw/\
 output_format slot=Binary16/\
 canonical_events=earlier++MemoryEvent event::later/\
 reference_trace(source_contract_index target)(source_contract_memory target)first earlier before/\
 write_event_effect(source_contract_memory target)before after event/\
 event_width event=Store16/\event_value event=Bits(Integer W16)actual/\floating_raw_valid Binary16 actual/\
 event_allocation event=output_allocation slot/\event_offset event=output_offset slot/\
 reference_trace(source_contract_index target)(source_contract_memory target)after later canonical_final/\
 Forall(machine_event_disjoint_floating_slot slot)later/\
 byte_memory_equiv(owned_caller_projection(input_caller input)canonical_final)(owned_caller_projection(input_caller input)final)/\
 floating_budget_equiv Binary16(budget slot)source_raw actual.
Theorem actual_observed_canonical_half_slot_derives_one_reference_values:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)first final budget slot,
 serial_source_contract target source selector schema checked input->
 actual_observed_canonical_half_slot_witness target source selector schema checked input first final budget slot->
 exists reference actual,
 floating_slot_value(config_byte_order(source_contract_memory target))(ordinary_source_final focus)slot=Some reference/\
 floating_slot_value(config_byte_order(source_contract_memory target))(owned_caller_projection(input_caller input)final)slot=Some actual/\
 floating_budget_equiv(output_format slot)(budget slot)reference actual.
Proof.
 intros target source selector schema bound checked site controls stores input focus first final budget slot Caller Witness.
 destruct Witness as[reference[source_raw[actual[events[canonical[before[after[event[earlier[later Facts]]]]]]]]]].
 destruct Facts as[Outcome[Reference[Format[Events[Prefix[Write[Width[Value[Valid[Allocation[Offset[Suffix[Disjoint[Equivalent Budget]]]]]]]]]]]]]].
 assert(Source:floating_slot_value(config_byte_order(source_contract_memory target))(ordinary_source_final focus)slot=Some source_raw).
 { rewrite(floating_slot_value_byte_equiv _ _ _ _ (actual_original_focus_matches_every_serial_outcome _ _ _ _ _ _ _ _ stores _ focus reference Caller Outcome));exact Reference. }
 assert(EventSlot:{|output_format:=Binary16;output_allocation:=event_allocation event;output_offset:=event_offset event|}=slot).
 { destruct slot as[format allocation offset];cbn in Allocation,Offset,Format;subst;reflexivity. }
 assert(Canonical:floating_slot_value(config_byte_order(source_contract_memory target))canonical slot=Some actual).
 { rewrite <-EventSlot;eapply (actual_store16_with_later_disjoint_events_defines_final_half_slot (output_profile:=Kcert.Analyses.collective.OwnedOutputProfile.half_output_profile));
 [exact Write|exact Width|exact Value|exact Valid|exact Suffix|cbn[Kcert.Analyses.collective.OwnedOutputProfile.owned_output_format Kcert.Analyses.collective.OwnedOutputProfile.half_output_profile];rewrite EventSlot;exact Disjoint]. }
 assert(Identity:caller_identityb(input_caller input)(output_allocation slot)=true).
 { eapply original_observed_slot_is_original_caller_identity;
 [exact(proj1(actual_immutable_original_final_headers_frame _ _ _ _ _ _ _ _ stores _ focus))|exact Source]. }
 exists source_raw,actual;split;[exact Source|]. split;[|rewrite Format;exact Budget].
 rewrite <-(floating_slot_value_byte_equiv _ _ _ _ Equivalent).
 rewrite(projected_floating_slot_is_actual _ _ _ _ Identity);exact Canonical.
Qed.
Theorem actual_complete_candidate_and_observed_canonical_slots_derive_original_numerical_outcome:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)first events final budget,
 serial_source_contract target source selector schema checked input->caller_globalsb(input_caller input)=true->
 (forall id,owned_caller_projection(input_caller input)first id=listed_memory(input_caller input)id)->
 reference_trace(source_contract_index target)(source_contract_memory target)first events final->
 Forall(machine_event_output_coverage(admitted_nested_active_slots focus))events->
 Forall(actual_observed_canonical_half_slot_witness target source selector schema checked input first final budget)(admitted_nested_active_slots focus)->
 exists reference,
 source_stage_outcome _ _ _ _(SerialSourceStage checked)input reference/\
 numerical_memory_observation(config_byte_order(source_contract_memory target))(admitted_nested_active_slots focus)budget
 reference(owned_caller_projection(input_caller input)final).
Proof.
 intros target source selector schema bound checked site controls stores input focus first events final budget Caller Global Initial Trace Coverage Witnesses.
 exists(ordinary_source_final focus);split.
 - eapply actual_original_focus_is_complete_serial_outcome;[exact stores|exact Caller].
 - destruct(actual_original_and_collective_completed_headers_frame _ _ _ _ _ _ _ _ stores _ focus _ _ _ _ _ Global Initial Trace Coverage)as[Headers Frame].
   split;[exact Headers|]. split;[exact Frame|].
   intros slot Member;rewrite Forall_forall in Witnesses.
   eapply actual_observed_canonical_half_slot_derives_one_reference_values;
   [exact stores|exact Caller|apply Witnesses;exact Member].
Qed.
