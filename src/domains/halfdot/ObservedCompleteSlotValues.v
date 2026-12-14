(** Observed source outcomes and actual complete candidate slot values join one reference. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingValue FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory MemoryEquivalence Trace Invocation NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Domains.halfdot Require Import OriginalSerialOutcomeBridge ActualCompletedMemoryFrames.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames.
Import ListNotations.
Definition actual_observed_complete_half_slot_values target source selector schema
 (checked:checked_serial_source target source selector schema)input final(budget:floating_output_slot->Z)slot:Prop:=
 exists reference source_raw actual,
 source_stage_outcome _ _ _ _(SerialSourceStage checked)input reference/\
 output_format slot=Binary16/\
 floating_slot_value(config_byte_order(source_contract_memory target))reference slot=Some source_raw/\
 floating_slot_value(config_byte_order(source_contract_memory target))(owned_caller_projection(input_caller input)final)slot=Some actual/\
 floating_budget_equiv Binary16(budget slot)source_raw actual.
Theorem actual_observed_complete_half_slot_values_share_one_reference:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)final budget slot,
 serial_source_contract target source selector schema checked input->
 actual_observed_complete_half_slot_values target source selector schema checked input final budget slot->
 exists reference actual,
 floating_slot_value(config_byte_order(source_contract_memory target))(ordinary_source_final focus)slot=Some reference/\
 floating_slot_value(config_byte_order(source_contract_memory target))(owned_caller_projection(input_caller input)final)slot=Some actual/\
 floating_budget_equiv(output_format slot)(budget slot)reference actual.
Proof.
 intros target source selector schema bound checked site controls stores input focus final budget slot Caller
 [reference[source_raw[actual[Outcome[Format[Source[Candidate Budget]]]]]]].
 exists source_raw,actual;split.
 - rewrite(floating_slot_value_byte_equiv _ _ _ _
 (actual_original_focus_matches_every_serial_outcome _ _ _ _ _ _ _ _ stores _ focus reference Caller Outcome));exact Source.
 - split;[exact Candidate|rewrite Format;exact Budget].
Qed.
Theorem actual_complete_candidate_and_observed_slot_values_derive_numerical_outcome:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)first events final budget,
 serial_source_contract target source selector schema checked input->caller_globalsb(input_caller input)=true->
 (forall id,owned_caller_projection(input_caller input)first id=listed_memory(input_caller input)id)->
 reference_trace(source_contract_index target)(source_contract_memory target)first events final->
 Forall(machine_event_output_coverage(admitted_nested_active_slots focus))events->
 Forall(actual_observed_complete_half_slot_values target source selector schema checked input final budget)(admitted_nested_active_slots focus)->
 exists reference,
 source_stage_outcome _ _ _ _(SerialSourceStage checked)input reference/\
 numerical_memory_observation(config_byte_order(source_contract_memory target))(admitted_nested_active_slots focus)budget
 reference(owned_caller_projection(input_caller input)final).
Proof.
 intros target source selector schema bound checked site controls stores input focus first events final budget Caller Global Initial Trace Coverage Values.
 exists(ordinary_source_final focus);split.
 - eapply actual_original_focus_is_complete_serial_outcome;[exact stores|exact Caller].
 - destruct(actual_original_and_collective_completed_headers_frame _ _ _ _ _ _ _ _ stores _ focus _ _ _ _ _ Global Initial Trace Coverage)as[Headers Frame].
   split;[exact Headers|];split;[exact Frame|].
   intros slot Member;rewrite Forall_forall in Values.
   eapply actual_observed_complete_half_slot_values_share_one_reference;
   [exact stores|exact Caller|apply Values;exact Member].
Qed.
