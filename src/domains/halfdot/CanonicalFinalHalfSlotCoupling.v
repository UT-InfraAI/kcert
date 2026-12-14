(** A different complete canonical schedule may witness each output slot.
    Collective confluence supplies exact caller-byte equivalence to the
    actual completed candidate. The numerical bound is then transported. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence Trace NormalizedInvocation Invocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
From Kcert.Domains.halfdot Require Import ActualFinalHalfSlotCoupling.
Import ListNotations.
Open Scope Z_scope.
Definition actual_canonical_half_slot_witness {target source selector schema bound checked site controls input}
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)
 first actual_final(budget:floating_output_slot->Z)slot:Prop:=
 exists canonical_events canonical_final,
 actual_final_half_slot_witness focus first canonical_events canonical_final budget slot/\
 byte_memory_equiv(owned_caller_projection(input_caller input)canonical_final)
 (owned_caller_projection(input_caller input)actual_final).
Theorem actual_canonical_half_slot_witness_derives_observed_values:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)first final budget slot,
 actual_canonical_half_slot_witness focus first final budget slot->exists reference actual,
 floating_slot_value(config_byte_order(source_contract_memory target))(ordinary_source_final focus)slot=Some reference/\
 floating_slot_value(config_byte_order(source_contract_memory target))(owned_caller_projection(input_caller input)final)slot=Some actual/\
 floating_budget_equiv(output_format slot)(budget slot)reference actual.
Proof.
 intros target source selector schema bound checked site controls stores input focus first final budget slot[events[canonical[Witness Equivalent]]].
 destruct(actual_final_half_slot_witness_derives_observed_values _ _ _ _ _ _ _ _ stores _ focus _ _ _ _ _ Witness)
 as[reference[actual[Source[Candidate Bound]]]].
 exists reference,actual;split;[exact Source|]. split;[|exact Bound].
 rewrite <-(floating_slot_value_byte_equiv _ _ _ _ Equivalent);exact Candidate.
Qed.
Theorem actual_complete_candidate_and_canonical_slots_derive_numerical_observation:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)first events final budget,
 caller_globalsb(input_caller input)=true->
 (forall id,owned_caller_projection(input_caller input)first id=listed_memory(input_caller input)id)->
 reference_trace(source_contract_index target)(source_contract_memory target)first events final->
 Forall(machine_event_output_coverage(admitted_nested_active_slots focus))events->
 Forall(actual_canonical_half_slot_witness focus first final budget)(admitted_nested_active_slots focus)->
 numerical_memory_observation(config_byte_order(source_contract_memory target))(admitted_nested_active_slots focus)budget
 (ordinary_source_final focus)(owned_caller_projection(input_caller input)final).
Proof.
 intros target source selector schema bound checked site controls stores input focus first events final budget Global Initial Trace Coverage Witnesses.
 destruct(actual_original_and_collective_completed_headers_frame _ _ _ _ _ _ _ _ stores _ focus _ _ _ _ _ Global Initial Trace Coverage)as[Headers Frame].
 split;[exact Headers|]. split;[exact Frame|].
 intros slot Member;rewrite Forall_forall in Witnesses.
 eapply actual_canonical_half_slot_witness_derives_observed_values;[exact stores|apply Witnesses;exact Member].
Qed.
