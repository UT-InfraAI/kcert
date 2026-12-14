(** The final numerical observation is paired with a real immutable source
    stage outcome. Source admission and actual collective execution supply
    the witnesses consumed by the numerical transition constructor. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Invocation Trace NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Domains.halfdot Require Import OriginalSerialOutcomeBridge.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames.
From Kcert.Domains.halfdot Require Import CanonicalFinalHalfSlotCoupling.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_completed_collective_has_original_numerical_outcome:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)first events final budget,
 serial_source_contract target source selector schema checked input->caller_globalsb(input_caller input)=true->
 (forall id,owned_caller_projection(input_caller input)first id=listed_memory(input_caller input)id)->
 reference_trace(source_contract_index target)(source_contract_memory target)first events final->
 Forall(machine_event_output_coverage(admitted_nested_active_slots focus))events->
 Forall(actual_canonical_half_slot_witness focus first final budget)(admitted_nested_active_slots focus)->
 exists reference,
 source_stage_outcome _ _ _ _(SerialSourceStage checked)input reference/\
 numerical_memory_observation(config_byte_order(source_contract_memory target))(admitted_nested_active_slots focus)budget
 reference(owned_caller_projection(input_caller input)final).
Proof.
 intros target source selector schema bound checked site controls stores input focus first events final budget Caller Globals Initial Trace Coverage Witnesses.
 exists(ordinary_source_final focus);split.
 - eapply actual_original_focus_is_complete_serial_outcome;[exact stores|exact Caller].
 - eapply actual_complete_candidate_and_canonical_slots_derive_numerical_observation;
   [exact stores|exact Globals|exact Initial|exact Trace|exact Coverage|exact Witnesses].
Qed.
