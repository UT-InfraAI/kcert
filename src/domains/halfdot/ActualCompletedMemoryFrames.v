(** Whole completed memory frames join actual original execution with the
    candidate collective trace. Only observed output bytes may differ. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Invocation Trace Interleaving Barrier NormalizedInvocation.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames.
From Kcert.Domains.halfdot Require Import OriginalSerialFinalFrames.
From Kcert.Domains.halfdot Require Import OriginalSerialOutcomeBridge.
Import ListNotations.
Lemma original_caller_projection_listed_identity:forall caller id,
 owned_caller_projection caller(listed_memory caller)id=listed_memory caller id.
Proof.
 intros caller id;unfold owned_caller_projection;destruct(existsb _ caller)eqn:Listed;[reflexivity|].
 symmetry;apply original_listed_caller_identity_absent;exact Listed.
Qed.
Theorem actual_owned_initial_is_exact_original_caller:forall settings declarations caller
 (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values initial id,
 initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial->
 owned_caller_projection caller(collective_memory initial)id=listed_memory caller id.
Proof.
 intros;rewrite(initialize_owned_invocation_caller_projection _ _ _ _ _ _ _ _ _ id H).
 apply original_caller_projection_listed_identity.
Qed.
Lemma pointwise_memory_headers_frame:forall slots first final,
 (forall id,first id=final id)->memory_headers_equiv first final/\memory_framing slots first final.
Proof. intros slots first final Same;split;[intros id;rewrite(Same id);destruct(final id);reflexivity||exact I|intros id address Outside;rewrite(Same id);destruct(final id);reflexivity||exact I]. Qed.
Theorem actual_original_and_collective_completed_headers_frame:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)
 iw cfg first events final,
 caller_globalsb(input_caller input)=true->
 (forall id,owned_caller_projection(input_caller input)first id=listed_memory(input_caller input)id)->
 reference_trace iw cfg first events final->Forall(machine_event_output_coverage(admitted_nested_active_slots focus))events->
 memory_headers_equiv(ordinary_source_final focus)(owned_caller_projection(input_caller input)final)/\
 memory_framing(admitted_nested_active_slots focus)(ordinary_source_final focus)(owned_caller_projection(input_caller input)final).
Proof.
 intros target source selector schema bound checked site controls stores input focus iw cfg first events final Globals Initial Trace Coverage.
 destruct(actual_immutable_original_final_headers_frame _ _ _ _ _ _ _ _ stores _ focus)as[SourceHeaders SourceFrame].
 assert(Global:caller_global_memory(input_caller input)first).
 { eapply caller_global_memory_from_original_projection;[exact Globals|].
   intros id;rewrite Initial,original_caller_projection_listed_identity;reflexivity. }
 destruct(actual_reference_trace_caller_projection_headers_and_frame _ _ _ _ _ _ _ Global Trace Coverage)as[Headers Frame].
 destruct(pointwise_memory_headers_frame(admitted_nested_active_slots focus)_ _ Initial)as[InitialHeaders InitialFrame].
 split.
 - eapply memory_headers_equiv_trans;[apply memory_headers_equiv_sym;exact SourceHeaders|].
   eapply memory_headers_equiv_trans;[apply memory_headers_equiv_sym;exact InitialHeaders|exact Headers].
 - eapply memory_framing_trans;[apply memory_framing_sym;exact SourceFrame|].
   eapply memory_framing_trans;[apply memory_framing_sym;exact InitialFrame|exact Frame].
Qed.
Theorem actual_complete_schedule_has_reference_memory_trace:forall schedule first final,
 run_barrier_schedule schedule first=Returned final->exists events,
 run_trace schedule first=Returned(final,events)/\
 reference_trace(launch_index_width(settings_limits(collective_settings first)))(settings_memory(collective_settings first))
 (collective_memory first)events(collective_memory final).
Proof.
 intros schedule first final Run;pose proof(run_trace_erasure schedule first)as Erasure;rewrite Run in Erasure.
 unfold erase_trace in Erasure;destruct(run_trace schedule first)as[[after events]|r| |r|r]eqn:Trace;cbn in Erasure;try discriminate.
 inversion Erasure;subst after;exists events;split;[reflexivity|eapply run_trace_reference_memory;exact Trace].
Qed.
