(** Before the first release, owned publication cannot change caller bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory AccessEvents Interleaving Barrier Trace Progress Invocation.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import collective.BlockPoolConflicts collective.SingleBarrierCollective correspondence.CallerProjectionTraceFrames.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma actual_action_publication_ledger_extends:forall action state next events,
 traced_action action state=Returned(next,events)->
 exists added,collective_publications next=added++collective_publications state.
Proof.
 intros action state next events Step.
 assert(Action:collective_action action state=Returned next).
 { pose proof(traced_action_erasure action state)as Erased;rewrite Step in Erased;exact(eq_sym Erased). }
 destruct action as[index|index];cbn[collective_action]in Action.
 - destruct(advance_collective_local _ _ _ Action)as[Settings[Capabilities[Contexts[Publications Others]]]].
   exists [];exact Publications.
 - destruct(release_block_publication _ _ _ Action)as[publication[Publications Participants]].
   exists[publication];exact Publications.
Qed.
Theorem actual_run_publication_ledger_extends:forall schedule state final events,
 run_trace schedule state=Returned(final,events)->
 exists added,collective_publications final=added++collective_publications state.
Proof.
 induction schedule as[|action rest IH];intros state final events Run;cbn[run_trace]in Run.
 - inversion Run;subst;exists [];reflexivity.
 - destruct(traced_action action state)as[[middle first]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace rest middle)as[[after later]|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate;inversion Run;subst after events.
   destruct(actual_action_publication_ledger_extends _ _ _ _ Step)as[first_added First].
   destruct(IH _ _ _ Tail)as[later_added Later].
   exists(later_added++first_added);rewrite Later,First,app_assoc;reflexivity.
Qed.
Lemma actual_run_empty_publication_ledger_has_empty_origin:forall schedule state final events,
 run_trace schedule state=Returned(final,events)->collective_publications final=[]->collective_publications state=[].
Proof.
 intros schedule state final events Run Empty.
 destruct(actual_run_publication_ledger_extends _ _ _ _ Run)as[added Ledger].
 rewrite Empty in Ledger;symmetry in Ledger;apply app_eq_nil in Ledger;exact(proj2 Ledger).
Qed.
Theorem actual_unreleased_owned_run_has_no_global_output_events:forall initial inputs output slot,
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event inputs output slot current event)->
 forall schedule state final events,
 reachable_collective initial state->run_trace schedule state=Returned(final,events)->collective_publications final=[]->
 Forall(machine_event_output_coverage [])events.
Proof.
 intros initial inputs output slot Roles schedule;induction schedule as[|action rest IH];intros state final events Reach Run Empty;cbn[run_trace]in Run.
 - inversion Run;subst;constructor.
 - destruct(traced_action action state)as[[middle first]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace rest middle)as[[after later]|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate;inversion Run;subst after events.
   assert(MiddleEmpty:collective_publications middle=[])
   by(eapply actual_run_empty_publication_ledger_has_empty_origin;[exact Tail|exact Empty]).
   assert(StateEmpty:collective_publications state=[]).
   { destruct(actual_action_publication_ledger_extends _ _ _ _ Step)as[added Ledger].
     rewrite MiddleEmpty in Ledger;symmetry in Ledger;apply app_eq_nil in Ledger;exact(proj2 Ledger). }
   apply Forall_app;split.
   + apply Forall_forall;intros event Member;destruct event as[access|publication];[|exact I].
     unfold machine_event_output_coverage,global_write_output_coverage;intros Write Global.
     destruct action as[index|index].
     * pose proof(Roles state Reach index middle first access Step Member)as Role.
       unfold owned_block_pool_event,owned_block_publication_event in Role;rewrite StateEmpty in Role;cbn[single_barrier_released]in Role.
       destruct Role as[[[Domain Read]Input]|[Shared Rest]];congruence.
     * assert(Action:release_block index state=Returned middle).
       { pose proof(traced_action_erasure(ReleaseBlock index)state)as Erased;rewrite Step in Erased;exact(eq_sym Erased). }
       destruct(release_block_publication _ _ _ Action)as[p[Ledger Rest]];rewrite MiddleEmpty in Ledger;discriminate.
   + apply(IH middle final later);[eapply ReachAction;[exact Reach|exact Step]|exact Tail|exact Empty].
Qed.
Theorem actual_unreleased_owned_run_frames_all_caller_bytes:forall initial inputs output slot caller schedule final events,
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event inputs output slot current event)->
 caller_global_memory caller(collective_memory initial)->
 run_trace schedule initial=Returned(final,events)->collective_publications final=[]->
 memory_headers_equiv(owned_caller_projection caller(collective_memory initial))(owned_caller_projection caller(collective_memory final))/\
 memory_framing [](owned_caller_projection caller(collective_memory initial))(owned_caller_projection caller(collective_memory final)).
Proof.
 intros initial inputs output slot caller schedule final events Roles Global Run Empty.
 eapply actual_reference_trace_caller_projection_headers_and_frame.
 - exact Global.
 - eapply run_trace_reference_memory;exact Run.
 - eapply actual_unreleased_owned_run_has_no_global_output_events;[exact Roles|constructor|exact Run|exact Empty].
Qed.

End OutputProfile.
