(** Source admission supplies independence for the candidate's delayed stores.
    Exact per-prefix store trails connect local fusion to an actual source run. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
 Progress PhaseAdmission Ordering.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail execution.PendingWriteFrame scheduling.PendingOwnerQueue prefix.PendingPrefixInitialization admission.PrefixIndependenceAdmission.
From Kcert.Analyses Require Import collective.ObservedPrefixCollective prefix.CompleteFusedPrefix.
Import ListNotations.

Definition prefix_store_trails_equal first second:=Forall2(fun left right=>write_trail left=write_trail right)first second.
Theorem prefix_store_trails_equal_pending:forall first second,
 prefix_store_trails_equal first second->initial_pending_publications first=initial_pending_publications second.
Proof.
 intros first second Equal;induction Equal;[reflexivity|].
 change(write_trail x++initial_pending_publications l=write_trail y++initial_pending_publications l').
 rewrite H,IHEqual;reflexivity.
Qed.
Lemma pending_publications_in_source_events:forall trails,
 incl(initial_pending_publications trails)(concat trails).
Proof.
 intros trails event Member;rewrite<-write_trail_concat in Member;unfold write_trail in Member;
 apply filter_In in Member;exact(proj1 Member).
Qed.

Theorem source_aligned_prefix_pool:forall initial(certificate:phase_source_certificate initial)state fallback generation
 source_plans candidate_plans final source_trails candidate_trails,
 reachable_collective initial state->
 observed_prefix_initialization(launch_index_width(settings_limits(collective_settings state)))(settings_memory(collective_settings state))
 source_plans(collective_memory state)final source_trails->
 Forall(physical_prefix_entry(collective_settings state))source_plans->
 collective_threads state=map(prefix_initial_thread fallback generation)source_plans->
 observed_prefix_initialization(launch_index_width(settings_limits(collective_settings state)))(settings_memory(collective_settings state))
 candidate_plans(collective_memory state)final candidate_trails->
 NoDup(map prefix_entry_owner candidate_plans)->prefix_store_trails_equal candidate_trails source_trails->
 exists schedule,
 run_trace schedule state=Returned
  (with_collective state(map(prefix_final_thread fallback generation)source_plans)final(collective_publications state),map MemoryEvent(concat source_trails))/\
 pending_write_frame(launch_index_width(settings_limits(collective_settings state)))(settings_memory(collective_settings state))
  (initial_pending_publications candidate_trails)(collective_memory state)final/\
 Forall2(fun entry events=>pending_owner_queue(prefix_entry_owner entry)(initial_pending_publications candidate_trails)=write_trail events)
  candidate_plans candidate_trails/\
 (forall pending, incl pending(initial_pending_publications candidate_trails)->forall first second,
  In first pending->In second pending->event_owner first<>event_owner second->~byte_conflict first second).
Proof.
 intros initial certificate state fallback generation source_plans candidate_plans final source_trails candidate_trails
 Reach Source Physical Threads Candidate Distinct Equal.
 destruct(observed_prefix_pool_collective fallback(collective_settings state)(collective_capabilities state)generation
  source_plans(collective_memory state)final source_trails Source Physical state[]eq_refl eq_refl eq_refl Threads)as[schedule Run].
 exists schedule;split;[exact Run|];split;[eapply prefix_initialization_pending_frame;exact Candidate|];split.
 - eapply distinct_prefix_initialization_queues;[exact Candidate|exact Distinct].
 - intros pending Included first second First Second Different.
   eapply admitted_prefix_publications_independent;
   [exact certificate|exact Reach|exact Run| |exact First|exact Second|exact Different].
   intros event Member;apply pending_publications_in_source_events.
   rewrite<-(prefix_store_trails_equal_pending _ _ Equal);apply Included;exact Member.
Qed.

Theorem phase_ordered_cross_block_independent:forall events first second,
 phase_ordered_trace events->In(MemoryEvent first)events->In(MemoryEvent second)events->
 context_block(event_owner first)<>context_block(event_owner second)->~byte_conflict first second.
Proof.
 intros events first second Ordered First Second Different Conflict.
 apply In_nth_error in First as[i First];apply In_nth_error in Second as[j Second].
 destruct(PeanoNat.Nat.lt_trichotomy i j)as[Before|[Equal|After]].
 - pose proof(Ordered i j first second Before First Second Conflict)as Edge.
   destruct(order_edge_owners _ _ _ Edge)as[a[b[A[B Same]]]];apply Different;congruence.
 - subst j;assert(first=second)by congruence;subst;apply Different;reflexivity.
 - pose proof(Ordered j i second first After Second First(byte_conflict_symmetric _ _ Conflict))as Edge.
   destruct(order_edge_owners _ _ _ Edge)as[a[b[A[B Same]]]];apply Different;congruence.
Qed.
Theorem admitted_prefix_future_block_independent:forall initial(certificate:phase_source_certificate initial)state prefix cut first_events
 suffix final later pending event,
 reachable_collective initial state->run_trace prefix state=Returned(cut,first_events)->
 run_trace suffix cut=Returned(final,later)->incl(map MemoryEvent pending)first_events->
 In(MemoryEvent event)later->
 (forall earlier,In earlier pending->context_block(event_owner earlier)<>context_block(event_owner event))->
 forall earlier,In earlier pending->~byte_conflict earlier event.
Proof.
 intros initial certificate state prefix cut first_events suffix final later pending event Reach Prefix Suffix Included Event Other earlier Member.
 assert(Full:run_trace(prefix++suffix)state=Returned(final,first_events++later)).
 { rewrite run_trace_append,Prefix;cbn[bind_execution];rewrite Suffix;reflexivity. }
 eapply phase_ordered_cross_block_independent;
 [eapply admitted_reachable_trace_order;[exact certificate|exact Reach|exact Full]| | |apply Other;exact Member].
 - apply in_or_app;left;apply Included;apply in_map;exact Member.
 - apply in_or_app;right;exact Event.
Qed.
