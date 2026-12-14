(** Source phase admission rules out cross-owner conflicts before release. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents Interleaving Barrier Trace Progress Ordering PhaseAdmission.
From Kcert.Analyses Require Import correspondence.ActualReachableInputAllocations execution.PendingWriteFrame scheduling.PendingOwnerQueue.
Import ListNotations.

Lemma phase_ordered_trace_suffix:forall prefix suffix,
 phase_ordered_trace(prefix++suffix)->phase_ordered_trace suffix.
Proof. induction prefix;intros suffix Ordered;[exact Ordered|apply IHprefix;eapply phase_ordered_trace_tail;exact Ordered]. Qed.
Theorem admitted_reachable_trace_order:forall initial(certificate:phase_source_certificate initial)state schedule final events,
 reachable_collective initial state->run_trace schedule state=Returned(final,events)->phase_ordered_trace events.
Proof.
 intros initial certificate state schedule final events Reach Run.
 destruct(actual_reachable_collective_has_trace _ _ Reach)as[prefix[first Before]].
 eapply phase_ordered_trace_suffix with(prefix:=first).
 eapply phase_source_order with(schedule:=prefix++schedule)(final:=final);[exact certificate|].
 rewrite run_trace_append,Before;cbn[bind_execution];rewrite Run;reflexivity.
Qed.
Lemma memory_trace_has_no_publication:forall events index publication,
 nth_error(map MemoryEvent events)index<>Some(PublicationEvent publication).
Proof.
 intros events index publication;rewrite nth_error_map;destruct(nth_error events index);discriminate.
Qed.
Lemma memory_trace_order_edge_owner:forall events i j first second,
 nth_error(map MemoryEvent events)i=Some(MemoryEvent first)->
 nth_error(map MemoryEvent events)j=Some(MemoryEvent second)->
 order_edge(map MemoryEvent events)i j->event_owner first=event_owner second.
Proof.
 intros events i j first second First Second Edge;inversion Edge;subst.
 - assert(a=first)by congruence;assert(b=second)by congruence;subst;assumption.
 - exfalso;eapply memory_trace_has_no_publication;eassumption.
Qed.
Theorem phase_ordered_prefix_cross_owner_independent:forall events first second,
 phase_ordered_trace(map MemoryEvent events)->In first events->In second events->
 event_owner first<>event_owner second->~byte_conflict first second.
Proof.
 intros events first second Ordered First Second Different Conflict.
 apply In_nth_error in First as[i First];apply In_nth_error in Second as[j Second].
 assert(FirstAt:nth_error(map MemoryEvent events)i=Some(MemoryEvent first))by(rewrite nth_error_map,First;reflexivity).
 assert(SecondAt:nth_error(map MemoryEvent events)j=Some(MemoryEvent second))by(rewrite nth_error_map,Second;reflexivity).
 destruct(Nat.lt_trichotomy i j)as[Before|[Equal|After]].
 - apply Different;eapply memory_trace_order_edge_owner;[exact FirstAt|exact SecondAt|eapply Ordered;eassumption].
 - subst j;assert(first=second)by congruence;subst;apply Different;reflexivity.
 - apply Different;symmetry;eapply memory_trace_order_edge_owner;[exact SecondAt|exact FirstAt|].
   eapply Ordered;[exact After|exact SecondAt|exact FirstAt|apply byte_conflict_symmetric;exact Conflict].
Qed.
Theorem admitted_prefix_publications_independent:forall initial(certificate:phase_source_certificate initial)state schedule final events pending,
 reachable_collective initial state->run_trace schedule state=Returned(final,map MemoryEvent events)->incl pending events->
 forall first second,In first pending->In second pending->event_owner first<>event_owner second->~byte_conflict first second.
Proof.
 intros initial certificate state schedule final events pending Reach Run Included first second First Second Different.
 eapply phase_ordered_prefix_cross_owner_independent;
 [eapply admitted_reachable_trace_order;[exact certificate|exact Reach|exact Run]|apply Included;exact First|apply Included;exact Second|exact Different].
Qed.
Theorem admitted_pending_queue_head_independent:forall initial(certificate:phase_source_certificate initial)state schedule final events pending owner event rest,
 reachable_collective initial state->run_trace schedule state=Returned(final,map MemoryEvent events)->incl pending events->
 pending_owner_queue owner pending=event::rest->
 forall earlier,In earlier pending->event_owner earlier<>owner->~byte_conflict earlier event.
Proof.
 intros initial certificate state schedule final events pending owner event rest Reach Run Included Queue earlier Earlier Other.
 assert(Event:In event pending/\event_owner event=owner).
 { apply(proj1(pending_owner_queue_member _ _ _));rewrite Queue;left;reflexivity. }
 eapply admitted_prefix_publications_independent;
 [exact certificate|exact Reach|exact Run|exact Included|exact Earlier|exact(proj1 Event)|rewrite(proj2 Event);exact Other].
Qed.
