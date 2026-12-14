(** Trace rules reject releases and later accesses that pass a conflicting pending store. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding AccessEvents Interleaving Barrier Trace Ordering PhaseAdmission.
From Kcert.Test.ir Require Import ReadonlyFusionRegression PendingWriteFrameRegression PrefixTrailQueueRegression
 PrefixIndependenceAdmissionRegression.
From Kcert.Analyses Require Import prefix.DelayedPrefixTraceOrdering.
From Kcert.Test.ir Require Import FusedLaunchAdmissionRegression.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module W:=PendingWriteFrameRegression.
Module Q:=PrefixTrailQueueRegression.
Module D:=PrefixIndependenceAdmissionRegression.
Module A:=FusedLaunchAdmissionRegression.
Definition test_publication:barrier_publication:={|publication_block:=0;
 publication_occurrence:={|occurrence_site:=0;occurrence_loops:=[];occurrence_generation:=0|};
 publication_participants:=[F.fusion_owner;Q.second_owner]|}.
Definition reversed_stores:=[DelayedPrefixStore Q.second_event;DelayedPrefixStore W.left_event].
Lemma reversed_store_alignment:delayed_prefix_trace[W.left_event;Q.second_event][]reversed_stores.
Proof.
 eapply DelayedTraceStore with(remaining:=[W.left_event]);[right;left;reflexivity|intros event[<-|[]];left;reflexivity|].
 eapply DelayedTraceStore with(remaining:=[]);[left;reflexivity|intros event[]|constructor].
Qed.
Example independent_prefix_stores_can_reverse_physical_order:
 phase_ordered_trace(map delayed_event_observation reversed_stores).
Proof.
 eapply delayed_prefix_phase_order with(prefix:=[W.left_event;Q.second_event])(pending:=[W.left_event;Q.second_event])(source:=[]).
 - intros event Member;exact Member.
 - exact reversed_store_alignment.
 - intros read event[]Other.
 - apply D.actual_distinct_participant_writes_have_a_phase_ordered_trace.
 - rewrite app_nil_r;apply D.actual_distinct_participant_writes_have_a_phase_ordered_trace.
Qed.
Definition covered_post_write:=[DelayedPrefixStore W.left_event;DelayedSourceEvent(PublicationEvent test_publication);
 DelayedSourceEvent(MemoryEvent D.overlapping_peer_event)].
Lemma covered_post_alignment:delayed_prefix_trace[W.left_event]
 [PublicationEvent test_publication;MemoryEvent D.overlapping_peer_event]covered_post_write.
Proof.
 eapply DelayedTraceStore with(remaining:=[]);[left;reflexivity|intros event[]|].
 constructor;[intros event[]|constructor;[intros event[]|constructor]].
Qed.
Example a_conflicting_later_owner_uses_the_retained_publication:
 phase_ordered_trace(map delayed_event_observation covered_post_write).
Proof.
 eapply delayed_prefix_phase_order with(prefix:=[W.left_event])(pending:=[W.left_event])
 (source:=[PublicationEvent test_publication;MemoryEvent D.overlapping_peer_event]).
 - intros event Member;exact Member.
 - exact covered_post_alignment.
 - intros read event[]Other.
 - apply(proj1(check_phase_ordered_trace_spec _));reflexivity.
 - apply(proj1(check_phase_ordered_trace_spec _));vm_compute;reflexivity.
Qed.
Example a_release_cannot_pass_a_pending_participant_that_it_covers:
 ~delayed_source_guard[W.left_event](PublicationEvent test_publication).
Proof. intro Guard;apply(Guard W.left_event);left;reflexivity. Qed.
Example a_conflicting_later_access_cannot_pass_a_pending_store:
 ~delayed_source_guard[W.left_event](MemoryEvent D.overlapping_peer_event).
Proof.
 intro Guard;apply(Guard W.left_event);[left;reflexivity|apply byte_conflictb_spec;vm_compute;reflexivity].
Qed.
Definition stores_with_read:=[DelayedPrefixStore Q.second_event;DelayedCallerRead A.caller_read_event;DelayedPrefixStore W.left_event].
Example immutable_caller_reads_can_move_between_independent_prefix_stores:
 phase_ordered_trace(map delayed_event_observation stores_with_read).
Proof.
 eapply delayed_prefix_phase_order with(prefix:=[W.left_event;Q.second_event])(pending:=[W.left_event;Q.second_event])(source:=[]).
 - intros event Member;exact Member.
 - eapply DelayedTraceStore with(remaining:=[W.left_event]);[right;left;reflexivity|intros event[<-|[]];left;reflexivity|].
   constructor;eapply DelayedTraceStore with(remaining:=[]);[left;reflexivity|intros event[]|constructor].
 - intros read event[<-|[]][Equal|[Equal|[Equal|[]]]];injection Equal as <-.
   all:intros[Domain[Overlap Modes]];cbn in Domain,Modes;try discriminate;destruct Modes;discriminate.
 - apply D.actual_distinct_participant_writes_have_a_phase_ordered_trace.
 - rewrite app_nil_r;apply D.actual_distinct_participant_writes_have_a_phase_ordered_trace.
Qed.
Definition aliasing_read:=access_event Q.second_owner ReadAccess 1(F.fusion_allocation(WorkgroupDomain 0)1)0 Store32(Bits(Integer W32)1)[1;0;0;0].
Example an_aliasing_scratch_read_fails_the_immutable_read_rule:
 ~delayed_reads_safe[DelayedCallerRead aliasing_read;DelayedPrefixStore W.left_event].
Proof.
 intro Safe;apply(Safe aliasing_read W.left_event);[left;reflexivity|right;left;reflexivity|
 apply byte_conflictb_spec;vm_compute;reflexivity].
Qed.
