(** Source phase order supplies the independence premise for queue discharge. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding AccessEvents LaunchContext ThreadStep Interleaving Barrier Trace Progress Ordering PhaseAdmission.
From Kcert.Analyses Require Import scheduling.PendingOwnerQueue.
From Kcert.Test.ir Require Import ReadonlyFusionRegression PendingWriteFrameRegression PrefixTrailQueueRegression BarrierCutAdmissionRegression.
From Kcert.Analyses Require Import admission.PrefixIndependenceAdmission.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Module W:=PendingWriteFrameRegression.
Module Q:=PrefixTrailQueueRegression.
Module A:=BarrierCutAdmissionRegression.
Example actual_distinct_participant_writes_have_a_phase_ordered_trace:
 phase_ordered_trace(map MemoryEvent Q.owned_pending).
Proof. apply(proj1(check_phase_ordered_trace_spec _));vm_compute;reflexivity. Qed.
Example source_order_implies_independence_for_both_queue_owners:
 ~byte_conflict W.left_event Q.second_event/\~byte_conflict Q.second_event W.left_event.
Proof.
 split;eapply phase_ordered_prefix_cross_owner_independent with(events:=Q.owned_pending);
 [exact actual_distinct_participant_writes_have_a_phase_ordered_trace|left;reflexivity|right;left;reflexivity|discriminate|
 exact actual_distinct_participant_writes_have_a_phase_ordered_trace|right;left;reflexivity|left;reflexivity|discriminate].
Qed.
Definition overlapping_peer_event:=access_event Q.second_owner WriteAccess 1(F.fusion_allocation(WorkgroupDomain 0)1)
 0 Store32(Bits(Integer W32)28)[28;0;0;0].
Example an_overlapping_peer_store_has_no_phase_order_without_a_release:
 ~phase_ordered_trace(map MemoryEvent[W.left_event;overlapping_peer_event]).
Proof. intro Ordered;apply check_no_unordered_conflict_complete in Ordered;vm_compute in Ordered;discriminate. Qed.
Example order_from_before_the_reachable_state_does_not_supply_a_suffix_release:
 forall(certificate:phase_source_certificate A.cut_initial)state schedule final events,
 reachable_collective A.cut_initial state->run_trace schedule state=Returned(final,map MemoryEvent events)->
 forall first second,In first events->In second events->event_owner first<>event_owner second->~byte_conflict first second.
Proof.
 intros certificate state schedule final events Reach Run first second First Second Different.
 eapply admitted_prefix_publications_independent with(pending:=events);
 [exact certificate|exact Reach|exact Run|intros event Member;exact Member|exact First|exact Second|exact Different].
Qed.
Example source_admission_supplies_the_actual_queue_discharge_premise:
 forall(certificate:phase_source_certificate A.cut_initial)state schedule final events pending owner event rest,
 reachable_collective A.cut_initial state->run_trace schedule state=Returned(final,map MemoryEvent events)->incl pending events->
 pending_owner_queue owner pending=event::rest->forall earlier,
 In earlier pending->event_owner earlier<>owner->~byte_conflict earlier event.
Proof. intros;eapply admitted_pending_queue_head_independent;eassumption. Qed.
