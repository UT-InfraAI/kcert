(** Active members inherit independent source frontiers. Silent controller
    steps have no event to reflect. Logical member indices are injective. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ThreadStep Interleaving Barrier Trace AccessEvents Ordering OperationalFork OperationalCommutation.
From Kcert.Analyses Require Import scheduling.WorkgroupEventTransport coarsen.CoarsenedPoolCorrespondence.
Import ListNotations.
Open Scope Z_scope.

Definition coarsened_frontier_reflects factor (member:nat->nat) source target :=
 forall index after events event,
 traced_action(AdvanceThread index)target=Returned(after,events) ->In(MemoryEvent event)events ->
 exists original original_events original_event owner,
 (member index<Z.to_nat factor)%nat /\
 traced_action(AdvanceThread(coarsened_source_index factor index(member index)))source=Returned(original,original_events) /\
 In(MemoryEvent original_event)original_events /\event=event_with_owner owner original_event.

Theorem coarsened_pool_frontier_nonconflicting:forall factor member source target,
 0<factor ->frontier_nonconflicting source ->coarsened_frontier_reflects factor member source target ->
 frontier_nonconflicting target.
Proof.
 intros factor member source target Factor Source Reflect first second left right first_events second_events Different
 First Second a b A B Conflict.
 destruct(Reflect _ _ _ _ First A)as[old_left[old_first[a0[owner_a[FirstMember[OldFirst[OldA EqualA]]]]]]].
 destruct(Reflect _ _ _ _ Second B)as[old_right[old_second[b0[owner_b[SecondMember[OldSecond[OldB EqualB]]]]]]].
 subst a b.
 eapply(Source _ _ _ _ _ _ (coarsened_source_indices_distinct _ _ _ _ _ Factor FirstMember SecondMember Different)
 OldFirst OldSecond _ _ OldA OldB).
 apply(proj1(reowned_byte_conflict owner_a owner_b a0 b0));exact Conflict.
Qed.

Theorem coarsened_reowned_advance_reflects:forall factor member index source target original next observation owner event,
 (member index<Z.to_nat factor)%nat ->
 traced_action(AdvanceThread(coarsened_source_index factor index(member index)))source=
 Returned(original,observation_events observation) ->
 traced_action(AdvanceThread index)target=Returned(next,observation_events(option_map(event_with_owner owner)observation)) ->
 In(MemoryEvent event)(observation_events(option_map(event_with_owner owner)observation)) ->
 exists original_events original_event,
 traced_action(AdvanceThread(coarsened_source_index factor index(member index)))source=Returned(original,original_events) /\
 In(MemoryEvent original_event)original_events /\event=event_with_owner owner original_event.
Proof.
 intros factor member index source target original next[observation|]owner event Range Source Target Inside;
 cbn[option_map observation_events]in Inside;[|contradiction].
 destruct Inside as[Equal|[]];inversion Equal;subst.
 exists[MemoryEvent observation],observation;split;[exact Source|];split;[now left|reflexivity].
Qed.
