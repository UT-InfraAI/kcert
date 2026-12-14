(** A ready merged workgroup makes each covered logical workgroup ready. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedOwnerBlocks coalesce.CoalescedBarrierBatch.
Import ListNotations.
Open Scope Z_scope.
Record coalesced_barrier_pair limits groups original(first second:barrier_thread):Prop:={
 coalesced_barrier_context:thread_context(collective_thread first)=
 coalesced_virtual_context groups original(thread_context(collective_thread second));
 coalesced_barrier_launch:context_launch(thread_context(collective_thread second))=coalesced_launch groups original;
 coalesced_barrier_valid:launch_context_valid limits(thread_context(collective_thread second));
 coalesced_barrier_generation:collective_generation first=collective_generation second;
 coalesced_barrier_occurrence:option_map wait_occurrence(collective_wait first)=option_map wait_occurrence(collective_wait second)
}.
Theorem coalesced_barrier_waiting_matches:forall limits groups original first second token,
 coalesced_barrier_pair limits groups original first second->waiting_matches token first=waiting_matches token second.
Proof.
 intros limits groups original first second token[Contexts Shape Valid Generation Occurrences].
 unfold waiting_matches;rewrite Generation.
 destruct(collective_wait first)as[old_wait|],(collective_wait second)as[new_wait|];cbn in Occurrences|-*;try discriminate;[|reflexivity].
 injection Occurrences as Occurrence;rewrite Occurrence;reflexivity.
Qed.
Theorem coalesced_barrier_block_parent:forall limits groups original first second,
 checked_coalesced_launch limits groups original->coalesced_barrier_pair limits groups original first second->
 Z.of_N(block_of_thread first)/groups=Z.of_N(block_of_thread second).
Proof.
 intros limits groups original first second Checked[Contexts Shape Valid Generation Occurrences].
 unfold block_of_thread;rewrite Contexts;eapply(proj1(coalesced_owner_block_quotient _ _ _ _ Checked Shape Valid)).
Qed.
Definition coalesced_barrier_pool_coverage limits groups original old_pool new_pool:=forall first,
 In first old_pool->exists second,In second new_pool /\coalesced_barrier_pair limits groups original first second.
Theorem coalesced_logical_waiters_ready:forall limits groups original old_pool new_pool parent logical token,
 checked_coalesced_launch limits groups original->coalesced_barrier_pool_coverage limits groups original old_pool new_pool->
 Z.of_N logical/groups=Z.of_N parent->
 (forall thread,In thread new_pool->block_of_thread thread=parent->waiting_matches token thread=true)->
 forallb(waiting_matches token)(block_participants logical old_pool)=true.
Proof.
 intros limits groups original old_pool new_pool parent logical token Checked Coverage Parent Ready.
 apply forallb_forall;intros first Member;unfold block_participants in Member;apply filter_In in Member as[Member Block].
 apply N.eqb_eq in Block.
 destruct(Coverage first Member)as[second[NewMember Pair]].
 rewrite(coalesced_barrier_waiting_matches _ _ _ _ _ _ Pair).
 apply Ready;[exact NewMember|].
 apply N2Z.inj;pose proof(coalesced_barrier_block_parent _ _ _ _ _ Checked Pair)as Actual;
 rewrite Block,Parent in Actual;congruence.
Qed.
Theorem coalesced_logical_release_ready:forall limits groups original state new_pool parent logical token index thread,
 checked_coalesced_launch limits groups original->
 coalesced_barrier_pool_coverage limits groups original(collective_threads state)new_pool->
 Z.of_N logical/groups=Z.of_N parent->
 (forall member,In member new_pool->block_of_thread member=parent->waiting_matches token member=true)->
 nth_error(collective_threads state)index=Some thread->block_of_thread thread=logical->
 barrier_capabilities_check(collective_capabilities state)=true->
 block_completeb(settings_shape(collective_settings state))logical(collective_owners(collective_threads state))=true->
 coalesced_release_ready state index logical.
Proof.
 intros limits groups original state new_pool parent logical token index thread Checked Coverage Parent Ready Thread Block Capabilities Complete.
 pose proof(coalesced_logical_waiters_ready _ _ _ _ _ _ _ _ Checked Coverage Parent Ready)as Waiters.
 assert(Member:In thread(block_participants logical(collective_threads state))).
 { unfold block_participants;apply filter_In;split;[eapply nth_error_In;exact Thread|apply N.eqb_eq;exact Block]. }
 pose proof Waiters as Waiting;apply forallb_forall with(x:=thread)in Waiting;[|exact Member].
 destruct(waiting_matches_sound _ _ Waiting)as[wait[Wait[Occurrence Generation]]].
 exists thread,wait;repeat split;try assumption.
 - rewrite Capabilities,Complete;reflexivity.
 - rewrite Occurrence;exact Waiters.
Qed.
