(** Whole-pool invariant with scoped entry snapshots and explicit stuttering. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import RuntimeBinding.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext CompactParticipants ThreadStep Interleaving Barrier BlockCommutation Progress.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedBarrierReadiness coalesce.CoalescedBarrierBlocks coalesce.CoalescedBarrierBatch coalesce.CoalescedBarrierPool.
From Kcert.Analyses Require Import coalesce.CoalescedPoolCorrespondence coalesce.CoalescedThreadCoupling.
Import ListNotations.
Section Pool.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable setup:nat.
Variable roots:list nat.
Variable source_entries parent_entries:nat->runtime_environment.
Let physical index:=launch_participant_context(coalesced_launch groups original)(Z.of_nat index).
Definition coalesced_pool_thread_pair index first second:=coalesced_coupled_threads limits groups original(physical index)setup roots
 (source_entries index)(parent_entries index)first second.
Definition coalesced_whole_pool:=coalesced_pools_related groups original coalesced_pool_thread_pair.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Theorem coalesced_whole_source_coverage:forall old_pool new_pool first,
 coalesced_whole_pool old_pool new_pool->In first old_pool->exists index second,
 nth_error old_pool(coalesced_source_index groups original index)=Some first /\nth_error new_pool index=Some second /\
 coalesced_pool_thread_pair index first second.
Proof.
 intros old_pool new_pool first Related Member;apply In_nth_error in Member as[position Lookup].
 destruct(coalesced_pool_target_lookup limits groups original coalesced_pool_thread_pair Checked old_pool new_pool position first Related Lookup)
 as[second[Second Pair]].
 exists(coalesced_target_index groups original position),second;split.
 - rewrite(coalesced_source_target_index limits groups original position Checked).
   + exact Lookup.
   + pose proof(coalesced_pool_order_length _ _(cpr_source_order _ _ _ _ _ Related))as Length.
     rewrite <-Length;apply nth_error_Some;rewrite Lookup;discriminate.
 - auto.
Qed.
Theorem coalesced_whole_pair_barrier:forall old_pool new_pool index first second,
 coalesced_whole_pool old_pool new_pool->nth_error old_pool(coalesced_source_index groups original index)=Some first->
 nth_error new_pool index=Some second->coalesced_pool_thread_pair index first second->
 coalesced_barrier_pair limits groups original first second.
Proof.
 intros old_pool new_pool index first second Related First Second Pair.
 pose proof(cpr_target_order _ _ _ _ _ Related)as Order.
 pose proof(coalesced_pool_order_length _ _ Order)as Length.
 assert(Bound:(index<List.length new_pool)%nat)by(apply nth_error_Some;rewrite Second;discriminate).
 pose proof(coalesced_pool_order_context _ _ _ _ Order Second)as Context.
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[Groups[Grid[Y[Z New]]]]]].
 eapply coalesced_coupled_threads_barrier_pair;[exact Pair| | |].
 - eapply coalesced_pool_pair_context;[exact Checked|exact Related|exact First|exact Second].
 - rewrite Context;reflexivity.
 - rewrite Context;apply launch_participant_context_valid;[exact Limits|exact New|lia].
Qed.
Theorem coalesced_whole_barrier_coverage:forall old_pool new_pool,
 coalesced_whole_pool old_pool new_pool->coalesced_barrier_pool_coverage limits groups original old_pool new_pool.
Proof.
 intros old_pool new_pool Related first Member.
 destruct(coalesced_whole_source_coverage _ _ _ Related Member)as[index[second[First[Second Pair]]]].
 exists second;split;[eapply nth_error_In;exact Second|eapply coalesced_whole_pair_barrier;eassumption].
Qed.
Definition coalesced_pool_finished pool:=Forall(fun thread=>thread_state(collective_thread thread)=ThreadFinished /\collective_wait thread=None)pool.
Theorem coalesced_whole_pool_finished:forall old_pool new_pool,
 coalesced_whole_pool old_pool new_pool->(coalesced_pool_finished old_pool<->coalesced_pool_finished new_pool).
Proof.
 intros old_pool new_pool Related;unfold coalesced_pool_finished;rewrite !Forall_forall;split.
 - intros Finished second Member;apply In_nth_error in Member as[index Second].
   destruct(coalesced_pool_source_lookup limits groups original coalesced_pool_thread_pair Checked old_pool new_pool index second Related Second)
   as[first[First Pair]].
   apply(coalesced_coupled_threads_finished _ _ _ _ _ _ _ _ _ _ Pair);apply Finished;eapply nth_error_In;exact First.
 - intros Finished first Member.
   destruct(coalesced_whole_source_coverage _ _ _ Related Member)as[index[second[First[Second Pair]]]].
   apply(coalesced_coupled_threads_finished _ _ _ _ _ _ _ _ _ _ Pair);apply Finished;eapply nth_error_In;exact Second.
Qed.
Theorem coalesced_whole_pool_release:forall old_pool new_pool parent,
 coalesced_whole_pool old_pool new_pool->
 coalesced_whole_pool(coalesced_release_pool(coalesced_child_blocks groups parent)old_pool)(map(release_thread parent)new_pool).
Proof.
 intros old_pool new_pool parent Related;rewrite coalesced_release_pool_as_map.
 eapply coalesced_pool_mapped_update;[exact Related| | |].
 - intros thread;apply coalesced_release_sequence_context.
 - intros thread;apply release_thread_context.
 - intros index first second First Second Pair.
   eapply coalesced_coupled_threads_merged_release;[exact Checked| |exact Pair].
   eapply coalesced_whole_pair_barrier;eassumption.
Qed.
End Pool.
