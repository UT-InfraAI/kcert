(** Actual successful advances and canonical paired contexts supply local safety inputs. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedIdentityTransport coalesce.CoalescedPoolCorrespondence coalesce.CoalescedWholePool coalesce.CoalescedBarrierReadiness.
Import ListNotations.
Lemma coalesced_successful_thread_unfinished:forall settings capabilities thread memory after final,
 step_collective_thread settings capabilities thread memory=Returned(after,final)->
 thread_state(collective_thread thread)<>ThreadFinished.
Proof.
 intros settings capabilities thread memory after final Step Finished;unfold step_collective_thread in Step.
 destruct(check_bound_launch_context _ _ _)as[unit|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate;destruct unit.
 destruct(collective_wait thread);[discriminate|];rewrite Finished in Step;unfold step_thread in Step.
 destruct(check_execution_context _ _)as[unit|reason| |reason|reason];cbn[bind_execution]in Step;discriminate.
Qed.
Lemma coalesced_valid_bound_context:forall limits shape context,
 context_launch context=shape->launch_context_valid limits context->check_bound_launch_context limits shape context=Returned tt.
Proof.
 intros limits shape context Shape Valid.
 pose proof(coalesced_valid_context_checked limits context Valid)as Checked.
 cbn[check_execution_context]in Checked;rewrite(proj2(index_width_eqb_spec _ _)eq_refl)in Checked.
 unfold check_bound_launch_context;rewrite Shape,(proj2(launch_shape_eqb_spec _ _)eq_refl);exact Checked.
Qed.
Theorem coalesced_whole_pair_step_contexts:forall limits groups original setup roots source_entries parent_entries old_pool new_pool index first second,
 checked_coalesced_launch limits groups original->
 coalesced_whole_pool limits groups original setup roots source_entries parent_entries old_pool new_pool->
 nth_error old_pool(coalesced_source_index groups original index)=Some first->nth_error new_pool index=Some second->
 thread_context(collective_thread second)=launch_participant_context(coalesced_launch groups original)(Z.of_nat index) /\
 thread_context(collective_thread first)=coalesced_virtual_context groups original(thread_context(collective_thread second)) /\
 context_launch(thread_context(collective_thread second))=coalesced_launch groups original /\
 check_bound_launch_context limits original(thread_context(collective_thread first))=Returned tt /\
 check_bound_launch_context limits(coalesced_launch groups original)(thread_context(collective_thread second))=Returned tt /\
 check_execution_context(launch_index_width limits)(PhysicalContext limits(thread_context(collective_thread first)))=Returned tt /\
 check_execution_context(launch_index_width limits)(PhysicalContext limits(thread_context(collective_thread second)))=Returned tt.
Proof.
 intros limits groups original setup roots source_entries parent_entries old_pool new_pool index first second Checked Related First Second.
 pose proof(coalesced_pool_order_context _ _ _ _(cpr_target_order _ _ _ _ _ Related)Second)as Canonical.
 pose proof(cpr_pairs _ _ _ _ _ Related index first second First Second)as Pair.
 destruct(coalesced_whole_pair_barrier _ _ _ _ _ _ _ Checked _ _ _ _ _ Related First Second Pair)
 as[Contexts Shape Valid Generation Occurrences].
 pose proof(coalesced_virtual_context_valid _ _ _ _ Checked Shape Valid)as OldValid.
 assert(OldShape:context_launch(thread_context(collective_thread first))=original)by(rewrite Contexts;reflexivity).
 rewrite <-Contexts in OldValid.
 split;[exact Canonical|];split;[exact Contexts|];split;[exact Shape|];split;[apply coalesced_valid_bound_context;assumption|].
 split;[apply coalesced_valid_bound_context;assumption|];split;apply coalesced_valid_context_checked;assumption.
Qed.
