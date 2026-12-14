(** A successful physical release has an actual complete logical release batch. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants Interleaving Barrier BlockCommutation.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedBarrierBlocks coalesce.CoalescedBarrierReadiness coalesce.CoalescedBarrierBatch coalesce.CoalescedBarrierPool.
From Kcert.Analyses Require Import coalesce.CoalescedPoolCorrespondence coalesce.CoalescedWholePool.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_block_representative shape block:=Z.to_nat(Z.of_N block*dimensions_volume(launch_block shape)).
Definition coalesced_release_requests groups original parent:=map(fun block=>(coalesced_block_representative original block,block))(coalesced_child_blocks groups parent).
Lemma coalesced_release_request_blocks:forall groups original parent,
 map snd(coalesced_release_requests groups original parent)=coalesced_child_blocks groups parent.
Proof. intros;unfold coalesced_release_requests;rewrite map_map;apply map_id. Qed.
Theorem coalesced_child_grid_bound:forall limits groups original parent logical,
 checked_coalesced_launch limits groups original->
 0<=Z.of_N parent<dimensions_volume(launch_grid(coalesced_launch groups original))->
 In logical(coalesced_child_blocks groups parent)->0<=Z.of_N logical<dimensions_volume(launch_grid original).
Proof.
 intros limits groups original parent logical Checked Parent Member.
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[Positive[Grid[Y[Z New]]]]]].
 apply coalesced_child_blocks_membership in Member;[|exact Positive].
 pose proof(Z.div_mod(Z.of_N logical)groups ltac:(lia))as Split.
 pose proof(Z.mod_pos_bound(Z.of_N logical)groups Positive)as Remainder.
 pose proof(N2Z.is_nonneg logical).
 assert(Volume:dimensions_volume(launch_grid original)=groups*dimensions_volume(launch_grid(coalesced_launch groups original))).
 { unfold dimensions_volume;cbn[coalesced_launch launch_grid dim_x dim_y dim_z]in Grid|-*;nia. }
 rewrite Volume;split;nia.
Qed.
Theorem coalesced_pool_block_representative:forall limits groups original pool logical,
 checked_coalesced_launch limits groups original->coalesced_pool_order original pool->
 0<=Z.of_N logical<dimensions_volume(launch_grid original)->exists thread,
 nth_error pool(coalesced_block_representative original logical)=Some thread /\block_of_thread thread=logical.
Proof.
 intros limits groups original pool logical Checked Order Range.
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old Rest]].
 destruct Old as[Grid[Block RestOld]].
 pose proof(positive_dimensions_volume _ Block)as Volume.
 pose proof(coalesced_pool_order_length _ _ Order)as Length.
 assert(Index:(coalesced_block_representative original logical<List.length pool)%nat).
 { rewrite Length;unfold coalesced_block_representative,launch_participant_count;nia. }
 destruct(coalesced_pool_lookup_exists _ _ Index)as[thread Thread].
 exists thread;split;[exact Thread|].
 unfold block_of_thread;rewrite(coalesced_pool_order_context _ _ _ _ Order Thread).
 unfold coalesced_block_representative;rewrite Z2Nat.id by nia.
 change(Z.to_N(linearize_coordinates(delinearize_coordinates
 ((Z.of_N logical*dimensions_volume(launch_block original))/dimensions_volume(launch_block original))(launch_grid original))(launch_grid original))=logical).
 rewrite Z.div_mul by lia;rewrite delinearize_coordinates_roundtrip by exact Grid;apply N2Z.id.
Qed.
Theorem coalesced_context_block_range:forall limits context,
 launch_context_valid limits context->0<=Z.of_N(context_block(physical_access_context context))<dimensions_volume(launch_grid(context_launch context)).
Proof.
 intros limits context[Limits[[Grid Rest][Block Thread]]].
 pose proof(linearize_coordinates_bounds _ _ Grid Block)as Range.
 unfold physical_access_context;cbn[context_block];rewrite Z2N.id by lia;exact Range.
Qed.
Lemma coalesced_valid_block_complete:forall state index thread,
 collective_valid state->nth_error(collective_threads state)index=Some thread->
 block_completeb(settings_shape(collective_settings state))(block_of_thread thread)(collective_owners(collective_threads state))=true.
Proof.
 intros state index thread[Valid[Full Capabilities]]Thread;unfold full_blocksb in Full.
 apply forallb_forall with(x:=block_of_thread thread)in Full;[exact Full|].
 apply nodup_In;unfold collective_owners,pool_owners;rewrite !map_map.
 change(In(block_of_thread thread)(map block_of_thread(collective_threads state)));apply in_map;eapply nth_error_In;exact Thread.
Qed.
Section Simulation.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable setup:nat.
Variable roots:list nat.
Variable source_entries parent_entries:nat->RuntimeBinding.runtime_environment.
Let related:=coalesced_whole_pool limits groups original setup roots source_entries parent_entries.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Theorem coalesced_logical_batch_ready:forall source target parent token,
 related(collective_threads source)(collective_threads target)->collective_valid source->
 settings_shape(collective_settings source)=original->
 0<=Z.of_N parent<dimensions_volume(launch_grid(coalesced_launch groups original))->
 (forall thread,In thread(collective_threads target)->block_of_thread thread=parent->waiting_matches token thread=true)->
 Forall(fun request=>coalesced_release_ready source(fst request)(snd request))(coalesced_release_requests groups original parent).
Proof.
 intros source target parent token Related Valid Shape Parent Ready.
 pose proof(coalesced_whole_barrier_coverage _ _ _ _ _ _ _ Checked _ _ Related)as Coverage.
 pose proof(cpr_source_order _ _ _ _ _ Related)as Order.
 pose proof(coalesced_launch_facts _ _ _ Checked)as[_[_[Positive Rest]]].
 apply Forall_forall;intros request Member;unfold coalesced_release_requests in Member;apply in_map_iff in Member as[logical[Request Member]];subst request;cbn[fst snd].
 destruct(coalesced_pool_block_representative limits groups original _ logical Checked Order
 (coalesced_child_grid_bound _ _ _ _ _ Checked Parent Member))as[thread[Thread Block]].
 eapply coalesced_logical_release_ready;[exact Checked|exact Coverage| |exact Ready|exact Thread|exact Block|exact(proj2(proj2 Valid))|].
 - apply coalesced_child_blocks_membership;assumption.
 - rewrite <-Block;eapply coalesced_valid_block_complete;[exact Valid|exact Thread].
Qed.
Theorem coalesced_physical_release_simulated:forall source target index final,
 related(collective_threads source)(collective_threads target)->collective_valid source->
 settings_shape(collective_settings source)=original->release_block index target=Returned final->
 exists parent after,
 run_barrier_schedule(map(fun request=>ReleaseBlock(fst request))(coalesced_release_requests groups original parent))source=Returned after /\
 related(collective_threads after)(collective_threads final) /\collective_memory after=collective_memory source /\
 collective_memory final=collective_memory target /\collective_settings after=collective_settings source /\
 collective_capabilities after=collective_capabilities source.
Proof.
 intros source target index final Related Valid Shape Release.
 destruct(release_block_origin _ _ _ Release)as[thread[wait[Thread[Waiting[Guards[Ready Final]]]]]].
 pose proof(cpr_target_order _ _ _ _ _ Related)as Order.
 pose proof(coalesced_pool_order_length _ _ Order)as Length.
 assert(Index:(index<List.length(collective_threads target))%nat)by(apply nth_error_Some;rewrite Thread;discriminate).
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[Positive[Grid[Y[Z New]]]]]].
 assert(Context:launch_context_valid limits(thread_context(collective_thread thread))).
 { rewrite(coalesced_pool_order_context _ _ _ _ Order Thread);apply launch_participant_context_valid;[exact Limits|exact New|lia]. }
 assert(Parent:0<=Z.of_N(block_of_thread thread)<dimensions_volume(launch_grid(coalesced_launch groups original))).
 { pose proof(coalesced_context_block_range _ _ Context)as Bound.
   rewrite(coalesced_pool_order_context _ _ _ _ Order Thread)in Bound.
   unfold block_of_thread;rewrite(coalesced_pool_order_context _ _ _ _ Order Thread);exact Bound. }
 assert(AllReady:forall member,In member(collective_threads target)->block_of_thread member=block_of_thread thread->waiting_matches(wait_occurrence wait)member=true).
 { intros member Member Block;apply forallb_forall with(x:=member)in Ready;[exact Ready|].
   unfold block_participants;apply filter_In;split;[exact Member|apply N.eqb_eq;exact Block]. }
 pose proof(coalesced_logical_batch_ready _ _ _ _ Related Valid Shape Parent AllReady)as Requests.
 assert(Unique:NoDup(map snd(coalesced_release_requests groups original(block_of_thread thread)))).
 { rewrite coalesced_release_request_blocks;apply coalesced_child_blocks_unique;exact Positive. }
 destruct(coalesced_release_batch _ _ Unique Requests)as[after[Run[Threads[Memory[Settings Capabilities]]]]].
 exists(block_of_thread thread),after;split;[exact Run|].
 split.
 - rewrite Threads,coalesced_release_request_blocks;subst final;cbn[released_state with_collective collective_threads].
   eapply coalesced_whole_pool_release;[exact Checked|exact Related].
 - split;[exact Memory|];split;[subst final;reflexivity|auto].
Qed.
End Simulation.
