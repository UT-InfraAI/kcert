(** A physical release retains an actual logical publication trace batch. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants Interleaving Barrier Trace BlockCommutation.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedBarrierBlocks coalesce.CoalescedBarrierReadiness coalesce.CoalescedBarrierBatch coalesce.CoalescedBarrierPool coalesce.CoalescedPoolCorrespondence coalesce.CoalescedWholePool coalesce.CoalescedReleaseSimulation.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedReleaseTraceBatch CoalescedPublicationMapping.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_release_trace_fragment limits groups original schedule old_events new_events:=
 exists parent old_publications new_publication,
 schedule=map(fun request=>ReleaseBlock(fst request))(coalesced_release_requests groups original parent) /\
 old_events=map PublicationEvent old_publications /\new_events=[PublicationEvent new_publication] /\
 map publication_block old_publications=coalesced_child_blocks groups parent /\publication_block new_publication=parent /\
 Forall(fun old=>coalesced_publication_mapping limits groups original old new_publication)old_publications.
Section Simulation.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable setup:nat.
Variable roots:list nat.
Variable source_entries parent_entries:nat->RuntimeBinding.runtime_environment.
Let related:=coalesced_whole_pool limits groups original setup roots source_entries parent_entries.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Theorem coalesced_physical_release_trace:forall source target index final target_events,
 related(collective_threads source)(collective_threads target)->collective_valid source->
 settings_shape(collective_settings source)=original->settings_shape(collective_settings target)=coalesced_launch groups original->
 traced_action(ReleaseBlock index)target=Returned(final,target_events)->
 exists schedule after source_events,
 coalesced_release_trace_fragment limits groups original schedule source_events target_events /\
 run_trace schedule source=Returned(after,source_events) /\related(collective_threads after)(collective_threads final) /\
 collective_memory after=collective_memory source /\collective_memory final=collective_memory target /\
 collective_settings after=collective_settings source /\collective_capabilities after=collective_capabilities source.
Proof.
 intros source target index final target_events Related Valid Shape TargetShape Traced.
 destruct(traced_release_origin _ _ _ _ Traced)as[thread[wait[Thread[Waiting[Guards[Ready[Final Events]]]]]]].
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
 pose proof(coalesced_logical_batch_ready _ _ _ _ _ _ _ Checked _ _ _ _ Related Valid Shape Parent AllReady)as Requests.
 assert(TokenReady:Forall(coalesced_token_ready source(wait_occurrence wait))(coalesced_release_requests groups original(block_of_thread thread))).
 { apply Forall_forall;intros request Member;split.
   - apply Forall_forall with(x:=request)in Requests;assumption.
   - pose proof Member as Child;unfold coalesced_release_requests in Child;apply in_map_iff in Child as[logical[Request Child]];subst request;cbn[snd].
     eapply coalesced_logical_waiters_ready;[exact Checked|eapply coalesced_whole_barrier_coverage;[exact Checked|exact Related]| |exact AllReady].
     apply coalesced_child_blocks_membership;assumption. }
 assert(Unique:NoDup(map snd(coalesced_release_requests groups original(block_of_thread thread)))).
 { rewrite coalesced_release_request_blocks;apply coalesced_child_blocks_unique;exact Positive. }
 destruct(coalesced_token_release_batch _ _ _ Unique TokenReady)as[after[Run[Threads[Memory[Settings Capabilities]]]]].
 set(old_publications:=map(fun request=>coalesced_block_publication(wait_occurrence wait)(collective_threads source)(snd request))
   (coalesced_release_requests groups original(block_of_thread thread))).
 exists(map(fun request=>ReleaseBlock(fst request))(coalesced_release_requests groups original(block_of_thread thread))),after,(map PublicationEvent old_publications);split.
 - exists(block_of_thread thread),old_publications,(release_publication thread wait(collective_threads target)).
   split;[reflexivity|];split;[reflexivity|];split;[exact Events|];split.
   + unfold old_publications;rewrite map_map;change(map snd(coalesced_release_requests groups original(block_of_thread thread))=coalesced_child_blocks groups(block_of_thread thread));apply coalesced_release_request_blocks.
   + split;[reflexivity|];apply Forall_forall;intros publication Member;unfold old_publications in Member;apply in_map_iff in Member as[request[Publication Member]];subst publication.
     eapply coalesced_release_publication_mapping;[exact Checked|exact TargetShape|apply andb_true_iff in Guards;exact(proj2 Guards)|reflexivity|].
     cbn[coalesced_block_publication publication_block];apply coalesced_child_blocks_membership;[exact Positive|].
     rewrite <-(coalesced_release_request_blocks groups original(block_of_thread thread));apply in_map;exact Member.
 - split.
   + unfold old_publications;rewrite map_map;exact Run.
   + split.
     * rewrite Threads,coalesced_release_request_blocks;subst final;cbn[released_state with_collective collective_threads].
       eapply coalesced_whole_pool_release;[exact Checked|exact Related].
     * split;[exact Memory|];split;[subst final;reflexivity|auto].
Qed.
End Simulation.
