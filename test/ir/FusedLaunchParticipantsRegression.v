(** A release can pass another block's pending publication in the common relation. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress AccessEvents
 CollectiveRank MemoryEquivalence MemoryTotality.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail prefix.InferredPrefixCursor execution.PendingWriteFrame scheduling.PendingOwnerQueue publication.PendingReleaseFrame scheduling.ThreadFragmentContext collective.CollectivePostReplay collective.BlockPhaseExecution readonly.ReadonlyFixedViews execution.InferredReadWriteFrames.
From Kcert.Test.ir Require Import ReadonlyFusionRegression InferredReadWriteFramesRegression InferredPrefixCursorRegression
 PendingReleaseFrameRegression PrefixTrailQueueRegression CoarsenedPhaseProgramRegression.
From Kcert.Analyses Require Import fusion.FusedLaunchParticipants.
From Kcert.Analyses Require Import prefix.PendingPrefixInitialization.
From Kcert.Analyses Require Import collective.ObservedPrefixCollective fusion.FusedLaunchInitialization.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module I:=InferredReadWriteFramesRegression.
Module C:=InferredPrefixCursorRegression.
Module R:=PendingReleaseFrameRegression.
Module Q:=PrefixTrailQueueRegression.
Module P:=CoarsenedPhaseProgramRegression.
Definition prefix_frame:thread_fragment_context:={|fragment_outer_exit:=ReturnExit;fragment_outer_types:=[];
 fragment_outer_suffix:=RegionDo(BarrierInstruction P.planned_barrier[])R.release_following;fragment_outer_continuation:=FinishThread|}.
Definition prefix_source:=nonwaiting_thread(R.release_context 0)0(fragment_control prefix_frame Q.single_publication_end).
Definition prefix_candidate:=nonwaiting_thread(R.release_context 0)0(fragment_control prefix_frame Q.single_publication_start).
Definition relation:=fused_launch_participant I.io_parameters I.io_values[1]%nat Q.single_publication_root C.cursor_origin R.release_settings I.io_owned_memory.
Definition pool_relation:=fused_launch_pool I.io_parameters I.io_values[1]%nat Q.single_publication_root C.cursor_origin R.release_settings I.io_owned_memory.
Lemma physical_store_trail:
 inferred_prefix_trail I.io_parameters I.io_values[1]%nat Q.single_publication_root C.cursor_origin Index64 F.fusion_config
 (PhysicalContext R.release_settings.(settings_limits)(R.release_context 0))I.io_owned_memory Q.single_publication_end
 [Q.single_publication_event]Q.single_publication_start.
Proof.
 eapply inferred_prefix_trail_initial;[exact C.cursor_initial_environment|].
 eapply ObservedThreadStep with(observation:=Some Q.single_publication_event)(events:=[])
 (next:=Q.single_publication_end)(after:=Q.single_publication_after);[vm_compute;reflexivity|vm_compute;reflexivity|constructor].
Qed.
Example actual_store_prefix_belongs_to_the_common_relation:
 relation[Q.single_publication_event]prefix_source prefix_candidate.
Proof. econstructor;[discriminate|exact physical_store_trail|reflexivity|reflexivity|reflexivity]. Qed.
Example a_completed_reference_trail_supplies_a_finite_remaining_cursor:exists count,
 inferred_prefix_cursor I.io_parameters I.io_values[1]%nat Q.single_publication_root C.cursor_origin Index64 F.fusion_config
 (PhysicalContext R.release_settings.(settings_limits)(R.release_context 0))I.io_owned_memory Q.single_publication_end count Q.single_publication_start.
Proof. eapply inferred_trail_has_finite_cursor;exact physical_store_trail. Qed.
Example the_actual_scoped_store_updates_relation_memory_and_peer_queues:exists remaining next after observation,
 step_thread Index64 F.fusion_config(PhysicalContext R.release_settings.(settings_limits)(R.release_context 0))
 (fragment_control prefix_frame Q.single_publication_start)I.io_owned_memory=Returned(fragment_control prefix_frame next,after)/\
 thread_access Index64 F.fusion_config(PhysicalContext R.release_settings.(settings_limits)(R.release_context 0))
 (fragment_control prefix_frame Q.single_publication_start)I.io_owned_memory=Returned observation/\
 relation remaining prefix_source(nonwaiting_thread(R.release_context 0)0(fragment_control prefix_frame next))/\
 pending_write_frame Index64 F.fusion_config remaining after Q.single_publication_after/\
 (forall other,other<>F.fusion_owner->pending_owner_queue other remaining=pending_owner_queue other[Q.single_publication_event]).
Proof.
 destruct(fused_participant_prefix_advance I.io_parameters I.io_values[1]%nat Q.single_publication_root C.cursor_origin
 R.release_settings I.io_owned_memory I.io_schema I.io_entries[Q.single_publication_event]I.io_owned_memory Q.single_publication_after
 (R.release_context 0)0 prefix_frame Q.single_publication_end Q.single_publication_start[Q.single_publication_event]
 I.io_contract_valid C.cursor_parameters ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)I.io_owned_caller_allocations_present
 ltac:(discriminate)ltac:(discriminate)physical_store_trail
 ltac:(split;[apply memory_initialized_extension_refl|apply fixed_views_memory_agree_refl])Q.single_publication_pending_frame
 ltac:(reflexivity)ltac:(intros earlier event Member Other;cbn in Member;destruct Member as[<-|[]];exfalso;apply Other;reflexivity)eq_refl eq_refl)
 as[remaining[next[after[observation[Step[Access[Pair[InputMemory[Frame[Others Included]]]]]]]]]].
 exists remaining,next,after,observation;split;[exact Step|split;[exact Access|split;[exact Pair|split;assumption]]].
Qed.
Definition ready_peer:=phase_arrived P.planned_barrier R.release_following(R.release_context 1)C.cursor_origin 0.
Definition participant_state threads memory:barrier_state:={|collective_settings:=R.release_settings;
 collective_capabilities:=collective_capabilities R.release_source;collective_threads:=threads;collective_memory:=memory;collective_publications:=[]|}.
Definition source_state:=participant_state[ready_peer;prefix_source]Q.single_publication_after.
Definition candidate_state:=participant_state[ready_peer;prefix_candidate]I.io_owned_memory.
Lemma common_pool:pool_relation[Q.single_publication_event](collective_threads source_state)(collective_threads candidate_state).
Proof.
 constructor;[constructor;vm_compute;reflexivity|constructor;[exact actual_store_prefix_belongs_to_the_common_relation|constructor]].
Qed.
Example completing_one_store_updates_the_whole_pool:
 pool_relation[](collective_threads source_state)(replace_collective 1 prefix_source(collective_threads candidate_state)).
Proof.
 eapply fused_pool_rebase_and_advance with(pending:=[Q.single_publication_event])(old:=prefix_candidate).
 - exact common_pool.
 - reflexivity.
 - vm_compute;constructor;[intros[Equal|[]];discriminate|constructor;[intros[]|constructor]].
 - intros original At;cbn[source_state participant_state nth_error]in At;injection At as <-;constructor;reflexivity.
 - intros other Different;symmetry;apply pending_owner_queue_none.
   intros event[<-|[]]Equal;apply Different;symmetry;exact Equal.
Qed.
Definition candidate_release:=traced_action(ReleaseBlock 0)candidate_state.
Definition candidate_released:=match candidate_release with Returned(state,_)=>state|_=>candidate_state end.
Definition candidate_release_events:=match candidate_release with Returned(_,events)=>events|_=>[]end.
Lemma actual_other_block_release:candidate_release=Returned(candidate_released,candidate_release_events).
Proof.
 assert(Complete:match candidate_release with Returned _=>true|_=>false end=true)by(vm_compute;reflexivity).
 unfold candidate_released,candidate_release_events;destruct candidate_release as[[state events]|reason| |reason|reason];try discriminate;reflexivity.
Qed.
Example an_actual_release_keeps_the_unfinished_store_in_the_common_relation:exists after,
 traced_action(ReleaseBlock 0)source_state=Returned(after,candidate_release_events)/\
 pool_relation[Q.single_publication_event](collective_threads after)(collective_threads candidate_released)/\
 collective_memory after=Q.single_publication_after/\collective_memory candidate_released=I.io_owned_memory.
Proof.
 exact(fused_pool_actual_release I.io_parameters I.io_values[1]%nat Q.single_publication_root C.cursor_origin R.release_settings I.io_owned_memory
 [Q.single_publication_event]source_state candidate_state 0 candidate_released candidate_release_events eq_refl eq_refl common_pool actual_other_block_release).
Qed.
Example release_does_not_finish_the_peer_prefix:
 nth_error(collective_threads candidate_released)1=Some prefix_candidate/\
 thread_state(collective_thread prefix_candidate)<>ThreadFinished.
Proof. split;[vm_compute;reflexivity|discriminate]. Qed.
Definition released_ready:=release_thread 1 ready_peer.
Definition finished_ready:=nonwaiting_thread(R.release_context 1)1 ThreadFinished.
Example a_released_participant_can_finish_while_another_block_owes_a_store:exists after,
 step_collective_thread R.release_settings(collective_capabilities R.release_source)released_ready I.io_owned_memory=Returned(finished_ready,after)/\
 pending_write_frame Index64 F.fusion_config[Q.single_publication_event]after Q.single_publication_after/\
 pool_relation[Q.single_publication_event]
 (replace_collective 0 finished_ready(map(release_thread 1)(collective_threads source_state)))
 (replace_collective 0 finished_ready(map(release_thread 1)(collective_threads candidate_state))).
Proof.
 destruct(fused_pool_ready_advance I.io_parameters I.io_values[1]%nat Q.single_publication_root C.cursor_origin
 R.release_settings I.io_owned_memory(collective_capabilities R.release_source)[Q.single_publication_event]
 (map(release_thread 1)(collective_threads source_state))(map(release_thread 1)(collective_threads candidate_state))
 I.io_owned_memory Q.single_publication_after 0 released_ready finished_ready Q.single_publication_after None)
 as[after[Actual[Recorded[Frame Pool]]]].
 - apply fused_pool_release;exact common_pool.
 - reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - exact Q.single_publication_pending_frame.
 - vm_compute;reflexivity.
 - reflexivity.
 - intros earlier event Member Equal;discriminate.
 - exists after;split;[exact Actual|split;assumption].
Qed.
Example an_unfinished_prefix_cannot_be_marked_finished:
 ~relation[Q.single_publication_event]prefix_source(nonwaiting_thread(R.release_context 0)0 ThreadFinished).
Proof.
 intro Pair;pose proof(proj2(fused_participant_finished _ _ _ _ _ _ _ _ _ _ Pair)eq_refl)as Finished;discriminate.
Qed.
Example barrier_uniformity_uses_the_same_common_relation:
 collective_uniform source_state->collective_uniform candidate_state.
Proof. intro Uniform;eapply fused_pool_uniform;[exact common_pool|exact Uniform]. Qed.
Example completed_participants_and_empty_queues_give_exact_final_memory:
 byte_memory_equiv Q.single_publication_after Q.single_publication_after.
Proof.
 eapply fused_pool_finished_memory with(parameters:=I.io_parameters)(values:=I.io_values)(owned:=[1]%nat)
 (root:=Q.single_publication_root)(origin:=C.cursor_origin)(settings:=R.release_settings)(initial:=I.io_owned_memory)
 (pending:=[])(source:=[nonwaiting_thread(R.release_context 0)0 ThreadFinished])
 (candidate:=[nonwaiting_thread(R.release_context 0)0 ThreadFinished]).
 - constructor;[constructor;reflexivity|constructor].
 - constructor.
 - constructor;[reflexivity|constructor].
 - apply pending_write_frame_refl.
Qed.
Definition initial_store_entry:prefix_initialization_entry:={|
 prefix_execution_context:=PhysicalContext R.release_settings.(settings_limits)(R.release_context 0);
 prefix_initial_control:=Q.single_publication_start;prefix_terminal_control:=Q.single_publication_end|}.
Example actual_paths_initialize_the_common_launch_relation:
 pool_relation[Q.single_publication_event]
  (map(prefix_scope_thread prefix_frame)(map(prefix_final_thread(R.release_context 0)0)[initial_store_entry]))
  (map(prefix_scope_thread prefix_frame)(map(prefix_initial_thread(R.release_context 0)0)[initial_store_entry]))/\
 pending_write_frame Index64 F.fusion_config[Q.single_publication_event]I.io_owned_memory Q.single_publication_after/\
 inferred_prefix_memory Q.single_publication_root C.cursor_origin I.io_owned_memory Q.single_publication_after.
Proof.
 eapply checked_fused_pool_initialization with(parameters:=I.io_parameters)(schema:=I.io_schema)(values:=I.io_values)
 (entries:=I.io_entries)(owned:=[1]%nat)(root:=Q.single_publication_root)(origin:=C.cursor_origin)
 (settings:=R.release_settings)(initial:=I.io_owned_memory)(trails:=[[Q.single_publication_event]]).
 - exact I.io_contract_valid.
 - exact C.cursor_parameters.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact I.io_owned_caller_allocations_present.
 - exact C.cursor_initial_environment.
 - econstructor;[|constructor].
   eapply ObservedThreadStep with(observation:=Some Q.single_publication_event)(events:=[])
    (next:=Q.single_publication_end)(after:=Q.single_publication_after);[vm_compute;reflexivity|vm_compute;reflexivity|constructor].
 - constructor;[reflexivity|constructor].
 - constructor;[exists(R.release_context 0);split;[reflexivity|exact(proj1 R.both_block_contexts_are_valid)]|constructor].
 - constructor;[discriminate|constructor].
 - constructor;[intros[]|constructor].
 - split;[apply memory_initialized_extension_refl|apply fixed_views_memory_agree_refl].
 - constructor;[reflexivity|constructor].
 - reflexivity.
Qed.
