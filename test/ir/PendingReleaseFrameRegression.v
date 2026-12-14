(** One block can release while another block still executes its prefix. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import collective.BlockPhaseExecution.
From Kcert.Test.ir Require Import ReadonlyFusionRegression InferredReadWriteFramesRegression CoarsenedPhaseProgramRegression.
From Kcert.Analyses Require Import publication.PendingReleaseFrame.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module I:=InferredReadWriteFramesRegression.
Module P:=CoarsenedPhaseProgramRegression.
Definition release_shape:launch_shape:={|launch_grid:=P.planned_xyz 2 1 1;launch_block:=P.planned_xyz 1 1 1|}.
Definition release_context block:launch_context:={|context_launch:=release_shape;context_block_coordinates:=P.planned_xyz block 0 0;
 context_thread_coordinates:=P.planned_xyz 0 0 0|}.
Definition release_settings:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=release_shape;settings_memory:=F.fusion_config|}.
Definition release_following:=RegionEnd ReturnExit[].
Definition release_waiting:=phase_arrived P.planned_barrier release_following(release_context 0)I.io_environment 0.
Definition release_source_peer:=phase_barrier P.planned_barrier release_following(release_context 1)I.io_environment 0.
Definition release_candidate_peer:=phase_thread(release_context 1)
 (ThreadRunning ReturnExit[](RegionDo(LoadInstruction 80 0[2]%nat)(RegionEnd ReturnExit[]))I.io_environment FinishThread)0.
Definition release_state peer:barrier_state:={|collective_settings:=release_settings;collective_capabilities:=a100_barrier_capabilities;
 collective_threads:=[release_waiting;peer];collective_memory:=I.io_owned_memory;collective_publications:=[]|}.
Definition release_source:=release_state release_source_peer.
Definition release_candidate:=release_state release_candidate_peer.
Definition release_run:=traced_action(ReleaseBlock 0)release_candidate.
Definition release_next:=match release_run with Returned(state,_)=>state|_=>release_candidate end.
Definition release_events:=match release_run with Returned(_,events)=>events|_=>[]end.
Lemma actual_release_pool_frame:pending_release_pool(collective_threads release_source)(collective_threads release_candidate).
Proof.
 constructor.
 - split;[reflexivity|left;reflexivity].
 - constructor;[split;[reflexivity|right;split;reflexivity]|constructor].
Qed.
Example the_ready_block_can_release:
 release_run=Returned(release_next,release_events)/\length release_events=1%nat/\length(collective_publications release_next)=1%nat.
Proof. vm_compute;auto. Qed.
Example the_other_block_prefix_keeps_running:
 nth_error(collective_threads release_next)1=Some release_candidate_peer/\collective_wait release_candidate_peer=None.
Proof. vm_compute;auto. Qed.
Example a_release_has_an_actual_source_counterpart:exists after,
 traced_action(ReleaseBlock 0)release_source=Returned(after,release_events)/\
 pending_release_pool(collective_threads after)(collective_threads release_next)/\
 collective_memory after=I.io_owned_memory/\collective_publications after=collective_publications release_next.
Proof.
 destruct(pending_pool_actual_release release_source release_candidate 0 release_next release_events eq_refl eq_refl actual_release_pool_frame
 (proj1 the_ready_block_can_release))as[after[Run[Pool[SourceMemory[CandidateMemory Publications]]]]].
 exists after;split;[exact Run|];split;[exact Pool|];split;[exact SourceMemory|apply Publications;reflexivity].
Qed.
Example an_unfinished_peer_cannot_release_its_own_block:forall after events,
 traced_action(ReleaseBlock 1)release_candidate<>Returned(after,events).
Proof. intros;vm_compute;discriminate. Qed.
Example ready_block_participants_match_before_release:
 block_participants 0(collective_threads release_source)=block_participants 0(collective_threads release_candidate).
Proof.
 eapply pending_release_pool_ready_block with(token:={|occurrence_site:=barrier_site P.planned_barrier;occurrence_loops:=[];occurrence_generation:=0|});[exact actual_release_pool_frame|vm_compute;reflexivity].
Qed.
Example both_block_contexts_are_valid:
 check_bound_launch_context a100_launch_limits release_shape(release_context 0)=Returned tt/\
 check_bound_launch_context a100_launch_limits release_shape(release_context 1)=Returned tt.
Proof. vm_compute;auto. Qed.
Example the_unfinished_peer_has_an_actual_next_step:exists next memory,
 step_collective_thread release_settings a100_barrier_capabilities release_candidate_peer I.io_owned_memory=Returned(next,memory).
Proof. vm_compute;eexists;eexists;reflexivity. Qed.
