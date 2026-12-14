(** All-member state, refused early release, actual member switches, and
    complete logical coverage of a physical workgroup release. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseControl coarsen.CoarsenedCellState coarsen.CoarsenedMemberStatus coarsen.CoarsenedCellControl coarsen.CoarsenedCellCompletion coarsen.CoarsenedCellBody coarsen.CoarsenedCellRelease.
From Kcert.Forms.coarsen_participants Require Import CoarsenedCellFrontier.
From Kcert.Analyses Require Import coarsen.CoarsenedWholeCells coarsen.CoarsenedMemberBoundary coarsen.CoarsenedGroupedPool coarsen.CoarsenedCursorFrontier collective.OrdinaryBarrierArrival collective.CollectivePostReplay scheduling.SilentThreadPath scheduling.ScopedIdentityAgreement correspondence.SourceContinuationRefocus scheduling.ThreadFragmentContext.
From Kcert.Test.ir Require Import CoarsenedPhaseProgramRegression CoarsenedCursorRegression ThreadFragmentRegression.
Import ListNotations.
Open Scope Z_scope.
Module F:=CoarsenedPhaseProgramRegression.
Module C:=CoarsenedCursorRegression.
Module T:=ThreadFragmentRegression.

Definition cell_context tid:=F.planned_context F.planned_target_shape tid.
Definition cell_setups index member:=C.cursor_saved(Z.of_nat(2*index+member)).
Definition cell_waiting_member tid:=arrived_ordinary_thread(F.planned_context F.planned_source_shape tid)0 ReturnExit[]
 F.planned_barrier(coarsened_phase_after F.planned_source)(C.cursor_saved tid)FinishThread.
Definition cell_prepared_member tid:=nonwaiting_thread(F.planned_context F.planned_source_shape tid)0
 (fragment_control(coarsened_source_pre_frame F.planned_source)
 (ThreadRunning YieldExit[]F.planned_pre(C.cursor_saved tid)FinishThread)).
Definition cell_source_pool:=map cell_waiting_member[0;1;2;3].
Definition cell_target_pool:=map(fun tid=>arrived_ordinary_thread(cell_context tid)0 ReturnExit[]F.planned_barrier
 (coarsened_phase_following 2 F.planned_source_shape 100 F.planned_source)T.member_parent FinishThread)[0;1].
Definition cell_pair index:=coarsened_cell_state 100 a100_launch_limits F.planned_config 2 F.planned_source_shape
 (launch_participant_context F.planned_target_shape(Z.of_nat index))F.planned_source T.member_parent(cell_setups index).
Lemma cell_checked_launch:checked_coarsened_launch a100_launch_limits 2 F.planned_source_shape.
Proof. constructor;vm_compute;reflexivity. Qed.

Example grouped_replacement_changes_only_the_selected_logical_slot:
 coarsened_replace_member 1(cell_waiting_member 1)[Some(cell_waiting_member 0);Some(cell_prepared_member 1)]=
 [Some(cell_waiting_member 0);Some(cell_waiting_member 1)].
Proof. reflexivity. Qed.

Example a_pending_member_cannot_be_counted_as_arrived:
 coarsened_member_status 2 2(coarsened_waiting_member 2 F.planned_source_shape(cell_context 0)F.planned_source(cell_setups 0))
 (fun member thread=>thread=coarsened_prepared_member 2 F.planned_source_shape(cell_context 0)F.planned_source(cell_setups 0)member)
 [Some(cell_waiting_member 0);Some(cell_prepared_member 1)] ->False.
Proof.
 intros[_[_ States]];destruct(States 1%nat ltac:(lia))as[thread[Found Waiting]].
 cbn in Found;injection Found as <-;cbn[Nat.ltb]in Waiting.
 destruct Waiting as[env[Equal Agree]].
 pose proof(f_equal collective_wait Equal)as Impossible;discriminate.
Qed.

Example the_end_cursor_is_the_physical_barrier:
 coarsened_pre_selection 2 F.planned_source_shape 100 F.planned_source T.member_parent 2=
 ThreadRunning ReturnExit[](RegionDo(BarrierInstruction F.planned_barrier[])
 (coarsened_phase_following 2 F.planned_source_shape 100 F.planned_source))T.member_parent FinishThread.
Proof. reflexivity. Qed.
Example the_end_post_cursor_is_the_final_return:
 coarsened_post_selection 2 F.planned_source_shape 100 F.planned_source T.member_parent 2=
 ThreadRunning ReturnExit[](RegionEnd ReturnExit[])T.member_parent FinishThread.
Proof. reflexivity. Qed.
Example cursor_one_selects_the_second_source_member:
 coarsened_pre_selection 2 F.planned_source_shape 100 F.planned_source T.member_parent 1=
 ThreadRunning ReturnExit[](RegionDo(coarsened_phase_member 2 F.planned_source_shape 100 1 F.planned_prefix F.planned_pre)
 (RegionDo(BarrierInstruction F.planned_barrier[])(coarsened_phase_following 2 F.planned_source_shape 100 F.planned_source)))T.member_parent FinishThread.
Proof. reflexivity. Qed.

Lemma cell_all_waiting:coarsened_whole_cells 100 a100_launch_limits F.planned_config 2 F.planned_source_shape
 F.planned_source(fun _=>T.member_parent)cell_setups cell_source_pool cell_target_pool.
Proof.
 constructor;[vm_compute;reflexivity|vm_compute;reflexivity|].
 intros index thread Selected;destruct index as[|[|index]];cbn[cell_target_pool map nth_error]in Selected;
 try(destruct index;discriminate);injection Selected as <-.
 all:apply CoarsenedCellWaiting;split;[reflexivity|];split;[lia|].
 all:intros member Range;destruct member as[|[|member]];try lia.
 all:eexists;split;[reflexivity|];cbn[Nat.ltb];eexists;split;[reflexivity|intros id Inside;reflexivity].
Qed.
Lemma cell_physical_waiters:forall thread,In thread(block_participants 0 cell_target_pool) ->exists wait,collective_wait thread=Some wait.
Proof.
 intros thread Member;unfold block_participants in Member;apply filter_In in Member as[Member Block].
 cbn[cell_target_pool map]in Member;destruct Member as[<-|[<-|[]]];eexists;reflexivity.
Qed.
Example physical_ready_implies_all_four_logical_members_arrived:forall thread,
 In thread(block_participants 0 cell_source_pool) ->exists context env,
 thread=arrived_ordinary_thread context 0 ReturnExit[]F.planned_barrier(coarsened_phase_after F.planned_source)env FinishThread.
Proof.
 eapply(coarsened_whole_cells_logical_waiters 100 a100_launch_limits F.planned_config 2 F.planned_source_shape F.planned_source
 (fun _=>T.member_parent)cell_setups cell_source_pool cell_target_pool 0);
 [exact cell_checked_launch|exact cell_all_waiting|exact cell_physical_waiters].
Qed.
Example one_release_retains_all_original_post_environments:
 coarsened_whole_cells 100 a100_launch_limits F.planned_config 2 F.planned_source_shape F.planned_source
 (fun _=>T.member_parent)cell_setups(map(release_thread 0)cell_source_pool)(map(release_thread 0)cell_target_pool).
Proof.
 eapply coarsened_whole_cells_release;[exact cell_checked_launch|exact cell_all_waiting|exact cell_physical_waiters].
Qed.
Example released_logical_member_three_keeps_its_own_environment:
 nth_error(map(release_thread 0)cell_source_pool)3=Some(nonwaiting_thread(F.planned_context F.planned_source_shape 3)1
 (initial_thread_control(coarsened_phase_after F.planned_source)(C.cursor_saved 3))).
Proof. vm_compute;reflexivity. Qed.
Example released_physical_member_starts_the_first_post_call:
 nth_error(map(release_thread 0)cell_target_pool)0=Some(nonwaiting_thread(cell_context 0)1
 (coarsened_post_selection 2 F.planned_source_shape 100 F.planned_source T.member_parent 0)).
Proof. vm_compute;reflexivity. Qed.
Example release_of_an_unrelated_block_retains_every_cell:
 map(release_thread 1)cell_source_pool=cell_source_pool /\map(release_thread 1)cell_target_pool=cell_target_pool.
Proof. vm_compute;split;reflexivity. Qed.

Definition cell_source_state:barrier_state:={|collective_settings:=F.planned_settings F.planned_source_shape;
 collective_capabilities:=a100_barrier_capabilities;collective_threads:=cell_source_pool;collective_memory:=F.planned_memory;collective_publications:=[]|}.
Definition cell_target_state:barrier_state:={|collective_settings:=F.planned_settings F.planned_target_shape;
 collective_capabilities:=a100_barrier_capabilities;collective_threads:=cell_target_pool;collective_memory:=F.planned_memory;collective_publications:=[]|}.
Example actual_releases_publish_distinct_complete_participant_counts:
 bind_execution(traced_action(ReleaseBlock 0)cell_source_state)(fun '(state,events)=>Returned(map(fun publication=>length(publication_participants publication))(collective_publications state)))=Returned[4%nat] /\
 bind_execution(traced_action(ReleaseBlock 0)cell_target_state)(fun '(state,events)=>Returned(map(fun publication=>length(publication_participants publication))(collective_publications state)))=Returned[2%nat].
Proof. vm_compute;split;reflexivity. Qed.

Example a_waiting_cell_projects_to_a_safe_frontier:forall members,
 coarsened_member_status 2 2(coarsened_waiting_member 2 F.planned_source_shape(cell_context 0)F.planned_source(cell_setups 0))
 (fun member thread=>thread=coarsened_prepared_member 2 F.planned_source_shape(cell_context 0)F.planned_source(cell_setups 0)member)members ->
 exists member observations,coarsened_cell_frontier_cursor 100 observations a100_launch_limits F.planned_config 2 F.planned_source_shape member members
 (arrived_ordinary_thread(cell_context 0)0 ReturnExit[]F.planned_barrier(coarsened_phase_following 2 F.planned_source_shape 100 F.planned_source)T.member_parent FinishThread).
Proof.
 intros members Status;eapply(coarsened_complete_cell_frontier 100 a100_launch_limits F.planned_config 2 F.planned_source_shape
 (cell_context 0)F.planned_source T.member_parent(cell_setups 0)members);
 [vm_compute;reflexivity|vm_compute;reflexivity|apply CoarsenedCellWaiting;exact Status].
Qed.
