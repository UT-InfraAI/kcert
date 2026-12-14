(** Initial member state, exact entry bindings, live boundaries, and complete-launch completion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedCellState.
From Kcert.Forms.coarsen_participants Require Import CoarsenedCellSafety.
From Kcert.Analyses Require Import coarsen.CoarsenedInitialCell coarsen.CoarsenedWholeCells coarsen.CoarsenedGroupedPool coarsen.CoarsenedMemberBoundary coarsen.CoarsenedMemberStatus scheduling.ThreadFragmentContext collective.FragmentInternalProgress collective.MemberCursorProgress scheduling.SilentThreadPath scheduling.WorkgroupMemberCursor coalesce.CoalescedPoolInitialization collective.CollectivePostReplay prefix.PurePrefix admission.PoolSetupAdmission.
From Kcert.Framework Require Import CoarsenedPreparedMemory CoarsenedPreparedSetup CoarsenedPreparedCells.
From Kcert.Test.ir Require Import CoarsenedPhaseProgramRegression CoarsenedCellRegression CoarsenedCursorRegression CoarsenedPoolRegression ThreadFragmentRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Module F:=CoarsenedPhaseProgramRegression.
Module C:=CoarsenedCellRegression.
Module U:=CoarsenedCursorRegression.
Module P:=CoarsenedPoolRegression.
Module T:=ThreadFragmentRegression.

Lemma initial_root_absent:BoundedBindingDomain.environment_absent_above 100 F.planned_env.
Proof. intros id Above;unfold F.planned_env;do 9(destruct id as[|id];[lia|]);reflexivity. Qed.
Definition initial_members(index:nat):=map(fun member=>Some(coarsened_prepared_member 2 F.planned_source_shape(C.cell_context(Z.of_nat index))
 F.planned_source(C.cell_setups index)member))[0;1]%nat.

Example actual_initial_cell_records_both_pending_members:
 coarsened_cell_state 100 a100_launch_limits F.planned_config 2 F.planned_source_shape(C.cell_context 1)F.planned_source
 (coarsened_parent_entry 100 F.planned_env)(C.cell_setups 1)(initial_members 1)
 (nonwaiting_thread(C.cell_context 1)0(initial_thread_control(coarsened_phase_program 2 F.planned_source_shape 100 F.planned_source)F.planned_env)).
Proof.
 apply coarsened_initial_cell;[vm_compute;reflexivity|exact initial_root_absent|reflexivity|].
 intros[|[|member]]Range;try(lia);reflexivity.
Qed.

Example first_generated_step_binds_only_the_parent_truth:
 run_thread_steps 1 Index64 F.planned_config(PhysicalContext a100_launch_limits(C.cell_context 1))
 (initial_thread_control(coarsened_phase_program 2 F.planned_source_shape 100 F.planned_source)F.planned_env)F.planned_memory=
 Returned(coarsened_pre_selection 2 F.planned_source_shape 100 F.planned_source(coarsened_parent_entry 100 F.planned_env)0,F.planned_memory).
Proof.
 apply silent_path_run;apply(coarsened_initial_control_path 100 a100_launch_limits);[vm_compute;reflexivity|exact initial_root_absent].
Qed.

Example generated_truth_retains_the_original_memref_and_absent_locals:
 coarsened_parent_entry 100 F.planned_env 0%nat=F.planned_env 0%nat /\
 coarsened_parent_entry 100 F.planned_env 7%nat=F.planned_env 7%nat /\
 coarsened_parent_entry 100 F.planned_env 101%nat=None.
Proof. repeat split;reflexivity. Qed.

Example a_second_truth_binding_is_rejected:
 bind_fresh(coarsened_parent_entry 100 F.planned_env)100(ScalarBinding(Bits(Integer W1)1))=
 Unsupported "SSA identifier already bound".
Proof. reflexivity. Qed.

Example member_one_of_physical_one_keeps_original_thread_three:
 coarsened_prepared_member 2 F.planned_source_shape(C.cell_context 1)F.planned_source(C.cell_setups 1)1=
 C.cell_prepared_member 3.
Proof. vm_compute;reflexivity. Qed.

Example a_nested_member_stays_live_after_its_first_step:forall memory next final,
 step_thread Index64 F.planned_config WorkgroupScopedRegression.scoped_old
 (T.nested_local WorkgroupScopedRegression.scoped_origin)memory=Returned(next,final) ->next<>ThreadFinished.
Proof.
 intros memory next final Step;eapply(fragment_internal_step_unfinished Index64 F.planned_config WorkgroupScopedRegression.scoped_old
 (T.nested_local WorkgroupScopedRegression.scoped_origin)memory next final);[reflexivity|exact Step].
Qed.

Example a_ready_source_boundary_is_classified_as_the_original_barrier:
 exists env,U.cursor_source_boundary=ThreadRunning ReturnExit[]
 (RegionDo(BarrierInstruction F.planned_barrier[])(coarsened_phase_after F.planned_source))env FinishThread.
Proof.
 unfold U.cursor_source_boundary;apply(fragment_noninternal_root(coarsened_source_pre_frame F.planned_source)U.cursor_done);
 discriminate||reflexivity.
Qed.

Example a_generation_zero_cell_cannot_be_prematurely_finished:
 coarsened_cell_state 100 a100_launch_limits F.planned_config 2 F.planned_source_shape(C.cell_context 1)F.planned_source
 (coarsened_parent_entry 100 F.planned_env)(C.cell_setups 1)(initial_members 1)
 (nonwaiting_thread(C.cell_context 1)0 ThreadFinished) ->False.
Proof.
 intro Cell;destruct(coarsened_cell_finished_members _ _ _ _ _ _ _ _ _ _ _ Cell eq_refl)as[Exact Status].
 pose proof(f_equal collective_generation Exact)as Generation;discriminate.
Qed.

Example pending_source_members_prevent_a_final_physical_completion_claim:
 coarsened_cell_state 100 a100_launch_limits F.planned_config 2 F.planned_source_shape(C.cell_context 1)F.planned_source
 (coarsened_parent_entry 100 F.planned_env)(C.cell_setups 1)(initial_members 1)
 (nonwaiting_thread(C.cell_context 1)1 ThreadFinished) ->False.
Proof.
 intro Cell;destruct(coarsened_cell_finished_members _ _ _ _ _ _ _ _ _ _ _ Cell eq_refl)as[Exact Status].
 destruct(coarsened_status_all_complete _ _ _ _ Status 0%nat ltac:(lia))as[thread[Lookup Finished]].
 cbn[initial_members map nth_error]in Lookup;injection Lookup as <-.
 pose proof(f_equal(fun t=>thread_state(collective_thread t))Finished)as Control;discriminate.
Qed.

Definition finished_source_pool:=map(fun tid=>nonwaiting_thread(F.planned_context F.planned_source_shape tid)1 ThreadFinished)[0;1;2;3].
Definition finished_target_pool:=map(fun tid=>nonwaiting_thread(C.cell_context tid)1 ThreadFinished)[0;1].
Lemma finished_cells:coarsened_whole_cells 100 a100_launch_limits F.planned_config 2 F.planned_source_shape
 F.planned_source(fun _=>coarsened_parent_entry 100 F.planned_env)C.cell_setups finished_source_pool finished_target_pool.
Proof.
 constructor;[vm_compute;reflexivity|vm_compute;reflexivity|].
 intros index thread Selected;destruct index as[|[|index]];cbn[finished_target_pool map nth_error]in Selected;
 try(destruct index;discriminate);injection Selected as <-.
 all:apply CoarsenedCellFinished;split;[reflexivity|];split;[lia|];intros[|[|member]]Range;try(lia).
 all:eexists;split;reflexivity.
Qed.
Definition finished_state shape pool:barrier_state:={|collective_settings:=F.planned_settings shape;
 collective_capabilities:=Kcert.Spec.profiles.a100_v0.Barrier.a100_barrier_capabilities;
 collective_threads:=pool;collective_memory:=F.planned_memory;collective_publications:=[]|}.
Example physical_launch_completion_covers_all_four_logical_source_members:
 collective_finished(finished_state F.planned_source_shape finished_source_pool).
Proof.
 eapply coarsened_whole_finished with(new:=finished_state F.planned_target_shape finished_target_pool).
 - exact C.cell_checked_launch.
 - exact finished_cells.
 - repeat constructor.
Qed.
