(** Actual startup suspension, phase boundaries, and concrete whole-pool
    frontier and update laws. Undefined source loads still prevent admission. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace AccessEvents
 Progress OperationalConfluence OperationalCommutation OperationalFork.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Analyses Require Import execution.BoundedStructured readonly.ReadonlyPrefixReadSetTransport prefix.PurePrefix base.BoundedEnvironment base.BoundedBindingDomain execution.StructuredBodyCorrespondence coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPrefixTransport coarsen.CoarsenedMemberBoundary coarsen.CoarsenedMemberPath coarsen.CoarsenedPostEntry scheduling.WorkgroupMemberCursor coarsen.CoarsenedMemberCursor coarsen.CoarsenedCursorFrontier.
From Kcert.Forms.coarsen_participants Require Import CoarsenedCursorUpdate.
From Kcert.Analyses Require Import coarsen.CoarsenedGroupedPool scheduling.ThreadFragmentContext scheduling.SilentThreadPath execution.RootEnvironmentFrame scheduling.SmallStepRefocus correspondence.SourceContinuationRefocus scheduling.ScopedIdentityAgreement scheduling.WorkgroupScopedThread coalesce.CoalescedControlTransport collective.CollectivePostReplay collective.OrdinaryBarrierArrival.
From Kcert.Test.ir Require Import CoarsenedPhaseProgramRegression WorkgroupScopedRegression CoarsenedPoolRegression ThreadFragmentRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Module F:=CoarsenedPhaseProgramRegression.
Module S:=WorkgroupScopedRegression.
Module P:=CoarsenedPoolRegression.
Module T:=ThreadFragmentRegression.

Definition cursor_saved tid:=match eval_pure_prefix Index64
 (PhysicalContext a100_launch_limits(F.planned_context F.planned_source_shape tid))F.planned_prefix F.planned_env with
 |Returned env=>env|_=>F.planned_env end.
Definition cursor_pre_ids:=structured_region_identities F.planned_pre.
Definition cursor_root:=ThreadRunning YieldExit[]F.planned_pre(cursor_saved 1)FinishThread.
Definition cursor_original:=fragment_control(coarsened_source_pre_frame F.planned_source)cursor_root.
Definition cursor_pre setup count current:=workgroup_member_cursor 100 cursor_pre_ids
 (source_region_identity_scope(coarsened_phase_after F.planned_source))(cursor_saved 1)
 Index64 F.planned_config T.member_context(coarsened_source_pre_frame F.planned_source)
 (coarsened_member_body_frame ReturnExit[]T.member_following T.member_parent setup FinishThread)count cursor_original current.

Example checked_source_setup_builds_a_concrete_entry_cursor:exists setup,cursor_pre setup 13(T.member_first F.planned_pre).
Proof.
 eapply(coarsened_pre_cursor_entry 100 a100_launch_limits 2 F.planned_source_shape
 (F.planned_context F.planned_target_shape 0)1 F.planned_source F.planned_config F.planned_env(cursor_saved 1)
 T.member_parent ReturnExit[]T.member_following FinishThread).
 - constructor;vm_compute;reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - lia.
 - intros id Above;unfold T.member_parent,F.planned_generated_parent;assert(Different:Nat.eqb id 100=false)by(apply Nat.eqb_neq;lia).
   rewrite Different;unfold F.planned_env;do 9(destruct id as[|id];[lia|]);reflexivity.
 - intros id Below;unfold T.member_parent,F.planned_generated_parent;assert(Different:Nat.eqb id 100=false)by(apply Nat.eqb_neq;lia).
   rewrite Different;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.

Example five_startup_steps_leave_eight_steps_and_the_same_source:exists setup middle,
 run_thread_steps 5 Index64 F.planned_config T.member_context(T.member_first F.planned_pre)F.planned_memory=Returned(middle,F.planned_memory) /\
 cursor_pre setup 8 middle.
Proof.
 destruct checked_source_setup_builds_a_concrete_entry_cursor as[setup Cursor].
 destruct(workgroup_member_cursor_delay_run 5 100 cursor_pre_ids _ _ _ _ _ _ _ 8 _ _ Cursor F.planned_memory)as[middle[Run Ready]].
 exists setup,middle;auto.
Qed.

Example a_peer_write_does_not_invalidate_the_remaining_startup:exists setup middle ready,
 run_thread_steps 5 Index64 F.planned_config T.member_context(T.member_first F.planned_pre)F.planned_memory=Returned(middle,F.planned_memory) /\
 run_thread_steps 8 Index64 F.planned_config T.member_context middle T.changed_memory=Returned(ready,T.changed_memory) /\
 cursor_pre setup 0 ready.
Proof.
 destruct five_startup_steps_leave_eight_steps_and_the_same_source as[setup[middle[Run Cursor]]].
 destruct(workgroup_member_cursor_delay_run 8 100 cursor_pre_ids _ _ _ _ _ _ _ 0 _ _ Cursor T.changed_memory)as[ready[Later Ready]].
 exists setup,middle,ready;auto.
Qed.

Example ready_cursor_retains_the_post_barrier_root:forall setup ready,cursor_pre setup 0 ready ->
 exists first second,cursor_original=fragment_control(coarsened_source_pre_frame F.planned_source)first /\
 ready=fragment_control(coarsened_member_body_frame ReturnExit[]T.member_following T.member_parent setup FinishThread)second /\
 workgroup_scoped_controls 100 cursor_pre_ids first second /\
 root_environment_control(source_region_identity_scope(coarsened_phase_after F.planned_source))(cursor_saved 1)first.
Proof. intros;eapply workgroup_member_cursor_ready;exact H. Qed.

Definition cursor_done:=ThreadRunning YieldExit[](RegionEnd YieldExit[])(cursor_saved 1)FinishThread.
Definition cursor_source_boundary:=fragment_control(coarsened_source_pre_frame F.planned_source)cursor_done.
Definition cursor_target_frame:=coarsened_member_body_frame ReturnExit[]T.member_following T.member_parent T.member_parent FinishThread.
Definition cursor_target_boundary:=fragment_control cursor_target_frame cursor_done.
Lemma cursor_boundary_related:workgroup_member_cursor 100 cursor_pre_ids
 (source_region_identity_scope(coarsened_phase_after F.planned_source))(cursor_saved 1)
 Index64 F.planned_config T.member_context(coarsened_source_pre_frame F.planned_source)cursor_target_frame
 0 cursor_source_boundary cursor_target_boundary.
Proof.
 econstructor.
 - constructor;[split;[reflexivity|];split;[reflexivity|constructor]|intros id Member;reflexivity|constructor].
 - apply RootEnvironmentTop;[intros id Member Inside;contradiction|intros id Member;reflexivity].
 - constructor.
Qed.
Example root_boundary_restores_both_generated_scopes:exists env,
 cursor_source_boundary=ThreadRunning ReturnExit[](RegionDo(BarrierInstruction F.planned_barrier[])(coarsened_phase_after F.planned_source))env FinishThread /\
 environments_agree_in_scope(source_region_identity_scope(coarsened_phase_after F.planned_source))env(cursor_saved 1) /\
 silent_thread_path Index64 F.planned_config T.member_context cursor_target_boundary 2
 (ThreadRunning ReturnExit[]T.member_following T.member_parent FinishThread).
Proof.
 eapply(coarsened_pre_cursor_boundary 100 cursor_pre_ids(cursor_saved 1)Index64 F.planned_config T.member_context F.planned_source
 ReturnExit[]T.member_following T.member_parent T.member_parent FinishThread cursor_source_boundary cursor_target_boundary);
 [exact cursor_boundary_related|exists(cursor_saved 1);reflexivity|vm_compute;reflexivity].
Qed.
Example a_boundary_scope_step_has_no_memory_access:forall memory,
 thread_access Index64 F.planned_config T.member_context cursor_target_boundary memory=Returned None.
Proof. reflexivity. Qed.

Definition cursor_boundary_source_state:barrier_state:={|
 collective_settings:=F.planned_settings F.planned_source_shape;collective_capabilities:=a100_barrier_capabilities;
 collective_threads:=[nonwaiting_thread(F.planned_context F.planned_source_shape 1)0 cursor_source_boundary];
 collective_memory:=F.planned_memory;collective_publications:=[]|}.
Example actual_source_arrival_is_silent_and_retains_the_resume_environment:
 traced_action(AdvanceThread 0)cursor_boundary_source_state=Returned
 (with_collective cursor_boundary_source_state
 [arrived_ordinary_thread(F.planned_context F.planned_source_shape 1)0 ReturnExit[]F.planned_barrier
 (coarsened_phase_after F.planned_source)(cursor_saved 1)FinishThread]F.planned_memory[],[]).
Proof. vm_compute;reflexivity. Qed.

Example post_entry_constructs_a_cursor_from_the_retained_pre_result:exists setup,
 workgroup_member_cursor 20(structured_region_identities P.framed_post)(fun _=>False)P.framed_after Index64 F.planned_config S.scoped_new
 coarsened_source_post_frame(coarsened_member_body_frame ReturnExit[](RegionEnd ReturnExit[])P.framed_parent setup FinishThread)8
 (initial_thread_control P.framed_post P.framed_after)P.framed_candidate_first.
Proof.
 eapply(coarsened_post_cursor_entry 20 a100_launch_limits 2 F.planned_source_shape
 (F.planned_context F.planned_target_shape 0)1[]P.framed_post F.planned_config
 S.scoped_origin S.scoped_origin P.framed_after P.framed_parent ReturnExit[](RegionEnd ReturnExit[])FinishThread).
 - constructor;vm_compute;reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - lia.
 - intros id Above;unfold P.framed_parent;assert(Different:Nat.eqb id 20=false)by(apply Nat.eqb_neq;lia).
   rewrite Different;unfold S.scoped_candidate,S.scoped_env;do 7(destruct id as[|id];[lia|]);
   do 93(destruct id as[|id];[reflexivity|]);reflexivity.
 - intros id Below;unfold P.framed_parent;assert(Different:Nat.eqb id 20=false)by(apply Nat.eqb_neq;lia).
   rewrite Different;unfold S.scoped_origin,S.scoped_candidate,S.scoped_env;
   do 7(destruct id as[|id];[reflexivity|]);do 13(destruct id as[|id];[reflexivity|]);lia.
 - vm_compute;reflexivity.
 - reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - eapply root_environment_run_steps;[exact P.framed_initial|exact P.framed_completed].
Qed.

Definition cursor_source_pool:=map(fun tid=>nonwaiting_thread(F.planned_context F.planned_source_shape tid)0
 (fragment_control(coarsened_source_pre_frame F.planned_source)
 (ThreadRunning YieldExit[]F.planned_pre(cursor_saved tid)FinishThread)))[0;1;2;3].
Definition cursor_target_pool:=map(fun tid=>nonwaiting_thread(F.planned_context F.planned_target_shape tid)0
 (fragment_control cursor_target_frame(ThreadRunning YieldExit[]F.planned_pre(cursor_saved(2*tid))FinishThread)))[0;1].
Lemma cursor_same_member:forall env context,
 workgroup_member_cursor 100 cursor_pre_ids(source_region_identity_scope(coarsened_phase_after F.planned_source))env
 Index64 F.planned_config context
 (coarsened_source_pre_frame F.planned_source)cursor_target_frame 0
 (fragment_control(coarsened_source_pre_frame F.planned_source)(ThreadRunning YieldExit[]F.planned_pre env FinishThread))
 (fragment_control cursor_target_frame(ThreadRunning YieldExit[]F.planned_pre env FinishThread)).
Proof.
 intros env context;econstructor.
 - constructor;[split;[reflexivity|];split;[vm_compute;reflexivity|unfold scoped_structured_region,identities_in_scope;apply Forall_forall;auto]|
   intros id Member;reflexivity|constructor].
 - apply RootEnvironmentTop.
   + change(root_results_disjoint(source_region_identity_scope(coarsened_phase_after F.planned_source))[]);intros id Observed Inside;contradiction.
   + intros id Member;reflexivity.
 - constructor.
Qed.
Lemma cursor_actual_groups:coarsened_grouped_pools 2 F.planned_source_shape
 (fun _=>coarsened_cell_frontier_cursor 100 cursor_pre_ids a100_launch_limits F.planned_config 2 F.planned_source_shape 0)
 cursor_source_pool cursor_target_pool.
Proof.
 constructor;[vm_compute;reflexivity|vm_compute;reflexivity|].
 intros index thread Found;destruct index as[|[|index]];cbn[cursor_target_pool map nth_error]in Found;try(destruct index;discriminate);injection Found as <-.
 all:eapply CoarsenedCursorMember with(remaining:=0%nat)(retain:=source_region_identity_scope(coarsened_phase_after F.planned_source));
 [cbn;lia|reflexivity|].
 all:apply cursor_same_member.
Qed.

Definition cursor_source_state:barrier_state:={|collective_settings:=F.planned_settings F.planned_source_shape;
 collective_capabilities:=a100_barrier_capabilities;collective_threads:=cursor_source_pool;
 collective_memory:=F.planned_memory;collective_publications:=[]|}.
Definition cursor_target_state:barrier_state:={|collective_settings:=F.planned_settings F.planned_target_shape;
 collective_capabilities:=a100_barrier_capabilities;collective_threads:=cursor_target_pool;
 collective_memory:=F.planned_memory;collective_publications:=[]|}.
Example concrete_pool_frontier_requires_no_external_event_reflection:forall(certificate:operational_source_certificate cursor_source_state),
 frontier_nonconflicting cursor_target_state.
Proof.
 intro certificate;eapply(coarsened_cursor_pool_nonconflicting 100 cursor_pre_ids a100_launch_limits F.planned_config 2
 F.planned_source_shape(fun _=>0%nat)cursor_source_state certificate cursor_source_state cursor_target_state).
 - constructor;vm_compute;reflexivity.
 - constructor.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact S.scoped_memory_domains.
 - exact cursor_actual_groups.
Qed.

Example active_store_reconstructs_the_whole_pool_cursor:forall(certificate:operational_source_certificate cursor_source_state),
 exists old new original_events mapped_events,
 traced_action(AdvanceThread 0)cursor_source_state=Returned(old,original_events) /\
 traced_action(AdvanceThread 0)cursor_target_state=Returned(new,mapped_events) /\
 collective_memory new=collective_memory old /\
 coarsened_grouped_pools 2 F.planned_source_shape
 (fun _=>coarsened_cell_frontier_cursor 100 cursor_pre_ids a100_launch_limits F.planned_config 2 F.planned_source_shape 0)
 (collective_threads old)(collective_threads new) /\reachable_collective cursor_source_state old.
Proof.
 intro certificate.
 assert(Checked:checked_coarsened_launch a100_launch_limits 2 F.planned_source_shape)by(constructor;vm_compute;reflexivity).
 assert(Related:workgroup_scoped_controls 100 cursor_pre_ids
 (ThreadRunning YieldExit[]F.planned_pre(cursor_saved 0)FinishThread)
 (ThreadRunning YieldExit[]F.planned_pre(cursor_saved 0)FinishThread)).
 { constructor;[split;[reflexivity|];split;[vm_compute;reflexivity|unfold scoped_structured_region,identities_in_scope;apply Forall_forall;auto]|
   intros id Member;reflexivity|constructor]. }
 assert(Frame:root_environment_control(source_region_identity_scope(coarsened_phase_after F.planned_source))(cursor_saved 0)
 (ThreadRunning YieldExit[]F.planned_pre(cursor_saved 0)FinishThread)).
 { apply RootEnvironmentTop.
   - change(root_results_disjoint(source_region_identity_scope(coarsened_phase_after F.planned_source))[]);intros id Observed Inside;contradiction.
   - intros id Member;reflexivity. }
 destruct(coarsened_grouped_cursor_body 100 cursor_pre_ids a100_launch_limits F.planned_config 2 F.planned_source_shape(fun _=>0%nat)
 cursor_source_state cursor_target_state 0(F.planned_context F.planned_target_shape 0)0
 (coarsened_source_pre_frame F.planned_source)ReturnExit[]T.member_following T.member_parent T.member_parent FinishThread
 (source_region_identity_scope(coarsened_phase_after F.planned_source))(cursor_saved 0)
 (ThreadRunning YieldExit[]F.planned_pre(cursor_saved 0)FinishThread)
 (ThreadRunning YieldExit[]F.planned_pre(cursor_saved 0)FinishThread)cursor_source_state certificate
 Checked(ReachInitial _)eq_refl eq_refl eq_refl eq_refl S.scoped_memory_domains cursor_actual_groups eq_refl
 ltac:(cbn;lia)eq_refl Related Frame eq_refl)as[next[mapped[written[observation[Old[New[Groups[Safe Reach]]]]]]]].
 do 4 eexists;split;[exact Old|];split;[exact New|];split;[reflexivity|];auto.
Qed.

Definition cursor_post_done:=ThreadRunning YieldExit[](RegionEnd YieldExit[])P.framed_after FinishThread.
Example post_scope_exit_has_two_silent_steps:
 silent_thread_path Index64 F.planned_config T.member_context(fragment_control cursor_target_frame cursor_post_done)2
 (ThreadRunning ReturnExit[]T.member_following T.member_parent FinishThread).
Proof.
 eapply(coarsened_post_cursor_boundary 100 cursor_pre_ids P.framed_after Index64 F.planned_config T.member_context
 ReturnExit[]T.member_following T.member_parent T.member_parent FinishThread
 (fragment_control coarsened_source_post_frame cursor_post_done)(fragment_control cursor_target_frame cursor_post_done)).
 - econstructor.
   + constructor;[split;[reflexivity|];split;[reflexivity|constructor]|intros id Member;reflexivity|constructor].
   + apply RootEnvironmentTop;[intros id Impossible;contradiction|intros id Impossible;contradiction].
   + constructor.
 - exists P.framed_after;reflexivity.
 - vm_compute;reflexivity.
Qed.
Example exact_post_return_finishes_with_an_empty_access_trace:
 let state:={|collective_settings:=F.planned_settings F.planned_source_shape;collective_capabilities:=a100_barrier_capabilities;
 collective_threads:=[nonwaiting_thread(F.planned_context F.planned_source_shape 1)1
 (fragment_control coarsened_source_post_frame cursor_post_done)];collective_memory:=P.framed_published;collective_publications:=[]|}in
 traced_action(AdvanceThread 0)state=Returned(nonwaiting_update state 0(F.planned_context F.planned_source_shape 1)1 ThreadFinished P.framed_published,[]).
Proof. vm_compute;reflexivity. Qed.

Definition cursor_invalid_source:barrier_state:={|
 collective_settings:=F.planned_settings F.planned_source_shape;collective_capabilities:=a100_barrier_capabilities;
 collective_threads:=[nonwaiting_thread(F.planned_context F.planned_source_shape 1)0
 (initial_thread_control T.invalid_member_body(cursor_saved 1))];
 collective_memory:=F.planned_memory;collective_publications:=[]|}.
Example an_uninitialized_source_load_cannot_supply_admission:
 operational_source_certificate cursor_invalid_source ->False.
Proof.
 intro certificate;destruct(source_local_safety cursor_invalid_source certificate cursor_invalid_source(ReachInitial _)0%nat
 (nonwaiting_thread(F.planned_context F.planned_source_shape 1)0(initial_thread_control T.invalid_member_body(cursor_saved 1)))
 eq_refl eq_refl ltac:(discriminate))as[next[written Step]].
 vm_compute in Step;discriminate.
Qed.

Example waiting_threads_have_a_concrete_frontier_case:forall members,
 coarsened_cell_frontier_cursor 100 cursor_pre_ids a100_launch_limits F.planned_config 2 F.planned_source_shape 0 members
 (arrived_ordinary_thread(F.planned_context F.planned_target_shape 0)0 ReturnExit[]F.planned_barrier T.member_following T.member_parent FinishThread).
Proof. intro members;eapply CoarsenedCursorWaiting;reflexivity. Qed.
Example physical_barrier_entry_has_a_concrete_frontier_case:forall members,
 coarsened_cell_frontier_cursor 100 cursor_pre_ids a100_launch_limits F.planned_config 2 F.planned_source_shape 0 members
 (nonwaiting_thread(F.planned_context F.planned_target_shape 0)0(ThreadRunning ReturnExit[]T.member_following T.member_parent FinishThread)).
Proof. intro members;apply CoarsenedCursorBarrier. Qed.
Example completed_threads_have_a_concrete_frontier_case:forall members,
 coarsened_cell_frontier_cursor 100 cursor_pre_ids a100_launch_limits F.planned_config 2 F.planned_source_shape 0 members
 (nonwaiting_thread(F.planned_context F.planned_target_shape 0)1 ThreadFinished).
Proof. intro members;apply CoarsenedCursorFinished. Qed.
