(** Actual member selection and controller progress for the complete cell
    state. Retained setup metadata builds the next member's entry cursor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace.
From Kcert.Analyses Require Import execution.BoundedStructured execution.StructuredBodyCorrespondence coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseControl coarsen.CoarsenedMemberCursor coarsen.CoarsenedMemberStatus coarsen.CoarsenedCellState coarsen.CoarsenedMemberBoundary scheduling.WorkgroupMemberCursor scheduling.ThreadFragmentContext scheduling.SilentThreadPath coalesce.CoalescedIdentityTransport collective.CollectivePostReplay execution.RootEnvironmentFrame scheduling.ScopedIdentityAgreement correspondence.SourceContinuationRefocus coarsen.CoarsenedPostEntry.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_remaining_at_end:forall factor original bound source body following,
 coarsened_phase_remaining factor original bound source body(Z.to_nat factor)following=following.
Proof. intros;unfold coarsened_phase_remaining;rewrite Nat.sub_diag;reflexivity. Qed.

Theorem coarsened_remaining_head:forall factor original bound source body cursor following,
 (cursor<Z.to_nat factor)%nat ->
 coarsened_phase_remaining factor original bound source body cursor following=
 RegionDo(coarsened_phase_member factor original bound(Z.of_nat cursor)(coarsened_phase_setup source)body)
 (coarsened_phase_remaining factor original bound source body(S cursor)following).
Proof.
 intros factor original bound source body cursor following Range;unfold coarsened_phase_remaining.
 replace(Z.to_nat factor-cursor)%nat with(S(Z.to_nat factor-S cursor))by lia;reflexivity.
Qed.

Theorem coarsened_pre_selection_next:forall factor original bound source parent cursor,
 (cursor<Z.to_nat factor)%nat ->
 coarsened_pre_selection factor original bound source parent cursor=
 ThreadRunning ReturnExit[]
 (RegionDo(coarsened_phase_member factor original bound(Z.of_nat cursor)(coarsened_phase_setup source)
 (fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source)))
 (match coarsened_pre_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|_=>RegionEnd ReturnExit[]end))parent FinishThread.
Proof. intros;unfold coarsened_pre_selection;rewrite coarsened_remaining_head by exact H;reflexivity. Qed.

Theorem coarsened_post_selection_next:forall factor original bound source parent cursor,
 (cursor<Z.to_nat factor)%nat ->
 coarsened_post_selection factor original bound source parent cursor=
 ThreadRunning ReturnExit[]
 (RegionDo(coarsened_phase_member factor original bound(Z.of_nat cursor)(coarsened_phase_setup source)
 (RegionExitTransport.region_with_exit YieldExit(coarsened_phase_after source)))
 (match coarsened_post_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|_=>RegionEnd ReturnExit[]end))parent FinishThread.
Proof. intros;unfold coarsened_post_selection;rewrite coarsened_remaining_head by exact H;reflexivity. Qed.

Theorem coarsened_cell_pre_select:forall bound limits cfg factor original physical source parent roots setups parameters members cursor,
 checked_coarsened_phase_plan limits factor original bound parameters source ->
 context_launch physical=coarsened_launch factor original ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->
 coarsened_cell_setup bound limits factor original physical source parent roots setups ->
 coarsened_member_status(Z.to_nat factor)cursor
 (coarsened_waiting_member factor original physical source setups)
 (fun member thread=>thread=coarsened_prepared_member factor original physical source setups member)members ->
 (cursor<Z.to_nat factor)%nat ->
 coarsened_cell_state bound limits cfg factor original physical source parent setups members
 (nonwaiting_thread physical 0(coarsened_pre_selection factor original bound source parent cursor)).
Proof.
 intros bound limits cfg factor original physical source parent roots setups parameters members cursor Checked Shape Context Metadata Status Range.
 destruct(coarsened_phase_plan_facts _ _ _ _ _ _ Checked)as[Launch[Parameters[Prefix[Before[After[Independent[Declaration Void]]]]]]].
 destruct Metadata as[Fresh Truth Roots Setups].
 destruct(coarsened_status_selected _ _ _ _ _ Status Range)as[thread[Selected Prepared]];subst thread.
 assert(RangeZ:0<=Z.of_nat cursor<factor).
 { destruct(coarsened_launch_facts _ _ _ Launch)as[_[_[Factor _]]].
   pose proof(proj1(Nat2Z.inj_lt _ _)Range)as Bound;rewrite Z2Nat.id in Bound by lia;lia. }
 set(following:=match coarsened_pre_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|_=>RegionEnd ReturnExit[]end).
 destruct(coarsened_pre_cursor_entry bound limits factor original physical(Z.of_nat cursor)source cfg(roots cursor)(setups cursor)
 parent ReturnExit[]following FinishThread Launch Shape Context RangeZ Fresh(Roots cursor Range)Truth Prefix Before Independent(Setups cursor Range))
 as[local Cursor].
 eapply CoarsenedCellPreActive with(cursor:=cursor)(following:=following)
 (first:=ThreadRunning YieldExit[](fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))(setups cursor)FinishThread).
 - exact Range.
 - eapply coarsened_status_focus;[exact Status|exact Range|exact Selected].
 - reflexivity.
 - rewrite coarsened_pre_selection_next by exact Range;exact Cursor.
 - discriminate.
Qed.

Theorem coarsened_cell_pre_controller_step:forall bound limits cfg factor original physical source parent setups members cursor current remaining,
 coarsened_member_status(Z.to_nat factor)cursor
 (coarsened_waiting_member factor original physical source setups)
 (fun member thread=>thread=coarsened_prepared_member factor original physical source setups member)members ->
 silent_thread_path(launch_index_width limits)cfg(PhysicalContext limits physical)current(S remaining)
 (coarsened_pre_selection factor original bound source parent cursor) ->forall memory,
 exists next,step_thread(launch_index_width limits)cfg(PhysicalContext limits physical)current memory=Returned(next,memory) /\
 thread_access(launch_index_width limits)cfg(PhysicalContext limits physical)current memory=Returned None /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups members(nonwaiting_thread physical 0 next).
Proof.
 intros bound limits cfg factor original physical source parent setups members cursor current remaining Status Path memory.
 destruct(silent_path_enabled _ _ _ _ _ _ Path memory)as[next[Step[Access Tail]]].
 exists next;split;[exact Step|];split;[exact Access|eapply CoarsenedCellPreController;[exact Status|exact Tail]].
Qed.

Theorem coarsened_cell_post_controller_step:forall bound limits cfg factor original physical source parent setups members cursor current remaining,
 coarsened_member_status(Z.to_nat factor)cursor(fun member thread=>thread=coarsened_finished_member factor original physical member)
 (coarsened_resumed_member factor original physical source setups)members ->
 silent_thread_path(launch_index_width limits)cfg(PhysicalContext limits physical)current(S remaining)
 (coarsened_post_selection factor original bound source parent cursor) ->forall memory,
 exists next,step_thread(launch_index_width limits)cfg(PhysicalContext limits physical)current memory=Returned(next,memory) /\
 thread_access(launch_index_width limits)cfg(PhysicalContext limits physical)current memory=Returned None /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups members(nonwaiting_thread physical 1 next).
Proof.
 intros bound limits cfg factor original physical source parent setups members cursor current remaining Status Path memory.
 destruct(silent_path_enabled _ _ _ _ _ _ Path memory)as[next[Step[Access Tail]]].
 exists next;split;[exact Step|];split;[exact Access|eapply CoarsenedCellPostController;[exact Status|exact Tail]].
Qed.

Theorem coarsened_cell_post_select:forall bound limits cfg factor original physical source parent roots setups parameters members cursor,
 checked_coarsened_phase_plan limits factor original bound parameters source ->
 context_launch physical=coarsened_launch factor original ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->
 coarsened_cell_setup bound limits factor original physical source parent roots setups ->
 coarsened_member_status(Z.to_nat factor)cursor(fun member thread=>thread=coarsened_finished_member factor original physical member)
 (coarsened_resumed_member factor original physical source setups)members ->
 (cursor<Z.to_nat factor)%nat ->
 coarsened_cell_state bound limits cfg factor original physical source parent setups members
 (nonwaiting_thread physical 1(coarsened_post_selection factor original bound source parent cursor)).
Proof.
 intros bound limits cfg factor original physical source parent roots setups parameters members cursor Checked Shape Context Metadata Status Range.
 destruct(coarsened_phase_plan_facts _ _ _ _ _ _ Checked)as[Launch[Parameters[Prefix[Before[After[Independent[Declaration Void]]]]]]].
 destruct Metadata as[Fresh Truth Roots Setups].
 destruct(coarsened_status_selected _ _ _ _ _ Status Range)as[thread[Selected[env[Prepared Agree]]]];subst thread.
 assert(RangeZ:0<=Z.of_nat cursor<factor).
 { destruct(coarsened_launch_facts _ _ _ Launch)as[_[_[Factor _]]].
   pose proof(proj1(Nat2Z.inj_lt _ _)Range)as Bound;rewrite Z2Nat.id in Bound by lia;lia. }
 set(following:=match coarsened_post_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|_=>RegionEnd ReturnExit[]end).
 assert(Frame:root_environment_control(source_region_identity_scope(coarsened_phase_after source))(setups cursor)
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])env FinishThread)).
 { apply RootEnvironmentTop;[intros id Observed Inside;contradiction|exact Agree]. }
 destruct(coarsened_post_cursor_entry bound limits factor original physical(Z.of_nat cursor)(coarsened_phase_setup source)
 (coarsened_phase_after source)cfg(roots cursor)(setups cursor)env parent ReturnExit[]following FinishThread
 Launch Shape Context RangeZ Fresh(Roots cursor Range)Truth Prefix Void After(Setups cursor Range)Frame)as[local Cursor].
 eapply CoarsenedCellPostActive with(cursor:=cursor)(following:=following)(source_after:=env)
 (first:=ThreadRunning YieldExit[](RegionExitTransport.region_with_exit YieldExit(coarsened_phase_after source))env FinishThread).
 - exact Range.
 - rewrite coarsened_source_post_exact by exact Void.
   eapply coarsened_status_focus;[exact Status|exact Range|exact Selected].
 - reflexivity.
 - rewrite coarsened_post_selection_next by exact Range.
   rewrite coarsened_source_post_exact by exact Void;exact Cursor.
 - discriminate.
Qed.
