(** Actual generated delay steps retain the complete live cell. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedCellState coarsen.CoarsenedMemberBoundary coarsen.CoarsenedPostEntry execution.BoundedStructured scheduling.WorkgroupMemberCursor scheduling.ThreadFragmentContext scheduling.SilentThreadPath correspondence.SourceContinuationRefocus collective.CollectivePostReplay.
Import ListNotations.

Theorem coarsened_pre_active_delay:forall bound limits cfg factor original physical source parent setups members cursor first current remaining local_setup following,
 (cursor<Z.to_nat factor)%nat ->
 coarsened_member_status(Z.to_nat factor)cursor(coarsened_waiting_member factor original physical source setups)
 (fun member thread=>if Nat.eqb member cursor then
 thread=nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))0
 (fragment_control(coarsened_source_pre_frame source)first)
 else thread=coarsened_prepared_member factor original physical source setups member)members ->
 following=match coarsened_pre_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|ThreadFinished=>RegionEnd ReturnExit[]end ->
 workgroup_member_cursor bound(structured_region_identities(fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source)))
 (source_region_identity_scope(coarsened_phase_after source))(setups cursor)(launch_index_width limits)cfg(PhysicalContext limits physical)
 (coarsened_source_pre_frame source)(coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)(S remaining)
 (fragment_control(coarsened_source_pre_frame source)first)current ->first<>ThreadFinished ->
 forall memory,exists next,
 step_thread(launch_index_width limits)cfg(PhysicalContext limits physical)current memory=Returned(next,memory) /\
 thread_access(launch_index_width limits)cfg(PhysicalContext limits physical)current memory=Returned None /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups members(nonwaiting_thread physical 0 next).
Proof.
 intros bound limits cfg factor original physical source parent setups members cursor first current remaining local_setup following
 Range Status Following Cursor Live memory.
 destruct(workgroup_member_cursor_delay _ _ _ _ _ _ _ _ _ _ _ _ Cursor memory)as[next[Step[Access Tail]]].
 exists next;split;[exact Step|];split;[exact Access|].
 eapply CoarsenedCellPreActive with(cursor:=cursor)(first:=first)(following:=following);
 [exact Range|exact Status|exact Following|exact Tail|exact Live].
Qed.

Theorem coarsened_post_active_delay:forall bound limits cfg factor original physical source parent setups members cursor first current remaining local_setup following source_after,
 (cursor<Z.to_nat factor)%nat ->
 coarsened_member_status(Z.to_nat factor)cursor(fun member thread=>thread=coarsened_finished_member factor original physical member)
 (fun member thread=>if Nat.eqb member cursor then
 thread=nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))1
 (fragment_control coarsened_source_post_frame first)
 else coarsened_resumed_member factor original physical source setups member thread)members ->
 following=match coarsened_post_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|ThreadFinished=>RegionEnd ReturnExit[]end ->
 workgroup_member_cursor bound(structured_region_identities(coarsened_phase_after source))(fun _=>False)source_after
 (launch_index_width limits)cfg(PhysicalContext limits physical)coarsened_source_post_frame
 (coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)(S remaining)
 (fragment_control coarsened_source_post_frame first)current ->first<>ThreadFinished ->
 forall memory,exists next,
 step_thread(launch_index_width limits)cfg(PhysicalContext limits physical)current memory=Returned(next,memory) /\
 thread_access(launch_index_width limits)cfg(PhysicalContext limits physical)current memory=Returned None /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups members(nonwaiting_thread physical 1 next).
Proof.
 intros bound limits cfg factor original physical source parent setups members cursor first current remaining local_setup following source_after
 Range Status Following Cursor Live memory.
 destruct(workgroup_member_cursor_delay _ _ _ _ _ _ _ _ _ _ _ _ Cursor memory)as[next[Step[Access Tail]]].
 exists next;split;[exact Step|];split;[exact Access|].
 eapply CoarsenedCellPostActive with(cursor:=cursor)(first:=first)(following:=following)(source_after:=source_after);
 [exact Range|exact Status|exact Following|exact Tail|exact Live].
Qed.
