(** Completing one active member advances the complete cell's finished or
    waiting prefix. The candidate closes its actual scopes while the source
    remains at its admitted waiting or finished state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace
 Progress OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import execution.BoundedStructured coarsen.CoarsenedCellState coarsen.CoarsenedMemberStatus coarsen.CoarsenedCellControl coarsen.CoarsenedMemberCursor coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedMemberBoundary coarsen.CoarsenedPostEntry scheduling.WorkgroupMemberCursor scheduling.ThreadFragmentContext scheduling.SilentThreadPath collective.OrdinaryBarrierArrival collective.CollectivePostReplay scheduling.ScopedIdentityAgreement correspondence.SourceContinuationRefocus.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_pre_member_completion_advance:forall bound limits cfg factor original physical source parent setups members cursor first current local_setup following
 initial(certificate:operational_source_certificate initial)state source_index,
 (cursor<Z.to_nat factor)%nat ->
 coarsened_member_status(Z.to_nat factor)cursor(coarsened_waiting_member factor original physical source setups)
 (fun member thread=>if Nat.eqb member cursor then
 thread=nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))0
 (fragment_control(coarsened_source_pre_frame source)first)
 else thread=coarsened_prepared_member factor original physical source setups member)members ->
 following=match coarsened_pre_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|_=>RegionEnd ReturnExit[]end ->
 workgroup_member_cursor bound(structured_region_identities(fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source)))
 (source_region_identity_scope(coarsened_phase_after source))(setups cursor)(launch_index_width limits)cfg(PhysicalContext limits physical)
 (coarsened_source_pre_frame source)(coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)0
 (fragment_control(coarsened_source_pre_frame source)first)current ->
 (exists env,fragment_control(coarsened_source_pre_frame source)first=
 ThreadRunning ReturnExit[](RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])(coarsened_phase_after source))env FinishThread) ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->
 reachable_collective initial state ->
 nth_error(collective_threads state)source_index=Some(nonwaiting_thread
 (coarsened_virtual_context factor original physical(Z.of_nat cursor))0(fragment_control(coarsened_source_pre_frame source)first)) ->
 exists env next_control,
 let arrived:=arrived_ordinary_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))0 ReturnExit[]
 (coarsened_phase_barrier source)(coarsened_phase_after source)env FinishThread in
 let next:=with_collective state(replace_collective source_index arrived(collective_threads state))
 (collective_memory state)(collective_publications state)in
 traced_action(AdvanceThread source_index)state=Returned(next,[]) /\reachable_collective initial next /\
 step_thread(launch_index_width limits)cfg(PhysicalContext limits physical)current(collective_memory state)=Returned(next_control,collective_memory state) /\
 thread_access(launch_index_width limits)cfg(PhysicalContext limits physical)current(collective_memory state)=Returned None /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups(coarsened_replace_member cursor arrived members)
 (nonwaiting_thread physical 0 next_control).
Proof.
 intros bound limits cfg factor original physical source parent setups members cursor first current local_setup following initial certificate state source_index
 Range Status Following Cursor Boundary Context Reach Selected.
 destruct(coarsened_pre_cursor_close bound _ (setups cursor)limits cfg physical source ReturnExit[]following parent local_setup FinishThread
 (fragment_control(coarsened_source_pre_frame source)first)current initial certificate state source_index 0
 Cursor Boundary Context Reach(coarsened_virtual_context factor original physical(Z.of_nat cursor))Selected)
 as[env[Frame[Advance[Ready Path]]]].
 destruct(silent_path_enabled _ _ _ _ _ _ Path(collective_memory state))as[next_control[Step[Access Tail]]].
 exists env,next_control;split;[exact Advance|];split;[exact Ready|];split;[exact Step|];split;[exact Access|].
 eapply CoarsenedCellPreController with(cursor:=S cursor)(remaining:=1%nat).
 - eapply coarsened_status_complete_current;[exact Status|exact Range|].
   exists env;split;[reflexivity|exact Frame].
 - rewrite Following in Tail;cbn[coarsened_pre_selection]in Tail;exact Tail.
Qed.
Theorem coarsened_post_member_completion_advance:forall bound limits cfg factor original physical source parent setups members cursor first current local_setup following source_after
 initial(certificate:operational_source_certificate initial)state source_index,
 (cursor<Z.to_nat factor)%nat ->
 coarsened_member_status(Z.to_nat factor)cursor(fun member thread=>thread=coarsened_finished_member factor original physical member)
 (fun member thread=>if Nat.eqb member cursor then
 thread=nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))1
 (fragment_control coarsened_source_post_frame first)
 else coarsened_resumed_member factor original physical source setups member thread)members ->
 following=match coarsened_post_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|_=>RegionEnd ReturnExit[]end ->
 workgroup_member_cursor bound(structured_region_identities(coarsened_phase_after source))(fun _=>False)source_after
 (launch_index_width limits)cfg(PhysicalContext limits physical)coarsened_source_post_frame
 (coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)0
 (fragment_control coarsened_source_post_frame first)current ->
 (exists env,fragment_control coarsened_source_post_frame first=ThreadRunning ReturnExit[](RegionEnd ReturnExit[])env FinishThread) ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->
 reachable_collective initial state ->
 nth_error(collective_threads state)source_index=Some(nonwaiting_thread
 (coarsened_virtual_context factor original physical(Z.of_nat cursor))1(fragment_control coarsened_source_post_frame first)) ->
 let finished:=coarsened_finished_member factor original physical cursor in
 let next:=nonwaiting_update state source_index(coarsened_virtual_context factor original physical(Z.of_nat cursor))1
 ThreadFinished(collective_memory state)in
 exists next_control,
 traced_action(AdvanceThread source_index)state=Returned(next,[]) /\reachable_collective initial next /\
 step_thread(launch_index_width limits)cfg(PhysicalContext limits physical)current(collective_memory state)=Returned(next_control,collective_memory state) /\
 thread_access(launch_index_width limits)cfg(PhysicalContext limits physical)current(collective_memory state)=Returned None /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups(coarsened_replace_member cursor finished members)
 (nonwaiting_thread physical 1 next_control).
Proof.
 intros bound limits cfg factor original physical source parent setups members cursor first current local_setup following source_after initial certificate state source_index
 Range Status Following Cursor Boundary Context Reach Selected finished next.
 pose proof(coarsened_post_cursor_boundary bound _ source_after(launch_index_width limits)cfg(PhysicalContext limits physical)
 ReturnExit[]following parent local_setup FinishThread(fragment_control coarsened_source_post_frame first)current Cursor Boundary Context)as Path.
 destruct Boundary as[env Boundary];rewrite Boundary in Selected.
 destruct(admitted_member_void_return initial certificate state source_index(coarsened_virtual_context factor original physical(Z.of_nat cursor))1 env Reach Selected)
 as[Advance Ready].
 destruct(silent_path_enabled _ _ _ _ _ _ Path(collective_memory state))as[next_control[Step[Access Tail]]].
 exists next_control;split;[exact Advance|];split;[exact Ready|];split;[exact Step|];split;[exact Access|].
 eapply CoarsenedCellPostController with(cursor:=S cursor)(remaining:=1%nat).
 - eapply coarsened_status_complete_current;[exact Status|exact Range|reflexivity].
 - rewrite Following in Tail;cbn[coarsened_post_selection]in Tail;exact Tail.
Qed.
