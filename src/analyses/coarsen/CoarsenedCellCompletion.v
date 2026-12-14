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

Theorem coarsened_cell_pre_complete:forall bound limits cfg factor original physical source parent setups members cursor first current local_setup following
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
 exists env,
 let arrived:=arrived_ordinary_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))0 ReturnExit[]
 (coarsened_phase_barrier source)(coarsened_phase_after source)env FinishThread in
 let next:=with_collective state(replace_collective source_index arrived(collective_threads state))
 (collective_memory state)(collective_publications state)in
 traced_action(AdvanceThread source_index)state=Returned(next,[]) /\reachable_collective initial next /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups(coarsened_replace_member cursor arrived members)
 (nonwaiting_thread physical 0 current).
Proof.
 intros bound limits cfg factor original physical source parent setups members cursor first current local_setup following initial certificate state source_index
 Range Status Following Cursor Boundary Context Reach Selected.
 destruct(coarsened_pre_cursor_close bound _ (setups cursor)limits cfg physical source ReturnExit[]following parent local_setup FinishThread
 (fragment_control(coarsened_source_pre_frame source)first)current initial certificate state source_index 0
 Cursor Boundary Context Reach(coarsened_virtual_context factor original physical(Z.of_nat cursor))Selected)
 as[env[Frame[Advance[Ready Path]]]].
 exists env;split;[exact Advance|];split;[exact Ready|].
 eapply CoarsenedCellPreController with(cursor:=S cursor)(remaining:=2%nat).
 - eapply coarsened_status_complete_current;[exact Status|exact Range|].
   exists env;split;[reflexivity|exact Frame].
 - rewrite Following in Path;cbn[coarsened_pre_selection]in Path;exact Path.
Qed.

Theorem coarsened_cell_post_complete:forall bound limits cfg factor original physical source parent setups members cursor first current local_setup following source_after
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
 traced_action(AdvanceThread source_index)state=Returned(next,[]) /\reachable_collective initial next /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups(coarsened_replace_member cursor finished members)
 (nonwaiting_thread physical 1 current).
Proof.
 intros bound limits cfg factor original physical source parent setups members cursor first current local_setup following source_after initial certificate state source_index
 Range Status Following Cursor Boundary Context Reach Selected finished next.
 pose proof(coarsened_post_cursor_boundary bound _ source_after(launch_index_width limits)cfg(PhysicalContext limits physical)
 ReturnExit[]following parent local_setup FinishThread(fragment_control coarsened_source_post_frame first)current Cursor Boundary Context)as Path.
 destruct Boundary as[env Boundary];rewrite Boundary in Selected.
 destruct(admitted_member_void_return initial certificate state source_index(coarsened_virtual_context factor original physical(Z.of_nat cursor))1 env Reach Selected)
 as[Advance Ready].
 split;[exact Advance|];split;[exact Ready|].
 eapply CoarsenedCellPostController with(cursor:=S cursor)(remaining:=2%nat).
 - eapply coarsened_status_complete_current;[exact Status|exact Range|reflexivity].
 - rewrite Following in Path;cbn[coarsened_post_selection]in Path;exact Path.
Qed.

Theorem coarsened_cell_physical_arrival:forall bound limits cfg factor original physical source parent setups members state index,
 coarsened_member_status(Z.to_nat factor)(Z.to_nat factor)
 (coarsened_waiting_member factor original physical source setups)
 (fun member thread=>thread=coarsened_prepared_member factor original physical source setups member)members ->
 collective_settings state={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 check_bound_launch_context limits(coarsened_launch factor original)physical=Returned tt ->
 barrier_capabilities_check(collective_capabilities state)=true ->barrier_declaration_check(coarsened_phase_barrier source)=true ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread physical 0
 (coarsened_pre_selection factor original bound source parent(Z.to_nat factor))) ->
 let waiting:=arrived_ordinary_thread physical 0 ReturnExit[](coarsened_phase_barrier source)
 (CoarsenedPhaseControl.coarsened_phase_following factor original bound source)parent FinishThread in
 traced_action(AdvanceThread index)state=Returned
 (with_collective state(replace_collective index waiting(collective_threads state))(collective_memory state)(collective_publications state),[]) /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups members waiting.
Proof.
 intros bound limits cfg factor original physical source parent setups members state index Status Settings Context Caps Declaration Selected waiting.
 unfold coarsened_pre_selection in Selected;rewrite coarsened_remaining_at_end in Selected.
 split;[|apply CoarsenedCellWaiting;exact Status].
 apply traced_advance_construct with(observation:=None)(thread:=nonwaiting_thread physical 0
 (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])
 (CoarsenedPhaseControl.coarsened_phase_following factor original bound source))parent FinishThread));[exact Selected| |reflexivity].
 rewrite Settings;unfold step_collective_thread;cbn[nonwaiting_thread collective_thread thread_context collective_wait thread_state].
 cbn[settings_limits settings_shape];rewrite Context;cbn[bind_execution];rewrite Caps,Declaration;reflexivity.
Qed.

Theorem coarsened_cell_physical_return:forall bound limits cfg factor original physical source parent setups members state index,
 coarsened_member_status(Z.to_nat factor)(Z.to_nat factor)(fun member thread=>thread=coarsened_finished_member factor original physical member)
 (coarsened_resumed_member factor original physical source setups)members ->
 collective_settings state={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 check_bound_launch_context limits(coarsened_launch factor original)physical=Returned tt ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread physical 1
 (coarsened_post_selection factor original bound source parent(Z.to_nat factor))) ->
 traced_action(AdvanceThread index)state=Returned(nonwaiting_update state index physical 1 ThreadFinished(collective_memory state),[]) /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups members(nonwaiting_thread physical 1 ThreadFinished).
Proof.
 intros bound limits cfg factor original physical source parent setups members state index Status Settings Context Selected.
 unfold coarsened_post_selection in Selected;rewrite coarsened_remaining_at_end in Selected.
 split;[|apply CoarsenedCellFinished;exact Status].
 apply traced_advance_construct with(observation:=None)(thread:=nonwaiting_thread physical 1
 (ThreadRunning ReturnExit[](RegionEnd ReturnExit[])parent FinishThread));[exact Selected| |reflexivity].
 rewrite Settings;eapply OrdinaryCollectiveReplay.successful_nonwaiting_collective_step;[exact Context|].
 cbn[settings_limits settings_memory];unfold step_thread;rewrite(MappedCollectiveAdmission.bound_context_execution _ _ _ Context);reflexivity.
Qed.
