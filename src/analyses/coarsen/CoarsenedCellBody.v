(** Active ordinary steps preserve every other member of the complete cell.
    Source admission supplies the enabled body action and the exact memory. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace
 Progress OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import execution.BoundedStructured coarsen.CoarsenedCellState coarsen.CoarsenedMemberStatus coarsen.CoarsenedCellControl coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedMemberBoundary coarsen.CoarsenedPostEntry scheduling.WorkgroupMemberCursor scheduling.ThreadFragmentContext scheduling.SilentThreadPath collective.CollectivePostReplay scheduling.WorkgroupScopedThread execution.RootEnvironmentFrame scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport coalesce.CoalescedPoolStepFacts correspondence.SourceContinuationRefocus.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_cell_pre_body:forall bound limits cfg factor original physical source parent setups members cursor first second local_setup following
 initial(certificate:operational_source_certificate initial)old new source_index target_index,
 checked_coarsened_launch limits factor original ->context_launch physical=coarsened_launch factor original ->
 check_bound_launch_context limits(coarsened_launch factor original)physical=Returned tt ->
 (cursor<Z.to_nat factor)%nat ->
 coarsened_member_status(Z.to_nat factor)cursor(coarsened_waiting_member factor original physical source setups)
 (fun member thread=>if Nat.eqb member cursor then
 thread=nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))0
 (fragment_control (coarsened_source_pre_frame source) first)else thread=coarsened_prepared_member factor original physical source setups member)members ->
 following=match coarsened_pre_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|_=>RegionEnd ReturnExit[]end ->
 workgroup_scoped_controls bound(structured_region_identities(fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source)))first second ->
 root_environment_control (source_region_identity_scope(coarsened_phase_after source))(setups cursor)first ->fragment_internalb first=true ->
 reachable_collective initial old ->
 collective_settings old={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|} ->
 collective_settings new={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 collective_capabilities new=collective_capabilities old ->collective_memory new=collective_memory old ->
 memory_nonprivate_domains(collective_memory old) ->
 nth_error(collective_threads old)source_index=Some(nonwaiting_thread
 (coarsened_virtual_context factor original physical(Z.of_nat cursor))0(fragment_control (coarsened_source_pre_frame source) first)) ->
 nth_error(collective_threads new)target_index=Some(nonwaiting_thread physical 0
 (fragment_control(coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)second)) ->
 exists next mapped final observation,
 let old_next:=nonwaiting_update old source_index(coarsened_virtual_context factor original physical(Z.of_nat cursor))0
 (fragment_control (coarsened_source_pre_frame source) next)final in
 let new_next:=nonwaiting_update new target_index physical 0
 (fragment_control(coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)mapped)final in
 traced_action(AdvanceThread source_index)old=Returned(old_next,observation_events observation) /\
 traced_action(AdvanceThread target_index)new=Returned(new_next,observation_events(option_map(event_with_owner(physical_access_context physical))observation)) /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups
 (coarsened_replace_member cursor(nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))0
 (fragment_control (coarsened_source_pre_frame source) next))members)
 (nonwaiting_thread physical 0(fragment_control(coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)mapped)) /\
 memory_nonprivate_domains final /\reachable_collective initial old_next.
Proof.
 intros bound limits cfg factor original physical source parent setups members cursor first second local_setup following initial certificate old new source_index target_index
 Checked Shape Context Range Status Following Related Frame Internal Reach OldSettings NewSettings Caps Memory Domains OldSelected NewSelected.
 destruct(check_bound_launch_context_sound _ _ _ Context)as[PhysicalShape PhysicalValid].
 assert(RangeZ:0<=Z.of_nat cursor<factor).
 { destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor _]]].
   pose proof(proj1(Nat2Z.inj_lt _ _)Range)as Bound;rewrite Z2Nat.id in Bound by lia;lia. }
 pose proof(coarsened_virtual_context_valid _ _ _ _ _ Checked Shape PhysicalValid RangeZ)as Virtual.
 pose proof(coalesced_valid_bound_context limits original(coarsened_virtual_context factor original physical(Z.of_nat cursor))eq_refl Virtual)as Bound.
 destruct(workgroup_member_cursor_body_collective bound(structured_region_identities(fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source)))(source_region_identity_scope(coarsened_phase_after source))(setups cursor)limits cfg original(coarsened_launch factor original)
 (collective_capabilities old)(coarsened_virtual_context factor original physical(Z.of_nat cursor))physical
 (coarsened_source_pre_frame source)(coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)
 first second initial certificate old new 0 source_index target_index Reach OldSettings NewSettings eq_refl Caps Bound Context
 (coarsened_virtual_context_keeps_block_owner _ _ _ _ Shape)Memory Domains Related Frame Internal OldSelected NewSelected)
 as[next[mapped[final[observation[Old[New[Cursor[Safe[Ready Live]]]]]]]]].
 exists next,mapped,final,observation;split;[exact Old|];split;[exact New|];split;[|auto].
 eapply CoarsenedCellPreActive with(cursor:=cursor)(following:=following);
 [exact Range|eapply coarsened_status_current_retained;[exact Status|exact Range]|exact Following|exact Cursor|exact Live].
Qed.

Theorem coarsened_cell_post_body:forall bound limits cfg factor original physical source parent setups members cursor first second local_setup following source_after
 initial(certificate:operational_source_certificate initial)old new source_index target_index,
 checked_coarsened_launch limits factor original ->context_launch physical=coarsened_launch factor original ->
 check_bound_launch_context limits(coarsened_launch factor original)physical=Returned tt ->
 (cursor<Z.to_nat factor)%nat ->
 coarsened_member_status(Z.to_nat factor)cursor(fun member thread=>thread=coarsened_finished_member factor original physical member)
 (fun member thread=>if Nat.eqb member cursor then
 thread=nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))1
 (fragment_control coarsened_source_post_frame first)else coarsened_resumed_member factor original physical source setups member thread)members ->
 following=match coarsened_post_selection factor original bound source parent(S cursor)with
 |ThreadRunning _ _ body _ _=>body|_=>RegionEnd ReturnExit[]end ->
 workgroup_scoped_controls bound(structured_region_identities(coarsened_phase_after source))first second ->
 root_environment_control (fun _=>False)source_after first ->fragment_internalb first=true ->
 reachable_collective initial old ->
 collective_settings old={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|} ->
 collective_settings new={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 collective_capabilities new=collective_capabilities old ->collective_memory new=collective_memory old ->
 memory_nonprivate_domains(collective_memory old) ->
 nth_error(collective_threads old)source_index=Some(nonwaiting_thread
 (coarsened_virtual_context factor original physical(Z.of_nat cursor))1(fragment_control coarsened_source_post_frame first)) ->
 nth_error(collective_threads new)target_index=Some(nonwaiting_thread physical 1
 (fragment_control(coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)second)) ->
 exists next mapped final observation,
 let old_next:=nonwaiting_update old source_index(coarsened_virtual_context factor original physical(Z.of_nat cursor))1
 (fragment_control coarsened_source_post_frame next)final in
 let new_next:=nonwaiting_update new target_index physical 1
 (fragment_control(coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)mapped)final in
 traced_action(AdvanceThread source_index)old=Returned(old_next,observation_events observation) /\
 traced_action(AdvanceThread target_index)new=Returned(new_next,observation_events(option_map(event_with_owner(physical_access_context physical))observation)) /\
 coarsened_cell_state bound limits cfg factor original physical source parent setups
 (coarsened_replace_member cursor(nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))1
 (fragment_control coarsened_source_post_frame next))members)
 (nonwaiting_thread physical 1(fragment_control(coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)mapped)) /\
 memory_nonprivate_domains final /\reachable_collective initial old_next.
Proof.
 intros bound limits cfg factor original physical source parent setups members cursor first second local_setup following source_after initial certificate old new source_index target_index
 Checked Shape Context Range Status Following Related Frame Internal Reach OldSettings NewSettings Caps Memory Domains OldSelected NewSelected.
 destruct(check_bound_launch_context_sound _ _ _ Context)as[PhysicalShape PhysicalValid].
 assert(RangeZ:0<=Z.of_nat cursor<factor).
 { destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor _]]].
   pose proof(proj1(Nat2Z.inj_lt _ _)Range)as Bound;rewrite Z2Nat.id in Bound by lia;lia. }
 pose proof(coarsened_virtual_context_valid _ _ _ _ _ Checked Shape PhysicalValid RangeZ)as Virtual.
 pose proof(coalesced_valid_bound_context limits original(coarsened_virtual_context factor original physical(Z.of_nat cursor))eq_refl Virtual)as Bound.
 destruct(workgroup_member_cursor_body_collective bound(structured_region_identities(coarsened_phase_after source))(fun _=>False)source_after limits cfg original(coarsened_launch factor original)
 (collective_capabilities old)(coarsened_virtual_context factor original physical(Z.of_nat cursor))physical
 coarsened_source_post_frame(coarsened_member_body_frame ReturnExit[]following parent local_setup FinishThread)
 first second initial certificate old new 1 source_index target_index Reach OldSettings NewSettings eq_refl Caps Bound Context
 (coarsened_virtual_context_keeps_block_owner _ _ _ _ Shape)Memory Domains Related Frame Internal OldSelected NewSelected)
 as[next[mapped[final[observation[Old[New[Cursor[Safe[Ready Live]]]]]]]]].
 exists next,mapped,final,observation;split;[exact Old|];split;[exact New|];split;[|auto].
 eapply CoarsenedCellPostActive with(cursor:=cursor)(following:=following)(source_after:=source_after);
 [exact Range|eapply coarsened_status_current_retained;[exact Status|exact Range]|exact Following|exact Cursor|exact Live].
Qed.
