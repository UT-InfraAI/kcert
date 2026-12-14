(** Concrete whole-pool cursor advances. The selected member relation is
    reconstructed after actual updates. Other physical cells keep their exact
    member projections. No external cell-update proof is required here. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace
 Progress OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import scheduling.ThreadFragmentContext execution.RootEnvironmentFrame scheduling.WorkgroupScopedThread scheduling.WorkgroupMemberCursor coarsen.CoarsenedLaunch coarsen.CoarsenedPoolCorrespondence coarsen.CoarsenedGroupedPool coarsen.CoarsenedCursorFrontier coarsen.CoarsenedMemberBoundary collective.CollectivePostReplay collective.CollectiveThreadExecution coalesce.CoalescedPoolStepFacts scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_grouped_cursor_delay:forall bound observations limits cfg factor original member source target index physical generation
 source_frame expected types following parent setup rest retain source_setup remaining source_control target_control,
 checked_coarsened_launch limits factor original ->
 collective_settings target={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 coarsened_grouped_pools factor original
 (fun index=>coarsened_cell_frontier_cursor bound observations limits cfg factor original(member index))
 (collective_threads source)(collective_threads target) ->
 nth_error(collective_threads target)index=Some(nonwaiting_thread physical generation target_control) ->
 (member index<Z.to_nat factor)%nat ->
 nth_error(collective_threads source)(coarsened_source_index factor index(member index))=
 Some(nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat(member index)))generation source_control) ->
 workgroup_member_cursor bound observations retain source_setup(launch_index_width limits)cfg(PhysicalContext limits physical)
 source_frame(coarsened_member_body_frame expected types following parent setup rest)(S remaining)source_control target_control ->
 exists next,
 traced_action(AdvanceThread index)target=Returned(nonwaiting_update target index physical generation next(collective_memory target),[]) /\
 coarsened_grouped_pools factor original
 (fun index=>coarsened_cell_frontier_cursor bound observations limits cfg factor original(member index))
 (collective_threads source)(collective_threads(nonwaiting_update target index physical generation next(collective_memory target))).
Proof.
 intros bound observations limits cfg factor original member source target index physical generation source_frame expected types following
 parent setup rest retain source_setup remaining source_control target_control Checked Settings Groups Selected Range Original Cursor.
 pose proof(coarsened_ordered_pool_contexts limits factor original(collective_threads target)Checked(cgp_target_order _ _ _ _ _ Groups))as Contexts.
 rewrite Forall_forall in Contexts.
 pose proof(Contexts _ (nth_error_In _ _ Selected))as Context.
 destruct(workgroup_member_cursor_delay_collective bound observations retain source_setup
 {|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|}physical source_frame
 (coarsened_member_body_frame expected types following parent setup rest)remaining source_control target_control target index generation
 Cursor Context Settings Selected)as[next[Advance Tail]].
 exists next;split;[exact Advance|].
 cbn[nonwaiting_update with_collective collective_threads].
 eapply coarsened_grouped_target_update;[exact Groups|exact Selected|reflexivity|].
 eapply CoarsenedCursorMember;[exact Range| |exact Tail].
 rewrite coarsened_cell_member_lookup by exact Range;rewrite Original;reflexivity.
Qed.

Theorem coarsened_grouped_cursor_body:forall bound observations limits cfg factor original member source target index physical generation
 source_frame expected types following parent setup rest retain source_setup first second initial(certificate:operational_source_certificate initial),
 checked_coarsened_launch limits factor original ->reachable_collective initial source ->
 collective_settings source={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|} ->
 collective_settings target={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 collective_capabilities target=collective_capabilities source ->collective_memory target=collective_memory source ->
 memory_nonprivate_domains(collective_memory source) ->
 coarsened_grouped_pools factor original
 (fun index=>coarsened_cell_frontier_cursor bound observations limits cfg factor original(member index))
 (collective_threads source)(collective_threads target) ->
 nth_error(collective_threads target)index=Some(nonwaiting_thread physical generation
 (fragment_control(coarsened_member_body_frame expected types following parent setup rest)second)) ->
 (member index<Z.to_nat factor)%nat ->
 nth_error(collective_threads source)(coarsened_source_index factor index(member index))=
 Some(nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat(member index)))generation(fragment_control source_frame first)) ->
 workgroup_scoped_controls bound observations first second ->root_environment_control retain source_setup first ->
 fragment_internalb first=true ->
 exists next mapped final observation,
 let old:=nonwaiting_update source(coarsened_source_index factor index(member index))
 (coarsened_virtual_context factor original physical(Z.of_nat(member index)))generation(fragment_control source_frame next)final in
 let new:=nonwaiting_update target index physical generation
 (fragment_control(coarsened_member_body_frame expected types following parent setup rest)mapped)final in
 traced_action(AdvanceThread(coarsened_source_index factor index(member index)))source=Returned(old,observation_events observation) /\
 traced_action(AdvanceThread index)target=Returned(new,observation_events(option_map(event_with_owner(physical_access_context physical))observation)) /\
 coarsened_grouped_pools factor original
 (fun index=>coarsened_cell_frontier_cursor bound observations limits cfg factor original(member index))
 (collective_threads old)(collective_threads new) /\
 memory_nonprivate_domains final /\reachable_collective initial old.
Proof.
 intros bound observations limits cfg factor original member source target index physical generation source_frame expected types following
 parent setup rest retain source_setup first second initial certificate Checked Reach OldSettings NewSettings Caps Memory Domains Groups
 Selected Range Original Related Frame Internal.
 pose proof(coarsened_ordered_pool_contexts limits factor original(collective_threads target)Checked(cgp_target_order _ _ _ _ _ Groups))as Contexts.
 rewrite Forall_forall in Contexts.
 pose proof(Contexts _ (nth_error_In _ _ Selected))as Context.
 destruct(check_bound_launch_context_sound _ _ _ Context)as[Shape Valid].
 assert(RangeZ:0<=Z.of_nat(member index)<factor).
 { destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor _]]].
   apply Nat2Z.inj_lt in Range;rewrite Z2Nat.id in Range by lia;lia. }
 pose proof(coarsened_virtual_context_valid _ _ _ _ _ Checked Shape Valid RangeZ)as Virtual.
 pose proof(coalesced_valid_bound_context limits original(coarsened_virtual_context factor original physical(Z.of_nat(member index)))eq_refl Virtual)as Bound.
 destruct(workgroup_member_cursor_body_collective bound observations retain source_setup limits cfg original(coarsened_launch factor original)
 (collective_capabilities source)(coarsened_virtual_context factor original physical(Z.of_nat(member index)))physical source_frame
 (coarsened_member_body_frame expected types following parent setup rest)first second initial certificate source target generation
 (coarsened_source_index factor index(member index))index Reach OldSettings NewSettings eq_refl Caps Bound Context
 (coarsened_virtual_context_keeps_block_owner _ _ _ _ Shape)Memory Domains Related Frame Internal Original Selected)
 as[next[mapped[final[observation[Old[New[Cursor[Safe[Ready Live]]]]]]]]].
 exists next,mapped,final,observation;split;[exact Old|];split;[exact New|];split;[|auto].
 cbn[nonwaiting_update with_collective collective_threads].
 eapply(coarsened_grouped_paired_update limits factor original
 (fun index=>coarsened_cell_frontier_cursor bound observations limits cfg factor original(member index))Checked);
 [exact Groups|exact Original|exact Selected|exact Range|reflexivity|reflexivity|].
 eapply CoarsenedCursorMember;[exact Range| |exact Cursor].
 rewrite coarsened_cell_member_lookup by exact Range.
 rewrite(replace_collective_lookup _ _ _ _ Original);reflexivity.
Qed.
