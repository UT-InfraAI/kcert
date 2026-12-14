(** One actual physical advance has a source schedule with zero or one
    advances. The relation retains all logical members, exact memory, source
    reachability, and the byte-event owner correspondence. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace
 Progress CollectiveRank OperationalConfluence OperationalCommutation OperationalFork.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedCellState coarsen.CoarsenedWholeCells coarsen.CoarsenedGroupedPool coarsen.CoarsenedCursorFrontier coarsen.CoarsenedPoolCorrespondence coalesce.CoalescedPoolCorrespondence coarsen.CoarsenedMemberStatus coarsen.CoarsenedCellControl coarsen.CoarsenedCellSelect coarsen.CoarsenedCellDelay coarsen.CoarsenedCellCompletion coarsen.CoarsenedCellBody coarsen.CoarsenedMemberCompleteAdvance coarsen.CoarsenedAdvanceSupport collective.MemberCursorProgress collective.FragmentInternalProgress scheduling.ThreadFragmentContext scheduling.WorkgroupMemberCursor scheduling.SilentThreadPath coarsen.CoarsenedMemberBoundary coarsen.CoarsenedPostEntry collective.CollectivePostReplay collective.OrdinaryBarrierArrival scheduling.WorkgroupEventTransport scheduling.WorkgroupMemoryContext coalesce.CoalescedPoolStepFacts.
Import ListNotations.
Open Scope Z_scope.

Inductive coarsened_advance_fragment factor physical index:
 list barrier_action->list machine_event->list machine_event->Prop:=
 |CoarsenedAdvanceSilent:coarsened_advance_fragment factor physical index[][][]
 |CoarsenedAdvanceMatched:forall member observation,(member<Z.to_nat factor)%nat ->
 coarsened_advance_fragment factor physical index[AdvanceThread(coarsened_source_index factor index member)]
 (observation_events observation)
 (observation_events(option_map(event_with_owner(physical_access_context physical))observation)).

Definition coarsened_advance_simulated bound limits cfg factor original source parents setups initial old new index:=
 exists old_after new_after schedule old_events new_events,
 run_trace schedule old=Returned(old_after,old_events) /\
 traced_action(AdvanceThread index)new=Returned(new_after,new_events) /\
 coarsened_advance_fragment factor(launch_participant_context(coarsened_launch factor original)(Z.of_nat index))index
 schedule old_events new_events /\
 reachable_collective initial old_after /\
 coarsened_whole_cells bound limits cfg factor original source parents setups(collective_threads old_after)(collective_threads new_after) /\
 collective_memory new_after=collective_memory old_after /\memory_nonprivate_domains(collective_memory old_after).

Theorem coarsened_silent_advance_simulation:forall bound limits cfg factor original source parents setups initial old new index next,
 reachable_collective initial old ->memory_nonprivate_domains(collective_memory old) ->
 traced_action(AdvanceThread index)new=Returned(next,[]) ->
 coarsened_whole_cells bound limits cfg factor original source parents setups(collective_threads old)(collective_threads next) ->
 collective_memory next=collective_memory old ->
 coarsened_advance_simulated bound limits cfg factor original source parents setups initial old new index.
Proof.
 intros bound limits cfg factor original source parents setups initial old new index next Reach Domains Advance Groups Memory.
 exists old,next,[],[],[];split;[reflexivity|];split;[exact Advance|];split;[constructor|];auto.
Qed.

Theorem coarsened_matched_advance_simulation:forall bound limits cfg factor original source parents setups initial old new index member old_after new_after observation,
 (member<Z.to_nat factor)%nat ->
 traced_action(AdvanceThread(coarsened_source_index factor index member))old=Returned(old_after,observation_events observation) ->
 traced_action(AdvanceThread index)new=Returned(new_after,
 observation_events(option_map(event_with_owner(physical_access_context(launch_participant_context(coarsened_launch factor original)(Z.of_nat index))))observation)) ->
 reachable_collective initial old_after ->
 coarsened_whole_cells bound limits cfg factor original source parents setups(collective_threads old_after)(collective_threads new_after) ->
 collective_memory new_after=collective_memory old_after ->memory_nonprivate_domains(collective_memory old_after) ->
 coarsened_advance_simulated bound limits cfg factor original source parents setups initial old new index.
Proof.
 intros bound limits cfg factor original source parents setups initial old new index member old_after new_after observation
 Range Old New Reach Groups Memory Domains.
 exists old_after,new_after,[AdvanceThread(coarsened_source_index factor index member)],(observation_events observation),
 (observation_events(option_map(event_with_owner(physical_access_context(launch_participant_context(coarsened_launch factor original)(Z.of_nat index))))observation)).
 split;[cbn[run_trace];rewrite Old;cbn[bind_execution run_trace];rewrite app_nil_r;reflexivity|].
 split;[exact New|];split;[constructor;exact Range|];auto.
Qed.

Theorem coarsened_whole_enabled_advance:forall bound limits cfg factor original source parameters parents roots setups
 initial(certificate:operational_source_certificate initial)old new index thread,
 checked_coarsened_phase_plan limits factor original bound parameters source ->
 reachable_collective initial old ->
 collective_settings old={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|} ->
 collective_settings new={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 collective_capabilities new=collective_capabilities old ->collective_memory new=collective_memory old ->
 memory_nonprivate_domains(collective_memory old) ->
 coarsened_whole_cells bound limits cfg factor original source parents setups(collective_threads old)(collective_threads new) ->
 (forall position selected,nth_error(collective_threads new)position=Some selected ->
 coarsened_cell_setup bound limits factor original
 (launch_participant_context(coarsened_launch factor original)(Z.of_nat position))source(parents position)(roots position)(setups position)) ->
 nth_error(collective_threads new)index=Some thread ->collective_wait thread=None ->
 thread_state(collective_thread thread)<>ThreadFinished ->
 coarsened_advance_simulated bound limits cfg factor original source parents setups initial old new index.
Proof.
 intros bound limits cfg factor original source parameters parents roots setups initial certificate old new index thread
 Plan Reach OldSettings NewSettings Caps Memory Domains Groups Metadata Selected Waiting Live.
 destruct(coarsened_phase_plan_facts _ _ _ _ _ _ Plan)as[Checked[Parameters[Prefix[Before[After[Independent[Declaration Void]]]]]]].
 pose proof(cgp_cells _ _ _ _ _ Groups _ _ Selected)as Cell.
 set(physical:=launch_participant_context(coarsened_launch factor original)(Z.of_nat index))in *.
 assert(Context:check_bound_launch_context limits(coarsened_launch factor original)physical=Returned tt).
 { pose proof(coarsened_ordered_pool_contexts limits factor original(collective_threads new)Checked(cgp_target_order _ _ _ _ _ Groups))as Contexts.
   unfold physical;rewrite<-(coalesced_pool_order_context _ _ _ _(cgp_target_order _ _ _ _ _ Groups)Selected).
   exact(proj1(Forall_forall _ _)Contexts _ (nth_error_In _ _ Selected)). }
 assert(Execution:check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt).
 { eapply MappedCollectiveAdmission.bound_context_execution;exact Context. }
 pose proof(Metadata index thread Selected)as Setup.
 destruct Cell as[cursor current remaining Status Path|
 cursor first current remaining local_setup following Range Status Following Cursor MemberLive|
 Status|cursor current remaining Status Path|
 cursor first current remaining local_setup following source_after Range Status Following Cursor MemberLive|Status].
 - destruct remaining as[|remaining].
   + inversion Path;subst.
     destruct(lt_dec cursor(Z.to_nat factor))as[Range|End].
     * destruct(coarsened_cell_pre_selection_advance bound limits cfg factor original physical source(parents index)(roots index)(setups index)
       parameters _ cursor Plan eq_refl Execution Setup Status Range(collective_memory new))as[next[Step[Access Updated]]].
       destruct(coarsened_whole_silent_advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked NewSettings Groups Selected Step Access Updated)as[Advance Cells].
       eapply coarsened_silent_advance_simulation;[exact Reach|exact Domains|exact Advance|exact Cells|exact Memory].
     * assert(EndCursor:cursor=Z.to_nat factor)by(destruct Status as[_[Bound _]];lia);subst cursor.
       destruct(coarsened_cell_physical_arrival bound limits cfg factor original physical source(parents index)(setups index)_ new index
       Status NewSettings Context ltac:(rewrite Caps;exact(proj2(proj2(reachable_collective_valid _ _(source_valid _ certificate)Reach)))) Declaration Selected)
       as[Advance Updated].
       eapply coarsened_silent_advance_simulation;[exact Reach|exact Domains|exact Advance| |exact Memory].
       cbn[with_collective collective_threads];eapply coarsened_grouped_target_update;[exact Groups|exact Selected|reflexivity|exact Updated].
   + destruct(coarsened_cell_pre_controller_step bound limits cfg factor original physical source(parents index)(setups index)_ cursor current remaining
     Status Path(collective_memory new))as[next[Step[Access Updated]]].
     destruct(coarsened_whole_silent_advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked NewSettings Groups Selected Step Access Updated)as[Advance Cells].
     eapply coarsened_silent_advance_simulation;[exact Reach|exact Domains|exact Advance|exact Cells|exact Memory].
 - destruct remaining as[|remaining].
   + assert(Original:nth_error(collective_threads old)(coarsened_source_index factor index cursor)=Some(nonwaiting_thread
     (coarsened_virtual_context factor original physical(Z.of_nat cursor))0(fragment_control(coarsened_source_pre_frame source)first))).
     { eapply coarsened_active_member_selected;[exact Status|exact Range]. }
     destruct(workgroup_member_cursor_ready_cases _ _ _ _ _ _ _ _ _ _ _ Cursor
     ltac:(intro Finished;apply fragment_control_finished_iff in Finished;contradiction))as[Body|Boundary].
     * destruct Body as[local[mapped[First[Current[Related[Frame Internal]]]]]].
       rewrite First in Original;rewrite Current in Selected.
       assert(Active:coarsened_member_status(Z.to_nat factor)cursor(coarsened_waiting_member factor original physical source(setups index))
       (fun member t=>if Nat.eqb member cursor then t=nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))0
       (fragment_control(coarsened_source_pre_frame source)local)else t=coarsened_prepared_member factor original physical source(setups index)member)
       (coarsened_cell_members factor(collective_threads old)index)).
       { rewrite<-First;exact Status. }
       destruct(coarsened_cell_pre_body bound limits cfg factor original physical source(parents index)(setups index)_ cursor local mapped local_setup following
       initial certificate old new(coarsened_source_index factor index cursor)index Checked eq_refl Context Range Active Following Related Frame Internal
       Reach OldSettings NewSettings Caps Memory Domains Original Selected)as[next[mapped_next[final[observation[Old[New[Updated[Safe Ready]]]]]]]].
       eapply coarsened_matched_advance_simulation;[exact Range|exact Old|exact New|exact Ready| |reflexivity|exact Safe].
       cbn[nonwaiting_update with_collective collective_threads].
       eapply coarsened_whole_paired_member_update;[exact Checked|exact Groups|exact Original|exact Selected|exact Range|reflexivity|reflexivity|exact Updated].
     * destruct(coarsened_pre_member_completion_advance bound limits cfg factor original physical source(parents index)(setups index)_ cursor first current
       local_setup following initial certificate old(coarsened_source_index factor index cursor)Range Status Following Cursor Boundary Execution Reach Original)
       as[env[next[Old[Ready[Step[Access Updated]]]]]].
       assert(New:traced_action(AdvanceThread index)new=Returned(nonwaiting_update new index physical 0 next(collective_memory new),[])).
       { apply traced_advance_construct with(thread:=nonwaiting_thread physical 0 current)(observation:=None);[exact Selected| |].
         - rewrite NewSettings;eapply OrdinaryCollectiveReplay.successful_nonwaiting_collective_step;[exact Context|rewrite Memory;exact Step].
         - unfold collective_access;rewrite NewSettings,Memory;exact Access. }
       eapply coarsened_matched_advance_simulation with(observation:=None);[exact Range|exact Old|exact New|exact Ready| |exact Memory|exact Domains].
       cbn[nonwaiting_update with_collective collective_threads].
       eapply coarsened_whole_paired_member_update;[exact Checked|exact Groups|exact Original|exact Selected|exact Range|reflexivity|reflexivity|exact Updated].
   + destruct(coarsened_pre_active_delay bound limits cfg factor original physical source(parents index)(setups index)_ cursor first current remaining
     local_setup following Range Status Following Cursor MemberLive(collective_memory new))as[next[Step[Access Updated]]].
     destruct(coarsened_whole_silent_advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked NewSettings Groups Selected Step Access Updated)as[Advance Cells].
     eapply coarsened_silent_advance_simulation;[exact Reach|exact Domains|exact Advance|exact Cells|exact Memory].
 - discriminate.
 - destruct remaining as[|remaining].
   + inversion Path;subst.
     destruct(lt_dec cursor(Z.to_nat factor))as[Range|End].
     * destruct(coarsened_cell_post_selection_advance bound limits cfg factor original physical source(parents index)(roots index)(setups index)
       parameters _ cursor Plan eq_refl Execution Setup Status Range(collective_memory new))as[next[Step[Access Updated]]].
       destruct(coarsened_whole_silent_advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked NewSettings Groups Selected Step Access Updated)as[Advance Cells].
       eapply coarsened_silent_advance_simulation;[exact Reach|exact Domains|exact Advance|exact Cells|exact Memory].
     * assert(EndCursor:cursor=Z.to_nat factor)by(destruct Status as[_[Bound _]];lia);subst cursor.
       destruct(coarsened_cell_physical_return bound limits cfg factor original physical source(parents index)(setups index)_ new index
       Status NewSettings Context Selected)as[Advance Updated].
       eapply coarsened_silent_advance_simulation;[exact Reach|exact Domains|exact Advance| |exact Memory].
       cbn[nonwaiting_update with_collective collective_threads];eapply coarsened_grouped_target_update;[exact Groups|exact Selected|reflexivity|exact Updated].
   + destruct(coarsened_cell_post_controller_step bound limits cfg factor original physical source(parents index)(setups index)_ cursor current remaining
     Status Path(collective_memory new))as[next[Step[Access Updated]]].
     destruct(coarsened_whole_silent_advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked NewSettings Groups Selected Step Access Updated)as[Advance Cells].
     eapply coarsened_silent_advance_simulation;[exact Reach|exact Domains|exact Advance|exact Cells|exact Memory].
 - destruct remaining as[|remaining].
   + assert(Original:nth_error(collective_threads old)(coarsened_source_index factor index cursor)=Some(nonwaiting_thread
     (coarsened_virtual_context factor original physical(Z.of_nat cursor))1(fragment_control coarsened_source_post_frame first))).
     { eapply coarsened_active_member_selected;[exact Status|exact Range]. }
     destruct(workgroup_member_cursor_ready_cases _ _ _ _ _ _ _ _ _ _ _ Cursor
     ltac:(intro Finished;apply fragment_control_finished_iff in Finished;contradiction))as[Body|Boundary].
     * destruct Body as[local[mapped[First[Current[Related[Frame Internal]]]]]].
       rewrite First in Original;rewrite Current in Selected.
       assert(Active:coarsened_member_status(Z.to_nat factor)cursor(fun member t=>t=coarsened_finished_member factor original physical member)
       (fun member t=>if Nat.eqb member cursor then t=nonwaiting_thread(coarsened_virtual_context factor original physical(Z.of_nat cursor))1
       (fragment_control coarsened_source_post_frame local)else coarsened_resumed_member factor original physical source(setups index)member t)
       (coarsened_cell_members factor(collective_threads old)index)).
       { rewrite<-First;exact Status. }
       destruct(coarsened_cell_post_body bound limits cfg factor original physical source(parents index)(setups index)_ cursor local mapped local_setup following source_after
       initial certificate old new(coarsened_source_index factor index cursor)index Checked eq_refl Context Range Active Following Related Frame Internal
       Reach OldSettings NewSettings Caps Memory Domains Original Selected)as[next[mapped_next[final[observation[Old[New[Updated[Safe Ready]]]]]]]].
       eapply coarsened_matched_advance_simulation;[exact Range|exact Old|exact New|exact Ready| |reflexivity|exact Safe].
       cbn[nonwaiting_update with_collective collective_threads].
       eapply coarsened_whole_paired_member_update;[exact Checked|exact Groups|exact Original|exact Selected|exact Range|reflexivity|reflexivity|exact Updated].
     * destruct(coarsened_post_member_completion_advance bound limits cfg factor original physical source(parents index)(setups index)_ cursor first current
       local_setup following source_after initial certificate old(coarsened_source_index factor index cursor)Range Status Following Cursor Boundary Execution Reach Original)
       as[next[Old[Ready[Step[Access Updated]]]]].
       assert(New:traced_action(AdvanceThread index)new=Returned(nonwaiting_update new index physical 1 next(collective_memory new),[])).
       { apply traced_advance_construct with(thread:=nonwaiting_thread physical 1 current)(observation:=None);[exact Selected| |].
         - rewrite NewSettings;eapply OrdinaryCollectiveReplay.successful_nonwaiting_collective_step;[exact Context|rewrite Memory;exact Step].
         - unfold collective_access;rewrite NewSettings,Memory;exact Access. }
       eapply coarsened_matched_advance_simulation with(observation:=None);[exact Range|exact Old|exact New|exact Ready| |exact Memory|exact Domains].
       cbn[nonwaiting_update with_collective collective_threads].
       eapply coarsened_whole_paired_member_update;[exact Checked|exact Groups|exact Original|exact Selected|exact Range|reflexivity|reflexivity|exact Updated].
   + destruct(coarsened_post_active_delay bound limits cfg factor original physical source(parents index)(setups index)_ cursor first current remaining
     local_setup following source_after Range Status Following Cursor MemberLive(collective_memory new))as[next[Step[Access Updated]]].
     destruct(coarsened_whole_silent_advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked NewSettings Groups Selected Step Access Updated)as[Advance Cells].
     eapply coarsened_silent_advance_simulation;[exact Reach|exact Domains|exact Advance|exact Cells|exact Memory].
 - exfalso;apply Live;reflexivity.
Qed.
