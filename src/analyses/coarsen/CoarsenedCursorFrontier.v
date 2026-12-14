(** The concrete frontier projection of a coarsened cell. A generated thread
    either runs a selected source member, takes a silent controller edge,
    reaches the physical barrier, waits, or finishes. This projection derives
    event reflection. The complete phase invariant must also retain the
    completed and pending members and prove barrier release and trace framing. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace AccessEvents
 Progress OperationalConfluence OperationalCommutation OperationalFork.
From Kcert.Analyses Require Import scheduling.ThreadFragmentContext coalesce.CoalescedControlTransport scheduling.WorkgroupScopedThread scheduling.WorkgroupMemberCursor scheduling.WorkgroupFragmentSimulation scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport coarsen.CoarsenedLaunch coalesce.CoalescedPoolCorrespondence coarsen.CoarsenedPoolCorrespondence coarsen.CoarsenedGroupedPool coarsen.CoarsenedPoolFrontier coarsen.CoarsenedMemberBoundary scheduling.SilentThreadPath collective.CollectivePoolExecution collective.CollectivePostReplay coalesce.CoalescedPoolStepFacts admission.MappedCollectiveAdmission.
Import ListNotations.
Open Scope Z_scope.

Lemma coarsened_member_boundary_access:forall bound observations first second iw cfg context expected types following parent setup rest memory,
 workgroup_scoped_controls bound observations first second ->fragment_internalb first=false ->
 thread_access iw cfg context(fragment_control(coarsened_member_body_frame expected types following parent setup rest)second)memory=Returned None.
Proof.
 intros bound observations first second iw cfg context expected types following parent setup rest memory Related Boundary.
 destruct Related;[reflexivity|].
 destruct H as[<- Facts];destruct rest0;destruct first;cbn[fragment_internalb]in Boundary;try discriminate.
 inversion H1;subst;reflexivity.
Qed.

Inductive coarsened_cell_frontier_cursor bound observations limits cfg factor original member
 (members:list(option barrier_thread)):barrier_thread->Prop:=
 |CoarsenedCursorMember:forall physical generation source_control target_control remaining source_frame
 expected types following parent setup rest retain source_setup,
 (member<Z.to_nat factor)%nat ->
 nth_error members member=Some(Some(nonwaiting_thread
 (coarsened_virtual_context factor original physical(Z.of_nat member))generation source_control)) ->
 workgroup_member_cursor bound observations retain source_setup(launch_index_width limits)cfg(PhysicalContext limits physical)
 source_frame(coarsened_member_body_frame expected types following parent setup rest)remaining source_control target_control ->
 coarsened_cell_frontier_cursor bound observations limits cfg factor original member members
 (nonwaiting_thread physical generation target_control)
 |CoarsenedCursorSilent:forall physical generation current remaining final,
 silent_thread_path(launch_index_width limits)cfg(PhysicalContext limits physical)current(S remaining)final ->
 coarsened_cell_frontier_cursor bound observations limits cfg factor original member members(nonwaiting_thread physical generation current)
 |CoarsenedCursorBarrier:forall physical generation expected types operation following env rest,
 coarsened_cell_frontier_cursor bound observations limits cfg factor original member members
 (nonwaiting_thread physical generation(ThreadRunning expected types(RegionDo(BarrierInstruction operation[])following)env rest))
 |CoarsenedCursorWaiting:forall thread wait,collective_wait thread=Some wait ->
 coarsened_cell_frontier_cursor bound observations limits cfg factor original member members thread
 |CoarsenedCursorFinished:forall physical generation,
 coarsened_cell_frontier_cursor bound observations limits cfg factor original member members(nonwaiting_thread physical generation ThreadFinished).

Lemma traced_advance_silent_access:forall state index thread after events,
 nth_error(collective_threads state)index=Some thread ->
 collective_access(collective_settings state)thread(collective_memory state)=Returned None ->
 traced_action(AdvanceThread index)state=Returned(after,events) ->events=[].
Proof.
 intros state index thread after events Selected Access Advance.
 destruct(traced_advance_origin _ _ _ _ Advance)as[before[next[written[observation[Found[Step[Observed[State Events]]]]]]]].
 rewrite Selected in Found;injection Found as <-;rewrite Access in Observed;injection Observed as <-;exact Events.
Qed.

Theorem coarsened_cursor_cell_reflection:forall bound observations limits cfg factor original member
 initial(certificate:operational_source_certificate initial)source target index thread,
 checked_coarsened_launch limits factor original ->reachable_collective initial source ->
 collective_settings source={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|} ->
 collective_settings target={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 collective_capabilities target=collective_capabilities source ->collective_memory target=collective_memory source ->
 memory_nonprivate_domains(collective_memory source) ->
 check_bound_launch_context limits(coarsened_launch factor original)(thread_context(collective_thread thread))=Returned tt ->
 nth_error(collective_threads target)index=Some thread ->
 coarsened_cell_frontier_cursor bound observations limits cfg factor original member
 (coarsened_cell_members factor(collective_threads source)index)thread ->
 forall after events event,traced_action(AdvanceThread index)target=Returned(after,events) ->In(MemoryEvent event)events ->
 exists old old_events old_event owner,
 (member<Z.to_nat factor)%nat /\
 traced_action(AdvanceThread(coarsened_source_index factor index member))source=Returned(old,old_events) /\
 In(MemoryEvent old_event)old_events /\event=event_with_owner owner old_event.
Proof.
 intros bound observations limits cfg factor original member initial certificate source target index thread
 Checked Reach SourceSettings TargetSettings Caps Memory Domains Context Selected Cursor after events event Advance Inside.
 destruct Cursor as[physical generation source_control target_control remaining source_frame expected types following parent setup rest retain source_setup
 Range Member Cursor|physical generation current remaining final Path|physical generation expected types operation following env rest|
 thread wait Waiting|physical generation].
 - rewrite coarsened_cell_member_lookup in Member by exact Range;injection Member as Member.
   assert(RangeZ:0<=Z.of_nat member<factor).
   { destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor _]]].
     apply Nat2Z.inj_lt in Range;rewrite Z2Nat.id in Range by lia;lia. }
   destruct remaining as[|remaining].
   + destruct(workgroup_member_cursor_ready _ _ _ _ _ _ _ _ _ _ _ Cursor)
     as[first[second[SourceControl[TargetControl[Related Frame]]]]];subst source_control target_control.
     destruct(fragment_internalb first)eqn:Internal.
     * destruct(check_bound_launch_context_sound _ _ _ Context)as[Shape Valid].
       pose proof(coarsened_virtual_context_valid _ _ _ _ _ Checked Shape Valid RangeZ)as Virtual.
       pose proof(coalesced_valid_bound_context limits original(coarsened_virtual_context factor original physical(Z.of_nat member))eq_refl Virtual)as Bound.
       destruct(workgroup_member_cursor_body_collective bound observations retain source_setup limits cfg original
       (coarsened_launch factor original)(collective_capabilities source)
       (coarsened_virtual_context factor original physical(Z.of_nat member))physical source_frame
       (coarsened_member_body_frame expected types following parent setup rest)first second initial certificate source target generation
       (coarsened_source_index factor index member)index Reach SourceSettings TargetSettings eq_refl Caps Bound Context
       (coarsened_virtual_context_keeps_block_owner _ _ _ _ Shape) Memory Domains Related Frame Internal Member Selected)
       as[next[mapped[written[observation[Old[New Rest]]]]]].
       rewrite New in Advance;injection Advance as <- <-.
       destruct(coarsened_reowned_advance_reflects factor(fun _=>member)index source target _ _ observation
       (physical_access_context physical)event Range Old New Inside)as[old_events[old_event[OldAdvance[OldInside Equal]]]].
       exists(nonwaiting_update source(coarsened_source_index factor index member)
       (coarsened_virtual_context factor original physical(Z.of_nat member))generation(fragment_control source_frame next)written),
       old_events,old_event,(physical_access_context physical);repeat split;assumption.
     * assert(Silent:collective_access(collective_settings target)
       (nonwaiting_thread physical generation(fragment_control(coarsened_member_body_frame expected types following parent setup rest)second))
       (collective_memory target)=Returned None).
       { unfold collective_access;rewrite TargetSettings;eapply coarsened_member_boundary_access;[exact Related|exact Internal]. }
       rewrite(traced_advance_silent_access _ _ _ _ _ Selected Silent Advance)in Inside;contradiction.
   + destruct(workgroup_member_cursor_delay _ _ _ _ _ _ _ _ _ _ _ _ Cursor(collective_memory target))as[next[Step[Access Tail]]].
     assert(Silent:collective_access(collective_settings target)(nonwaiting_thread physical generation target_control)(collective_memory target)=Returned None).
     { unfold collective_access;rewrite TargetSettings;exact Access. }
     rewrite(traced_advance_silent_access _ _ _ _ _ Selected Silent Advance)in Inside;contradiction.
 - inversion Path as[|first middle count last Edge Tail];subst.
   assert(Silent:collective_access(collective_settings target)(nonwaiting_thread physical generation current)(collective_memory target)=Returned None).
   { unfold collective_access;rewrite TargetSettings;exact(proj2(Edge(collective_memory target))). }
   rewrite(traced_advance_silent_access _ _ _ _ _ Selected Silent Advance)in Inside;contradiction.
 - assert(Silent:collective_access(collective_settings target)(nonwaiting_thread physical generation
   (ThreadRunning expected types(RegionDo(BarrierInstruction operation[])following)env rest))(collective_memory target)=Returned None)by reflexivity.
   rewrite(traced_advance_silent_access _ _ _ _ _ Selected Silent Advance)in Inside;contradiction.
 - destruct(traced_advance_origin _ _ _ _ Advance)as[before[next[written[observation[Found[Step Rest]]]]]].
   rewrite Selected in Found;injection Found as <-.
   assert(Bound:check_bound_launch_context(settings_limits(collective_settings target))(settings_shape(collective_settings target))
   (thread_context(collective_thread thread))=Returned tt)by(rewrite TargetSettings;exact Context).
   rewrite(step_collective_waiting_blocked _ _ _ _ _ Bound Waiting)in Step;discriminate.
 - assert(Silent:collective_access(collective_settings target)(nonwaiting_thread physical generation ThreadFinished)(collective_memory target)=Returned None)by reflexivity.
   rewrite(traced_advance_silent_access _ _ _ _ _ Selected Silent Advance)in Inside;contradiction.
Qed.

Lemma coarsened_ordered_pool_contexts:forall limits factor original pool,
 checked_coarsened_launch limits factor original ->coalesced_pool_order(coarsened_launch factor original)pool ->
 Forall(fun thread=>check_bound_launch_context limits(coarsened_launch factor original)(thread_context(collective_thread thread))=Returned tt)pool.
Proof.
 intros limits factor original pool Checked Order;apply Forall_nth_error;intros index thread Selected.
 rewrite(coalesced_pool_order_context _ _ _ _ Order Selected).
 apply coalesced_valid_bound_context;[reflexivity|].
 destruct(coarsened_launch_facts _ _ _ Checked)as[Limits[Old[Factor[Count[Y[Z New]]]]]].
 apply launch_participant_context_valid;[exact Limits|exact New|].
 assert(Bound:(index<length pool)%nat)by(apply nth_error_Some;rewrite Selected;discriminate).
 rewrite(coalesced_pool_order_length _ _ Order)in Bound;lia.
Qed.

Theorem coarsened_cursor_pool_reflection:forall bound observations limits cfg factor original member
 initial(certificate:operational_source_certificate initial)source target,
 checked_coarsened_launch limits factor original ->reachable_collective initial source ->
 collective_settings source={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|} ->
 collective_settings target={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 collective_capabilities target=collective_capabilities source ->collective_memory target=collective_memory source ->
 memory_nonprivate_domains(collective_memory source) ->
 coarsened_grouped_pools factor original
 (fun index=>coarsened_cell_frontier_cursor bound observations limits cfg factor original(member index))
 (collective_threads source)(collective_threads target) ->
 coarsened_frontier_reflects factor member source target.
Proof.
 intros bound observations limits cfg factor original member initial certificate source target Checked Reach SourceSettings TargetSettings Caps Memory Domains Groups.
 intros index after events event Advance Inside.
 destruct(traced_advance_origin _ _ _ _ Advance)as[thread[next[written[observation[Selected Rest]]]]].
 eapply(coarsened_cursor_cell_reflection bound observations limits cfg factor original(member index)initial certificate source target index thread);
 try eassumption.
 - pose proof(coarsened_ordered_pool_contexts limits factor original(collective_threads target)Checked(cgp_target_order _ _ _ _ _ Groups))as Contexts.
   rewrite Forall_forall in Contexts;apply Contexts;eapply nth_error_In;exact Selected.
 - exact(cgp_cells _ _ _ _ _ Groups _ _ Selected).
Qed.

Theorem coarsened_cursor_pool_nonconflicting:forall bound observations limits cfg factor original member
 initial(certificate:operational_source_certificate initial)source target,
 checked_coarsened_launch limits factor original ->reachable_collective initial source ->
 collective_settings source={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|} ->
 collective_settings target={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 collective_capabilities target=collective_capabilities source ->collective_memory target=collective_memory source ->
 memory_nonprivate_domains(collective_memory source) ->
 coarsened_grouped_pools factor original
 (fun index=>coarsened_cell_frontier_cursor bound observations limits cfg factor original(member index))
 (collective_threads source)(collective_threads target) ->
 frontier_nonconflicting target.
Proof.
 intros bound observations limits cfg factor original member initial certificate source target Checked Reach SourceSettings TargetSettings Caps Memory Domains Groups.
 eapply(coarsened_pool_frontier_nonconflicting factor member source target);[|exact(source_independent_frontier initial certificate source Reach)|].
 - destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor _]]];lia.
 - eapply coarsened_cursor_pool_reflection;eassumption.
Qed.
