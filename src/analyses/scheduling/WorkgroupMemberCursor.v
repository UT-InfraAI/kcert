(** A resumable member cursor includes actual generated startup steps, the
    active source body, and its retained root environment. Controller steps
    permit arbitrary peer writes. Active steps use original source admission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace AccessEvents
 Progress OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import scheduling.ThreadFragmentContext collective.FragmentInternalProgress scheduling.SilentThreadPath execution.RootEnvironmentFrame scheduling.WorkgroupScopedThread scheduling.WorkgroupFragmentSimulation scheduling.WorkgroupAdmittedFragment scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport coarsen.CoarsenedMemberBoundary coalesce.CoalescedControlTransport collective.CollectivePostReplay collective.OrdinaryCollectiveReplay admission.MappedCollectiveAdmission.
Import ListNotations.

Inductive workgroup_member_cursor bound observations retain setup iw cfg context source_frame target_frame:
 nat->thread_control->thread_control->Prop:=
 |WorkgroupMemberCursor:forall first second current remaining,
 workgroup_scoped_controls bound observations first second ->
 root_environment_control retain setup first ->
 silent_thread_path iw cfg context current remaining(fragment_control target_frame second) ->
 workgroup_member_cursor bound observations retain setup iw cfg context source_frame target_frame remaining
 (fragment_control source_frame first)current.

Theorem workgroup_member_cursor_ready:forall bound observations retain setup iw cfg context source_frame target_frame source target,
 workgroup_member_cursor bound observations retain setup iw cfg context source_frame target_frame 0 source target ->
 exists first second,source=fragment_control source_frame first /\target=fragment_control target_frame second /\
 workgroup_scoped_controls bound observations first second /\root_environment_control retain setup first.
Proof.
 intros bound observations retain setup iw cfg context source_frame target_frame source target Cursor.
 inversion Cursor as[first second current remaining Related Frame Path];subst.
 inversion Path;subst;exists first,second;auto.
Qed.

Theorem workgroup_member_cursor_delay:forall bound observations retain setup iw cfg context source_frame target_frame remaining source target,
 workgroup_member_cursor bound observations retain setup iw cfg context source_frame target_frame(S remaining)source target ->
 forall memory,exists next,
 step_thread iw cfg context target memory=Returned(next,memory) /\thread_access iw cfg context target memory=Returned None /\
 workgroup_member_cursor bound observations retain setup iw cfg context source_frame target_frame remaining source next.
Proof.
 intros bound observations retain setup iw cfg context source_frame target_frame remaining source target Cursor memory.
 inversion Cursor as[first second current count Related Frame Path];subst.
 destruct(silent_path_enabled _ _ _ _ _ _ Path memory)as[next[Step[Access Tail]]].
 exists next;split;[exact Step|];split;[exact Access|econstructor;eassumption].
Qed.

Theorem workgroup_member_cursor_delay_run:forall elapsed bound observations retain setup iw cfg context source_frame target_frame
 remaining source target,
 workgroup_member_cursor bound observations retain setup iw cfg context source_frame target_frame(elapsed+remaining)source target ->
 forall memory,exists next,
 run_thread_steps elapsed iw cfg context target memory=Returned(next,memory) /\
 workgroup_member_cursor bound observations retain setup iw cfg context source_frame target_frame remaining source next.
Proof.
 induction elapsed as[|elapsed IH];intros bound observations retain setup iw cfg context source_frame target_frame remaining source target Cursor memory.
 - exists target;split;[reflexivity|exact Cursor].
 - destruct(workgroup_member_cursor_delay _ _ _ _ _ _ _ _ _ _ _ _ Cursor memory)as[middle[Step[Access Tail]]].
   destruct(IH _ _ _ _ _ _ _ _ _ _ _ _ Tail memory)as[next[Run Ready]].
   exists next;split;[cbn[run_thread_steps];rewrite Step;cbn[bind_execution];exact Run|exact Ready].
Qed.

Theorem workgroup_member_cursor_delay_collective:forall bound observations retain setup settings context source_frame target_frame
 remaining source target state index generation,
 workgroup_member_cursor bound observations retain setup(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)source_frame target_frame(S remaining)source target ->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
 collective_settings state=settings ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation target) ->
 exists next,traced_action(AdvanceThread index)state=Returned
 (nonwaiting_update state index context generation next(collective_memory state),[]) /\
 workgroup_member_cursor bound observations retain setup(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)source_frame target_frame remaining source next.
Proof.
 intros bound observations retain setup settings context source_frame target_frame remaining source target state index generation
 Cursor Context Settings Selected.
 destruct(workgroup_member_cursor_delay _ _ _ _ _ _ _ _ _ _ _ _ Cursor(collective_memory state))as[next[Step[Access Tail]]].
 exists next;split;[|exact Tail].
 change(traced_action(AdvanceThread index)state=Returned
 (nonwaiting_update state index context generation next(collective_memory state),observation_events None)).
 apply traced_advance_construct with(thread:=nonwaiting_thread context generation target);[exact Selected| |].
 - rewrite Settings;eapply successful_nonwaiting_collective_step;[exact Context|exact Step].
 - unfold collective_access;rewrite Settings;exact Access.
Qed.

Theorem workgroup_member_cursor_body_collective:forall bound observations retain setup limits cfg old_shape new_shape capabilities
 first_context second_context first_frame second_frame first second initial(certificate:operational_source_certificate initial)
 source target generation source_index target_index,
 reachable_collective initial source ->
 collective_settings source={|settings_limits:=limits;settings_shape:=old_shape;settings_memory:=cfg|} ->
 collective_settings target={|settings_limits:=limits;settings_shape:=new_shape;settings_memory:=cfg|} ->
 collective_capabilities source=capabilities ->collective_capabilities target=capabilities ->
 check_bound_launch_context limits old_shape first_context=Returned tt ->
 check_bound_launch_context limits new_shape second_context=Returned tt ->
 context_block(physical_access_context first_context)=context_block(physical_access_context second_context) ->
 collective_memory target=collective_memory source ->memory_nonprivate_domains(collective_memory source) ->
 workgroup_scoped_controls bound observations first second ->root_environment_control retain setup first ->
 fragment_internalb first=true ->
 nth_error(collective_threads source)source_index=Some(nonwaiting_thread first_context generation(fragment_control first_frame first)) ->
 nth_error(collective_threads target)target_index=Some(nonwaiting_thread second_context generation(fragment_control second_frame second)) ->
 exists next mapped final observation,
 traced_action(AdvanceThread source_index)source=Returned
 (nonwaiting_update source source_index first_context generation(fragment_control first_frame next)final,observation_events observation) /\
 traced_action(AdvanceThread target_index)target=Returned
 (nonwaiting_update target target_index second_context generation(fragment_control second_frame mapped)final,
 observation_events(option_map(event_with_owner(physical_access_context second_context))observation)) /\
 workgroup_member_cursor bound observations retain setup(launch_index_width limits)cfg(PhysicalContext limits second_context)
 first_frame second_frame 0(fragment_control first_frame next)(fragment_control second_frame mapped) /\
 memory_nonprivate_domains final /\
 reachable_collective initial(nonwaiting_update source source_index first_context generation(fragment_control first_frame next)final) /\next<>ThreadFinished.
Proof.
 intros bound observations retain setup limits cfg old_shape new_shape capabilities first_context second_context first_frame second_frame
 first second initial certificate source target generation source_index target_index Reach OldSettings NewSettings OldCaps NewCaps
 OldContext NewContext Block Memory Domains Related Frame Internal OldSelected NewSelected.
 assert(Unfinished:fragment_control first_frame first<>ThreadFinished).
 { destruct Related;[discriminate|destruct rest;discriminate]. }
 destruct(source_local_safety initial certificate source Reach source_index
 (nonwaiting_thread first_context generation(fragment_control first_frame first))OldSelected eq_refl Unfinished)
 as[active[final Collective]].
 rewrite OldSettings,OldCaps in Collective.
 rewrite(ordinary_nonwaiting_collective_step {|settings_limits:=limits;settings_shape:=old_shape;settings_memory:=cfg|}
 capabilities first_context generation(fragment_control first_frame first)(collective_memory source)OldContext
 (workgroup_fragment_ordinary _ _ _ _ first_frame Related Internal))in Collective.
 cbn[settings_limits settings_memory]in Collective.
 destruct(step_thread(launch_index_width limits)cfg(PhysicalContext limits first_context)
 (fragment_control first_frame first)(collective_memory source))as[[after written]|reason| |reason|reason]eqn:OldStep;
 cbn[bind_execution]in Collective;try discriminate.
 destruct(workgroup_fragment_step bound observations(launch_index_width limits)cfg
 (PhysicalContext limits first_context)(PhysicalContext limits second_context)first_frame second_frame first second
 (collective_memory source)after written(bound_context_execution _ _ _ OldContext)(bound_context_execution _ _ _ NewContext)
 Block Domains Related Internal OldStep)as[next[mapped[After[Local[NewStep[Coupled Safe]]]]]];subst after.
 destruct(step_thread_access_exists _ _ _ _ _ _ _ OldStep)as[observation OldAccess].
 pose proof(workgroup_fragment_access bound observations(launch_index_width limits)cfg
 (PhysicalContext limits first_context)(PhysicalContext limits second_context)first_frame second_frame first second
 (collective_memory source)observation Domains Block Related Internal OldAccess)as NewAccess.
 assert(OldAdvance:traced_action(AdvanceThread source_index)source=Returned
 (nonwaiting_update source source_index first_context generation(fragment_control first_frame next)written,observation_events observation)).
 { apply traced_advance_construct with(thread:=nonwaiting_thread first_context generation(fragment_control first_frame first));[exact OldSelected| |].
   - rewrite OldSettings,OldCaps;eapply successful_nonwaiting_collective_step;[exact OldContext|exact OldStep].
   - unfold collective_access;rewrite OldSettings;exact OldAccess. }
 exists next,mapped,written,observation;split;[exact OldAdvance|];split.
 - apply traced_advance_construct with(thread:=nonwaiting_thread second_context generation(fragment_control second_frame second));[exact NewSelected| |].
   + rewrite NewSettings,NewCaps,Memory;eapply successful_nonwaiting_collective_step;[exact NewContext|exact NewStep].
   + unfold collective_access;rewrite NewSettings,Memory;exact NewAccess.
 - split.
   + econstructor;[exact Coupled|eapply root_environment_step;[exact Frame|exact Local]|constructor].
   + split;[exact Safe|];split;[eapply ReachAction;[exact Reach|exact OldAdvance]|].
     eapply fragment_internal_step_unfinished;[exact Internal|exact Local].
Qed.
