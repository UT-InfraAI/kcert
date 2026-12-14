(** Source admission supplies an enabled candidate member advance inside its
    actual generated caller frames. Both pools retain the same final memory. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace AccessEvents
 Progress CollectiveRank OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport scheduling.WorkgroupScopedThread scheduling.ThreadFragmentContext scheduling.WorkgroupFragmentSimulation collective.OrdinaryCollectiveReplay collective.CollectivePostReplay admission.MappedCollectiveAdmission.
Import ListNotations.

Theorem admitted_workgroup_fragment_advance : forall bound observations limits cfg old_shape new_shape capabilities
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
 workgroup_scoped_controls bound observations first second ->fragment_internalb first=true ->
 nth_error(collective_threads source)source_index=Some(nonwaiting_thread first_context generation(fragment_control first_frame first)) ->
 nth_error(collective_threads target)target_index=Some(nonwaiting_thread second_context generation(fragment_control second_frame second)) ->
 exists next mapped final observation,
 traced_action(AdvanceThread source_index)source=Returned
 (nonwaiting_update source source_index first_context generation(fragment_control first_frame next)final,observation_events observation) /\
 traced_action(AdvanceThread target_index)target=Returned
 (nonwaiting_update target target_index second_context generation(fragment_control second_frame mapped)final,
 observation_events(option_map(event_with_owner(physical_access_context second_context))observation)) /\
 workgroup_scoped_controls bound observations next mapped /\memory_nonprivate_domains final /\
 reachable_collective initial(nonwaiting_update source source_index first_context generation(fragment_control first_frame next)final).
Proof.
 intros bound observations limits cfg old_shape new_shape capabilities first_context second_context first_frame second_frame
 first second initial certificate source target generation source_index target_index
 Reach OldSettings NewSettings OldCapabilities NewCapabilities OldContext NewContext Block Memory Domains Related Internal OldSelected NewSelected.
 assert(Unfinished:fragment_control first_frame first<>ThreadFinished).
 { destruct Related;[discriminate|destruct rest;discriminate]. }
 destruct(source_local_safety initial certificate source Reach source_index
 (nonwaiting_thread first_context generation(fragment_control first_frame first))OldSelected eq_refl Unfinished)
 as[active[final Collective]].
 rewrite OldSettings,OldCapabilities in Collective.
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
   - rewrite OldSettings,OldCapabilities;eapply successful_nonwaiting_collective_step;[exact OldContext|exact OldStep].
   - unfold collective_access;rewrite OldSettings;exact OldAccess. }
 exists next,mapped,written,observation;split;[exact OldAdvance|];split.
 - apply traced_advance_construct with(thread:=nonwaiting_thread second_context generation(fragment_control second_frame second));[exact NewSelected| |].
   + rewrite NewSettings,NewCapabilities,Memory;eapply successful_nonwaiting_collective_step;[exact NewContext|exact NewStep].
   + unfold collective_access;rewrite NewSettings,Memory;exact NewAccess.
 - split;[exact Coupled|];split;[exact Safe|];eapply ReachAction;[exact Reach|exact OldAdvance].
Qed.
