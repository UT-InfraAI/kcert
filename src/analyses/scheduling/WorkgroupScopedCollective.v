(** Lift exact scoped member steps into the actual collective trace. The other
    participants and publication records remain unchanged by each advance. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence
 Interleaving Barrier Trace AccessEvents Ordering OperationalCommutation.
From Kcert.Analyses Require Import scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport scheduling.WorkgroupScopedThread collective.CollectivePostReplay collective.OrdinaryCollectiveReplay admission.MappedCollectiveAdmission.
Import ListNotations.

Theorem workgroup_scoped_advance : forall bound observations settings capabilities first_context second_context
 first second memory active final generation state index,
 check_execution_context(launch_index_width(settings_limits settings))first_context=Returned tt ->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)second_context=Returned tt ->
 context_block(execution_access_context first_context)=context_block(physical_access_context second_context) ->
 memory_nonprivate_domains memory ->workgroup_scoped_controls bound observations first second ->
 step_thread(launch_index_width(settings_limits settings))(settings_memory settings)first_context first memory=Returned(active,final) ->
 collective_settings state=settings ->collective_capabilities state=capabilities ->collective_memory state=memory ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread second_context generation second) ->
 exists after observation,
 thread_access(launch_index_width(settings_limits settings))(settings_memory settings)first_context first memory=Returned observation /\
 workgroup_scoped_controls bound observations active after /\memory_nonprivate_domains final /\
 traced_action(AdvanceThread index)state=Returned
 (with_collective state(replace_collective index(nonwaiting_thread second_context generation after)(collective_threads state))
 final(collective_publications state),
 observation_events(option_map(event_with_owner(physical_access_context second_context))observation)).
Proof.
 intros bound observations settings capabilities first_context second_context first second memory active final generation state index
 First Second Block Domains Related Step Settings Capabilities Memory Selected.
 pose proof(bound_context_execution _ _ _ Second)as SecondExecution.
 destruct(workgroup_scoped_step _ _ _ _ _ _ _ _ _ _ _ First SecondExecution Block Domains Related Step)
 as[after[After[Coupled Safe]]].
 destruct(step_thread_access_exists _ _ _ _ _ _ _ Step)as[observation Access].
 pose proof(workgroup_scoped_access bound observations _ _ first_context
 (PhysicalContext(settings_limits settings)second_context) first second memory observation Domains Block Related Access)as NewAccess.
 exists after,observation;split;[exact Access|];split;[exact Coupled|];split;[exact Safe|].
 apply traced_advance_construct with(thread:=nonwaiting_thread second_context generation second);[exact Selected| |].
 - rewrite Settings,Capabilities,Memory;apply successful_nonwaiting_collective_step;assumption.
 - unfold collective_access;rewrite Settings,Memory;exact NewAccess.
Qed.

Theorem workgroup_scoped_frontier_conflict : forall bound observations iw cfg first_context second_context third_context fourth_context
 first second third fourth memory first_event second_event,
 memory_nonprivate_domains memory ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 context_block(execution_access_context third_context)=context_block(execution_access_context fourth_context) ->
 workgroup_scoped_controls bound observations first second ->workgroup_scoped_controls bound observations third fourth ->
 thread_access iw cfg first_context first memory=Returned(Some first_event) ->
 thread_access iw cfg third_context third memory=Returned(Some second_event) ->
 thread_access iw cfg second_context second memory=Returned(Some(event_with_owner(execution_access_context second_context)first_event)) /\
 thread_access iw cfg fourth_context fourth memory=Returned(Some(event_with_owner(execution_access_context fourth_context)second_event)) /\
 (byte_conflict(event_with_owner(execution_access_context second_context)first_event)
 (event_with_owner(execution_access_context fourth_context)second_event)<->byte_conflict first_event second_event).
Proof.
 intros bound observations iw cfg first_context second_context third_context fourth_context first second third fourth memory first_event second_event
 Domains FirstBlock SecondBlock First Second FirstAccess SecondAccess.
 split;[exact(workgroup_scoped_access _ _ _ _ _ _ _ _ _ _ Domains FirstBlock First FirstAccess)|].
 split;[exact(workgroup_scoped_access _ _ _ _ _ _ _ _ _ _ Domains SecondBlock Second SecondAccess)|].
 apply reowned_byte_conflict.
Qed.
