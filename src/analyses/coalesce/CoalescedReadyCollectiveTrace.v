(** Ready thread pairs simulate actual ordinary advances and barrier arrivals. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier FixedViews FiniteMemory Trace OperationalCommutation.
From Kcert.Analyses Require Import base.BoundedEnvironment coalesce.CoalescedEnvironmentRelation coalesce.CoalescedLaunch coalesce.CoalescedAnnotatedControl coalesce.CoalescedThreadCoupling coalesce.CoalescedCollectiveOrdinary coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress coalesce.CoalescedBarrierControl memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedReadyProgress coalesce.CoalescedReadyShape coalesce.CoalescedReadyCollective.
From Kcert.Analyses Require Import coalesce.CoalescedObservationMapping coalesce.CoalescedReadyTrace coalesce.CoalescedOrdinaryCollectiveTrace.
Import ListNotations.
Section Simulation.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Variable cfg:byte_memory_config.
Variable capabilities:barrier_capabilities.
Let old_context:=coalesced_virtual_context groups original physical.
Let old_settings:interleaving_settings:={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|}.
Let new_settings:interleaving_settings:={|settings_limits:=limits;settings_shape:=coalesced_launch groups original;settings_memory:=cfg|}.
Let ready:=coalesced_ready_controls groups original physical setup roots source_entry parent_entry.
Let coupled:=coalesced_coupled_threads limits groups original physical setup roots source_entry parent_entry.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Shape:context_launch physical=coalesced_launch groups original.
Hypothesis Old:check_bound_launch_context limits original old_context=Returned tt.
Hypothesis New:check_bound_launch_context limits(coalesced_launch groups original)physical=Returned tt.
Hypothesis OldExecution:check_execution_context(launch_index_width limits)(PhysicalContext limits old_context)=Returned tt.
Hypothesis NewExecution:check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt.
Hypothesis Roots:identities_below setup roots.
Theorem coalesced_ready_collective_trace:forall callers keys first second old_memory new_memory source_after source_memory old_observation,
 thread_context(collective_thread first)=old_context->thread_context(collective_thread second)=physical->
 ready(thread_state(collective_thread first))(thread_state(collective_thread second))->
 collective_generation first=collective_generation second->collective_wait first=None->collective_wait second=None->
 root_control_views roots(caller_view_origin callers)(thread_state(collective_thread first))->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 coalesced_scratch_accesses(launch_index_width limits)cfg(PhysicalContext limits old_context)(PhysicalContext limits physical)
 groups physical roots source_entry parent_entry keys old_memory new_memory->
 step_collective_thread old_settings capabilities first old_memory=Returned(source_after,source_memory)->
 collective_access old_settings first old_memory=Returned old_observation->
 exists target_after target_memory observation,step_collective_thread new_settings capabilities second new_memory=Returned(target_after,target_memory) /\
 collective_access new_settings second new_memory=Returned observation /\
 ((target_memory=new_memory /\coupled first target_after /\observation=None) \/
 (coalesced_memory_related groups(map entry_identity callers)keys source_memory target_memory /\coupled source_after target_after /\
 coalesced_observations_mapped groups(map entry_identity callers)keys old_observation observation)).
Proof.
 intros callers keys first second old_memory new_memory source_after source_memory old_observation
 FirstContext SecondContext Ready Generation FirstWait SecondWait Views Layout Memory Scratch Source SourceObservation.
 destruct(coalesced_control_head_cases(thread_state(collective_thread first)))as[Ordinary|Head].
 - eapply coalesced_ready_ordinary_collective_trace;eassumption.
 - destruct Head as(expected & types & operation & operands & following & env & rest & Head).
   destruct first as[[first_context first_control]first_generation first_wait],second as[[second_context second_control]second_generation second_wait].
   cbn[collective_thread thread_context thread_state collective_generation collective_wait]in *;
   subst first_context second_context second_generation first_wait second_wait first_control.
   inversion Ready as[|fresh expected0 types0 source_region changed first_env actual first_rest next Regions Environments Rest];subst.
   assert(Progress:exists target_after,step_collective_thread new_settings capabilities
   {|collective_thread:={|thread_context:=physical;thread_state:=ThreadRunning expected types changed actual next|};
   collective_generation:=first_generation;collective_wait:=None|}new_memory=Returned(target_after,new_memory) /\
   source_memory=old_memory /\coupled source_after target_after).
   { eapply coalesced_ready_barrier_collective_progress;eassumption. }
   destruct Progress as[target_after[Target[Same Pair]]].
   destruct(collective_access_exists _ _ _ _ _ _ Target)as[observation Observation].
   assert(SilentOld:old_observation=None).
   { cbn[collective_access old_settings settings_limits settings_memory collective_thread thread_state thread_context thread_access]in SourceObservation.
     inversion SourceObservation;reflexivity. }
   subst old_observation.
   assert(Silent:observation=None).
   { eapply coalesced_ready_silent_observation with(iw:=launch_index_width limits)(cfg:=cfg)
     (old_context:=PhysicalContext limits old_context)(new_context:=PhysicalContext limits physical)(callers:=callers)(keys:=keys);
     [exact Memory|exact Ready|exact Views|reflexivity|exact Observation]. }
   subst observation;exists target_after,new_memory,None;split;[exact Target|];split;[exact Observation|];right.
   split;[rewrite Same;exact Memory|];split;[exact Pair|exact I].
Qed.
End Simulation.
