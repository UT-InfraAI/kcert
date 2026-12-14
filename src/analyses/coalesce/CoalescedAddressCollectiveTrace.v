(** Ready thread pairs simulate actual ordinary advances and barrier arrivals. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier FixedViews FiniteMemory Trace OperationalCommutation.
From Kcert.Analyses Require Import base.BoundedEnvironment coalesce.CoalescedEnvironmentRelation coalesce.CoalescedLaunch coalesce.CoalescedAnnotatedControl coalesce.CoalescedThreadCoupling coalesce.CoalescedCollectiveOrdinary coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress coalesce.CoalescedPrimitiveSimulation coalesce.CoalescedBarrierControl memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedReadyProgress coalesce.CoalescedReadyShape coalesce.CoalescedControlNormalization.
From Kcert.Analyses Require Import coalesce.CoalescedObservationMapping coalesce.CoalescedPrimitiveTrace.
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
Theorem coalesced_address_ordinary_collective_trace:forall callers keys first second old_memory new_memory source_after source_memory old_observation,
 thread_context(collective_thread first)=old_context->thread_context(collective_thread second)=physical->
 coalesced_address_control limits groups original physical setup roots source_entry parent_entry(thread_state(collective_thread first))(thread_state(collective_thread second))->
 collective_generation first=collective_generation second->collective_wait first=None->collective_wait second=None->
 coalesced_nonbarrier_control(thread_state(collective_thread first))->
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
 intros callers keys first second old_memory new_memory source_after source_memory old_observation FirstContext SecondContext
 (fresh & instruction & following & tail & last & prefix & core & expected & types & env & actual & rest & next & First & Primitive & Bounded & Rewrite & Pure & Fresh & Regions & Related & Rest & History)
 Generation FirstWait SecondWait Ordinary Views Layout Memory Scratch Source SourceObservation.
 destruct(coalesced_ordinary_collective_step_origin _ _ _ _ _ _ Ordinary Source)as[active[Bound[Wait[Step After]]]].
 change(step_thread(launch_index_width limits)cfg(PhysicalContext limits(thread_context(collective_thread first)))
 (thread_state(collective_thread first))old_memory=Returned(active,source_memory))in Step;rewrite FirstContext,First in Step.
 unfold collective_access in SourceObservation;change(thread_access(launch_index_width limits)cfg(PhysicalContext limits(thread_context(collective_thread first)))(thread_state(collective_thread first))old_memory=Returned old_observation)in SourceObservation;rewrite FirstContext,First in SourceObservation.
 rewrite First in Views,Ordinary;pose proof Views as FullViews;destruct Views as[RootFixed[Environment Continuation]].
 cbn[root_control_views root_fixed_views_region]in RootFixed;apply andb_true_iff in RootFixed as[Header Following].
 assert(Fixed:fixed_views_instruction instruction=true)by(eapply coalesced_root_primitive_fixed;eassumption).
 destruct(coalesced_primitive_pending_trace limits groups original physical setup roots source_entry parent_entry Checked Shape OldExecution NewExecution Roots
 cfg fresh expected types instruction following tail last prefix core env actual rest next(thread_state(collective_thread second))callers keys old_memory new_memory active source_memory old_observation
 Fixed Primitive Bounded Rewrite Pure Fresh Regions Related Rest History FullViews Layout Memory Scratch Step SourceObservation)
 as[control[stored[observation[Target[Observation Cases]]]]].
 assert(TargetOrdinary:coalesced_nonbarrier_control(thread_state(collective_thread second))).
 { eapply coalesced_address_nonbarrier;[exact Fixed|exact Rewrite|exact History]. }
 assert(TargetStep:step_collective_thread new_settings capabilities second new_memory=Returned(coalesced_ordinary_thread_next second control,stored)).
 { eapply coalesced_ordinary_collective_step.
   - change(check_bound_launch_context limits(coalesced_launch groups original)(thread_context(collective_thread second))=Returned tt);now rewrite SecondContext.
   - exact SecondWait.
   - exact TargetOrdinary.
   - change(step_thread(launch_index_width limits)cfg(PhysicalContext limits(thread_context(collective_thread second)))
     (thread_state(collective_thread second))new_memory=Returned(control,stored));now rewrite SecondContext. }
 exists(coalesced_ordinary_thread_next second control),stored,observation;split;[exact TargetStep|];split.
 - unfold collective_access;change(thread_access(launch_index_width limits)cfg(PhysicalContext limits(thread_context(collective_thread second)))(thread_state(collective_thread second))new_memory=Returned observation);rewrite SecondContext;exact Observation.
 - destruct Cases as[[Same[Pair Silent]]|[NextMemory[Pair Mapped]]].
   + left;split;[exact Same|];split;[|exact Silent];split;[rewrite First;exact Pair|];split;[exact Generation|cbn[coalesced_ordinary_thread_next collective_wait];rewrite FirstWait;exact I].
   + right;split;[exact NextMemory|];split;[subst source_after;apply coalesced_ordinary_threads_coupled;[exact Pair|exact Generation]|exact Mapped].
Qed.
End Simulation.
