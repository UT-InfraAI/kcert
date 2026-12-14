(** Ready thread pairs simulate actual ordinary advances and barrier arrivals. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier OperationalFork FixedViews FiniteMemory Trace OperationalCommutation.
From Kcert.Analyses Require Import base.BoundedEnvironment coalesce.CoalescedEnvironmentRelation coalesce.CoalescedLaunch coalesce.CoalescedAnnotatedControl coalesce.CoalescedThreadCoupling coalesce.CoalescedCollectiveOrdinary coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress coalesce.CoalescedBarrierControl memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedReadyProgress coalesce.CoalescedReadyShape coalesce.CoalescedReadyCollective coalesce.CoalescedControlNormalization coalesce.CoalescedAddressCollective.
From Kcert.Analyses Require Import coalesce.CoalescedObservationMapping coalesce.CoalescedReadyCollectiveTrace coalesce.CoalescedAddressCollectiveTrace coalesce.CoalescedSetupTrace.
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
Theorem coalesced_thread_pair_trace:forall callers keys first second old_memory new_memory source_after source_memory old_observation,
 thread_context(collective_thread first)=old_context->thread_context(collective_thread second)=physical->coupled first second->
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
 [Controls[Generation Waits]]Views Layout Memory Scratch Source SourceObservation.
 pose proof(step_collective_nonwaiting _ _ _ _ _ _ Source)as FirstWait.
 assert(SecondWait:collective_wait second=None).
 { rewrite FirstWait in Waits;destruct(collective_wait second);[contradiction|reflexivity]. }
 inversion Controls as[first_control second_control Ready|first_control second_control Setup|first_control second_control Address];subst first_control second_control.
 - eapply coalesced_ready_collective_trace;[exact Checked|exact Shape|exact Old|exact New|exact OldExecution|exact NewExecution|exact Roots|
   exact FirstContext|exact SecondContext|exact Ready|exact Generation|exact FirstWait|exact SecondWait|exact Views|exact Layout|exact Memory|exact Scratch|exact Source|exact SourceObservation].
 - destruct(coalesced_setup_ready_or_trace limits groups original physical setup roots source_entry parent_entry cfg
   _ _ new_memory Checked Shape NewExecution Roots Setup)as[Ready|[active[Step[Pending[Ordinary Silent]]]]].
   + eapply coalesced_ready_collective_trace;[exact Checked|exact Shape|exact Old|exact New|exact OldExecution|exact NewExecution|exact Roots|
     exact FirstContext|exact SecondContext|exact Ready|exact Generation|exact FirstWait|exact SecondWait|exact Views|exact Layout|exact Memory|exact Scratch|exact Source|exact SourceObservation].
   + exists(coalesced_ordinary_thread_next second active),new_memory,None;split.
     * eapply coalesced_ordinary_collective_step.
       -- change(check_bound_launch_context limits(coalesced_launch groups original)(thread_context(collective_thread second))=Returned tt);now rewrite SecondContext.
       -- exact SecondWait.
       -- exact Ordinary.
       -- change(step_thread(launch_index_width limits)cfg(PhysicalContext limits(thread_context(collective_thread second)))
         (thread_state(collective_thread second))new_memory=Returned(active,new_memory));now rewrite SecondContext.
     * split.
       -- unfold collective_access;change(thread_access(launch_index_width limits)cfg(PhysicalContext limits(thread_context(collective_thread second)))(thread_state(collective_thread second))new_memory=Returned None);now rewrite SecondContext.
       -- left;split;[reflexivity|];split;[|reflexivity];split;[exact Pending|];split;[exact Generation|cbn[coalesced_ordinary_thread_next collective_wait];rewrite FirstWait;exact I].
 - destruct(coalesced_control_head_cases(thread_state(collective_thread first)))as[Ordinary|Head].
   + eapply coalesced_address_ordinary_collective_trace;[exact Checked|exact Shape|exact New|exact OldExecution|exact NewExecution|exact Roots|
     exact FirstContext|exact SecondContext|exact Address|exact Generation|exact FirstWait|exact SecondWait|exact Ordinary|exact Views|exact Layout|exact Memory|exact Scratch|exact Source|exact SourceObservation].
   + destruct Head as(expected & types & operation & operands & following & env & rest & Head).
     rewrite Head in Address.
     pose proof(coalesced_address_barrier_ready limits groups original physical setup roots source_entry parent_entry _ _ _ _ _ _ _ _ Address)as Ready.
     rewrite <-Head in Ready.
     eapply coalesced_ready_collective_trace;[exact Checked|exact Shape|exact Old|exact New|exact OldExecution|exact NewExecution|exact Roots|
     exact FirstContext|exact SecondContext|exact Ready|exact Generation|exact FirstWait|exact SecondWait|exact Views|exact Layout|exact Memory|exact Scratch|exact Source|exact SourceObservation].
Qed.
End Simulation.
