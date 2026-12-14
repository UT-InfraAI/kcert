(** Ready thread pairs simulate actual ordinary advances and barrier arrivals. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier FixedViews FiniteMemory.
From Kcert.Analyses Require Import base.BoundedEnvironment coalesce.CoalescedEnvironmentRelation coalesce.CoalescedLaunch coalesce.CoalescedAnnotatedControl coalesce.CoalescedThreadCoupling coalesce.CoalescedCollectiveOrdinary coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress coalesce.CoalescedBarrierControl memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedReadyProgress coalesce.CoalescedReadyShape.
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
Theorem coalesced_ready_ordinary_collective_progress:forall callers keys first second old_memory new_memory source_after source_memory,
 thread_context(collective_thread first)=old_context->thread_context(collective_thread second)=physical->
 ready(thread_state(collective_thread first))(thread_state(collective_thread second))->
 collective_generation first=collective_generation second->collective_wait first=None->collective_wait second=None->
 coalesced_nonbarrier_control(thread_state(collective_thread first))->
 root_control_views roots(caller_view_origin callers)(thread_state(collective_thread first))->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 coalesced_scratch_accesses(launch_index_width limits)cfg(PhysicalContext limits old_context)(PhysicalContext limits physical)
 groups physical roots source_entry parent_entry keys old_memory new_memory->
 step_collective_thread old_settings capabilities first old_memory=Returned(source_after,source_memory)->
 exists target_after target_memory,step_collective_thread new_settings capabilities second new_memory=Returned(target_after,target_memory) /\
 ((target_memory=new_memory /\coupled first target_after) \/
 (coalesced_memory_related groups(map entry_identity callers)keys source_memory target_memory /\coupled source_after target_after)).
Proof.
 intros callers keys first second old_memory new_memory source_after source_memory FirstContext SecondContext Ready Generation FirstWait SecondWait Ordinary Views Layout Memory Scratch Source.
 destruct(coalesced_ordinary_collective_step_origin _ _ _ _ _ _ Ordinary Source)as[active[Bound[Wait[Step After]]]].
 change(step_thread(launch_index_width limits)cfg(PhysicalContext limits(thread_context(collective_thread first)))
 (thread_state(collective_thread first))old_memory=Returned(active,source_memory))in Step;rewrite FirstContext in Step.
 destruct(coalesced_ready_ordinary_progress limits groups original physical setup roots source_entry parent_entry Checked Shape OldExecution NewExecution Roots cfg callers keys
 _ _ old_memory new_memory active source_memory Ready Ordinary Views Layout Memory Scratch Step)as[control[stored[Target Cases]]].
 assert(TargetStep:step_collective_thread new_settings capabilities second new_memory=Returned(coalesced_ordinary_thread_next second control,stored)).
 { eapply coalesced_ordinary_collective_step.
   - change(check_bound_launch_context limits(coalesced_launch groups original)(thread_context(collective_thread second))=Returned tt);now rewrite SecondContext.
   - exact SecondWait.
   - eapply coalesced_ready_nonbarrier;[exact Ready|exact Ordinary].
   - change(step_thread(launch_index_width limits)cfg(PhysicalContext limits(thread_context(collective_thread second)))
     (thread_state(collective_thread second))new_memory=Returned(control,stored));now rewrite SecondContext. }
 exists(coalesced_ordinary_thread_next second control),stored;split;[exact TargetStep|].
 destruct Cases as[[Same Pair]|[Related Pair]].
 - left;split;[exact Same|];split;[exact Pair|];split;[exact Generation|cbn[coalesced_ordinary_thread_next collective_wait];rewrite FirstWait;exact I].
 - right;split;[exact Related|subst source_after;apply coalesced_ordinary_threads_coupled;[exact Pair|exact Generation]].
Qed.

Theorem coalesced_ready_barrier_collective_progress:forall fresh expected types operation operands following changed first second rest next generation old_memory new_memory source_after source_memory,
 coalesced_region_translation groups original setup roots fresh(RegionDo(BarrierInstruction operation operands)following)changed->
 coalesced_environment_relation groups physical setup roots source_entry parent_entry fresh first second->
 coalesced_translated_continuations groups original physical setup roots source_entry parent_entry rest next->
 step_collective_thread old_settings capabilities
 {|collective_thread:={|thread_context:=old_context;thread_state:=ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)following)first rest|};
 collective_generation:=generation;collective_wait:=None|}old_memory=Returned(source_after,source_memory)->
 exists target_after,step_collective_thread new_settings capabilities
 {|collective_thread:={|thread_context:=physical;thread_state:=ThreadRunning expected types changed second next|};collective_generation:=generation;collective_wait:=None|}
 new_memory=Returned(target_after,new_memory) /\source_memory=old_memory /\coupled source_after target_after.
Proof.
 intros fresh expected types operation operands following changed first second rest next generation old_memory new_memory source_after source_memory Regions Environments Rest Source.
 pose proof Source as Actual;unfold step_collective_thread in Actual;cbn[collective_thread thread_context thread_state collective_wait]in Actual.
 change(bind_execution(check_bound_launch_context limits original old_context)(fun _=>
 if barrier_capabilities_check capabilities&&barrier_declaration_check operation then
 match operands with []=>Returned
 ({|collective_thread:={|thread_context:=old_context;thread_state:=ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)following)first rest|};
 collective_generation:=generation;collective_wait:=Some{|wait_occurrence:={|occurrence_site:=barrier_site operation;occurrence_loops:=active_loop_indices rest;occurrence_generation:=generation|};
 wait_resume:=ThreadRunning expected types following first rest|}|},old_memory)
 |_=>Unsupported "barrier runtime operands" end else Unsupported "barrier capability or declaration")=Returned(source_after,source_memory))in Actual.
 rewrite Old in Actual;cbn[bind_execution]in Actual.
 destruct(barrier_capabilities_check capabilities&&barrier_declaration_check operation)eqn:Guard;[|discriminate].
 destruct operands;[|discriminate];inversion Actual;subst source_after source_memory.
 destruct(coalesced_barrier_waits_translation groups original physical setup roots source_entry parent_entry fresh expected types operation[]following changed first second rest next generation
 Regions Environments Rest)as[tail[Changed Waits]];subst changed.
 exists{|collective_thread:={|thread_context:=physical;thread_state:=ThreadRunning expected types(RegionDo(BarrierInstruction operation[])tail)second next|};
 collective_generation:=generation;collective_wait:=Some{|wait_occurrence:={|occurrence_site:=barrier_site operation;occurrence_loops:=active_loop_indices next;occurrence_generation:=generation|};
 wait_resume:=ThreadRunning expected types tail second next|}|};split.
 - unfold step_collective_thread;cbn[collective_thread thread_context thread_state collective_wait new_settings settings_limits settings_shape].
   rewrite New;cbn[bind_execution];rewrite Guard;reflexivity.
 - split;[reflexivity|];split.
   + apply CoalescedCoupledReady;eapply CoalescedReadyRunning;[exact Regions|exact Environments|exact Rest].
   + split;[reflexivity|exact Waits].
Qed.
Theorem coalesced_ready_collective_progress:forall callers keys first second old_memory new_memory source_after source_memory,
 thread_context(collective_thread first)=old_context->thread_context(collective_thread second)=physical->
 ready(thread_state(collective_thread first))(thread_state(collective_thread second))->
 collective_generation first=collective_generation second->collective_wait first=None->collective_wait second=None->
 root_control_views roots(caller_view_origin callers)(thread_state(collective_thread first))->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 coalesced_scratch_accesses(launch_index_width limits)cfg(PhysicalContext limits old_context)(PhysicalContext limits physical)
 groups physical roots source_entry parent_entry keys old_memory new_memory->
 step_collective_thread old_settings capabilities first old_memory=Returned(source_after,source_memory)->
 exists target_after target_memory,step_collective_thread new_settings capabilities second new_memory=Returned(target_after,target_memory) /\
 ((target_memory=new_memory /\coupled first target_after) \/
 (coalesced_memory_related groups(map entry_identity callers)keys source_memory target_memory /\coupled source_after target_after)).
Proof.
 intros callers keys first second old_memory new_memory source_after source_memory FirstContext SecondContext Ready Generation FirstWait SecondWait Views Layout Memory Scratch Source.
 destruct(coalesced_control_head_cases(thread_state(collective_thread first)))as[Ordinary|Head].
 - eapply coalesced_ready_ordinary_collective_progress;eassumption.
 - destruct Head as(expected & types & operation & operands & following & env & rest & Head).
   destruct first as[[first_context first_control]first_generation first_wait],second as[[second_context second_control]second_generation second_wait].
   cbn[collective_thread thread_context thread_state collective_generation collective_wait]in *;
   subst first_context second_context second_generation first_wait second_wait first_control.
   inversion Ready as[|fresh expected0 types0 source_region changed first_env actual first_rest next Regions Environments Rest];subst.
   destruct(coalesced_ready_barrier_collective_progress _ _ _ _ _ _ _ _ _ _ _ _ _ new_memory _ _ Regions Environments Rest Source)
   as[target_after[Target[Same Pair]]].
   exists target_after,new_memory;split;[exact Target|right;split;[now rewrite Same|exact Pair]].
Qed.
End Simulation.
