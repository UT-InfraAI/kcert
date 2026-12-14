(** Completed expansion cores preserve silent and memory observations together. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedThreadCoupling coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress coalesce.CoalescedControlFrontiers coalesce.CoalescedMemoryHeads memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedObservationMapping.
Import ListNotations.
Section Boundary.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let iw:=launch_index_width limits.
Let old_context:=PhysicalContext limits(coalesced_virtual_context groups original physical).
Let new_context:=PhysicalContext limits physical.
Variable cfg:byte_memory_config.
Variable callers:list allocation_entry.
Variable keys:list coalesced_memory_key.
Variable old_memory new_memory:byte_memory.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Shape:context_launch physical=coalesced_launch groups original.
Hypothesis Context:check_execution_context iw new_context=Returned tt.
Hypothesis Roots:identities_below setup roots.
Hypothesis Layout:coalesced_memory_layout groups(map entry_identity callers)keys.
Hypothesis Memory:coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory.
Hypothesis Scratch:coalesced_scratch_accesses iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory.
Theorem coalesced_boundary_observations_mapped:forall fresh instruction prefix core last expected types following tail first second rest next old new,
 bounded_structured_instruction setup instruction->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(prefix++[core],last)->
 coalesced_coupled_controls limits groups original physical setup roots source_entry parent_entry
 (ThreadRunning expected types(RegionDo instruction following)first rest)(ThreadRunning expected types(RegionDo core tail)second next)->
 root_control_views roots(caller_view_origin callers)(ThreadRunning expected types(RegionDo instruction following)first rest)->
 thread_access iw cfg old_context(ThreadRunning expected types(RegionDo instruction following)first rest)old_memory=Returned old->
 thread_access iw cfg new_context(ThreadRunning expected types(RegionDo core tail)second next)new_memory=Returned new->
 coalesced_observations_mapped groups(map entry_identity callers)keys old new.
Proof.
 intros fresh instruction prefix core last expected types following tail first second rest next old new Bounded Rewrite Related Views Before After.
 destruct new as[event|].
 - destruct(coalesced_control_frontier_mapping limits groups original physical setup roots source_entry parent_entry cfg callers keys old_memory new_memory
 Checked Shape Context Roots Layout Memory Scratch _ _ _ _ Related Views Before After)as[old_event[Same Mapping]].
   subst old;exact Mapping.
 - destruct old as[event|];[|exact I].
   pose proof(coalesced_access_memory_instruction _ _ _ _ _ _ _ _ _ _ _ Before)as SourceMemory.
   pose proof(coalesced_memory_rewrite_core _ _ _ _ _ _ _ _ _ Bounded SourceMemory Rewrite)as CoreMemory.
   destruct(coalesced_memory_observation_present iw cfg new_context expected types core tail second next new_memory None CoreMemory After)
   as[impossible Equal];discriminate.
Qed.
End Boundary.
