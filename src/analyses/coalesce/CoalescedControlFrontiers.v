(** All coupled control states transport actual candidate memory events. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import base.BoundedEnvironment coalesce.CoalescedLaunch coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedThreadCoupling coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedMappedEvents coalesce.CoalescedMemoryHeads coalesce.CoalescedReadyFrontiers coalesce.CoalescedAddressFrontiers.
Import ListNotations.
Section Frontiers.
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
Theorem coalesced_control_frontier_mapping:forall first_control second_control observation event,
 coalesced_coupled_controls limits groups original physical setup roots source_entry parent_entry first_control second_control->
 root_control_views roots(caller_view_origin callers)first_control->
 thread_access iw cfg old_context first_control old_memory=Returned observation->
 thread_access iw cfg new_context second_control new_memory=Returned(Some event)->
 exists old,observation=Some old /\coalesced_event_mapping groups(map entry_identity callers)keys old event.
Proof.
 intros first_control second_control observation event Related Views Before After.
 destruct Related as[first_control second_control Ready|first_control second_control Setup|first_control second_control Address].
 - eapply coalesced_ready_frontier_mapping;[exact Memory|exact Ready|exact Views|exact Before|exact After].
 - pose proof Setup as InitialSetup;destruct Setup as(body &changed &First &Regions &Agree &Scope &History);subst first_control.
   destruct(coalesced_history_memory_boundary _ _ _ _ _ _ _ _ _ _ _ _ History After)as[environment[Second Prefix]];subst second_control.
   pose proof(coalesced_setup_control_boundary limits groups original physical setup roots source_entry parent_entry body changed environment
   Checked Shape Context Roots Regions InitialSetup)as Ready.
   eapply coalesced_ready_frontier_mapping;[exact Memory|exact Ready|exact Views|exact Before|exact After].
 - eapply coalesced_address_frontier_mapping;[exact Context|exact Roots|exact Layout|exact Memory|exact Scratch|exact Address|exact Views|exact Before|exact After].
Qed.
End Frontiers.
