(** Trace fragments distinguish address stuttering, memory effects, and merged releases. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace OperationalCommutation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedMemoryHeads.
From Kcert.Analyses Require Import coalesce.CoalescedObservationMapping coalesce.CoalescedAdvanceTrace.
From Kcert.Test.ir Require Import CoalescedFrontierRegression CoalescedExecutionRegression.
Import ListNotations.
Open Scope Z_scope.
Definition trace_worker_state shape context body environment memory:barrier_state:=
 {|collective_settings:={|settings_limits:=a100_launch_limits;settings_shape:=shape;settings_memory:=transport_cfg|};
 collective_capabilities:=a100_barrier_capabilities;
 collective_threads:=[{|collective_thread:={|thread_context:=context;thread_state:=initial_thread_control body environment|};
 collective_generation:=0;collective_wait:=None|}];collective_memory:=memory;collective_publications:=[]|}.
Definition trace_worker_source:=trace_worker_state transport_shape(coalesced_virtual_context 3 transport_shape transport_physical)
 (RegionDo(LoadInstruction 8 60[2%nat])(RegionEnd ReturnExit[]))(transport_source None)(transport_old 42).
Definition trace_worker_candidate:=trace_worker_state(coalesced_launch 3 transport_shape)transport_physical
 (coalesced_ir_instructions(coalesced_index_instructions 100 103 2)(RegionDo(LoadInstruction 8 60[104%nat])(RegionEnd ReturnExit[])))
 (transport_setup None)(transport_new 42).
Definition trace_worker_events count state:=match run_trace(repeat(AdvanceThread 0)count)state with
 Returned(_,events)=>Some events|_=>None end.
Example trace_source_load_emits_one_event:
 trace_worker_events 1 trace_worker_source=Some[MemoryEvent(transport_old_event 42 ReadAccess 42)].
Proof. vm_compute;reflexivity. Qed.
Example trace_first_address_step_emits_none:trace_worker_events 1 trace_worker_candidate=Some[].
Proof. vm_compute;reflexivity. Qed.
Example trace_both_address_steps_emit_none:trace_worker_events 2 trace_worker_candidate=Some[].
Proof. vm_compute;reflexivity. Qed.
Example trace_completed_candidate_load_emits_one_event:
 trace_worker_events 3 trace_worker_candidate=Some[MemoryEvent(transport_new_event 42 ReadAccess 42)].
Proof. vm_compute;reflexivity. Qed.
Example trace_actual_load_observations_map:
 coalesced_observations_mapped 3[][transport_key](Some(transport_old_event 42 ReadAccess 42))(Some(transport_new_event 42 ReadAccess 42)).
Proof. exact transport_integer_load_event. Qed.
Example trace_cannot_drop_source_memory:
 ~coalesced_observations_mapped 3[][transport_key](Some(transport_old_event 42 ReadAccess 42))None.
Proof. exact(fun impossible=>impossible). Qed.
Example trace_cannot_add_candidate_memory:
 ~coalesced_observations_mapped 3[][transport_key]None(Some(transport_new_event 42 ReadAccess 42)).
Proof. exact(fun impossible=>impossible). Qed.
Example trace_matched_silent_observations:coalesced_observations_mapped 3[][transport_key]None None.
Proof. exact I. Qed.
Example trace_pause_fragment_has_no_events:coalesced_advance_trace_fragment 3[][transport_key]0[][][].
Proof. left;auto. Qed.
Example trace_matched_fragment_keeps_both_events:
 coalesced_advance_trace_fragment 3[][transport_key]0[AdvanceThread 0]
 [MemoryEvent(transport_old_event 42 ReadAccess 42)][MemoryEvent(transport_new_event 42 ReadAccess 42)].
Proof.
 right;exists(Some(transport_old_event 42 ReadAccess 42)),(Some(transport_new_event 42 ReadAccess 42));
 split;[reflexivity|];split;[reflexivity|];split;[reflexivity|exact transport_integer_load_event].
Qed.
Definition trace_event_counts events:=(List.length(filter(fun event=>match event with MemoryEvent _=>true|_=>false end)events),
 List.length(filter(fun event=>match event with PublicationEvent _=>true|_=>false end)events)).
Example trace_complete_source_event_counts:
 match run_trace execution_source_schedule execution_source with Returned(_,events)=>Some(trace_event_counts events)|_=>None end=Some(36%nat,6%nat).
Proof. vm_compute;reflexivity. Qed.
Example trace_complete_candidate_event_counts:
 match run_trace execution_target_schedule execution_target with Returned(_,events)=>Some(trace_event_counts events)|_=>None end=Some(36%nat,2%nat).
Proof. vm_compute;reflexivity. Qed.
Example trace_initial_setup_is_silent:
 match run_trace(repeat(AdvanceThread 0)3)execution_target with Returned(_,events)=>Some events|_=>None end=Some[].
Proof. vm_compute;reflexivity. Qed.
Example trace_checked_scratch_rewrite_retains_memory_core:
 coalesced_memory_instruction(LoadInstruction 8 60[104%nat])=true.
Proof.
 eapply coalesced_memory_rewrite_core with(groups:=3)(original:=transport_shape)(roots:=[60%nat])(setup:=100%nat)(fresh:=103%nat)
 (instruction:=LoadInstruction 8 60[2%nat])(prefix:=coalesced_index_instructions 100 103 2)(next:=105%nat).
 - repeat constructor;lia.
 - reflexivity.
 - vm_compute;reflexivity.
Qed.
