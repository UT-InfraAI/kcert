(** An actual ordinary publication prefix ends at the collective barrier.
    The separate arrival preserves its memory and records the resume control. *)
From Stdlib Require Import Lists.List NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence
 Interleaving Barrier Trace OperationalCommutation.
From Kcert.Analyses Require Import collective.CollectiveThreadExecution collective.CollectivePostReplay collective.OrdinaryCollectiveReplay.
Import ListNotations.
Definition arrived_ordinary_thread context generation expected types operation following env continuation:barrier_thread:=
 {|collective_thread:={|thread_context:=context;thread_state:=ThreadRunning expected types
 (RegionDo(BarrierInstruction operation[])following)env continuation|};
 collective_generation:=generation;collective_wait:=Some{|wait_occurrence:={|occurrence_site:=barrier_site operation;
 occurrence_loops:=active_loop_indices continuation;occurrence_generation:=generation|};
 wait_resume:=ThreadRunning expected types following env continuation|}|}.
Theorem actual_ordinary_prefix_and_barrier_arrival:forall settings capabilities context generation control memory
 expected types operation following env continuation final_memory state index,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
 barrier_capabilities_check capabilities=true ->barrier_declaration_check operation=true ->
 collective_settings state=settings ->collective_capabilities state=capabilities ->collective_memory state=memory ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)control memory
 (ThreadRunning expected types(RegionDo(BarrierInstruction operation[])following)env continuation)final_memory ->
 exists prefix events,
 let before:=nonwaiting_update state index context generation
  (ThreadRunning expected types(RegionDo(BarrierInstruction operation[])following)env continuation)final_memory in
 let waiting:=with_collective state
  (replace_collective index(arrived_ordinary_thread context generation expected types operation following env continuation)(collective_threads state))
  final_memory(collective_publications state)in
 run_trace prefix state=Returned(before,events)/\
 traced_action(AdvanceThread index)before=Returned(waiting,[])/\
 run_trace(prefix++[AdvanceThread index])state=Returned(waiting,events).
Proof.
 intros settings capabilities context generation control memory expected types operation following env continuation final_memory state index
 Context Capabilities Declaration Settings StateCapabilities Memory Selected Prefix.
 destruct(ordinary_thread_execution_collective_embed settings capabilities context generation control memory
 (ThreadRunning expected types(RegionDo(BarrierInstruction operation[])following)env continuation)final_memory Prefix Context state index
 Settings StateCapabilities Memory Selected)as[schedule[events Embedded]].
 set(before:=nonwaiting_update state index context generation(ThreadRunning expected types(RegionDo(BarrierInstruction operation[])following)env continuation)final_memory).
 set(waiting:=with_collective state(replace_collective index(arrived_ordinary_thread context generation expected types operation following env continuation)(collective_threads state))final_memory(collective_publications state)).
 assert(Arrival:traced_action(AdvanceThread index)before=Returned(waiting,[])).
 { assert(Member:nth_error(collective_threads before)index=Some(nonwaiting_thread context generation
   (ThreadRunning expected types(RegionDo(BarrierInstruction operation[])following)env continuation))).
   { unfold before,nonwaiting_update;cbn[with_collective collective_threads];eapply replace_collective_lookup;exact Selected. }
   pose proof(traced_advance_construct index before
   (nonwaiting_thread context generation(ThreadRunning expected types(RegionDo(BarrierInstruction operation[])following)env continuation))
   (arrived_ordinary_thread context generation expected types operation following env continuation)final_memory None Member)as Construct.
   assert(Step:step_collective_thread(collective_settings before)(collective_capabilities before)
    (nonwaiting_thread context generation(ThreadRunning expected types(RegionDo(BarrierInstruction operation[])following)env continuation))
    (collective_memory before)=Returned(arrived_ordinary_thread context generation expected types operation following env continuation,final_memory)).
   { unfold before,nonwaiting_update;cbn[with_collective collective_settings collective_capabilities collective_memory].
     rewrite Settings,StateCapabilities;unfold step_collective_thread;cbn[nonwaiting_thread collective_thread thread_context collective_wait thread_state].
     rewrite Context;cbn[bind_execution];rewrite Capabilities,Declaration;reflexivity. }
   assert(Access:collective_access(collective_settings before)
    (nonwaiting_thread context generation(ThreadRunning expected types(RegionDo(BarrierInstruction operation[])following)env continuation))(collective_memory before)=Returned None)by reflexivity.
   specialize(Construct Step Access);unfold before,nonwaiting_update in Construct;cbn[with_collective collective_threads collective_publications]in Construct;
   rewrite replace_collective_overwrite in Construct;exact Construct. }
 exists schedule,events;split;[exact Embedded|];split;[exact Arrival|].
 rewrite run_trace_append,Embedded;cbn[bind_execution].
 change(bind_execution(run_trace[AdvanceThread index]before)(fun '(next,later)=>Returned(next,events++later))=Returned(waiting,events)).
 assert(One:run_trace[AdvanceThread index]before=Returned(waiting,[])).
 { cbn[run_trace];rewrite Arrival;reflexivity. }
 rewrite One;cbn[bind_execution];rewrite app_nil_r;reflexivity.
Qed.
