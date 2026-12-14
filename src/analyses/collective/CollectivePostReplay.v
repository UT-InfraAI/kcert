(** A barrier-free local execution can run alone after any barrier generation.
    Source progress then completes the pool. Source confluence transfers its
    final byte observations to every complete modeled schedule. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence
 Interleaving Barrier Trace FixedViews SingleThread Progress CollectiveRank MemoryEquivalence
 OperationalConfluence OperationalCommutation BlockCommutation PhaseAdmission.
From Kcert.Analyses Require Import collective.CollectiveThreadExecution.
Import ListNotations.

Definition nonwaiting_thread context generation control : barrier_thread :=
 {|collective_thread:={|thread_context:=context;thread_state:=control|};
 collective_generation:=generation;collective_wait:=None|}.

Lemma nonwaiting_fixed_views_step : forall P settings capabilities context generation control memory,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
 control_views P control ->
 step_collective_thread settings capabilities(nonwaiting_thread context generation control)memory=
 bind_execution(step_thread(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)control memory)
  (fun '(next,final)=>Returned(nonwaiting_thread context generation next,final)).
Proof.
 intros P settings capabilities context generation control memory Context Views.
 unfold step_collective_thread;cbn[nonwaiting_thread collective_thread thread_context collective_wait thread_state].
 rewrite Context;cbn[bind_execution].
 destruct control as[expected types region env continuation|];[|reflexivity].
 destruct Views as[Region Rest];destruct region as[kind ids|instruction following];[reflexivity|].
 cbn[fixed_views_region]in Region;apply Bool.andb_true_iff in Region as[Instruction Following].
 destruct instruction;try reflexivity;discriminate.
Qed.

Definition nonwaiting_update state index context generation control memory :=
 with_collective state(replace_collective index(nonwaiting_thread context generation control)(collective_threads state))
 memory(collective_publications state).

Theorem actual_nonwaiting_step_collective_embed : forall settings capabilities context generation control memory next next_memory observation P state index,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->control_views P control ->
 collective_settings state=settings ->collective_capabilities state=capabilities ->collective_memory state=memory ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 step_thread(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)control memory=Returned(next,next_memory)->
 thread_access(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)control memory=Returned observation ->
 traced_action(AdvanceThread index)state=Returned(nonwaiting_update state index context generation next next_memory,observation_events observation).
Proof.
 intros settings capabilities context generation control memory next next_memory observation P state index
 Context Views Settings Capabilities Memory Selected Step Event.
 apply traced_advance_construct with(thread:=nonwaiting_thread context generation control);[exact Selected| |].
 - rewrite Settings,Capabilities,Memory.
   rewrite(nonwaiting_fixed_views_step P settings capabilities context generation control memory Context Views),Step;reflexivity.
 - unfold collective_access;rewrite Settings,Memory;exact Event.
Qed.

Theorem nonwaiting_thread_execution_collective_embed : forall settings capabilities context generation control memory final final_memory,
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)control memory final final_memory ->
 forall P,check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
 control_views P control ->forall state index,
 collective_settings state=settings ->collective_capabilities state=capabilities ->collective_memory state=memory ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 exists schedule events,run_trace schedule state=Returned
 (with_collective state(replace_collective index(nonwaiting_thread context generation final)(collective_threads state))
  final_memory(collective_publications state),events).
Proof.
 intros settings capabilities context generation control memory final final_memory Run;induction Run;
 intros P Context Views state index Settings Capabilities Memory Selected.
 - exists [],[];cbn[run_trace];rewrite(replace_collective_same _ _ _ Selected),<-Memory,with_collective_same;reflexivity.
 - assert(MiddleViews:control_views P middle)by(eapply step_thread_views;[exact Views|exact H]).
   destruct(step_thread_access_exists _ _ _ _ _ _ _ H)as[observation Observed].
   assert(Step:step_collective_thread settings capabilities(nonwaiting_thread context generation control)memory=
    Returned(nonwaiting_thread context generation middle,next_memory)).
   { rewrite(nonwaiting_fixed_views_step P settings capabilities context generation control memory Context Views),H;reflexivity. }
   assert(Advance:traced_action(AdvanceThread index)state=Returned
    (with_collective state(replace_collective index(nonwaiting_thread context generation middle)(collective_threads state))
     next_memory(collective_publications state),observation_events observation)).
   { apply traced_advance_construct with(thread:=nonwaiting_thread context generation control);[exact Selected| |].
     - rewrite Settings,Capabilities,Memory;exact Step.
     - unfold collective_access;rewrite Settings,Memory;exact Observed. }
   destruct(IHRun P Context MiddleViews
    (with_collective state(replace_collective index(nonwaiting_thread context generation middle)(collective_threads state))
     next_memory(collective_publications state))index)as[schedule[events Later]];
    try assumption;try reflexivity.
   + eapply replace_collective_lookup;exact Selected.
   + exists(AdvanceThread index::schedule),(observation_events observation++events).
     cbn[run_trace];rewrite Advance;cbn[bind_execution];rewrite Later;cbn[bind_execution].
     cbn[with_collective collective_threads collective_publications];rewrite replace_collective_overwrite;reflexivity.
Qed.

Theorem actual_post_store_trace_decomposition : forall settings capabilities context generation control memory store_control store_memory after_store stored_memory
 final final_memory event P state index,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->control_views P control ->
 collective_settings state=settings ->collective_capabilities state=capabilities ->collective_memory state=memory ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)control memory store_control store_memory ->
 step_thread(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)store_control store_memory=Returned(after_store,stored_memory)->
 thread_access(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)store_control store_memory=Returned(Some event)->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)after_store stored_memory final final_memory ->
 exists prefix prefix_events suffix suffix_events,
 run_trace prefix state=Returned(nonwaiting_update state index context generation store_control store_memory,prefix_events)/\
 traced_action(AdvanceThread index)(nonwaiting_update state index context generation store_control store_memory)=
  Returned(nonwaiting_update state index context generation after_store stored_memory,[MemoryEvent event])/\
 run_trace suffix(nonwaiting_update state index context generation after_store stored_memory)=
  Returned(nonwaiting_update state index context generation final final_memory,suffix_events)/\
 run_trace(prefix++AdvanceThread index::suffix)state=
  Returned(nonwaiting_update state index context generation final final_memory,prefix_events++MemoryEvent event::suffix_events).
Proof.
 intros settings capabilities context generation control memory store_control store_memory after_store stored_memory final final_memory event P state index
 Context Views Settings Capabilities Memory Selected Prefix Store Event Suffix.
 assert(StoreViews:control_views P store_control)by(eapply thread_execution_views;[exact Prefix|exact Views]).
 assert(AfterViews:control_views P after_store)by(eapply step_thread_views;[exact StoreViews|exact Store]).
 destruct(nonwaiting_thread_execution_collective_embed settings capabilities context generation control memory store_control store_memory
  Prefix P Context Views state index Settings Capabilities Memory Selected)as[prefix[prefix_events Before]].
 assert(Stored:traced_action(AdvanceThread index)(nonwaiting_update state index context generation store_control store_memory)=
  Returned(nonwaiting_update state index context generation after_store stored_memory,[MemoryEvent event])).
 { pose proof(actual_nonwaiting_step_collective_embed settings capabilities context generation store_control store_memory after_store stored_memory(Some event)P
   (nonwaiting_update state index context generation store_control store_memory)index Context StoreViews
   Settings Capabilities eq_refl( replace_collective_lookup _ _ _ _ Selected)Store Event)as Advance.
   unfold nonwaiting_update in Advance;cbn[with_collective collective_threads collective_publications]in Advance;
   rewrite replace_collective_overwrite in Advance;exact Advance. }
 destruct(nonwaiting_thread_execution_collective_embed settings capabilities context generation after_store stored_memory final final_memory
  Suffix P Context AfterViews(nonwaiting_update state index context generation after_store stored_memory)index
  Settings Capabilities eq_refl(replace_collective_lookup _ _ _ _ Selected))as[suffix[suffix_events After]].
 unfold nonwaiting_update in After;cbn[with_collective collective_threads collective_publications]in After;
 rewrite replace_collective_overwrite in After.
 change(run_trace suffix(nonwaiting_update state index context generation after_store stored_memory)=
  Returned(nonwaiting_update state index context generation final final_memory,suffix_events))in After.
 exists prefix,prefix_events,suffix,suffix_events;split;[exact Before|];split;[exact Stored|];split;[exact After|].
 rewrite run_trace_append,Before;cbn[bind_execution].
 change(bind_execution
  (bind_execution(traced_action(AdvanceThread index)(nonwaiting_update state index context generation store_control store_memory))
   (fun '(next,first)=>bind_execution(run_trace suffix next)(fun '(last,later)=>Returned(last,first++later))))
  (fun '(last,later)=>Returned(last,prefix_events++later))=
  Returned(nonwaiting_update state index context generation final final_memory,prefix_events++MemoryEvent event::suffix_events)).
 rewrite Stored;cbn[bind_execution];rewrite After;reflexivity.
Qed.

Theorem actual_post_execution_has_complete_equivalent_schedule : forall initial
 (certificate:operational_source_certificate initial)state settings capabilities context generation control memory post_memory index P,
 reachable_collective initial state ->collective_settings state=settings ->collective_capabilities state=capabilities ->
 collective_memory state=memory ->nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->control_views P control ->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)control memory ThreadFinished post_memory ->
 exists post_schedule post_events middle completion completion_events final,
 run_trace post_schedule state=Returned(middle,post_events)/\
 middle=with_collective state(replace_collective index(nonwaiting_thread context generation ThreadFinished)(collective_threads state))
  post_memory(collective_publications state)/\
 run_trace completion middle=Returned(final,completion_events)/\collective_finished final/\
 reachable_collective initial final/\
 forall other_schedule other other_events,
 run_trace other_schedule initial=Returned(other,other_events)->collective_finished other->
 block_state_equiv final other.
Proof.
 intros initial certificate state settings capabilities context generation control memory post_memory index P
 Reach Settings Capabilities Memory Selected Context Views Post.
 destruct(nonwaiting_thread_execution_collective_embed settings capabilities context generation control memory ThreadFinished post_memory
  Post P Context Views state index Settings Capabilities Memory Selected)as[post_schedule[post_events Embedded]].
 set(middle:=with_collective state(replace_collective index(nonwaiting_thread context generation ThreadFinished)(collective_threads state))
  post_memory(collective_publications state)).
 assert(MiddleReach:reachable_collective initial middle)by(eapply run_trace_reachable;[exact Reach|exact Embedded]).
 destruct(progress_complete_run_exists initial(operational_progress_certificate initial certificate)middle MiddleReach)
  as[completion[final[completion_events[Complete[Finished Bound]]]]].
 assert(FinalReach:reachable_collective initial final)by(eapply run_trace_reachable;[exact MiddleReach|exact Complete]).
 exists post_schedule,post_events,middle,completion,completion_events,final.
 split;[exact Embedded|];split;[reflexivity|];split;[exact Complete|];split;[exact Finished|];split;[exact FinalReach|].
 intros other_schedule other other_events Other OtherFinished.
 eapply(admitted_finished_prefixes_equivalent initial certificate);[exact FinalReach|exact Finished| |exact OtherFinished].
 eapply run_trace_reachable;[constructor|exact Other].
Qed.
