(** Successful ordinary prefixes embed in the collective machine.
    A prefix can end at a barrier. The barrier arrival is a separate collective
    transition and is never executed by the ordinary evaluator. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving
 Barrier Trace OperationalCommutation.
From Kcert.Analyses Require Import collective.CollectiveThreadExecution.
From Kcert.Analyses Require Import collective.CollectivePostReplay.
Import ListNotations.

Definition ordinary_control_headb control:=match control with
 |ThreadRunning _ _ (RegionDo(BarrierInstruction _ _)_)_ _=>false|_=>true end.
Lemma successful_thread_step_has_ordinary_head:forall iw cfg context control memory next final,
 step_thread iw cfg context control memory=Returned(next,final)->ordinary_control_headb control=true.
Proof.
 intros iw cfg context control memory next final Step.
 destruct control as[expected types region env continuation|];[|reflexivity].
 destruct region as[kind ids|instruction following];[reflexivity|].
 destruct instruction;try reflexivity.
 unfold step_thread in Step;destruct(check_execution_context iw context)as[[]|reason| |reason|reason];
 cbn[bind_execution]in Step;try discriminate.
 unfold eval_instruction_in_context in Step;destruct(check_execution_context iw context)as[[]|reason| |reason|reason];
 cbn[bind_execution]in Step;discriminate.
Qed.
Lemma ordinary_nonwaiting_collective_step:forall settings capabilities context generation control memory,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
 ordinary_control_headb control=true ->
 step_collective_thread settings capabilities(nonwaiting_thread context generation control)memory=
 bind_execution(step_thread(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)control memory)
  (fun '(next,final)=>Returned(nonwaiting_thread context generation next,final)).
Proof.
 intros settings capabilities context generation control memory Context Head.
 unfold step_collective_thread;cbn[nonwaiting_thread collective_thread thread_context collective_wait thread_state].
 rewrite Context;cbn[bind_execution].
 destruct control as[expected types region env continuation|];[|reflexivity].
 destruct region as[kind ids|instruction following];[reflexivity|].
 destruct instruction;try reflexivity;discriminate.
Qed.
Theorem successful_nonwaiting_collective_step:forall settings capabilities context generation control memory next final,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
 step_thread(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)control memory=Returned(next,final)->
 step_collective_thread settings capabilities(nonwaiting_thread context generation control)memory=
 Returned(nonwaiting_thread context generation next,final).
Proof.
 intros settings capabilities context generation control memory next final Context Step.
 rewrite(ordinary_nonwaiting_collective_step settings capabilities context generation control memory Context
  (successful_thread_step_has_ordinary_head _ _ _ _ _ _ _ Step)),Step;reflexivity.
Qed.
Theorem ordinary_thread_execution_collective_embed:forall settings capabilities context generation control memory final final_memory,
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)control memory final final_memory ->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->forall state index,
 collective_settings state=settings ->collective_capabilities state=capabilities ->collective_memory state=memory ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 exists schedule events,run_trace schedule state=Returned(nonwaiting_update state index context generation final final_memory,events).
Proof.
 intros settings capabilities context generation control memory final final_memory Run;induction Run;
 intros Context state index Settings Capabilities Memory Selected.
 - exists [],[];unfold nonwaiting_update;cbn[run_trace];rewrite(replace_collective_same _ _ _ Selected),<-Memory,with_collective_same;reflexivity.
 - destruct(step_thread_access_exists _ _ _ _ _ _ _ H)as[observation Observed].
   assert(Step:step_collective_thread settings capabilities(nonwaiting_thread context generation control)memory=
    Returned(nonwaiting_thread context generation middle,next_memory)).
   { eapply successful_nonwaiting_collective_step;[exact Context|exact H]. }
   assert(Advance:traced_action(AdvanceThread index)state=Returned(nonwaiting_update state index context generation middle next_memory,observation_events observation)).
   { apply traced_advance_construct with(thread:=nonwaiting_thread context generation control);[exact Selected| |].
     - rewrite Settings,Capabilities,Memory;exact Step.
     - unfold collective_access;rewrite Settings,Memory;exact Observed. }
   destruct(IHRun Context(nonwaiting_update state index context generation middle next_memory)index)
   as[schedule[events Later]];try assumption;try reflexivity.
   + eapply replace_collective_lookup;exact Selected.
   + exists(AdvanceThread index::schedule),(observation_events observation++events).
     cbn[run_trace];rewrite Advance;cbn[bind_execution];rewrite Later;cbn[bind_execution].
     unfold nonwaiting_update;cbn[with_collective collective_threads collective_publications];rewrite replace_collective_overwrite;reflexivity.
Qed.
