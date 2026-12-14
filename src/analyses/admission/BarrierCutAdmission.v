(** Source admission supplies a complete ordinary prefix to the next common
    barrier. Nested loops and stores use the existing structural progress law. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat Arith.Wf_nat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress
 CollectiveRank OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import collective.SingleBarrierControl collective.CollectivePostReplay collective.CollectiveThreadExecution collective.CollectivePoolExecution collective.OrdinaryCollectiveReplay admission.MappedCollectiveAdmission.
Import ListNotations.

Theorem admitted_before_barrier_cut:forall initial(certificate:operational_source_certificate initial)state settings capabilities
 context generation control operation following index,
 reachable_collective initial state->collective_settings state=settings->collective_capabilities state=capabilities->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 single_barrier_before operation following control->exists environment final,
 let cut:=ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)environment FinishThread in
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
 control(collective_memory state)cut final/\exists schedule events,
 run_trace schedule state=Returned(nonwaiting_update state index context generation cut final,events)/\
 reachable_collective initial(nonwaiting_update state index context generation cut final).
Proof.
 intros initial certificate.
 set(progress:=operational_progress_certificate initial certificate).
 assert(Complete:forall bound state,(progress_variant initial progress state<=bound)%nat->forall settings capabilities context generation control operation following index,
 reachable_collective initial state->collective_settings state=settings->collective_capabilities state=capabilities->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 single_barrier_before operation following control->exists environment final,
 let cut:=ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)environment FinishThread in
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
 control(collective_memory state)cut final/\exists schedule events,
 run_trace schedule state=Returned(nonwaiting_update state index context generation cut final,events)/\
 reachable_collective initial(nonwaiting_update state index context generation cut final)).
 { intros bound;induction bound as[bound IH]using lt_wf_ind;intros state Bound settings capabilities context generation control operation following index
 Reach Settings Capabilities Context Selected Before.
   destruct(ordinary_control_headb control)eqn:Head.
   - destruct(source_local_safety initial certificate state Reach index(nonwaiting_thread context generation control)Selected eq_refl
     (single_barrier_before_unfinished _ _ _ Before))as[active[written Collective]].
     rewrite Settings,Capabilities, (ordinary_nonwaiting_collective_step _ _ _ _ _ _ Context Head)in Collective.
     destruct(step_thread(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
       control(collective_memory state))as[[next after]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Collective;try discriminate.
     injection Collective as <- <-.
     destruct(step_thread_access_exists _ _ _ _ _ _ _ Step)as[observation Access].
     assert(Advance:traced_action(AdvanceThread index)state=Returned
      (nonwaiting_update state index context generation next after,observation_events observation)).
     { apply traced_advance_construct with(thread:=nonwaiting_thread context generation control);[exact Selected| |].
       - rewrite Settings,Capabilities;eapply successful_nonwaiting_collective_step;[exact Context|exact Step].
       - unfold collective_access;rewrite Settings;exact Access. }
     set(middle:=nonwaiting_update state index context generation next after).
     assert(Ready:reachable_collective initial middle)by(eapply ReachAction;[exact Reach|exact Advance]).
     assert(Drop:(progress_variant initial progress middle<bound)%nat).
     { pose proof(progress_decreases initial progress _ _ _ _ Reach Advance)as Strict;fold middle in Strict;lia. }
     assert(NextBefore:single_barrier_before operation following next).
     { eapply single_barrier_before_step;[exact Before|exact Step]. }
     destruct(IH _ Drop middle(Nat.le_refl _)settings capabilities context generation next operation following index Ready Settings Capabilities Context
       ltac:(unfold middle,nonwaiting_update;cbn[with_collective collective_threads];eapply replace_collective_lookup;exact Selected)NextBefore)
       as[environment[final[Run[schedule[events[Trace FinalReach]]]]]].
     exists environment,final;split.
     + eapply thread_execution_step;[exact Step|exact Run].
     + assert(Last:nonwaiting_update middle index context generation
       (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)environment FinishThread)final=
       nonwaiting_update state index context generation
       (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)environment FinishThread)final).
       { unfold middle,nonwaiting_update;cbn[with_collective collective_threads collective_memory collective_publications];rewrite replace_collective_overwrite;reflexivity. }
       exists(AdvanceThread index::schedule),(observation_events observation++events);split.
       * cbn[run_trace];rewrite Advance;cbn[bind_execution];fold middle;rewrite Trace;cbn[bind_execution];rewrite Last;reflexivity.
       * rewrite<-Last;exact FinalReach.
   - destruct control as[expected types body environment rest|];[|discriminate].
     destruct body as[kind ids|instruction tail];[discriminate|];destruct instruction;cbn[ordinary_control_headb]in Head;try discriminate.
     destruct(single_barrier_before_arrival _ _ _ _ _ _ _ _ _ Before)as[Operation[Operands[Following[Expected[Types Rest]]]]];subst.
     exists environment,(collective_memory state);split;[constructor|].
     exists[],[];assert(Same:nonwaiting_update state index context generation
       (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)environment FinishThread)(collective_memory state)=state).
     { unfold nonwaiting_update;rewrite(replace_collective_same _ _ _ Selected),with_collective_same;reflexivity. }
     rewrite Same;split;[reflexivity|exact Reach]. }
 intros state settings capabilities context generation control operation following index Reach Settings Capabilities Context Selected Before.
 eapply Complete with(bound:=progress_variant initial progress state);[apply Nat.le_refl|exact Reach|exact Settings|exact Capabilities|exact Context|exact Selected|exact Before].
Qed.

Definition before_barrier_entry settings operation following thread:Prop:=exists context generation control,
 thread=nonwaiting_thread context generation control/\
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt/\single_barrier_before operation following control.
Definition admitted_barrier_cut_pair initial settings operation following original staged:Prop:=
 exists state index context generation control environment final,
 reachable_collective initial state/\collective_settings state=settings/\
 original=nonwaiting_thread context generation control/\
 staged=nonwaiting_thread context generation(ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)environment FinishThread)/\
 nth_error(collective_threads state)index=Some original/\
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
 control(collective_memory state)(ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)environment FinishThread)final.

Theorem admitted_pool_barrier_cut_suffix:forall initial(certificate:operational_source_certificate initial)settings operation following remaining,
 Forall(before_barrier_entry settings operation following)remaining->forall state completed,
 reachable_collective initial state->collective_settings state=settings->collective_threads state=completed++remaining->
 exists staged memory schedule events,
 Forall2(admitted_barrier_cut_pair initial settings operation following)remaining staged/\
 run_trace schedule state=Returned(with_collective state(completed++staged)memory(collective_publications state),events)/\
 reachable_collective initial(with_collective state(completed++staged)memory(collective_publications state)).
Proof.
 intros initial certificate settings operation following remaining Entries;induction Entries as[|thread remaining Entry Entries IH];
 intros state completed Reach Settings Threads.
 - exists[],(collective_memory state),[],[];split;[constructor|].
   assert(Same:with_collective state(completed++[])(collective_memory state)(collective_publications state)=state).
   { rewrite<-Threads;apply with_collective_same. }
   rewrite Same;split;[reflexivity|exact Reach].
 - destruct Entry as[context[generation[control[Equal[Context Before]]]]];subst thread.
   assert(Selected:nth_error(collective_threads state)(length completed)=Some(nonwaiting_thread context generation control)).
   { rewrite Threads;apply nth_error_at_prefix. }
   destruct(admitted_before_barrier_cut initial certificate state settings(collective_capabilities state)context generation control operation following
     (length completed)Reach Settings eq_refl Context Selected Before)
     as[environment[final[Execution[first[first_events[Run Ready]]]]]].
   set(cut:=ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)environment FinishThread).
   set(next_thread:=nonwaiting_thread context generation cut).
   set(middle:=nonwaiting_update state(length completed)context generation cut final).
   fold cut in Run,Ready;fold middle in Run,Ready;
   assert(MiddleThreads:collective_threads middle=(completed++[next_thread])++remaining).
   { unfold middle,nonwaiting_update;cbn[with_collective collective_threads];rewrite Threads,replace_collective_at_prefix;rewrite<-app_assoc;reflexivity. }
   destruct(IH middle(completed++[next_thread])Ready Settings MiddleThreads)as[staged[memory[schedule[events[Pairs[Later LastReach]]]]]].
   assert(Last:with_collective middle((completed++[next_thread])++staged)memory(collective_publications middle)=
     with_collective state(completed++next_thread::staged)memory(collective_publications state)).
   { unfold middle,nonwaiting_update;cbn[with_collective collective_publications];rewrite<-app_assoc;reflexivity. }
   exists(next_thread::staged),memory,(first++schedule),(first_events++events);split.
   + constructor;[|exact Pairs].
     exists state,(length completed),context,generation,control,environment,final;
     split;[exact Reach|];split;[exact Settings|];split;[reflexivity|];split;[reflexivity|];split;[exact Selected|exact Execution].
   + split.
     * rewrite run_trace_append,Run;cbn[bind_execution];fold middle;rewrite Later;cbn[bind_execution];rewrite Last;reflexivity.
     * rewrite<-Last;exact LastReach.
Qed.
Theorem admitted_complete_pool_barrier_cut:forall initial(certificate:operational_source_certificate initial)state operation following,
 reachable_collective initial state->Forall(before_barrier_entry(collective_settings state)operation following)(collective_threads state)->
 exists staged memory schedule events,
 Forall2(admitted_barrier_cut_pair initial(collective_settings state)operation following)(collective_threads state)staged/\
 run_trace schedule state=Returned(with_collective state staged memory(collective_publications state),events)/\
 reachable_collective initial(with_collective state staged memory(collective_publications state)).
Proof.
 intros initial certificate state operation following Reach Entries.
 exact(admitted_pool_barrier_cut_suffix initial certificate(collective_settings state)operation following _ Entries state[]Reach eq_refl eq_refl).
Qed.
