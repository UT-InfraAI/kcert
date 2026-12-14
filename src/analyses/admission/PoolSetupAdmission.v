(** Execute pure source setup for the complete pool before member replay.
    Source admission supplies every setup step. Memory and publications stay
    unchanged, and the retained setup results serve both barrier phases. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress OperationalConfluence.
From Kcert.Analyses Require Import prefix.PurePrefix admission.PureSetupAdmission collective.CollectivePostReplay collective.CollectivePoolExecution collective.CollectiveThreadExecution.
Import ListNotations.

Definition pure_pool_setup_entry settings prefix following thread :=
 exists context generation expected types env rest,
 thread=nonwaiting_thread context generation(ThreadRunning expected types(fold_right RegionDo following prefix)env rest) /\
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt.

Definition pure_pool_setup_pair settings prefix following first second :=
 exists context generation expected types env rest local,
 first=nonwaiting_thread context generation(ThreadRunning expected types(fold_right RegionDo following prefix)env rest) /\
 second=nonwaiting_thread context generation(ThreadRunning expected types following local rest) /\
 eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)context)prefix env=Returned local.

Theorem admitted_pool_setup_suffix:forall initial(certificate:operational_source_certificate initial)prefix following settings,
 forallb pure_prefix_instruction prefix=true ->forall remaining,
 Forall(pure_pool_setup_entry settings prefix following)remaining ->forall state completed,
 reachable_collective initial state ->collective_settings state=settings ->collective_threads state=completed++remaining ->
 exists staged schedule,
 Forall2(pure_pool_setup_pair settings prefix following)remaining staged /\
 run_trace schedule state=Returned
 (with_collective state(completed++staged)(collective_memory state)(collective_publications state),[]) /\
 reachable_collective initial(with_collective state(completed++staged)(collective_memory state)(collective_publications state)).
Proof.
 intros initial certificate prefix following settings Pure remaining Entries.
 induction Entries as[|thread remaining Entry Entries IH];intros state completed Reach Settings Threads.
 - exists[],[];split;[constructor|].
   assert(Same:with_collective state(completed++[])(collective_memory state)(collective_publications state)=state).
   { rewrite<-Threads;apply with_collective_same. }
   rewrite Same;split;[reflexivity|exact Reach].
 - destruct Entry as[context[generation[expected[types[env[rest[Thread Context]]]]]]];subst thread.
   assert(Selected:nth_error(collective_threads state)(length completed)=Some
   (nonwaiting_thread context generation(ThreadRunning expected types(fold_right RegionDo following prefix)env rest))).
   { rewrite Threads;apply nth_error_at_prefix. }
   destruct(admitted_pure_setup_complete prefix initial certificate state settings(collective_capabilities state)
   context generation expected types following env rest(length completed)Reach Settings eq_refl Context Selected Pure)
   as[local[Setup[Run Ready]]].
   set(next_thread:=nonwaiting_thread context generation(ThreadRunning expected types following local rest)).
   set(middle:=nonwaiting_update state(length completed)context generation(ThreadRunning expected types following local rest)(collective_memory state)).
   assert(MiddleThreads:collective_threads middle=(completed++[next_thread])++remaining).
   { unfold middle,nonwaiting_update;cbn[with_collective collective_threads];rewrite Threads,replace_collective_at_prefix.
     rewrite<-app_assoc;reflexivity. }
   destruct(IH middle(completed++[next_thread])Ready Settings MiddleThreads)as[staged[schedule[Pairs[Later Final]]]].
   assert(Next:with_collective middle((completed++[next_thread])++staged)(collective_memory middle)(collective_publications middle)=
   with_collective state(completed++next_thread::staged)(collective_memory state)(collective_publications state)).
   { unfold middle,nonwaiting_update;cbn[with_collective collective_memory collective_publications];rewrite<-app_assoc;reflexivity. }
   exists(next_thread::staged),(repeat(AdvanceThread(length completed))(length prefix)++schedule);split.
   + constructor;[|exact Pairs];exists context,generation,expected,types,env,rest,local;repeat split;try reflexivity;exact Setup.
   + split.
     * rewrite run_trace_append,Run;cbn[bind_execution];fold middle;rewrite Later;cbn[bind_execution];rewrite Next;reflexivity.
     * rewrite<-Next;exact Final.
Qed.

Theorem admitted_complete_pool_setup:forall initial(certificate:operational_source_certificate initial)state prefix following,
 reachable_collective initial state ->forallb pure_prefix_instruction prefix=true ->
 Forall(pure_pool_setup_entry(collective_settings state)prefix following)(collective_threads state) ->
 exists staged schedule,
 Forall2(pure_pool_setup_pair(collective_settings state)prefix following)(collective_threads state)staged /\
 run_trace schedule state=Returned(with_collective state staged(collective_memory state)(collective_publications state),[]) /\
 reachable_collective initial(with_collective state staged(collective_memory state)(collective_publications state)).
Proof.
 intros initial certificate state prefix following Reach Pure Entries.
 exact(admitted_pool_setup_suffix initial certificate prefix following(collective_settings state)Pure _ Entries state[]Reach eq_refl eq_refl).
Qed.
