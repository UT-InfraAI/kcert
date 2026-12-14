(** Actual prefix trails give an actual collective trace with the same events. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace OperationalCommutation.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail collective.CollectivePostReplay collective.CollectiveThreadExecution collective.OrdinaryCollectiveReplay.
Import ListNotations.

Theorem observed_ordinary_prefix_collective:forall settings capabilities context generation control memory final last events,
 observed_thread_path(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)control memory final last events->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->forall state index,
 collective_settings state=settings->collective_capabilities state=capabilities->collective_memory state=memory->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 exists schedule,run_trace schedule state=Returned(nonwaiting_update state index context generation final last,map MemoryEvent events).
Proof.
 intros settings capabilities context generation control memory final last events Path;induction Path;
 intros Context state index Settings Capabilities Memory Selected.
 - exists[];unfold nonwaiting_update;cbn[run_trace map];rewrite(replace_collective_same _ _ _ Selected),<-Memory,with_collective_same;reflexivity.
 - assert(Advance:traced_action(AdvanceThread index)state=Returned
    (nonwaiting_update state index context generation next after,observation_events observation)).
   { apply traced_advance_construct with(thread:=nonwaiting_thread context generation control);[exact Selected| |].
     - rewrite Settings,Capabilities,Memory;eapply successful_nonwaiting_collective_step;[exact Context|exact H].
     - unfold collective_access;rewrite Settings,Memory;exact H0. }
   destruct(IHPath Context(nonwaiting_update state index context generation next after)index Settings Capabilities eq_refl
    ltac:(unfold nonwaiting_update;cbn[with_collective collective_threads];eapply replace_collective_lookup;exact Selected))as[schedule Later].
   exists(AdvanceThread index::schedule);cbn[run_trace];rewrite Advance;cbn[bind_execution];rewrite Later;cbn[bind_execution].
   unfold nonwaiting_update;cbn[with_collective collective_threads collective_publications];rewrite replace_collective_overwrite.
   destruct observation;reflexivity.
Qed.

From Kcert.Analyses Require Import prefix.PendingPrefixInitialization collective.CollectivePoolExecution.
Definition physical_prefix_entry settings entry:Prop:=exists context,
 prefix_execution_context entry=PhysicalContext(settings_limits settings)context/\
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt.
Definition prefix_initial_thread (fallback:launch_context) generation entry:=match prefix_execution_context entry with
 |PhysicalContext _ context=>nonwaiting_thread context generation(prefix_initial_control entry)
 |LogicalContext _=>nonwaiting_thread fallback generation(prefix_initial_control entry)end.
Definition prefix_final_thread (fallback:launch_context) generation entry:=match prefix_execution_context entry with
 |PhysicalContext _ context=>nonwaiting_thread context generation(prefix_terminal_control entry)
 |LogicalContext _=>nonwaiting_thread fallback generation(prefix_terminal_control entry)end.

Theorem observed_prefix_pool_collective:forall fallback settings capabilities generation plans memory final trails,
 observed_prefix_initialization(launch_index_width(settings_limits settings))(settings_memory settings)plans memory final trails->
 Forall(physical_prefix_entry settings)plans->forall state completed,
 collective_settings state=settings->collective_capabilities state=capabilities->collective_memory state=memory->
 collective_threads state=completed++map(prefix_initial_thread fallback generation)plans->
 exists schedule,run_trace schedule state=Returned
  (with_collective state(completed++map(prefix_final_thread fallback generation)plans)final(collective_publications state),map MemoryEvent(concat trails)).
Proof.
 intros fallback settings capabilities generation plans memory final trails Initialized;induction Initialized;
 intros Physical state completed Settings Capabilities Memory Threads.
 - exists[];cbn[map]in Threads;cbn[map concat run_trace];rewrite<-Threads,<-Memory,with_collective_same;reflexivity.
 - inversion Physical as[|entry0 entries0 Entry Entries];subst entry0 entries0.
   destruct Entry as[context[Execution Bound]].
   assert(Selected:nth_error(collective_threads state)(length completed)=Some(nonwaiting_thread context generation(prefix_initial_control entry))).
   { rewrite Threads;cbn[map];rewrite nth_error_at_prefix;unfold prefix_initial_thread;rewrite Execution;reflexivity. }
   rewrite Execution in H.
   destruct(observed_ordinary_prefix_collective settings capabilities context generation _ _ _ _ _ H Bound state(length completed)
    Settings Capabilities Memory Selected)as[first Before].
   set(staged:=nonwaiting_update state(length completed)context generation(prefix_terminal_control entry)middle).
   assert(MiddleThreads:collective_threads staged=
    (completed++[prefix_final_thread fallback generation entry])++map(prefix_initial_thread fallback generation)entries).
   { unfold staged,nonwaiting_update;cbn[with_collective collective_threads];rewrite Threads;cbn[map].
     rewrite replace_collective_at_prefix;unfold prefix_final_thread;rewrite Execution,<-app_assoc;reflexivity. }
   destruct(IHInitialized Entries staged(completed++[prefix_final_thread fallback generation entry])Settings Capabilities eq_refl MiddleThreads)
    as[rest Later].
   exists(first++rest);rewrite run_trace_append,Before;cbn[bind_execution];fold staged;rewrite Later;cbn[bind_execution].
   unfold staged,nonwaiting_update;cbn[with_collective collective_publications map concat].
   rewrite<-app_assoc,map_app;reflexivity.
Qed.
