(** Two complete barrier-free participant pools execute through the same
    successive whole memories. Each real boundary and event trace is retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryTotality LaunchContext ThreadStep ThreadCorrespondence
 Interleaving Barrier Trace Progress PhaseAdmission CompactParticipants FixedViews SingleThread OperationalCommutation.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import base.LaunchInitialization collective.CollectiveThreadExecution collective.CollectivePoolExecution.
Import ListNotations.
Definition completed_pool_threads contexts:=map(fun context=>single_thread context ThreadFinished)contexts.

Theorem paired_finite_pool_complete_memory : forall remaining settings capabilities before after environment base,
 control_views descriptor_injective(initial_thread_control before environment)->
 control_views descriptor_injective(initial_thread_control after environment)->
 Forall(fun context=>check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt)remaining->
 (forall context,In context remaining->forall memory,memory_initialized_extension base memory->
  exists first_fuel second_fuel final,
  eval_region_in_context first_fuel(launch_index_width(settings_limits settings))(settings_memory settings)
   (PhysicalContext(settings_limits settings)context)ReturnExit[]before environment memory=Returned([],final)/\
  eval_region_in_context second_fuel(launch_index_width(settings_limits settings))(settings_memory settings)
   (PhysicalContext(settings_limits settings)context)ReturnExit[]after environment memory=Returned([],final)/\
  memory_initialized_extension base final)->
 forall first second prefix memory,
 collective_settings first=settings->collective_settings second=settings->
 collective_capabilities first=capabilities->collective_capabilities second=capabilities->
 collective_memory first=memory->collective_memory second=memory->memory_initialized_extension base memory->
 collective_threads first=prefix++initial_launch_threads remaining before environment->
 collective_threads second=prefix++initial_launch_threads remaining after environment->
 exists first_schedule first_events second_schedule second_events final,
 run_trace first_schedule first=Returned(with_collective first(prefix++completed_pool_threads remaining)final(collective_publications first),first_events)/\
 run_trace second_schedule second=Returned(with_collective second(prefix++completed_pool_threads remaining)final(collective_publications second),second_events)/\
 memory_initialized_extension base final.
Proof.
 intros remaining settings capabilities before after environment base BeforeViews AfterViews.
 induction remaining as[|context remaining IH];intros Bound Pair first second prefix memory FirstSettings SecondSettings FirstCaps SecondCaps FirstMemory SecondMemory Extension FirstThreads SecondThreads.
 - exists[],[],[],[],memory;cbn[completed_pool_threads initial_launch_threads]in FirstThreads,SecondThreads|-*.
   rewrite !app_nil_r in FirstThreads,SecondThreads|-*.
   split;[|split;[|exact Extension]];cbn[run_trace];
   [rewrite <-FirstThreads,<-FirstMemory,with_collective_same|rewrite <-SecondThreads,<-SecondMemory,with_collective_same];reflexivity.
 - inversion Bound as[|head tail ContextBound TailBound];subst head tail.
   destruct(Pair context ltac:(cbn;auto)memory Extension)as[first_fuel[second_fuel[written[FirstRun[SecondRun WrittenExtension]]]]].
   assert(FirstExecution:thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
    (initial_thread_control before environment)memory ThreadFinished written)
    by(eapply eval_region_thread_execution;[exact FirstRun|reflexivity]).
   assert(SecondExecution:thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
    (initial_thread_control after environment)memory ThreadFinished written)
    by(eapply eval_region_thread_execution;[exact SecondRun|reflexivity]).
   destruct(thread_execution_collective_embed settings capabilities context _ memory ThreadFinished written FirstExecution descriptor_injective ContextBound BeforeViews
    first(length prefix)FirstSettings FirstCaps FirstMemory ltac:(rewrite FirstThreads;apply nth_error_at_prefix))as[first_head_schedule[first_head_events FirstHead]].
   destruct(thread_execution_collective_embed settings capabilities context _ memory ThreadFinished written SecondExecution descriptor_injective ContextBound AfterViews
    second(length prefix)SecondSettings SecondCaps SecondMemory ltac:(rewrite SecondThreads;apply nth_error_at_prefix))as[second_head_schedule[second_head_events SecondHead]].
   rewrite FirstThreads in FirstHead;unfold initial_launch_threads in FirstHead;cbn[map]in FirstHead;rewrite replace_collective_at_prefix in FirstHead.
   rewrite SecondThreads in SecondHead;unfold initial_launch_threads in SecondHead;cbn[map]in SecondHead;rewrite replace_collective_at_prefix in SecondHead.
   set(first_middle:=with_collective first(prefix++single_thread context ThreadFinished::initial_launch_threads remaining before environment)written(collective_publications first)).
   set(second_middle:=with_collective second(prefix++single_thread context ThreadFinished::initial_launch_threads remaining after environment)written(collective_publications second)).
   assert(FirstMiddle:run_trace first_head_schedule first=Returned(first_middle,first_head_events))by exact FirstHead.
   assert(SecondMiddle:run_trace second_head_schedule second=Returned(second_middle,second_head_events))by exact SecondHead.
   assert(TailPair:forall next,In next remaining->forall current,memory_initialized_extension base current->
    exists first_fuel second_fuel final,
     eval_region_in_context first_fuel(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)next)ReturnExit[]before environment current=Returned([],final)/\
     eval_region_in_context second_fuel(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)next)ReturnExit[]after environment current=Returned([],final)/\
     memory_initialized_extension base final).
   { intros next Inside current Current;apply Pair;[cbn;auto|exact Current]. }
   destruct(IH TailBound TailPair first_middle second_middle(prefix++[single_thread context ThreadFinished])written
    FirstSettings SecondSettings FirstCaps SecondCaps eq_refl eq_refl WrittenExtension
    ltac:(unfold first_middle;cbn[with_collective collective_threads];rewrite <-app_assoc;reflexivity)
    ltac:(unfold second_middle;cbn[with_collective collective_threads];rewrite <-app_assoc;reflexivity))
    as[first_tail_schedule[first_tail_events[second_tail_schedule[second_tail_events[final[FirstTail[SecondTail FinalExtension]]]]]]].
   exists(first_head_schedule++first_tail_schedule),(first_head_events++first_tail_events),
    (second_head_schedule++second_tail_schedule),(second_head_events++second_tail_events),final.
   split;[|split;[|exact FinalExtension]].
   + rewrite run_trace_append,FirstMiddle;cbn[bind_execution];rewrite FirstTail;cbn[bind_execution].
     unfold first_middle;cbn[with_collective collective_publications];rewrite with_collective_overwrite.
     rewrite <-app_assoc;reflexivity.
   + rewrite run_trace_append,SecondMiddle;cbn[bind_execution];rewrite SecondTail;cbn[bind_execution].
     unfold second_middle;cbn[with_collective collective_publications];rewrite with_collective_overwrite.
     rewrite <-app_assoc;reflexivity.
Qed.

Theorem paired_initial_launches_complete_with_same_memory : forall contexts settings capabilities before after environment base,
 control_views descriptor_injective(initial_thread_control before environment)->
 control_views descriptor_injective(initial_thread_control after environment)->
 Forall(fun context=>check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt)contexts->
 (forall context,In context contexts->forall memory,memory_initialized_extension base memory->
  exists first_fuel second_fuel final,
  eval_region_in_context first_fuel(launch_index_width(settings_limits settings))(settings_memory settings)
   (PhysicalContext(settings_limits settings)context)ReturnExit[]before environment memory=Returned([],final)/\
  eval_region_in_context second_fuel(launch_index_width(settings_limits settings))(settings_memory settings)
   (PhysicalContext(settings_limits settings)context)ReturnExit[]after environment memory=Returned([],final)/\
  memory_initialized_extension base final)->
 exists first_schedule first_events first_final second_schedule second_events second_final,
 run_trace first_schedule(initial_launch_state settings capabilities contexts before environment base)=Returned(first_final,first_events)/\
 collective_finished first_final/\
 run_trace second_schedule(initial_launch_state settings capabilities contexts after environment base)=Returned(second_final,second_events)/\
 collective_finished second_final/\collective_memory first_final=collective_memory second_final.
Proof.
 intros contexts settings capabilities before after environment base BeforeViews AfterViews Bound Pair.
 destruct(paired_finite_pool_complete_memory contexts settings capabilities before after environment base BeforeViews AfterViews Bound Pair
  (initial_launch_state settings capabilities contexts before environment base)(initial_launch_state settings capabilities contexts after environment base)
  []base eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl(memory_initialized_extension_refl _)eq_refl eq_refl)
  as[first_schedule[first_events[second_schedule[second_events[final[First[Second Extension]]]]]]].
 exists first_schedule,first_events,
  (with_collective(initial_launch_state settings capabilities contexts before environment base)(completed_pool_threads contexts)final[]),
  second_schedule,second_events,
  (with_collective(initial_launch_state settings capabilities contexts after environment base)(completed_pool_threads contexts)final[]).
 split;[exact First|];split;[|split;[exact Second|];split;[|reflexivity]].
 all:unfold collective_finished;cbn[with_collective collective_threads app];unfold completed_pool_threads;
 apply Forall_forall;intros thread Member;apply in_map_iff in Member as[context[<- Inside]];split;reflexivity.
Qed.
