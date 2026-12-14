(** Source admission and a shared local transformation law construct complete
    launch prefixes in order. Each path starts at the previous path's memory. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress FixedViews OperationalConfluence.
From Kcert.Analyses Require Import admission.StructuredPrefixAdmission collective.CollectivePostReplay collective.CollectivePoolExecution prefix.InferredPrefixTrail prefix.PendingPrefixInitialization scheduling.ThreadFragmentContext scheduling.ScopedObservedPaths collective.ObservedPrefixCollective collective.SourceAlignedPrefixPool fusion.FusedLaunchInitialization.
Import ListNotations.
Definition complete_prefix_frame operation following:thread_fragment_context:={|
 fragment_outer_exit:=ReturnExit;fragment_outer_types:=[];
 fragment_outer_suffix:=RegionDo(BarrierInstruction operation[])following;fragment_outer_continuation:=FinishThread|}.
Definition source_prefix_thread instructions operation following context env :=
 nonwaiting_thread context 0(ThreadRunning ReturnExit[]
 (fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)instructions)env FinishThread).
Definition initial_prefix_source_entry settings instructions operation following(P:runtime_environment->Prop)thread:=
 exists context env,thread=source_prefix_thread instructions operation following context env /\
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt /\ P env.
Definition local_prefix_plan limits instructions context env local:prefix_initialization_entry:={|
 prefix_execution_context:=PhysicalContext limits context;
 prefix_initial_control:=ThreadRunning YieldExit[](fold_right RegionDo(RegionEnd YieldExit[])instructions)env FinishThread;
 prefix_terminal_control:=ThreadRunning YieldExit[](RegionEnd YieldExit[])local FinishThread|}.
Definition matching_prefix_entries settings source_instructions candidate_instructions(P:runtime_environment->Prop)first second:=
 exists context env local,
 first=local_prefix_plan(settings_limits settings)source_instructions context env local /\
 second=local_prefix_plan(settings_limits settings)candidate_instructions context env local /\
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt /\ P env.

Definition contextual_prefix_source_entry settings instructions operation following(P:launch_context->runtime_environment->Prop)thread:=
 exists context env,thread=source_prefix_thread instructions operation following context env/\
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt/\P context env.

Section ContextualInitialization.
Variable settings:interleaving_settings.
Variable source_instructions candidate_instructions:list structured_instruction.
Variable operation:barrier_operation.
Variable following:structured_region.
Variable P:launch_context->runtime_environment->Prop.
Variable fallback:launch_context.
Variable initial:barrier_state.
Variable certificate:operational_source_certificate initial.
Hypothesis Fixed:fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])source_instructions)=true.
Hypothesis Local:forall state context env index fuel final,
 reachable_collective initial state->collective_settings state=settings->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->P context env->
 nth_error(collective_threads state)index=Some(source_prefix_thread source_instructions operation following context env)->
 eval_region_in_context fuel(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)ReturnExit[]
 (fold_right RegionDo(RegionEnd ReturnExit[])source_instructions)env(collective_memory state)=Returned([],final)->
 exists local source_events candidate_events,
 write_trail candidate_events=write_trail source_events /\
 observed_thread_path(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)
 (prefix_initial_control(local_prefix_plan(settings_limits settings)source_instructions context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits settings)source_instructions context env local))final source_events /\
 observed_thread_path(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)
 (prefix_initial_control(local_prefix_plan(settings_limits settings)candidate_instructions context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits settings)candidate_instructions context env local))final candidate_events.

Theorem contextual_admitted_matched_prefix_initialization : forall remaining,
 Forall(contextual_prefix_source_entry settings source_instructions operation following P)remaining->forall state completed,
 reachable_collective initial state->collective_settings state=settings->collective_threads state=completed++remaining->
 exists source_plans candidate_plans final source_trails candidate_trails,
 observed_prefix_initialization(launch_index_width(settings_limits settings))(settings_memory settings)source_plans
 (collective_memory state)final source_trails /\
 observed_prefix_initialization(launch_index_width(settings_limits settings))(settings_memory settings)candidate_plans
 (collective_memory state)final candidate_trails /\
 prefix_store_trails_equal candidate_trails source_trails /\
 Forall2(matching_prefix_entries settings source_instructions candidate_instructions(fun env=>exists context,P context env))source_plans candidate_plans /\
 remaining=map(prefix_scope_thread(complete_prefix_frame operation following))(map(prefix_initial_thread
 fallback 0)source_plans).
Proof.
 intros remaining Entries;induction Entries;intros state completed Reach Settings Threads.
 - exists[],[],(collective_memory state),[],[];repeat split;constructor.
 - destruct H as[context[env[Head[Bound Env]]]];subst x.
   assert(Selected:nth_error(collective_threads state)(length completed)=
   Some(source_prefix_thread source_instructions operation following context env)).
   { rewrite Threads;apply nth_error_at_prefix. }
   destruct(admitted_structured_barrier_prefix initial certificate state settings(collective_capabilities state)context 0
   source_instructions env operation following(length completed)Reach Settings eq_refl Bound Fixed Selected)
   as[ignored_local[final[fuel[ignored_schedule[ignored_events[Execute Rest]]]]]].
   destruct(Local state context env(length completed)fuel final Reach Settings Bound Env Selected Execute)
   as[local[source_events[candidate_events[Writes[Source Candidate]]]]].
   pose(first:=local_prefix_plan(settings_limits settings)source_instructions context env local).
   pose(second:=local_prefix_plan(settings_limits settings)candidate_instructions context env local).
   assert(Embedded:observed_thread_path(launch_index_width(settings_limits settings))(settings_memory settings)
   (PhysicalContext(settings_limits settings)context)
   (ThreadRunning ReturnExit[](fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)source_instructions)env FinishThread)
   (collective_memory state)(ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)local FinishThread)final source_events).
   { pose proof(observed_path_fragment _ _ _ _ _ _ _ _ Source ltac:(discriminate)(complete_prefix_frame operation following))as Path.
     cbn[local_prefix_plan prefix_initial_control prefix_terminal_control fragment_control complete_prefix_frame]in Path.
     rewrite fragment_replace_end_prefix in Path;exact Path. }
   destruct(observed_ordinary_prefix_collective settings(collective_capabilities state)context 0 _ _ _ _ _ Embedded Bound state
   (length completed)Settings eq_refl eq_refl Selected)as[schedule Run].
   pose(next:=nonwaiting_update state(length completed)context 0
   (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)local FinishThread)final).
   assert(NextThreads:collective_threads next=
   (completed++[nonwaiting_thread context 0(ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)local FinishThread)])++l).
   { unfold next,nonwaiting_update;cbn[with_collective collective_threads];rewrite Threads,replace_collective_at_prefix,<-app_assoc;reflexivity. }
   destruct(IHEntries next _ ltac:(eapply run_trace_reachable;[exact Reach|exact Run])Settings NextThreads)
   as[source_plans[candidate_plans[last[source_trails[candidate_trails[SourcePaths[CandidatePaths[Equal[Pairs Initials]]]]]]]]].
   exists(first::source_plans),(second::candidate_plans),last,(source_events::source_trails),(candidate_events::candidate_trails).
   split;[econstructor;[exact Source|exact SourcePaths]|].
   split;[econstructor;[exact Candidate|exact CandidatePaths]|].
   split;[constructor;assumption|].
   split;[constructor;[exists context,env,local;repeat split;try assumption;try reflexivity;exists context;exact Env|exact Pairs]|].
   cbn[map];rewrite<-Initials;f_equal.
   unfold first,local_prefix_plan,prefix_scope_thread,prefix_initial_thread,complete_prefix_frame,source_prefix_thread;cbn.
   rewrite fragment_replace_end_prefix;reflexivity.
Qed.
End ContextualInitialization.

(** Context-independent entries are the special case [fun _ env=>P env]. *)
Section Initialization.
Variable settings:interleaving_settings.
Variable source_instructions candidate_instructions:list structured_instruction.
Variable operation:barrier_operation.
Variable following:structured_region.
Variable P:runtime_environment->Prop.
Variable fallback:launch_context.
Variable initial:barrier_state.
Variable certificate:operational_source_certificate initial.
Hypothesis Fixed:fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])source_instructions)=true.
Hypothesis Local:forall state context env index fuel final,
 reachable_collective initial state->collective_settings state=settings->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->P env->
 nth_error(collective_threads state)index=Some(source_prefix_thread source_instructions operation following context env)->
 eval_region_in_context fuel(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)ReturnExit[]
 (fold_right RegionDo(RegionEnd ReturnExit[])source_instructions)env(collective_memory state)=Returned([],final)->
 exists local source_events candidate_events,
 write_trail candidate_events=write_trail source_events /\
 observed_thread_path(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)
 (prefix_initial_control(local_prefix_plan(settings_limits settings)source_instructions context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits settings)source_instructions context env local))final source_events /\
 observed_thread_path(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)
 (prefix_initial_control(local_prefix_plan(settings_limits settings)candidate_instructions context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits settings)candidate_instructions context env local))final candidate_events.

Theorem admitted_matched_prefix_initialization : forall remaining,
 Forall(initial_prefix_source_entry settings source_instructions operation following P)remaining->forall state completed,
 reachable_collective initial state->collective_settings state=settings->collective_threads state=completed++remaining->
 exists source_plans candidate_plans final source_trails candidate_trails,
 observed_prefix_initialization(launch_index_width(settings_limits settings))(settings_memory settings)source_plans
 (collective_memory state)final source_trails /\
 observed_prefix_initialization(launch_index_width(settings_limits settings))(settings_memory settings)candidate_plans
 (collective_memory state)final candidate_trails /\
 prefix_store_trails_equal candidate_trails source_trails /\
 Forall2(matching_prefix_entries settings source_instructions candidate_instructions P)source_plans candidate_plans /\
 remaining=map(prefix_scope_thread(complete_prefix_frame operation following))(map(prefix_initial_thread
 fallback 0)source_plans).
Proof.
 intros remaining Entries state completed Reach Settings Threads.
 destruct(contextual_admitted_matched_prefix_initialization settings source_instructions candidate_instructions operation following
 (fun _ env=>P env)fallback initial certificate Fixed Local remaining Entries state completed Reach Settings Threads)
 as[source_plans[candidate_plans[final[source_trails[candidate_trails[SourcePaths[CandidatePaths[Equal[Pairs Initials]]]]]]]]].
 exists source_plans,candidate_plans,final,source_trails,candidate_trails.
 refine(conj SourcePaths(conj CandidatePaths(conj Equal(conj _ Initials)))).
 eapply Forall2_impl;[|exact Pairs].
 intros first second[context[env[local[First[Second[Bound[ignored Env]]]]]]].
 exists context,env,local;repeat split;assumption.
Qed.
End Initialization.
