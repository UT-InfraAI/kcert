(** Source admission supplies structured evaluation witnesses for each prefix.
    The kernel supplies its checked syntax and caller contract. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress FixedViews OperationalConfluence.
From Kcert.Analyses Require Import admission.BarrierCutAdmission collective.SingleBarrierControl collective.CollectivePostReplay admission.MappedCollectiveAdmission.
From Kcert.Analyses Require Import collective.BarrierPrefixCompletion.
Import ListNotations.

Lemma fixed_prefix_before_barrier:forall instructions operation following,
 fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])instructions)=true->
 single_barrier_prefix operation following(fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)instructions).
Proof.
 induction instructions as[|instruction instructions IH];intros operation following Fixed;[constructor|].
 cbn[fold_right fixed_views_region]in Fixed;apply Bool.andb_true_iff in Fixed as[Head Tail].
 constructor;[exact Head|apply IH;exact Tail].
Qed.
Theorem admitted_structured_barrier_prefix:forall initial(certificate:operational_source_certificate initial)state settings capabilities
 context generation instructions env operation following index,
 reachable_collective initial state->collective_settings state=settings->collective_capabilities state=capabilities->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
 fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])instructions)=true->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation
  (ThreadRunning ReturnExit[](fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)instructions)env FinishThread))->
 exists local final fuel schedule events,
 eval_region_in_context fuel(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
  ReturnExit[](fold_right RegionDo(RegionEnd ReturnExit[])instructions)env(collective_memory state)=Returned([],final)/\
 run_trace schedule state=Returned(nonwaiting_update state index context generation
  (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)local FinishThread)final,events)/\
 reachable_collective initial(nonwaiting_update state index context generation
  (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)local FinishThread)final).
Proof.
 intros initial certificate state settings capabilities context generation instructions env operation following index
 Reach Settings Capabilities Bound Fixed Selected.
 destruct(admitted_before_barrier_cut initial certificate state settings capabilities context generation
  (ThreadRunning ReturnExit[](fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)instructions)env FinishThread)
  operation following index Reach Settings Capabilities Bound Selected
  ltac:(constructor;eapply fixed_prefix_before_barrier;exact Fixed))as[local[final[Run[schedule[events[Trace Ready]]]]]].
 destruct(actual_barrier_prefix_hierarchical _ _ _ _ _ _ _ _ _ _ ltac:(eapply bound_context_execution;exact Bound)Fixed Run)as[fuel Region].
 exists local,final,fuel,schedule,events;split;[exact Region|split;assumption].
Qed.

Definition structured_prefix_entry settings instructions operation following thread:Prop:=exists context generation env,
 thread=nonwaiting_thread context generation(ThreadRunning ReturnExit[]
  (fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)instructions)env FinishThread)/\
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt.
Definition admitted_structured_cut_pair initial settings instructions operation following original staged:Prop:=
 exists state index context generation env local final fuel,
 reachable_collective initial state/\collective_settings state=settings/\
 original=nonwaiting_thread context generation(ThreadRunning ReturnExit[]
  (fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)instructions)env FinishThread)/\
 staged=nonwaiting_thread context generation(ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)local FinishThread)/\
 nth_error(collective_threads state)index=Some original/\
 eval_region_in_context fuel(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
  ReturnExit[](fold_right RegionDo(RegionEnd ReturnExit[])instructions)env(collective_memory state)=Returned([],final).

Lemma admitted_barrier_pair_structured:forall initial settings instructions operation following original staged,
 fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])instructions)=true->
 structured_prefix_entry settings instructions operation following original->
 admitted_barrier_cut_pair initial settings operation following original staged->
 admitted_structured_cut_pair initial settings instructions operation following original staged.
Proof.
 intros initial settings instructions operation following original staged Fixed
 [context[generation[env[Original Bound]]]]
 [state[index[other[other_generation[control[local[final[Reach[Settings[Equal[Staged[Selected Run]]]]]]]]]]]].
 rewrite Original in Equal;injection Equal as Context Generation Control;subst other other_generation control.
 destruct(actual_barrier_prefix_hierarchical _ _ _ _ _ _ _ _ _ _ ltac:(eapply bound_context_execution;exact Bound)Fixed Run)as[fuel Region].
 exists state,index,context,generation,env,local,final,fuel.
 split;[exact Reach|];split;[exact Settings|];split;[exact Original|];split;[exact Staged|];split;assumption.
Qed.
Theorem admitted_complete_pool_structured_cut:forall initial(certificate:operational_source_certificate initial)state instructions operation following,
 reachable_collective initial state->fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])instructions)=true->
 Forall(structured_prefix_entry(collective_settings state)instructions operation following)(collective_threads state)->
 exists staged memory schedule events,
 Forall2(admitted_structured_cut_pair initial(collective_settings state)instructions operation following)(collective_threads state)staged/\
 run_trace schedule state=Returned(with_collective state staged memory(collective_publications state),events)/\
 reachable_collective initial(with_collective state staged memory(collective_publications state)).
Proof.
 intros initial certificate state instructions operation following Reach Fixed Entries.
 assert(Before:Forall(before_barrier_entry(collective_settings state)operation following)(collective_threads state)).
 { eapply Forall_impl;[|exact Entries];intros thread[context[generation[env[Equal Bound]]]].
   exists context,generation,(ThreadRunning ReturnExit[]
    (fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)instructions)env FinishThread).
   split;[exact Equal|];split;[exact Bound|constructor;eapply fixed_prefix_before_barrier;exact Fixed]. }
 destruct(admitted_complete_pool_barrier_cut initial certificate state operation following Reach Before)
  as[staged[memory[schedule[events[Pairs[Run Ready]]]]]].
 exists staged,memory,schedule,events;split;[|split;assumption].
 clear Run Ready schedule events memory Before Reach;induction Pairs;inversion Entries;subst;constructor;[|apply IHPairs;assumption].
 eapply admitted_barrier_pair_structured;eassumption.
Qed.
