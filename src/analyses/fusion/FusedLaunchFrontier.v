(** Source admission and checked caller ranges establish every candidate frontier. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Progress
 OperationalConfluence OperationalCommutation OperationalFork PhaseAdmission MemoryTotality Ordering CollectiveRank.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl collective.IterationCollective prefix.InferredPrefixCursor scheduling.PendingOwnerQueue execution.PendingWriteFrame publication.PendingReleaseFrame admission.PrefixIndependenceAdmission collective.CollectiveStructuredFrame.
From Kcert.Analyses Require Import admission.IndependentCollectiveAdmission.
From Kcert.Analyses Require Import fusion.FusedExecutionRelation fusion.FusedLaunchParticipants collective.CollectiveGenerationFrame fusion.FusedParticipantAccess fusion.FusedReadyAccess execution.InferredReadEvents correspondence.CallerEventHeaders.
Import ListNotations.
Section Frontier.
Variable parameters:list(nat*runtime_type).
Variable schema:input_contract_schema.
Variable values:list runtime_binding.
Variable entries:list allocation_entry.
Variable owned:list nat.
Variable root:structured_region.
Variable origin:runtime_environment.
Variable settings:interleaving_settings.
Variable initial_memory:byte_memory.
Variable cut:barrier_state.
Variable source_events:list byte_access_event.
Let relation:=fused_execution_relation parameters values owned root origin settings initial_memory cut source_events.
Variable initial:barrier_state.
Variable certificate:phase_source_certificate initial.
Variable before:barrier_state.
Variable prefix:list barrier_action.
Hypothesis Before:reachable_collective initial before.
Hypothesis Prefix:run_trace prefix before=Returned(cut,map MemoryEvent source_events).
Hypothesis Contract:input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries.
Hypothesis Parameters:parameter_environment parameters values origin.
Hypothesis Direct:direct_read_view_parametersb parameters(region_read_view_ids root)=true.
Hypothesis Separate:inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true.
Hypothesis Origin:inferred_write_origin_checkb parameters owned root=true.
Hypothesis Caller:caller_allocations_present entries initial_memory.
Hypothesis Uniform:block_generations_uniform(collective_threads cut).
Hypothesis Heads:Forall zero_generation_barrier(collective_threads cut).
Lemma fused_frontier_caller_read_safe:forall candidate full_root a b first second,
 collective_settings candidate=settings->inferred_prefix_memory root origin initial_memory(collective_memory candidate)->
 collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters full_root)=true->
 inferred_write_origin_checkb parameters owned full_root=true->
 In b(collective_threads candidate)->
 collective_access(collective_settings candidate)a(collective_memory candidate)=Returned(Some first)->
 collective_access(collective_settings candidate)b(collective_memory candidate)=Returned(Some second)->
 inferred_read_event_origin parameters values(region_read_view_ids root)first->~byte_conflict first second.
Proof.
 intros candidate full_root a b first second Settings Memory FullFrame FullSeparate FullOrigin Member First Second Read.
 destruct(event_mode second)eqn:Mode.
 - intros[Domain[Overlap[Write|Write]]];[destruct Read as[Read Rest]|];congruence.
 - assert(Frame:structured_barrier_thread_frame full_root(inferred_write_environment parameters values owned)b).
   { apply(proj1(Forall_forall _ _)FullFrame);exact Member. }
   assert(Write:inferred_write_event_origin parameters values(inferred_parameter_write_ids parameters full_root)second).
   { eapply checked_nested_thread_store_origin;[exact FullOrigin|exact(proj1 Frame)|exact Second|exact Mode]. }
   rewrite Settings in First,Second.
   eapply checked_original_caller_read_write_nonconflicting;
   [exact Contract|exact Direct|exact FullSeparate|exact Caller|exact(proj1 Memory)|exact(proj1 Memory)|
    exact(collective_access_valid _ _ _ _ First)|exact(collective_access_valid _ _ _ _ Second)|exact Read|exact Write].
Qed.
Theorem fused_related_frontier_nonconflicting:forall source pending candidate full_root,
 relation source pending candidate->inferred_prefix_memory root origin initial_memory(collective_memory candidate)->
 collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters full_root)=true->
 inferred_write_origin_checkb parameters owned full_root=true->frontier_nonconflicting candidate.
Proof.
 intros source pending candidate full_root Relation Input FullFrame FullSeparate FullOrigin left right left_state right_state
 left_events right_events Different Left Right a b A B.
 destruct(traced_advance_origin _ _ _ _ Left)as[first[first_next[first_memory[first_observation[FirstAt[FirstStep[FirstAccess[FirstState FirstEvents]]]]]]]].
 destruct(traced_advance_origin _ _ _ _ Right)as[second[second_next[second_memory[second_observation[SecondAt[SecondStep[SecondAccess[SecondState SecondEvents]]]]]]]].
 rewrite FirstEvents in A;rewrite SecondEvents in B.
 destruct first_observation as[first_event|];[cbn in A;destruct A as[Equal|[]];injection Equal as Same;subst first_event|contradiction].
 destruct second_observation as[second_event|];[cbn in B;destruct B as[Equal|[]];injection Equal as Same;subst second_event|contradiction].
 pose proof(fused_relation_pool _ _ _ _ _ _ _ _ _ _ _ _ Relation)as Pool.
 destruct(fused_relation_settings _ _ _ _ _ _ _ _ _ _ _ _ Relation)as[SourceSettings CandidateSettings].
 destruct(fused_pool_lookup _ _ _ _ _ _ _ _ _ _ _ _ Pool FirstAt)as[original_first[OriginalFirst FirstPair]].
 destruct(fused_pool_lookup _ _ _ _ _ _ _ _ _ _ _ _ Pool SecondAt)as[original_second[OriginalSecond SecondPair]].
 pose proof FirstAccess as NormalFirst;pose proof SecondAccess as NormalSecond;rewrite CandidateSettings in NormalFirst,NormalSecond.
 destruct(fused_participant_access_class parameters schema values entries owned root origin settings initial_memory pending original_first first
  (collective_memory candidate)a Contract Parameters Direct Separate Origin Caller FirstPair Input NormalFirst)
  as[[FirstSame FirstEmpty]|[FirstRead|[FirstPending FirstWrite]]].
 - destruct(fused_participant_access_class parameters schema values entries owned root origin settings initial_memory pending original_second second
    (collective_memory candidate)b Contract Parameters Direct Separate Origin Caller SecondPair Input NormalSecond)
    as[[SecondSame SecondEmpty]|[SecondRead|[SecondPending SecondWrite]]].
   + subst original_first original_second.
     destruct(fused_relation_ready_access parameters values owned root origin settings initial_memory cut source_events initial certificate before prefix
      Before Prefix Uniform Heads source pending candidate left first first_next first_memory a Relation OriginalFirst FirstAt FirstEmpty FirstStep FirstAccess)
      as[source_first[source_first_memory[SourceFirstStep SourceFirstAccess]]].
     destruct(fused_relation_ready_access parameters values owned root origin settings initial_memory cut source_events initial certificate before prefix
      Before Prefix Uniform Heads source pending candidate right second second_next second_memory b Relation OriginalSecond SecondAt SecondEmpty SecondStep SecondAccess)
      as[source_second[source_second_memory[SourceSecondStep SourceSecondAccess]]].
     assert(FirstAction:traced_action(AdvanceThread left)source=Returned
      (with_collective source(replace_collective left source_first(collective_threads source))source_first_memory(collective_publications source),[MemoryEvent a])).
     { eapply traced_advance_construct with(observation:=Some a);[exact OriginalFirst|exact SourceFirstStep|exact SourceFirstAccess]. }
     assert(SecondAction:traced_action(AdvanceThread right)source=Returned
      (with_collective source(replace_collective right source_second(collective_threads source))source_second_memory(collective_publications source),[MemoryEvent b])).
     { eapply traced_advance_construct with(observation:=Some b);[exact OriginalSecond|exact SourceSecondStep|exact SourceSecondAccess]. }
     eapply(source_independent_frontier initial(phase_operational initial certificate));
      [eapply fused_relation_source_reachable;[exact Before|exact Prefix|exact Relation]|exact Different|exact FirstAction|exact SecondAction|left;reflexivity|left;reflexivity].
   + intro Conflict;eapply fused_frontier_caller_read_safe;
      [exact CandidateSettings|exact Input|exact FullFrame|exact FullSeparate|exact FullOrigin|
      eapply nth_error_In;exact FirstAt|exact SecondAccess|exact FirstAccess|exact SecondRead|apply byte_conflict_symmetric;exact Conflict].
   + subst original_first;intro Conflict.
     eapply fused_relation_ready_pending_independent;
      [exact certificate|exact Before|exact Prefix|exact Uniform|exact Heads|exact Relation|exact OriginalFirst|exact FirstAt|exact FirstEmpty|
      exact FirstStep|exact FirstAccess|exact SecondPending|apply byte_conflict_symmetric;exact Conflict].
 - eapply fused_frontier_caller_read_safe;
    [exact CandidateSettings|exact Input|exact FullFrame|exact FullSeparate|exact FullOrigin|
    eapply nth_error_In;exact SecondAt|exact FirstAccess|exact SecondAccess|exact FirstRead].
 - destruct(fused_participant_access_class parameters schema values entries owned root origin settings initial_memory pending original_second second
    (collective_memory candidate)b Contract Parameters Direct Separate Origin Caller SecondPair Input NormalSecond)
    as[[SecondSame SecondEmpty]|[SecondRead|[SecondPending SecondWrite]]].
   + subst original_second;eapply fused_relation_ready_pending_independent;
      [exact certificate|exact Before|exact Prefix|exact Uniform|exact Heads|exact Relation|exact OriginalSecond|exact SecondAt|exact SecondEmpty|
      exact SecondStep|exact SecondAccess|exact FirstPending].
   + intro Conflict;eapply fused_frontier_caller_read_safe;
      [exact CandidateSettings|exact Input|exact FullFrame|exact FullSeparate|exact FullOrigin|
      eapply nth_error_In;exact FirstAt|exact SecondAccess|exact FirstAccess|exact SecondRead|apply byte_conflict_symmetric;exact Conflict].
   + assert(Reach:reachable_collective initial source)by(eapply fused_relation_source_reachable;[exact Before|exact Prefix|exact Relation]).
     pose proof(reachable_collective_valid _ _(source_valid _ (phase_operational _ certificate))Reach)as Valid.
     assert(Unique:NoDup(collective_owners(collective_threads candidate))).
     { rewrite<-(pending_release_pool_owners _ _(fused_pool_pending_pairs _ _ _ _ _ _ _ _ _ _ Pool));exact(proj2(proj2(proj2(proj1 Valid)))). }
     assert(Owners:event_owner a<>event_owner b).
     { rewrite(collective_actual_access_owner _ _ _ _ FirstAccess),(collective_actual_access_owner _ _ _ _ SecondAccess).
       eapply collective_distinct_nth_owners;[exact Unique|exact FirstAt|exact SecondAt|exact Different]. }
     eapply admitted_prefix_publications_independent;
      [exact certificate|exact Before|exact Prefix|exact(fused_relation_events _ _ _ _ _ _ _ _ _ _ _ _ Relation)|exact FirstPending|exact SecondPending|exact Owners].
Qed.
End Frontier.
