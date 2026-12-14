(** Source history, pending memory, and participant correspondence form one state relation. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier Trace AccessEvents Progress CollectiveRank
 OperationalConfluence PhaseAdmission OperationalCommutation BlockCommutation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.PendingWriteFrame publication.PendingReleaseFrame admission.PrefixIndependenceAdmission readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins prefix.InferredPrefixCursor execution.IterationControl.
From Kcert.Analyses Require Import fusion.FusedLaunchParticipants fusion.FusedLaunchSafety fusion.FusedSourceHistoryFrame collective.CollectiveGenerationFrame.
From Kcert.Analyses Require Import fusion.FusedParticipantProgress fusion.FusedPendingOrigin.
From Kcert.Analyses Require Import fusion.FusedReachableInputFrame.
From Kcert.Analyses Require Import collective.CollectiveStructuredFrame.
Import ListNotations.

Lemma fused_action_capabilities:forall state action next events,
 traced_action action state=Returned(next,events)->collective_capabilities next=collective_capabilities state.
Proof.
 intros state[index|index]next events Action.
 - destruct(traced_advance_origin _ _ _ _ Action)as[thread[after[memory[observation[At[Step[Access[Next Events]]]]]]]];rewrite Next;reflexivity.
 - destruct(traced_release_origin _ _ _ _ Action)as[thread[wait[At[Waiting[Guards[Ready[Next Events]]]]]]];rewrite Next;reflexivity.
Qed.
Section Relation.
Variable parameters:list(nat*runtime_type).
Variable values:list runtime_binding.
Variable owned:list nat.
Variable root:structured_region.
Variable origin:runtime_environment.
Variable settings:interleaving_settings.
Variable initial_memory:byte_memory.
Variable cut:barrier_state.
Variable source_events:list byte_access_event.
Record fused_execution_relation(source:barrier_state)(pending:list byte_access_event)(candidate:barrier_state):Prop:={
 fused_relation_history:exists schedule events,run_trace schedule cut=Returned(source,events);
 fused_relation_pool:fused_launch_pool parameters values owned root origin settings initial_memory pending(collective_threads source)(collective_threads candidate);
 fused_relation_memory:pending_write_frame(launch_index_width(settings_limits settings))(settings_memory settings)pending(collective_memory candidate)(collective_memory source);
 fused_relation_events:incl pending source_events;
 fused_relation_settings:collective_settings source=settings/\collective_settings candidate=settings;
 fused_relation_capabilities:collective_capabilities source=collective_capabilities candidate;
 fused_relation_publications:collective_publications source=collective_publications candidate
}.

Theorem fused_execution_release_closed:forall source pending candidate index next events,
 fused_execution_relation source pending candidate->traced_action(ReleaseBlock index)candidate=Returned(next,events)->
 exists after,fused_execution_relation after pending next.
Proof.
 intros source pending candidate index next events Relation Release.
 destruct Relation as[[schedule[history History]]Pool Memory Included[SourceSettings CandidateSettings]Capabilities Publications].
 assert(Settings:collective_settings source=collective_settings candidate)by congruence.
 destruct(fused_pool_actual_release parameters values owned root origin settings initial_memory pending source candidate index next events
  Settings Capabilities Pool Release)as[after[Actual[Pairs[SourceMemory CandidateMemory]]]].
 destruct(pending_pool_actual_release source candidate index next events Settings Capabilities
  (fused_pool_pending_pairs _ _ _ _ _ _ _ _ _ _ Pool)Release)
  as[other[Other[OtherPairs[OtherSourceMemory[OtherCandidateMemory Public]]]]].
 rewrite Actual in Other;injection Other as Equal;subst other.
 exists after;constructor.
 - exists(schedule++[ReleaseBlock index]),(history++events).
   rewrite run_trace_append,History;cbn[run_trace bind_execution];rewrite Actual;cbn[bind_execution];rewrite app_nil_r;reflexivity.
 - exact Pairs.
 - rewrite SourceMemory,CandidateMemory;exact Memory.
 - exact Included.
 - split.
   + rewrite(traced_action_settings _ _ _ _ Actual);exact SourceSettings.
   + rewrite(traced_action_settings _ _ _ _ Release);exact CandidateSettings.
 - rewrite(fused_action_capabilities _ _ _ _ Actual),(fused_action_capabilities _ _ _ _ Release);exact Capabilities.
 - apply Public;exact Publications.
Qed.

Section Source.
Variable source_initial:barrier_state.
Variable certificate:phase_source_certificate source_initial.
Variable before:barrier_state.
Variable prefix:list barrier_action.
Hypothesis Before:reachable_collective source_initial before.
Hypothesis Prefix:run_trace prefix before=Returned(cut,map MemoryEvent source_events).
Theorem fused_relation_source_reachable:forall source pending candidate,
 fused_execution_relation source pending candidate->reachable_collective source_initial source.
Proof.
 intros source pending candidate Relation;destruct(fused_relation_history _ _ _ Relation)as[schedule[events Run]].
 eapply run_trace_reachable;[eapply run_trace_reachable;[exact Before|exact Prefix]|exact Run].
Qed.
Theorem fused_relation_barrier_uniform:forall source pending candidate,
 fused_execution_relation source pending candidate->collective_uniform candidate.
Proof.
 intros source pending candidate Relation.
 eapply fused_pool_uniform;[exact(fused_relation_pool _ _ _ Relation)|].
 eapply(source_uniform source_initial(phase_operational source_initial certificate));eapply fused_relation_source_reachable;exact Relation.
Qed.
Theorem fused_relation_finished_refinement:forall source pending candidate other,
 fused_execution_relation source pending candidate->collective_finished candidate->
 reachable_collective source_initial other->collective_finished other->block_state_equiv candidate other.
Proof.
 intros source pending candidate other Relation Finished OtherReach OtherFinished.
 destruct Relation as[History Pool Memory Included[SourceSettings CandidateSettings]Capabilities Publications].
 assert(Relation:fused_execution_relation source pending candidate)by(constructor;assumption||split;assumption).
 assert(Owners:Forall(fun event=>In(event_owner event)(collective_owners(collective_threads candidate)))pending).
 { destruct History as[schedule[events Run]].
   rewrite<-(pending_release_pool_owners _ _(fused_pool_pending_pairs _ _ _ _ _ _ _ _ _ _ Pool)).
   eapply source_history_pending_owner_coverage;[exact Prefix|exact Run|].
   intros observed Member;apply in_map_iff in Member as[event[<- Member]];apply in_map;apply Included;exact Member. }
 eapply fused_finished_launch_refinement;
 [exact(phase_operational source_initial certificate)|eapply fused_relation_source_reachable;exact Relation|exact OtherReach|exact OtherFinished|
 exact Pool|exact Owners|exact Finished|congruence|exact Capabilities|exact Publications|exact Memory].
Qed.

Variable schema:input_contract_schema.
Variable entries:list allocation_entry.
Hypothesis Contract:input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries.
Hypothesis Parameters:parameter_environment parameters values origin.
Hypothesis Direct:direct_read_view_parametersb parameters(region_read_view_ids root)=true.
Hypothesis Separate:inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true.
Hypothesis Origin:inferred_write_origin_checkb parameters owned root=true.
Hypothesis Caller:caller_allocations_present entries initial_memory.
Hypothesis Uniform:block_generations_uniform(collective_threads cut).
Hypothesis Heads:Forall zero_generation_barrier(collective_threads cut).

Lemma fused_successful_step_runnable:forall current capabilities thread memory next final,
 step_collective_thread current capabilities thread memory=Returned(next,final)->
 collective_wait thread=None/\thread_state(collective_thread thread)<>ThreadFinished.
Proof.
 intros current capabilities thread memory next final Step;pose proof Step as Actual;unfold step_collective_thread in Actual.
 destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Actual;try discriminate.
 destruct(collective_wait thread)eqn:Waiting;[discriminate|split;[reflexivity|]].
 intro Finished;rewrite Finished in Actual;unfold step_thread in Actual.
 destruct(check_execution_context _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Actual;discriminate.
Qed.
Theorem fused_execution_advance_closed:forall source pending candidate index next events,
 fused_execution_relation source pending candidate->inferred_prefix_memory root origin initial_memory(collective_memory candidate)->
 traced_action(AdvanceThread index)candidate=Returned(next,events)->
 exists after remaining,fused_execution_relation after remaining next.
Proof.
 intros source pending candidate index next events Relation InputFrame Advance.
 pose proof Relation as Whole.
 destruct Relation as[[schedule[history History]]Pool Memory Included[SourceSettings CandidateSettings]Capabilities Publications].
 destruct(traced_advance_origin _ _ _ _ Advance)as[thread[target_after[target_memory[target_observation[Selected[ActualStep[ActualAccess[TargetState TargetEvents]]]]]]]].
 subst next.
 destruct(fused_pool_lookup _ _ _ _ _ _ _ _ _ _ _ _ Pool Selected)as[original[Original Pair]].
 pose proof(fused_participant_pending_pair _ _ _ _ _ _ _ _ _ _ Pair)as Pending.
 destruct(fused_successful_step_runnable _ _ _ _ _ _ ActualStep)as[Waiting Unfinished].
 assert(SourceWait:collective_wait original=None).
 { destruct Pending as[Contexts[Same|[SourceWait CandidateWait]]];[subst original;exact Waiting|exact SourceWait]. }
 assert(SourceLive:thread_state(collective_thread original)<>ThreadFinished).
 { intro Finished;apply Unfinished;apply(proj1(fused_participant_finished _ _ _ _ _ _ _ _ _ _ Pair));exact Finished. }
 assert(SourceReach:reachable_collective source_initial source)by(eapply fused_relation_source_reachable;exact Whole).
 destruct(source_local_safety source_initial(phase_operational source_initial certificate)source SourceReach index original Original SourceWait SourceLive)
  as[source_next[source_memory SourceStep]].
 pose proof(successful_collective_context_checked _ _ _ _ _ _ SourceStep)as Bound.
 destruct Pending as[Contexts Coupled];rewrite Contexts,SourceSettings in Bound.
 destruct(fused_participant_ready_or_prefix_step parameters schema values entries owned root origin settings initial_memory
  (collective_capabilities candidate)pending original thread(collective_memory candidate)(collective_memory source)
  Contract Parameters Direct Separate Origin Caller Pair Bound InputFrame Memory)
  as[[Same Empty]|[remaining[active[after[observation[Step[Access[Next[After[Frame[Others InPending]]]]]]]]]]].
 - intros a b A B Other;eapply admitted_prefix_publications_independent;
   [exact certificate|exact Before|exact Prefix|exact Included|exact A|exact B|exact Other].
 - subst original;destruct(collective_access_exists _ _ _ _ _ _ SourceStep)as[observation Access].
   destruct(fused_ready_advance_from_history parameters values owned root origin initial_memory source_initial certificate before prefix cut
    (map MemoryEvent source_events)schedule source history(collective_threads candidate)pending(collective_memory candidate)index thread
    source_next source_memory observation Before Prefix History
    ltac:(intros observed Member;apply in_map_iff in Member as[event[<- Member]];apply in_map;apply Included;exact Member)
    Uniform Heads ltac:(rewrite SourceSettings;exact Pool)Original Selected Empty ltac:(rewrite SourceSettings;exact Memory)SourceStep Access)
    as[predicted_memory[Predicted[Recorded[NewMemory NewPool]]]].
   rewrite SourceSettings,Capabilities in Predicted;rewrite CandidateSettings in ActualStep;rewrite ActualStep in Predicted;
    injection Predicted as ActorEqual MemoryEqual;subst source_next predicted_memory.
   set(after:=with_collective source(replace_collective index target_after(collective_threads source))source_memory(collective_publications source)).
   assert(SourceAdvance:traced_action(AdvanceThread index)source=Returned(after,observation_events observation)).
   { unfold after;eapply traced_advance_construct;[exact Original|exact SourceStep|exact Access]. }
   exists after,pending;constructor.
   + exists(schedule++[AdvanceThread index]),(history++observation_events observation).
     rewrite run_trace_append,History;cbn[run_trace bind_execution];rewrite SourceAdvance;cbn[bind_execution];rewrite app_nil_r;reflexivity.
   + rewrite SourceSettings in NewPool;exact NewPool.
   + rewrite SourceSettings in NewMemory;exact NewMemory.
   + exact Included.
   + split;assumption.
   + exact Capabilities.
   + exact Publications.
 - rewrite CandidateSettings in ActualStep;rewrite ActualStep in Step;injection Step as ActorEqual MemoryEqual;subst active after.
   assert(Owners:collective_owners(collective_threads source)=collective_owners(collective_threads candidate)).
   { apply pending_release_pool_owners;eapply fused_pool_pending_pairs;exact Pool. }
   assert(Unique:NoDup(map participant_owner(collective_threads candidate))).
   { pose proof(reachable_collective_valid _ _(source_valid source_initial(phase_operational source_initial certificate))SourceReach)as Valid.
     pose proof(proj2(proj2(proj2(proj1 Valid))))as Unique.
     change(NoDup(collective_owners(collective_threads source)))in Unique;
     rewrite Owners in Unique;unfold collective_owners,pool_owners in Unique;rewrite map_map in Unique;exact Unique. }
   exists source,remaining;constructor.
   + exists schedule,history;exact History.
   + eapply fused_pool_rebase_and_advance;[exact Pool|exact Selected|exact Unique| |exact Others].
     intros previous At;assert(previous=original)by congruence;subst previous;exact Next.
   + exact Frame.
   + intros event Member;apply Included;apply InPending;exact Member.
   + split;assumption.
   + exact Capabilities.
   + exact Publications.
Qed.
Theorem fused_execution_action_closed:forall source pending candidate action next events,
 fused_execution_relation source pending candidate->inferred_prefix_memory root origin initial_memory(collective_memory candidate)->
 traced_action action candidate=Returned(next,events)->exists after remaining,fused_execution_relation after remaining next.
Proof.
 intros source pending candidate[index|index]next events Relation InputFrame Action.
 - eapply fused_execution_advance_closed;[exact Relation|exact InputFrame|exact Action].
 - destruct(fused_execution_release_closed _ _ _ _ _ _ Relation Action)as[after Related];exists after,pending;exact Related.
Qed.
Theorem fused_execution_all_reachable:forall candidate_initial,
 (exists source pending,fused_execution_relation source pending candidate_initial)->
 (forall candidate,reachable_collective candidate_initial candidate->inferred_prefix_memory root origin initial_memory(collective_memory candidate))->
 forall candidate,reachable_collective candidate_initial candidate->exists source pending,fused_execution_relation source pending candidate.
Proof.
 intros candidate_initial Initial Inputs candidate Reach;induction Reach;[exact Initial|].
 destruct IHReach as[source[pending Relation]].
 eapply fused_execution_action_closed;[exact Relation|apply Inputs;exact Reach|exact H].
Qed.
Theorem fused_execution_local_safety:forall source pending candidate,
 fused_execution_relation source pending candidate->inferred_prefix_memory root origin initial_memory(collective_memory candidate)->collective_local_safety candidate.
Proof.
 intros source pending candidate Relation InputFrame.
 destruct Relation as[[schedule[history History]]Pool Memory Included[SourceSettings CandidateSettings]Capabilities Publications].
 eapply fused_related_candidate_local_safety;
 [exact certificate|rewrite SourceSettings;exact Contract|exact Parameters|exact Direct|exact Separate|exact Origin|exact Caller|
 exact Before|exact Prefix|exact History|exact Included|exact Uniform|exact Heads|congruence|exact Capabilities|
 rewrite SourceSettings;exact Pool|exact InputFrame|rewrite SourceSettings;exact Memory].
Qed.
Theorem checked_fused_execution_all_reachable:forall candidate_initial full_root,
 collective_settings candidate_initial=settings->collective_memory candidate_initial=initial_memory->
 collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate_initial->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters full_root)=true->
 inferred_write_origin_checkb parameters owned full_root=true->
 (exists source pending,fused_execution_relation source pending candidate_initial)->
 forall candidate,reachable_collective candidate_initial candidate->exists source pending,fused_execution_relation source pending candidate.
Proof.
 intros candidate_initial full_root CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial candidate Reach.
 eapply fused_execution_all_reachable;[exact Initial| |exact Reach].
 intros current CurrentReach;rewrite<-CandidateMemory.
 eapply checked_fused_reachable_input_memory_from_frames;
 [exact CandidateSettings|exact Contract|exact Parameters|exact FullFrame|exact Direct|exact FullSeparate|exact FullOrigin|
 rewrite CandidateMemory;exact Caller|exact CurrentReach].
Qed.
Theorem checked_fused_execution_local_safety:forall candidate_initial full_root,
 collective_settings candidate_initial=settings->collective_memory candidate_initial=initial_memory->
 collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate_initial->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters full_root)=true->
 inferred_write_origin_checkb parameters owned full_root=true->
 (exists source pending,fused_execution_relation source pending candidate_initial)->
 forall candidate,reachable_collective candidate_initial candidate->collective_local_safety candidate.
Proof.
 intros candidate_initial full_root CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial candidate Reach.
 destruct(checked_fused_execution_all_reachable _ _ CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial _ Reach)
 as[source[pending Relation]].
 eapply fused_execution_local_safety;[exact Relation|].
 rewrite<-CandidateMemory;eapply checked_fused_reachable_input_memory_from_frames;
 [exact CandidateSettings|exact Contract|exact Parameters|exact FullFrame|exact Direct|exact FullSeparate|exact FullOrigin|
 rewrite CandidateMemory;exact Caller|exact Reach].
Qed.
Theorem checked_fused_execution_uniform:forall candidate_initial full_root,
 collective_settings candidate_initial=settings->collective_memory candidate_initial=initial_memory->
 collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate_initial->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters full_root)=true->
 inferred_write_origin_checkb parameters owned full_root=true->
 (exists source pending,fused_execution_relation source pending candidate_initial)->
 forall candidate,reachable_collective candidate_initial candidate->collective_uniform candidate.
Proof.
 intros candidate_initial full_root CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial candidate Reach.
 destruct(checked_fused_execution_all_reachable _ _ CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial _ Reach)
 as[source[pending Relation]].
 eapply fused_relation_barrier_uniform;exact Relation.
Qed.
Definition checked_fused_execution_progress candidate_initial full_root
 (CandidateSettings:collective_settings candidate_initial=settings)(CandidateMemory:collective_memory candidate_initial=initial_memory)
 (FullFrame:collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate_initial)
 (FullSeparate:inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters full_root)=true)
 (FullOrigin:inferred_write_origin_checkb parameters owned full_root=true)
 (Initial:exists source pending,fused_execution_relation source pending candidate_initial)
 (Positive:collective_positive candidate_initial)(Valid:collective_valid candidate_initial):progress_certificate candidate_initial:=
 structural_progress_certificate candidate_initial Positive Valid
  (checked_fused_execution_local_safety _ _ CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial)
  (checked_fused_execution_uniform _ _ CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial).
Theorem checked_fused_execution_finished_refinement:forall candidate_initial full_root,
 collective_settings candidate_initial=settings->collective_memory candidate_initial=initial_memory->
 collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate_initial->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters full_root)=true->
 inferred_write_origin_checkb parameters owned full_root=true->
 (exists source pending,fused_execution_relation source pending candidate_initial)->
 forall candidate other,reachable_collective candidate_initial candidate->collective_finished candidate->
 reachable_collective source_initial other->collective_finished other->block_state_equiv candidate other.
Proof.
 intros candidate_initial full_root CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial candidate other Reach Finished OtherReach OtherFinished.
 destruct(checked_fused_execution_all_reachable _ _ CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial _ Reach)
 as[source[pending Relation]].
 eapply fused_relation_finished_refinement;[exact Relation|exact Finished|exact OtherReach|exact OtherFinished].
Qed.
Theorem checked_fused_execution_maximal_refinement:forall candidate_initial full_root,
 collective_settings candidate_initial=settings->collective_memory candidate_initial=initial_memory->
 collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate_initial->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters full_root)=true->
 inferred_write_origin_checkb parameters owned full_root=true->
 (exists source pending,fused_execution_relation source pending candidate_initial)->
 collective_positive candidate_initial->collective_valid candidate_initial->
 forall schedule candidate events other,maximal_finite_execution candidate_initial schedule candidate events->
 reachable_collective source_initial other->collective_finished other->block_state_equiv candidate other.
Proof.
 intros candidate_initial full_root CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial Positive Valid
 schedule candidate events other Maximal OtherReach OtherFinished.
 pose proof(checked_fused_execution_progress candidate_initial full_root CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial Positive Valid)as Progress.
 eapply checked_fused_execution_finished_refinement;
 [exact CandidateSettings|exact CandidateMemory|exact FullFrame|exact FullSeparate|exact FullOrigin|exact Initial|
 eapply run_trace_reachable;[constructor|exact(proj1 Maximal)]|
 exact(maximal_execution_finished candidate_initial Progress schedule candidate events Maximal)|exact OtherReach|exact OtherFinished].
Qed.
Theorem checked_fused_execution_complete_reference:forall candidate_initial full_root,
 collective_settings candidate_initial=settings->collective_memory candidate_initial=initial_memory->
 collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate_initial->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters full_root)=true->
 inferred_write_origin_checkb parameters owned full_root=true->
 (exists source pending,fused_execution_relation source pending candidate_initial)->
 collective_positive candidate_initial->collective_valid candidate_initial->
 exists schedule candidate events,run_trace schedule candidate_initial=Returned(candidate,events)/\collective_finished candidate/\
 forall other,reachable_collective source_initial other->collective_finished other->block_state_equiv candidate other.
Proof.
 intros candidate_initial full_root CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial Positive Valid.
 pose proof(checked_fused_execution_progress candidate_initial full_root CandidateSettings CandidateMemory FullFrame FullSeparate FullOrigin Initial Positive Valid)as Progress.
 destruct(progress_complete_run_exists candidate_initial Progress candidate_initial(ReachInitial candidate_initial))
 as[schedule[candidate[events[Run[Finished Bound]]]]].
 exists schedule,candidate,events;split;[exact Run|];split;[exact Finished|].
 intros other OtherReach OtherFinished;eapply checked_fused_execution_finished_refinement;
 [exact CandidateSettings|exact CandidateMemory|exact FullFrame|exact FullSeparate|exact FullOrigin|exact Initial|
 eapply run_trace_reachable;[constructor|exact Run]|exact Finished|exact OtherReach|exact OtherFinished].
Qed.
End Source.
End Relation.
