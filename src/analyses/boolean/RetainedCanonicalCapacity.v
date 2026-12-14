(** A successor capacity induction retains actual pre-release metadata.
    The original result representation and frozen constructor stay unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace Progress FiniteMemory KernelArguments StaticScratch StaticAttributions AttributedInvocation LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission collective.CollectiveInitializationFrame prefix.PurePrefix admission.PrimitivePrefixAdmissionControl correspondence.OwnedScratchConstruction publication.WaitingPublishedWords collective.SingleBarrierCollective.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.OwnedBooleanEntryFactory boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanDenseViews.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CheckedBooleanOrdinaryPublication boolean.CanonicalBooleanArrivalClaims boolean.OwnedBooleanCapacityStep.
From Kcert.Analyses Require Import collective.OrdinaryBarrierArrival.
Import ListNotations.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity boolean.CanonicalCapacityRelease boolean.CanonicalCapacityWords.
From Kcert.Analyses Require Import collective.CollectivePostReplay.
From Kcert.Spec.machine Require Import BlockCommutation.
From Kcert.Analyses Require Import publication.PublicationBindingFrame.
From Kcert.Analyses Require Import publication.ActualOrdinaryPublicationFrame.
From Kcert.Analyses Require Import boolean.StrongOwnedCapacityParticipant.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section RetainedCapacity.
Variable settings:interleaving_settings.
Variable declarations:list static_attribution.
Variable plan:owned_workgroup_plan settings declarations.
Variable caller:list allocation_entry.
Variable realization:owned_scratch_realization settings declarations caller.
Variable capabilities:barrier_capabilities.
Variable source:structured_region.
Variable parameters:list(nat*runtime_type).
Variable values:list runtime_binding.
Variable schema:input_contract_schema.
Variable arguments:list kernel_argument.
Variable initial_facts:admission_facts.
Variable syntax:boolean_block_protocol_syntax.
Variable extent:Z.
Variable entry:checked_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent.
Variable initial:barrier_state.
Variable operand_prefix:list structured_instruction.
Variable checked:checked_boolean_block_protocol(launch_index_width(settings_limits settings))(launch_context_scope(settings_shape settings))initial_facts source operand_prefix syntax.
Variable inputs:list nat.
Variable output:nat.
Variable slot:N->Z.
Variable fuel:nat.
Hypothesis Contract:input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller.
Hypothesis Attached:attach_arguments parameters values=Returned arguments.
Hypothesis Initialized:initialize_owned_invocation _ _ _ realization capabilities source parameters values=Returned initial.
Hypothesis Capabilities:barrier_capabilities_check capabilities=true.
Hypothesis Budget:(N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked)<=fuel)%nat.
Hypothesis Roles:forall current,reachable_collective initial current->forall selected next events event,traced_action(AdvanceThread selected)current=Returned(next,events)->
 In(MemoryEvent event)events->Kcert.Analyses.collective.BlockPoolConflicts.owned_block_pool_event inputs output slot current event.
Local Definition origin:=owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization).
Local Definition partial owner:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)owner.
Local Definition flag owner:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)owner.
Definition retained_capacity_result_claims result:=canonical_boolean_word_claims(physical_access_context(thread_context(collective_thread(capacity_result_original result))))
 (partial(block_of_thread(capacity_result_original result)))(flag(block_of_thread(capacity_result_original result)))(capacity_result_raw result)(capacity_result_flag result).
Definition retained_capacity_result_waiting_thread result:=arrived_ordinary_thread(thread_context(collective_thread(capacity_result_original result)))0 ReturnExit[]
 (protocol_barrier syntax)(protocol_post syntax)(capacity_result_publication result)FinishThread.
Definition retained_capacity_result_evidence result:Prop:=
 reachable_collective initial(capacity_result_before result) /\nth_error(collective_threads initial)(capacity_result_index result)=Some(capacity_result_original result) /\
 nth_error(collective_threads(capacity_result_before result))(capacity_result_index result)=Some(capacity_result_original result) /\
 eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)(thread_context(collective_thread(capacity_result_original result))))
 (protocol_setup syntax)(origin(thread_context(collective_thread(capacity_result_original result))))=Returned(capacity_result_setup result) /\
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context(thread_context(collective_thread(capacity_result_original result))))(collective_memory initial)
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))(capacity_result_setup result) /\
 actual_boolean_local_result_payload(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)(thread_context(collective_thread(capacity_result_original result))))
 syntax(capacity_result_setup result)(collective_memory(capacity_result_before result))fuel(capacity_result_raw result)(capacity_result_flag result) /\
 ordinary_boolean_publication_evidence(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)(thread_context(collective_thread(capacity_result_original result))))syntax(capacity_result_setup result)(collective_memory(capacity_result_before result))fuel(partial(block_of_thread(capacity_result_original result)))(flag(block_of_thread(capacity_result_original result)))(Z.of_N(context_thread(physical_access_context(thread_context(collective_thread(capacity_result_original result)))))) /\
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context(thread_context(collective_thread(capacity_result_original result))))(collective_memory initial)(boolean_protocol_final_facts _ _ _ _ _ _ checked)(capacity_result_publication result) /\
 actual_setup_binding_frame(capacity_result_setup result)(capacity_result_publication result) /\
 publication_bindings(protocol_partial_view_id syntax)(protocol_flag_view_id syntax)(protocol_tid_id syntax)(partial(block_of_thread(capacity_result_original result)))(flag(block_of_thread(capacity_result_original result)))(Z.of_N(context_thread(physical_access_context(thread_context(collective_thread(capacity_result_original result))))))(capacity_result_publication result) /\
 floating_raw_valid Binary32(capacity_result_raw result) /\(capacity_result_flag result=0%Z\/capacity_result_flag result=1%Z) /\
 collective_publications(capacity_result_before result)=collective_publications initial.
Definition retained_capacity_ready indices claims state:Prop:=reachable_collective initial state /\collective_valid state /\collective_settings state=settings /\
 collective_capabilities state=capabilities /\collective_publications state=collective_publications initial /\exact_waiting_word_pool(settings_memory settings)claims state /\
 (forall index,In index indices->nth_error(collective_threads state)index=nth_error(collective_threads initial)index).
Theorem actual_retained_canonical_capacity_constructed:forall indices state claims,
 NoDup indices->(forall index,In index indices->exists original,nth_error(collective_threads initial)index=Some original)->retained_capacity_ready indices claims state->
 exists schedule final events results,
 run_trace schedule state=Returned(final,events) /\map capacity_result_index results=indices /\Forall retained_capacity_result_evidence results /\
 retained_capacity_ready[](claims++flat_map retained_capacity_result_claims results)final /\
 (forall result,In result results->nth_error(collective_threads final)(capacity_result_index result)=Some(retained_capacity_result_waiting_thread result)) /\
 (forall other,~In other indices->nth_error(collective_threads final)other=nth_error(collective_threads state)other).
Proof.
 induction indices as[|index indices IH];intros state claims Unique Bounded Ready.
 - exists [],state,[],[];split;[reflexivity|];split;[reflexivity|];split;[constructor|];split.
   + cbn[flat_map];rewrite app_nil_r;destruct Ready as[Reach[Valid[Settings[StateCapabilities[Publications[Claims Untouched]]]]]];split;[exact Reach|];split;[exact Valid|];split;[exact Settings|];split;[exact StateCapabilities|];split;[exact Publications|];split;[exact Claims|];intros other Member;contradiction.
   + split;[intros result Member;contradiction|intros;reflexivity].
 - inversion Unique as[|head tail NotIn TailUnique];subst.
   destruct Ready as[Reach[Valid[Settings[StateCapabilities[Publications[Claims Untouched]]]]]].
   destruct(Bounded index ltac:(left;reflexivity))as[original OriginalAt].
   assert(Selected:nth_error(collective_threads state)index=Some original)by(rewrite Untouched;[exact OriginalAt|left;reflexivity]).
   destruct(actual_owned_capacity_participant_with_exact_setup_frame settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial operand_prefix checked inputs output slot fuel original state index claims
   Contract Attached Initialized Capabilities Budget(nth_error_In _ _ OriginalAt)Reach Valid Settings StateCapabilities Selected Roles Claims)
   as[setup_env[raw[valid[publication_env[final_memory[prefix[events[History[Models[Payload[CompleteEvidence[PublicationModels[SetupFrame[PublicationBindings[Raw[Boolean[Run[NextClaims Others]]]]]]]]]]]]]]]]]].
   set(result:={|capacity_result_index:=index;capacity_result_original:=original;capacity_result_before:=state;capacity_result_setup:=setup_env;
   capacity_result_raw:=raw;capacity_result_flag:=valid;capacity_result_publication:=publication_env|}).
   set(waiting:=with_collective state(replace_collective index(retained_capacity_result_waiting_thread result)(collective_threads state))final_memory(collective_publications state)).
   assert(WaitingReady:retained_capacity_ready indices(claims++retained_capacity_result_claims result)waiting).
   { split;[eapply run_trace_reachable;[exact Reach|exact Run]|];split.
     - eapply run_barrier_schedule_valid;[exact Valid|].
       pose proof(run_trace_erasure(prefix++[AdvanceThread index])state)as Erased;rewrite Run in Erased;exact(eq_sym Erased).
     - split;[exact Settings|];split;[exact StateCapabilities|];split;[exact Publications|];split;[exact NextClaims|].
       intros other Member;rewrite Others;[apply Untouched;right;exact Member|intros Same;subst other;apply NotIn;exact Member]. }
   destruct(IH waiting(claims++retained_capacity_result_claims result)TailUnique ltac:(intros other Member;apply Bounded;right;exact Member)WaitingReady)
   as[tail_schedule[final[tail_events[results[TailRun[Indices[Evidence[FinalReady[FinalWaiting FinalOthers]]]]]]]]].
   exists(prefix++[AdvanceThread index]++tail_schedule),final,(events++tail_events),(result::results);split.
   + rewrite app_assoc,run_trace_append,Run;cbn[bind_execution];unfold waiting,retained_capacity_result_waiting_thread,result in TailRun;cbn[capacity_result_original capacity_result_publication]in TailRun;rewrite TailRun;reflexivity.
   + split;[cbn[map];rewrite Indices;reflexivity|];split.
     * constructor;[unfold retained_capacity_result_evidence,result;cbn;split;[exact Reach|];split;[exact OriginalAt|];split;[exact Selected|];split;[exact History|];split;[exact Models|];split;[exact Payload|];split;[exact CompleteEvidence|];split;[exact PublicationModels|];split;[exact SetupFrame|];split;[exact PublicationBindings|];split;[exact Raw|];split;[exact Boolean|exact Publications]|exact Evidence].
     * split.
       -- cbn[flat_map];rewrite app_assoc;exact FinalReady.
       -- split.
          ++ intros actual[Same|Member];[subst actual|apply FinalWaiting;exact Member].
             rewrite FinalOthers;[unfold waiting;cbn[with_collective collective_threads];eapply Kcert.Analyses.boolean.CheckedBooleanPoolTransfer.replace_collective_selected;exact Selected|exact NotIn].
          ++ intros other Excluded;rewrite FinalOthers;[apply Others;intro Same;subst other;apply Excluded;left;reflexivity|intro Member;apply Excluded;right;exact Member].
Qed.
Theorem actual_owned_all_retained_capacity_publications:
 exists schedule final events results,
 run_trace schedule initial=Returned(final,events) /\
 map capacity_result_index results=seq 0(length(collective_threads initial)) /\Forall retained_capacity_result_evidence results /\
 retained_capacity_ready[](flat_map retained_capacity_result_claims results)final /\
 (forall result,In result results->nth_error(collective_threads final)(capacity_result_index result)=Some(retained_capacity_result_waiting_thread result)).
Proof.
 destruct(actual_owned_capacity_initial_metadata _ _ _ realization _ _ _ _ _ Initialized)as[Valid[Settings[StateCapabilities Publications]]].
 assert(Ready:retained_capacity_ready(seq 0(length(collective_threads initial)))[]initial).
 { split;[constructor|];split;[exact Valid|];split;[exact Settings|];split;[exact StateCapabilities|];split;[reflexivity|];split;[constructor|intros;reflexivity]. }
 destruct(actual_retained_canonical_capacity_constructed(seq 0(length(collective_threads initial)))initial[]
 (seq_NoDup _ _)ltac:(intros index Member;apply in_seq in Member;destruct(nth_error(collective_threads initial)index)as[original|]eqn:At;
 [exists original;reflexivity|apply nth_error_None in At;lia])Ready)
 as[schedule[final[events[results[Run[Indices[Evidence[Final[Waiting Others]]]]]]]]].
 exists schedule,final,events,results;split;[exact Run|];split;[exact Indices|];split;[exact Evidence|];split;[exact Final|exact Waiting].
Qed.

Theorem actual_owned_retained_capacity_releases_selected_owner:forall owner,
 In owner(collective_owners(collective_threads initial))->
 exists schedule waiting events results selected released publication,
 run_trace schedule initial=Returned(waiting,events) /\
 map capacity_result_index results=seq 0(length(collective_threads initial)) /\
 Forall retained_capacity_result_evidence results /\
 retained_capacity_ready[](flat_map retained_capacity_result_claims results)waiting /\
 In selected results /\physical_access_context(thread_context(collective_thread(capacity_result_original selected)))=owner /\
 traced_action(ReleaseBlock(capacity_result_index selected))waiting=Returned(released,[PublicationEvent publication]) /\
 reachable_collective initial released /\collective_memory released=collective_memory waiting /\
 nth_error(collective_threads released)(capacity_result_index selected)=Some(nonwaiting_thread
 (thread_context(collective_thread(capacity_result_original selected)))1
 (ThreadRunning ReturnExit[](protocol_post syntax)(capacity_result_publication selected)FinishThread)) /\
 exact_waiting_word_pool(settings_memory settings)(flat_map retained_capacity_result_claims results)released.
Proof.
 intros owner Owner.
 destruct(actual_owned_all_retained_capacity_publications)as(schedule&waiting&events&results&Run&Indices&Evidence&Ready&Waiting).
 assert(Originals:forall result,In result results->nth_error(collective_threads initial)(capacity_result_index result)=Some(capacity_result_original result)).
 { intros result Member;pose proof(proj1(Forall_forall _ _)Evidence result Member)as Facts;exact(proj1(proj2 Facts)). }
 destruct(capacity_result_for_original_owner initial results owner Indices Originals Owner)as[selected[Member SelectedOwner]].
 pose proof Ready as[Reach[Valid[Settings[StateCapabilities[Publications[Claims Untouched]]]]]].
 assert(WaitingIndices:map capacity_result_index results=seq 0(length(collective_threads waiting))).
 { rewrite(actual_capacity_trace_length _ _ _ _ Run);exact Indices. }
 set(thread:=retained_capacity_result_waiting_thread selected).
 set(publication:=release_publication thread(canonical_capacity_wait syntax(capacity_result_publication selected))(collective_threads waiting)).
 set(released:=released_state waiting(block_of_thread thread)publication).
 assert(Release:traced_action(ReleaseBlock(capacity_result_index selected))waiting=Returned(released,[PublicationEvent publication])).
 { eapply actual_full_canonical_capacity_releases;[exact Valid|exact WaitingIndices|exact Waiting|exact Member]. }
 assert(ReleasedReach:reachable_collective initial released)by(eapply ReachAction;[exact Reach|exact Release]).
 assert(Selected:nth_error(collective_threads released)(capacity_result_index selected)=Some(nonwaiting_thread
 (thread_context(collective_thread(capacity_result_original selected)))1
 (ThreadRunning ReturnExit[](protocol_post syntax)(capacity_result_publication selected)FinishThread))).
 { unfold released,released_state;cbn[with_collective collective_threads];rewrite nth_error_map,(Waiting selected Member);cbn[option_map].
   unfold thread,retained_capacity_result_waiting_thread,release_thread;cbn[arrived_ordinary_thread block_of_thread nonwaiting_thread].
   rewrite N.eqb_refl;reflexivity. }
 exists schedule,waiting,events,results,selected,released,publication.
 split;[exact Run|];split;[exact Indices|];split;[exact Evidence|];split;[exact Ready|];split;[exact Member|];split;[exact SelectedOwner|];
 split;[exact Release|];split;[exact ReleasedReach|];split;[reflexivity|];split;[exact Selected|].
 eapply actual_release_keeps_exact_claim_pool;[exact Release|exact Claims].
Qed.
End RetainedCapacity.

End OutputProfile.
