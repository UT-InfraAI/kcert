(** Canonical capacity assembly invokes the finite participant constructor.
    Each actual local result remains linked to its source prefix and wait slot. *)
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
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity boolean.OwnedBooleanInitialContext.
From Kcert.Analyses Require Import vector.LanePublicationControl.
From Kcert.Analyses Require Import execution.AttributedControlInitialization publication.PairedPublicationFrontier collective.CollectivePostReplay.
From Kcert.Spec.machine Require Import MemoryTotality ThreadCorrespondence.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section Capacity.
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
Variable changed:structured_region.
Variable second_initial:barrier_state.
Hypothesis InitialPair:initialized_control_pair source changed initial second_initial.
Hypothesis Translate:forall original candidate setup_env publication_env memory final_memory,
 In original(collective_threads initial)->initial_control_pair source changed original candidate->
 memory_initialized_extension(collective_memory initial)memory->
 let physical:=thread_context(collective_thread original)in
 eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)
 (protocol_setup syntax)(origin physical)=Returned setup_env->
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)(collective_memory initial)
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))setup_env->
 ordinary_boolean_publication_evidence(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 syntax setup_env memory fuel(partial(block_of_thread original))(flag(block_of_thread original))(Z.of_N(context_thread(physical_access_context physical)))->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 (thread_state(collective_thread original))memory(publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)publication_env)final_memory->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 (thread_state(collective_thread candidate))memory(publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)publication_env)final_memory.
Theorem actual_paired_capacity_constructed:forall indices state second_state claims,
 NoDup indices->(forall index,In index indices->exists original,nth_error(collective_threads initial)index=Some original)->
 canonical_capacity_ready settings capabilities initial indices claims state->reachable_collective second_initial second_state->
 paired_publication_frontier indices(collective_threads second_initial)state second_state->
 exists cut,reachable_collective initial cut /\reachable_collective second_initial cut.
Proof.
 induction indices as[|index indices IH];intros state second_state claims Unique Bounded Ready SecondReach Pair.
 - pose proof(paired_publication_frontier_finished _ _ _ Pair)as Same;subst second_state.
   exists state;split;[exact(proj1 Ready)|exact SecondReach].
 - inversion Unique as[|head tail NotIn TailUnique];subst.
   destruct Ready as[Reach[Valid[Settings[StateCapabilities[Publications[Claims Untouched]]]]]].
   destruct(Bounded index ltac:(left;reflexivity))as[original OriginalAt].
   assert(Selected:nth_error(collective_threads state)index=Some original)by(rewrite Untouched;[exact OriginalAt|left;reflexivity]).
   destruct(actual_owned_capacity_participant_step settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial operand_prefix checked inputs output slot fuel original state index claims
   Contract Attached Initialized Capabilities Budget(nth_error_In _ _ OriginalAt)Reach Valid Settings StateCapabilities Selected Roles Claims)
   as[setup_env[raw[valid[publication_env[final_memory[prefix[events[History[Models[Payload[CompleteEvidence[OrdinaryPrefix[Raw[Boolean[Run[NextClaims Others]]]]]]]]]]]]]]]].
   destruct(initialized_control_pair_nth_left _ _ _ _ _ _ InitialPair OriginalAt)as[candidate[CandidateAt Related]].
   assert(SecondSelected:nth_error(collective_threads second_state)index=Some candidate).
   { rewrite(frontier_pending _ _ _ _ Pair index ltac:(left;reflexivity));exact CandidateAt. }
   assert(Extension:memory_initialized_extension(collective_memory initial)(collective_memory state))by(eapply actual_collective_reachable_initialized_extension;exact Reach).
   pose proof(Translate original candidate setup_env publication_env(collective_memory state)final_memory(nth_error_In _ _ OriginalAt)Related Extension History Models CompleteEvidence OrdinaryPrefix)as Translated.
   set(physical:=thread_context(collective_thread original))in *.
   assert(CandidateNonwaiting:candidate=nonwaiting_thread physical 0%N(thread_state(collective_thread candidate))).
   { destruct Related as[context[environment[Old New]]];unfold physical;rewrite Old,New;reflexivity. }
   rewrite CandidateNonwaiting in SecondSelected.
   pose proof(actual_owned_boolean_static_contexts settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial Attached Initialized)as StaticPool.
   destruct(proj1(Forall_forall _ _)StaticPool original(nth_error_In _ _ OriginalAt))as[Bound Rest].
   assert(SecondSettings:collective_settings second_state=settings)by(rewrite <-(frontier_settings _ _ _ _ Pair);exact Settings).
   assert(SecondCapabilities:collective_capabilities second_state=capabilities)by(rewrite <-(frontier_capabilities _ _ _ _ Pair);exact StateCapabilities).
   destruct(actual_ordinary_prefix_and_barrier_arrival settings capabilities physical 0%N(thread_state(collective_thread candidate))(collective_memory state)
   ReturnExit[](protocol_barrier syntax)(protocol_post syntax)publication_env FinishThread final_memory second_state index
   Bound Capabilities(protocol_barrier_declaration_checked _ _ _ _ _ _ checked)SecondSettings SecondCapabilities
   (eq_sym(frontier_memory _ _ _ _ Pair))SecondSelected Translated)as[second_prefix[second_events[SecondBefore[SecondArrival SecondRun]]]].
   set(waiting_thread:=arrived_ordinary_thread physical 0%N ReturnExit[](protocol_barrier syntax)(protocol_post syntax)publication_env FinishThread).
   set(waiting:=with_collective state(replace_collective index waiting_thread(collective_threads state))final_memory(collective_publications state)).
   set(second_waiting:=with_collective second_state(replace_collective index waiting_thread(collective_threads second_state))final_memory(collective_publications second_state)).
   assert(WaitingReady:canonical_capacity_ready settings capabilities initial indices
    (claims++canonical_boolean_word_claims(physical_access_context physical)(partial(block_of_thread original))(flag(block_of_thread original))raw valid)waiting).
   { split;[eapply run_trace_reachable;[exact Reach|exact Run]|];split.
     - eapply run_barrier_schedule_valid;[exact Valid|].
       pose proof(run_trace_erasure(prefix++[AdvanceThread index])state)as Erased;rewrite Run in Erased;exact(eq_sym Erased).
     - split;[exact Settings|];split;[exact StateCapabilities|];split;[exact Publications|];split;[exact NextClaims|].
       intros other Member;rewrite Others;[apply Untouched;right;exact Member|intros Same;subst other;apply NotIn;exact Member]. }
   assert(SecondWaitingReach:reachable_collective second_initial second_waiting)by(eapply run_trace_reachable;[exact SecondReach|exact SecondRun]).
   assert(WaitingPair:paired_publication_frontier indices(collective_threads second_initial)waiting second_waiting).
   { eapply paired_publication_frontier_retire;[exact Pair|exact NotIn|exact Selected|].
     rewrite(frontier_pending _ _ _ _ Pair index ltac:(left;reflexivity));exact CandidateAt. }
   eapply IH;[exact TailUnique| |exact WaitingReady|exact SecondWaitingReach|exact WaitingPair].
   intros other Member;apply Bounded;right;exact Member.
Qed.
Theorem actual_owned_paired_publication_common_cut:
 exists cut,reachable_collective initial cut /\reachable_collective second_initial cut.
Proof.
 destruct(actual_owned_capacity_initial_metadata _ _ _ realization _ _ _ _ _ Initialized)as[Valid[Settings[StateCapabilities Publications]]].
 assert(Ready:canonical_capacity_ready settings capabilities initial(seq 0(length(collective_threads initial)))[]initial).
 { split;[constructor|];split;[exact Valid|];split;[exact Settings|];split;[exact StateCapabilities|];split;[reflexivity|];split;[constructor|intros;reflexivity]. }
 eapply actual_paired_capacity_constructed with(state:=initial)(second_state:=second_initial)(claims:=[])(indices:=seq 0(length(collective_threads initial))).
 - apply seq_NoDup.
 - intros index Member;apply in_seq in Member;destruct(nth_error(collective_threads initial)index)as[original|]eqn:At;
   [exists original;reflexivity|apply nth_error_None in At;lia].
 - exact Ready.
 - constructor.
 - apply paired_publication_frontier_initial;[exact(control_pair_settings _ _ _ _ InitialPair)|exact(control_pair_capabilities _ _ _ _ InitialPair)|exact(control_pair_memory _ _ _ _ InitialPair)|exact(control_pair_publications _ _ _ _ InitialPair)|].
   eapply Forall2_length;exact(control_pair_threads _ _ _ _ InitialPair).
Qed.
End Capacity.

End OutputProfile.
