(** One canonical capacity step constructs arithmetic, actual arrival, and
    exact partial/flag claims from finite entry and protocol certificates. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryTotality LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress KernelArguments StaticScratch StaticAttributions AttributedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission collective.CollectivePostReplay collective.CollectiveInitializationFrame prefix.PurePrefix admission.PrimitivePrefixAdmissionControl execution.TerminalValueLoopExecution correspondence.OwnedScratchConstruction publication.WaitingPublishedWords.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.OwnedBooleanEntryFactory boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanInitialContext boolean.OwnedBooleanDenseViews.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import boolean.BooleanLanePublication vector.LanePublicationControl boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanPoolTransfer.
From Kcert.Analyses Require Import boolean.CheckedBooleanOrdinaryPublication boolean.OwnedBooleanOrdinaryMemory boolean.CanonicalBooleanArrivalClaims.
From Kcert.Analyses Require Import collective.OrdinaryBarrierArrival.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition actual_boolean_local_result_payload iw cfg context syntax parent memory fuel raw flag:Prop:=exists lower upper stride initial,
 parent(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index lower)) /\parent(protocol_upper_id syntax)=Some(ScalarBinding(Bits Index upper)) /\
 parent(protocol_stride_id syntax)=Some(ScalarBinding(Bits Index stride)) /\lookup_bindings parent[protocol_partial_initial syntax;protocol_validity_initial syntax]=Returned initial /\
 (0<=lower<scalar_half iw Index)%Z /\(0<=upper<scalar_half iw Index)%Z /\(0<stride<scalar_half iw Index)%Z /\
 run_runtime_for fuel iw boolean_local_types(ordinary_terminal_loop_body fuel iw cfg context parent(protocol_induction_id syntax)
 [protocol_partial_argument syntax;protocol_validity_argument syntax]boolean_local_types(protocol_local_body syntax))lower upper stride initial memory=
 Returned([FloatingBinding(FloatBits Binary32 raw);ScalarBinding(Bits(Integer W1)flag)],memory).
Theorem actual_boolean_local_result_payload_unique:forall iw cfg context syntax parent memory fuel first_raw first_flag second_raw second_flag,
 actual_boolean_local_result_payload iw cfg context syntax parent memory fuel first_raw first_flag->
 actual_boolean_local_result_payload iw cfg context syntax parent memory fuel second_raw second_flag->first_raw=second_raw /\first_flag=second_flag.
Proof.
 intros iw cfg context syntax parent memory fuel first_raw first_flag second_raw second_flag
 (lower&upper&stride&initial&Lower&Upper&Stride&Initial&LowerRange&UpperRange&StrideRange&First)
 (next_lower&next_upper&next_stride&next_initial&NextLower&NextUpper&NextStride&NextInitial&NextLowerRange&NextUpperRange&NextStrideRange&Second).
 rewrite Lower in NextLower;injection NextLower as SameLower;subst next_lower.
 rewrite Upper in NextUpper;injection NextUpper as SameUpper;subst next_upper.
 rewrite Stride in NextStride;injection NextStride as SameStride;subst next_stride.
 rewrite Initial in NextInitial;injection NextInitial as SameInitial;subst next_initial.
 rewrite First in Second;injection Second as SameRaw SameFlag;auto.
Qed.
Theorem actual_owned_capacity_participant_step:forall settings declarations(plan:owned_workgroup_plan settings declarations)caller
 (realization:owned_scratch_realization settings declarations caller)capabilities source parameters values schema arguments initial_facts syntax extent
 (entry:checked_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent)initial operand_prefix
 (checked:checked_boolean_block_protocol(launch_index_width(settings_limits settings))(launch_context_scope(settings_shape settings))initial_facts source operand_prefix syntax)
 inputs output slot fuel original state index claims,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller->
 attach_arguments parameters values=Returned arguments->initialize_owned_invocation _ _ _ realization capabilities source parameters values=Returned initial->
 barrier_capabilities_check capabilities=true->(N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked)<=fuel)%nat->
 In original(collective_threads initial)->reachable_collective initial state->collective_valid state->collective_settings state=settings->collective_capabilities state=capabilities->
 nth_error(collective_threads state)index=Some original->
 (forall current,reachable_collective initial current->forall selected next events event,traced_action(AdvanceThread selected)current=Returned(next,events)->
 In(MemoryEvent event)events->Kcert.Analyses.collective.BlockPoolConflicts.owned_block_pool_event inputs output slot current event)->
 exact_waiting_word_pool(settings_memory settings)claims state->
 let physical:=thread_context(collective_thread original)in
 let origin:=owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization)in
 let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)(block_of_thread original)in
 let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)(block_of_thread original)in
 exists setup_env raw valid publication_env final_memory prefix events,
 let waiting:=with_collective state(replace_collective index(arrived_ordinary_thread physical 0 ReturnExit[](protocol_barrier syntax)(protocol_post syntax)publication_env FinishThread)(collective_threads state))final_memory(collective_publications state)in
 eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)(protocol_setup syntax)(origin physical)=Returned setup_env /\
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)(collective_memory initial)
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))setup_env /\
 actual_boolean_local_result_payload(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 syntax setup_env(collective_memory state)fuel raw valid /\
 ordinary_boolean_publication_evidence(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)syntax setup_env(collective_memory state)fuel partial flag(Z.of_N(context_thread(physical_access_context physical))) /\
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 (thread_state(collective_thread original))(collective_memory state)
 (publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)publication_env)final_memory /\
 floating_raw_valid Binary32 raw /\(valid=0%Z\/valid=1%Z) /\
 run_trace(prefix++[AdvanceThread index])state=Returned(waiting,events) /\
 exact_waiting_word_pool(settings_memory settings)(claims++canonical_boolean_word_claims(physical_access_context physical)partial flag raw valid)waiting /\
 (forall other,other<>index->nth_error(collective_threads waiting)other=nth_error(collective_threads state)other).
Proof.
 intros settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial operand_prefix checked inputs output slot fuel original state index claims
 Contract Attached Initialized Capabilities Budget Member Reach Valid Settings StateCapabilities Selected Roles Claims physical origin partial flag.
 assert(Extension:memory_initialized_extension(collective_memory initial)(collective_memory state))by(eapply actual_collective_reachable_initialized_extension;exact Reach).
 destruct(actual_owned_member_ordinary_publication_prefix_at_memory settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial operand_prefix checked fuel original(collective_memory state)
 Contract Attached Initialized Extension Budget Member)as[setup_env[History[SetupModels[SetupExecution Evidence]]]].
 pose proof Evidence as CompleteEvidence;unfold ordinary_boolean_publication_evidence in Evidence.
 destruct Evidence as(lower&upper&stride&initial_values&raw&valid&local&publication_env&final_memory&Lower&Upper&Stride&InitialValues&LowerBounds&UpperBounds&StrideBounds&Execute&ForRun&Bind&Raw&Flag&LocalExecution&MemoryExtension&PartialWord&FlagWord&Wide&Boolean).
 assert(Full:thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 (thread_state(collective_thread original))(collective_memory state)(publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)publication_env)final_memory)
 by(eapply thread_execution_trans;[exact SetupExecution|exact LocalExecution]).
 pose proof(actual_owned_boolean_static_contexts settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial Attached Initialized)as StaticPool.
 destruct(proj1(Forall_forall _ _)StaticPool original Member)as[Bound[Scope[Y[Z[Stable[Views[PartialDense[FlagDense[Different[PartialSpace[FlagSpace Range]]]]]]]]]]].
 assert(CurrentPartial:dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)(collective_memory state)partial extent)
 by(eapply dense_owned_word_access_initialized_extension;[exact PartialDense|exact Extension]).
 assert(CurrentFlag:dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)(collective_memory state)flag extent)
 by(eapply dense_owned_word_access_initialized_extension;[exact FlagDense|exact Extension]).
 assert(Nonwaiting:original=nonwaiting_thread physical 0(thread_state(collective_thread original))).
 { destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Initialized Member)as[participant[Thread Rest]].
   unfold physical;rewrite Thread;reflexivity. }
 rewrite Nonwaiting in Selected.
 destruct(actual_boolean_prefix_arrives_with_exact_claims settings capabilities physical 0(thread_state(collective_thread original))(collective_memory state)
 (protocol_barrier syntax)(protocol_post syntax)publication_env final_memory state index partial flag extent raw valid
 Bound Capabilities(protocol_barrier_declaration_checked _ _ _ _ _ _ checked)Settings StateCapabilities eq_refl Selected
 CurrentPartial CurrentFlag PartialSpace FlagSpace Full PartialWord FlagWord)as[prefix[events[Run[NewClaims Others]]]].
 assert(OldClaims:exact_waiting_word_pool(settings_memory settings)claims
 (with_collective state(replace_collective index(arrived_ordinary_thread physical 0 ReturnExit[](protocol_barrier syntax)(protocol_post syntax)publication_env FinishThread)(collective_threads state))final_memory(collective_publications state))).
 { rewrite <-Settings;eapply actual_owned_run_keeps_exact_waiting_pool;[exact Roles|exact Reach|exact Valid|exact Run|rewrite Settings;exact Claims]. }
 exists setup_env,raw,valid,publication_env,final_memory,prefix,events;split;[exact History|];split;[exact SetupModels|];split.
 - exists lower,upper,stride,initial_values;repeat split;try assumption;tauto.
 - split;[exact CompleteEvidence|];split;[exact Full|];split;[exact Raw|];split;[exact Boolean|];split;[exact Run|];split;[apply Forall_app;split;[exact OldClaims|exact NewClaims]|exact Others].
Qed.

End OutputProfile.
