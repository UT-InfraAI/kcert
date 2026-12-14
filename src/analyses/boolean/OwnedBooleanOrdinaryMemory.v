(** Every actual owned participant has a constructed ordinary pre-publication
    prefix from the original caller contract and the checked source facts. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryTotality LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier KernelArguments StaticScratch StaticAttributions AttributedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission prefix.PurePrefix admission.PrimitivePrefixAdmissionControl prefix.PrimitivePrefixIdentityFrame admission.OwnedAttributionAdmission correspondence.OwnedScratchConstruction execution.StructuredControlFrame.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.OwnedBooleanEntryFactory boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanInitialContext boolean.OwnedBooleanDenseViews.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanPoolTransfer.
From Kcert.Analyses Require Import boolean.CheckedBooleanOrdinaryPublication.
Import ListNotations.
Theorem actual_owned_member_ordinary_publication_prefix_at_memory:forall settings declarations(plan:owned_workgroup_plan settings declarations)caller
 (realization:owned_scratch_realization settings declarations caller)capabilities source parameters values schema arguments initial_facts syntax extent
 (entry:checked_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent)initial operand_prefix
 (checked:checked_boolean_block_protocol(launch_index_width(settings_limits settings))(launch_context_scope(settings_shape settings))initial_facts source operand_prefix syntax)fuel thread memory,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller->
 attach_arguments parameters values=Returned arguments->initialize_owned_invocation _ _ _ realization capabilities source parameters values=Returned initial->
 memory_initialized_extension(collective_memory initial)memory->
 (N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked)<=fuel)%nat->In thread(collective_threads initial)->
 let physical:=thread_context(collective_thread thread)in
 let origin:=owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization)in
 let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)(block_of_thread thread)in
 let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)(block_of_thread thread)in
 exists setup_env,eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)(protocol_setup syntax)(origin physical)=Returned setup_env /\
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)(collective_memory initial)
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))setup_env /\
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 (thread_state(collective_thread thread))memory
 (ThreadRunning ReturnExit[](RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax))setup_env FinishThread)memory /\
 ordinary_boolean_publication_evidence(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 syntax setup_env memory fuel partial flag(Z.of_N(context_thread(physical_access_context physical))).
Proof.
 intros settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial operand_prefix checked fuel thread memory Contract Attached Initialized Extension Budget Member physical origin partial flag.
 pose proof(actual_owned_boolean_static_contexts settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial Attached Initialized)as StaticPool.
 pose proof(proj1(Forall_forall _ _)StaticPool thread Member)as Static.
 destruct Static as[Bound[Scope[Y[Z[Stable[Views[PartialDense[FlagDense[Different[PartialSpace[FlagSpace Range]]]]]]]]]]].
 destruct(actual_owned_member_context_and_binding settings declarations caller realization capabilities source parameters values arguments initial thread Attached Initialized Member)
 as[participant[Thread[Owner[ParticipantBound Binding]]]].
 assert(Origin:origin physical=participant_environment participant).
 { unfold origin,physical;rewrite Thread;cbn[start_collective start_thread collective_thread thread_context seed_context].
   eapply actual_owned_boolean_origin;exact Binding. }
 assert(Physical:physical=participant_context participant)by(unfold physical;rewrite Thread;reflexivity).
 assert(Control:thread_state(collective_thread thread)=ThreadRunning ReturnExit[]source(origin physical)FinishThread).
 { rewrite Thread;cbn[start_collective start_thread collective_thread thread_state initial_thread_control seed_body seed_environment];rewrite Origin;reflexivity. }
 assert(Models:admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)(collective_memory initial)initial_facts(origin physical)).
 { assert(ParticipantMember:In(start_collective(start_thread{|seed_context:=participant_context participant;seed_body:=source;seed_environment:=participant_environment participant|}))(collective_threads initial))by(rewrite <-Thread;exact Member).
   pose proof(proj1(initialized_owned_invocation_member_models settings declarations plan caller realization capabilities source parameters values schema arguments
   (owned_boolean_parameter_facts _ _ _ _ _ _ _ entry)initial_facts initial(participant_context participant)(participant_environment participant)
   Contract Attached(owned_boolean_parameters_derived _ _ _ _ _ _ _ entry)(owned_boolean_attributions_derived _ _ _ _ _ _ _ entry)Initialized ParticipantMember))as InitialModels.
   rewrite <-Physical in InitialModels;rewrite <-Origin in InitialModels;exact InitialModels. }
 assert(Pending:physical_tid_pending(protocol_tid_id syntax)physical(origin physical)).
 { left;rewrite Origin;eapply actual_owned_origin_tid_fresh;[exact Attached|exact(proj1(boolean_owned_tid_freshb_sound _ _ _(owned_boolean_tid_fresh _ _ _ _ _ _ _ entry)))|exact(proj2(boolean_owned_tid_freshb_sound _ _ _(owned_boolean_tid_fresh _ _ _ _ _ _ _ entry)))|exact Binding]. }
 destruct(Views(origin physical)(owned_boolean_frame_initial origin physical))as[PartialBinding FlagBinding].
 assert(CurrentPartial:dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)memory partial extent)by(eapply dense_owned_word_access_initialized_extension;[exact PartialDense|exact Extension]).
 assert(CurrentFlag:dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)memory flag extent)by(eapply dense_owned_word_access_initialized_extension;[exact FlagDense|exact Extension]).
 rewrite Control.
 eapply checked_boolean_ordinary_pre_prefix;[exact Models|exact Scope|exact(Kcert.Analyses.admission.MappedCollectiveAdmission.bound_context_execution _ _ _ Bound)|exact Y|exact Z|exact Extension|exact Budget|exact CurrentPartial|exact CurrentFlag|exact Different|exact Range|exact PartialBinding|exact FlagBinding|exact Pending].
Qed.
