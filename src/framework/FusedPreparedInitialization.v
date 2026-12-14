(** Actual owned preparations supply the finite launch adapter's entry facts. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref LaunchContext ThreadStep KernelArguments StaticAttributions
 Interleaving Barrier Invocation AttributedInvocation LaunchCoverage CompactParticipants NormalizedInvocation FixedViews RankedLayout CollectiveRank PhaseAdmission.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationControl base.ContractArguments base.ContractInitialization memory.InferredWriteOrigins execution.StructuredControlFrame collective.CollectiveStructuredFrame correspondence.OwnedScratchConstruction execution.AttributedWriteFrames boolean.RetainedDescriptorFrames collective.CollectiveRetainedDescriptorFrames correspondence.OwnedOriginalEntryAgreement.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Analyses Require Import collective.SingleBarrierInitialization.
Import ListNotations.
Theorem owned_prepared_attributed_initial:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 initialize_attributed_invocation(baseline_settings target shape)(baseline_barriers(selected_contract target))
 (decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ preparation)))
 (materialize_participants shape CompleteLaunchParticipants)
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _ preparation))(input_values input)(input_caller input)
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ preparation))
 (owned_workgroup_instances(source_contract_memory target)shape(decoded_function_attributions(owned_preparation_kernel _ _ _ _ preparation))(input_caller input))=
 Returned(prepared_initial invocation).
Proof.
 intros target source selector shape preparation input invocation Prepared.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared)as[Finite[Global Actual]].
 exact Actual.
Qed.
Theorem owned_prepared_initial_positive_valid:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 collective_positive(prepared_initial invocation)/\collective_valid(prepared_initial invocation).
Proof.
 intros target source selector shape preparation input invocation Prepared.
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Prepared)as Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Full]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Full)as[Barriers Rest].
 split;[eapply initialize_barriers_positive|eapply initialize_barriers_valid];exact Barriers.
Qed.
Theorem owned_prepared_initial_publications:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->collective_publications(prepared_initial invocation)=[].
Proof.
 intros target source selector shape preparation input invocation Prepared.
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Prepared)as Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Full]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Full)as[Barriers Rest].
 eapply initialize_barriers_empty_publications;exact Barriers.
Qed.
Theorem owned_prepared_initial_write_frame:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 collective_structured_frame(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ preparation)))
 (inferred_write_environment(decoded_function_parameters(owned_preparation_kernel _ _ _ _ preparation))(input_values input)
 (map attribution_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _ preparation))))(prepared_initial invocation).
Proof.
 intros;eapply attributed_invocation_initial_write_frame;
 [eapply owned_prepared_attributed_initial;exact H|exact(proj1(owned_preparation_static_facts _ _ _ _ preparation))].
Qed.
Theorem initialized_participant_bound_context:forall settings capabilities body participants memory initial participant,
 initialize_full_launch settings capabilities body participants memory=Returned initial->In participant participants->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)(participant_context participant)=Returned tt.
Proof.
 intros settings capabilities body participants memory initial participant Initialized Member.
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Initialized)as[Barriers Rest].
 unfold initialize_barriers in Barriers.
 destruct(_&&_&&_);[|discriminate].
 destruct(initialize_interleaving _ _ _)as[state|reason| |reason|reason]eqn:Interleaving;cbn[bind_execution]in Barriers;try discriminate.
 unfold initialize_interleaving in Interleaving.
 destruct(check_launch _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Interleaving;try discriminate.
 destruct(check_pool settings _)as[[]|reason| |reason|reason]eqn:Pool;cbn[bind_execution]in Interleaving;try discriminate.
 apply(check_pool_member_context settings _
 (start_thread{|seed_context:=participant_context participant;seed_body:=body;seed_environment:=participant_environment participant|})Pool).
 apply in_map_iff;exists{|seed_context:=participant_context participant;seed_body:=body;seed_environment:=participant_environment participant|};split;[reflexivity|].
 apply in_map_iff;exists participant;split;[reflexivity|exact Member].
Qed.
Theorem owned_prepared_initial_bound_contexts:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->forall thread,In thread(collective_threads(prepared_initial invocation))->
 check_bound_launch_context(settings_limits(baseline_settings target shape))shape(thread_context(collective_thread thread))=Returned tt.
Proof.
 intros target source selector shape preparation input invocation Prepared thread Member.
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Prepared)as Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Full]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Full)as[Barriers Rest].
 rewrite(initialize_barriers_pool _ _ _ _ _ _ Barriers)in Member.
 apply in_map_iff in Member as[participant[<- Member]].
 eapply initialized_participant_bound_context;[exact Full|exact Member].
Qed.
Theorem owned_prepared_initial_retained_layouts:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)schema input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 input_contract_valid(source_contract_index target)(source_contract_memory target)
 (map snd(decoded_function_parameters(owned_preparation_kernel _ _ _ _ preparation)))schema(input_values input)(input_caller input)->
 forallb(fun parameter=>identity_argument_type(snd parameter))(decoded_function_parameters(owned_preparation_kernel _ _ _ _ preparation))=true->
 single_barrier_attributions_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _ preparation))->
 retained_fixed_views_region(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ preparation)))=true->
 retained_collective_descriptor_frame descriptor_injective(prepared_initial invocation).
Proof.
 intros target source selector shape preparation schema input invocation Prepared Contract Identity Attributions Body.
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Prepared)as Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Full]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Full)as[Barriers Rest].
 pose proof(attributed_participants_bindings _ _ _ _ _ Participants)as Bindings.
 unfold retained_collective_descriptor_frame;rewrite(initialize_barriers_pool _ _ _ _ _ _ Barriers).
 apply Forall_forall;intros thread Member;apply in_map_iff in Member as[participant[<- Member]].
 split;[|exact I];apply retained_initial_control_descriptor_frame;[exact Body|].
 eapply bind_identity_attributions_views;[exact Attributions| |apply(proj1(Forall_forall _ _)Bindings);exact Member].
 eapply contract_argument_environment_injective;[exact Contract|exact Identity|exact Attached].
Qed.
