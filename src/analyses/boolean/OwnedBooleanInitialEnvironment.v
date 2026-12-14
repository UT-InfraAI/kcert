(** * The actual owned initializer constructs each protocol environment.
    The original caller contract and finite parameter/attribution admission
    checks supply every initial Models fact. Caller buffers keep their original
    initialization and alias requirements. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryTotality LaunchContext ThreadStep Interleaving Barrier KernelArguments StaticScratch StaticAttributions AttributedInvocation Invocation CompactParticipants.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.IterationFootprints execution.StructuredControlFrame prefix.PrimitivePrefixIdentityFrame correspondence.OwnedScratchConstruction correspondence.OwnedOriginalEntryAgreement admission.OwnedArgumentAdmission admission.OwnedAttributionAdmission admission.ArgumentAdmission readonly.ReadonlyPrefixReadSetTransport mapping.RectangularCallerIdentities.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl boolean.CheckedBooleanPublicationPool.
Import ListNotations.
Definition owned_boolean_origin arguments declarations instances physical:runtime_environment:=
 match bind_attributions(argument_environment arguments)declarations instances(physical_access_context physical)with
 |Returned env=>env|_=>fun _=>None end.
Definition owned_boolean_environment_frame(origin:launch_context->runtime_environment)physical env:=existing_bindings_preserved(origin physical)env.
Theorem owned_boolean_frame_initial :forall origin physical,
 owned_boolean_environment_frame origin physical(origin physical).
Proof. intros origin physical id value Present;exact Present. Qed.
Theorem owned_boolean_frame_stable :forall origin physical,
 environment_frame_property(owned_boolean_environment_frame origin physical).
Proof. intros origin physical before after Extension Frame id value Present;apply Extension;apply Frame;exact Present. Qed.
Theorem actual_owned_boolean_origin :forall arguments declarations instances physical env,
 bind_attributions(argument_environment arguments)declarations instances(physical_access_context physical)=Returned env ->
 owned_boolean_origin arguments declarations instances physical=env.
Proof. intros;unfold owned_boolean_origin;rewrite H;reflexivity. Qed.
Theorem actual_owned_origin_tid_fresh :forall parameters values arguments declarations instances physical env tid,
 attach_arguments parameters values=Returned arguments ->
 ~In tid(map fst parameters) ->~In tid(map attribution_identity declarations) ->
 bind_attributions(argument_environment arguments)declarations instances(physical_access_context physical)=Returned env ->env tid=None.
Proof.
 intros parameters values arguments declarations instances physical env tid Attached Parameters Attributions Bound.
 rewrite(bind_attributions_frame _ _ _ _ _ _ Bound Attributions);apply lookup_argument_absent.
 rewrite(attached_argument_identities _ _ _ Attached);exact Parameters.
Qed.

Theorem initialized_owned_boolean_pre_pool :forall settings declarations(plan:owned_workgroup_plan settings declarations)caller
 (realization:owned_scratch_realization settings declarations caller)capabilities source parameters values schema arguments facts initial_facts initial operand_prefix syntax
 (checked:checked_boolean_block_protocol(launch_index_width(settings_limits settings))(launch_context_scope(settings_shape settings))initial_facts source operand_prefix syntax)
 partial_view flag_view,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller ->
 attach_arguments parameters values=Returned arguments ->
 derive_parameter_facts(launch_index_width(settings_limits settings))(settings_memory settings)schema 0 parameters=Some facts ->
 derive_owned_attribution_facts(settings_memory settings)declarations facts=Some initial_facts ->
 ~In(protocol_tid_id syntax)(map fst parameters) ->~In(protocol_tid_id syntax)(map attribution_identity declarations) ->
 initialize_owned_invocation _ _ _ realization capabilities source parameters values=Returned initial ->
 checked_boolean_pre_pool(launch_index_width(settings_limits settings))(settings_memory settings)(settings_limits settings)(settings_shape settings)
 (collective_memory initial)initial_facts source operand_prefix syntax checked partial_view flag_view
 (owned_boolean_environment_frame(owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization)))
 (owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization))initial.
Proof.
 intros settings declarations plan caller realization capabilities source parameters values schema arguments facts initial_facts initial operand_prefix syntax checked partial_view flag_view
 Contract Attached Derived Extended Parameters Attributions Initialized thread Member Unreleased.
 destruct(initialized_attributed_original_entry settings capabilities source
 (materialize_participants(settings_shape settings)CompleteLaunchParticipants)parameters values caller declarations(realized_owned_instances _ _ _ realization)
 initial arguments thread[]Attached Initialized Member eq_refl)as[participant[Thread[Bound[Context Agree]]]].
 subst thread;cbn[start_collective start_thread collective_thread thread_context thread_state seed_context seed_body seed_environment initial_thread_control].
 assert(Origin:owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization)(participant_context participant)=participant_environment participant).
 { eapply actual_owned_boolean_origin;exact Bound. }
 rewrite Origin.
 eapply checked_boolean_pre_initial.
 - exact(proj1(initialized_owned_invocation_member_models settings declarations plan caller realization capabilities source parameters values schema arguments facts initial_facts initial
   (participant_context participant)(participant_environment participant)Contract Attached Derived Extended Initialized Member)).
 - unfold owned_boolean_environment_frame;rewrite Origin;intros id value Present;exact Present.
 - left;eapply actual_owned_origin_tid_fresh;eassumption.
Qed.
