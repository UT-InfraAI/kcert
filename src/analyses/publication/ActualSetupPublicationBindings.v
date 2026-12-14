(** Actual checked setup establishes physical tid and both owned view bindings. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryTotality LaunchContext ThreadStep Interleaving Barrier KernelArguments StaticAttributions AttributedInvocation.
From Kcert.Analyses Require Import contextual.ContextualAdmission admission.PrimitivePrefixAdmissionControl prefix.PrimitivePrefixIdentityFrame prefix.PurePrefix publication.PublicationBindingFrame correspondence.OwnedScratchConstruction execution.IterationFootprints.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl.
From Kcert.Analyses Require Import boolean.OwnedBooleanEntryFactory boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanInitialContext boolean.OwnedBooleanDenseViews.
Import ListNotations.
Theorem actual_pure_history_keeps_physical_tid_pending:forall instructions iw(cfg:byte_memory_config)limits physical first final(memory:byte_memory)tracked,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt->dim_y(launch_block(context_launch physical))=1->dim_z(launch_block(context_launch physical))=1->
 forallb pure_prefix_instruction instructions=true->physical_tid_prefixb tracked instructions=true->physical_tid_pending tracked physical first->
 eval_pure_prefix iw(PhysicalContext limits physical)instructions first=Returned final->physical_tid_pending tracked physical final.
Proof.
 induction instructions as[|instruction instructions IH];intros iw cfg limits physical first final memory tracked Context Y Z Pure Writers Pending Run.
 - inversion Run;subst;exact Pending.
 - cbn[forallb]in Pure;apply andb_true_iff in Pure as[Pure RestPure].
   unfold physical_tid_prefixb in Writers;cbn[forallb]in Writers;apply andb_true_iff in Writers as[Writer RestWriters].
   cbn[eval_pure_prefix]in Run;destruct(eval_pure_instruction iw(PhysicalContext limits physical)instruction first)as[local|reason| |reason|reason]eqn:Head;cbn[bind_execution]in Run;try discriminate.
   assert(Ordinary:eval_instruction_in_context iw cfg(PhysicalContext limits physical)0 no_nested_runner instruction first memory=Returned(local,memory)).
   { rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Pure),Head;reflexivity. }
   eapply(IH iw cfg limits physical local final memory tracked);[exact Context|exact Y|exact Z|exact RestPure|exact RestWriters| |exact Run].
   eapply actual_setup_instruction_preserves_physical_tid;[exact Context|exact Y|exact Z|exact Writer|exact Pending|exact Ordinary].
Qed.
Theorem actual_owned_member_setup_has_publication_bindings:forall settings declarations(plan:owned_workgroup_plan settings declarations)caller
 (realization:owned_scratch_realization settings declarations caller)capabilities source parameters values schema arguments initial_facts syntax extent
 (entry:checked_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent)initial operand_prefix
 (checked:checked_boolean_block_protocol(launch_index_width(settings_limits settings))(launch_context_scope(settings_shape settings))initial_facts source operand_prefix syntax)
 original setup,
 attach_arguments parameters values=Returned arguments->initialize_owned_invocation _ _ _ realization capabilities source parameters values=Returned initial->
 In original(collective_threads initial)->
 let physical:=thread_context(collective_thread original)in
 let origin:=owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization)in
 let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)(block_of_thread original)in
 let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)(block_of_thread original)in
 eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)(protocol_setup syntax)(origin physical)=Returned setup->
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)(collective_memory initial)
 (boolean_protocol_setup_facts _ _ _ _ _ _ checked)setup->
 publication_bindings(protocol_partial_view_id syntax)(protocol_flag_view_id syntax)(protocol_tid_id syntax)partial flag(Z.of_N(context_thread(physical_access_context physical)))setup.
Proof.
 intros settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial operand_prefix checked original setup Attached Initialized Member
 physical origin partial flag History Models.
 pose proof(actual_owned_boolean_static_contexts settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial Attached Initialized)as Statics.
 destruct(proj1(Forall_forall _ _)Statics original Member)as[Bound[Scope[Y[Z[Stable[Views Rest]]]]]].
 destruct(Views(origin physical)(owned_boolean_frame_initial origin physical))as[Partial Flag].
 assert(Absent:origin physical(protocol_tid_id syntax)=None).
 { destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Initialized Member)as[participant[Thread[Owner[Context Binding]]]].
   unfold origin,physical;rewrite Thread;cbn[start_collective start_thread collective_thread thread_context seed_context].
   rewrite(actual_owned_boolean_origin _ _ _ _ _ Binding).
   eapply actual_owned_origin_tid_fresh;[exact Attached|exact(proj1(boolean_owned_tid_freshb_sound _ _ _(owned_boolean_tid_fresh _ _ _ _ _ _ _ entry)))|
   exact(proj2(boolean_owned_tid_freshb_sound _ _ _(owned_boolean_tid_fresh _ _ _ _ _ _ _ entry)))|exact Binding]. }
 assert(Pending:physical_tid_pending(protocol_tid_id syntax)physical setup).
 { eapply(actual_pure_history_keeps_physical_tid_pending(protocol_setup syntax)(launch_index_width(settings_limits settings))(settings_memory settings)(settings_limits settings)physical(origin physical)setup(collective_memory initial)(protocol_tid_id syntax));
 [exact(Kcert.Analyses.admission.MappedCollectiveAdmission.bound_context_execution _ _ _ Bound)|exact Y|exact Z|exact(protocol_setup_pure_checked _ _ _ _ _ _ checked)|
 exact(protocol_lane_writer_checked _ _ _ _ _ _ checked)|left;exact Absent|exact History]. }
 assert(Tid:setup(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index(Z.of_N(context_thread(physical_access_context physical)))))).
 { destruct Pending as[Missing|Present];[|exact Present].
   pose proof(Models(protocol_tid_id syntax))as Known;unfold boolean_protocol_setup_facts in Known;rewrite(protocol_lane_fact_present _ _ _ _ _ _ checked)in Known;destruct Known as[binding[Known Model]];congruence. }
 split;[eapply pure_prefix_preserves_existing;[exact History|exact Partial]|];split;[eapply pure_prefix_preserves_existing;[exact History|exact Flag]|exact Tid].
Qed.
