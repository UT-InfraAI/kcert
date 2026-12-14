(** Finite source, entry, post and writer certificates produce the actual full
    phase source certificate. Every initial premise follows from the original
    caller contract and the owned initializer; callers supply no trace oracle. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref MemoryTotality LaunchContext ThreadStep Interleaving Barrier Trace KernelArguments StaticAttributions PhaseAdmission.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredControlFrame execution.IterationControl base.ContractInitialization base.ContractArguments correspondence.OriginalInputOutputEvents correspondence.OwnedScratchConstruction.
From Kcert.Domains.halfdot Require Import DeferredIndexWriterPool.
From Kcert.Analyses Require Import collective.CollectiveBarrierViews.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceAdmission.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl.
From Kcert.Analyses Require Import boolean.CheckedBooleanCollectiveAdmission boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanEntryFactory boolean.OwnedBooleanDenseViews boolean.OwnedBooleanInitialContext boolean.OwnedBooleanCollectiveInitialization.
From Kcert.Domains.halfdot Require Import OwnedParallelWriterSetup OwnedDeferredWriterInitial OwnedBooleanEventSourceFactory OwnedBooleanPoolEventRoles.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
From Kcert.Analyses Require Import correspondence.SourceIndexWriterControl.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
From Kcert.Spec.ir Require Import RuntimeTypes StaticTypes.
From Kcert.Spec.machine Require Import NormalizedInvocation RankedLayout.
From Kcert.Analyses.admission Require Import ArgumentAdmission.
From Kcert.Analyses.base Require Import ContractArguments.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem entry_environment_owned_output_view:forall parameters iw env position id extent,
 check_entry_environment iw(map fst parameters)(map snd parameters)env=true->
 nth_error parameters position=Some(id,FloatingMemrefType owned_output_format(rank_one_constraints owned_output_storage extent))->
 exists view,env id=Some(FloatingMemrefBinding owned_output_format view)/\
 view_element view=owned_output_storage/\view_space view=GlobalSpace/\view_offset view=0/\view_extents view=[extent]/\view_strides view=[1].
Proof.
 intros parameters iw env position id extent Checked ParameterChecked.
 destruct(entry_environment_parameter _ _ _ _ _ _ Checked ParameterChecked)as[value[Binding Typed]].
 destruct value as[scalar|descriptor|floating|actual view];try discriminate.
 apply runtime_floating_memref_binding_spec in Typed as[Format[View Cast]];subst actual.
 destruct(memref_cast_type_guarantee _ _ _ _ Cast)as[Same[Shape[Element[Space[Offset[Extents[Strides Identity]]]]]]].
 cbn[rank_one_constraints constraint_element constraint_space constraint_offset constraint_extents constraint_strides known_dimension]
 in Element,Space,Offset,Extents,Strides.
 apply known_dimensions_single in Extents,Strides.
 exists view;repeat split;assumption.
Qed.
Theorem actual_boolean_source_output_argument:forall iw cfg parameters schema values caller arguments position id extent,
 NoDup(map fst parameters)->input_contract_valid iw cfg(map snd parameters)schema values caller->attach_arguments parameters values=Returned arguments->
 boolean_output_parameterb parameters position id extent=true->exists output,
 argument_environment arguments id=Some(FloatingMemrefBinding owned_output_format output) /\argument_view values position=Some output /\
 view_element output=owned_output_storage /\view_space output=GlobalSpace /\view_offset output=0 /\view_extents output=[extent] /\view_strides output=[1].
Proof.
 intros iw cfg parameters schema values caller arguments position id extent Unique Contract Attached Checked.
 pose proof(boolean_output_parameterb_sound _ _ _ _ Checked)as ParameterChecked.
 destruct(entry_environment_owned_output_view parameters iw(argument_environment arguments)position id extent
 (contract_entry_environment_checked _ _ _ _ _ _ _ Contract Unique Attached)ParameterChecked)as[output[Binding Layout]].
 exists output;split;[exact Binding|];split;[|exact Layout].
 destruct(attached_parameter_environment _ _ _ Unique Attached position id(FloatingMemrefType owned_output_format(rank_one_constraints owned_output_storage extent))ParameterChecked)
 as[value[Value Env]];rewrite Binding in Env;injection Env as Same;subst value.
 unfold argument_view;rewrite Value;reflexivity.
Qed.
Theorem finite_owned_boolean_phase_source:forall settings declarations(plan:owned_workgroup_plan settings declarations)caller
 (realization:owned_scratch_realization settings declarations caller)capabilities source parameters values schema arguments initial_facts syntax extent
 (entry:checked_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent)initial operand_prefix
 (checked:checked_boolean_block_protocol(launch_index_width(settings_limits settings))(launch_context_scope(settings_shape settings))initial_facts source operand_prefix syntax)
 roles(post_checked:checked_canonical_post(launch_index_width(settings_limits settings))(settings_shape settings)(boolean_protocol_final_facts _ _ _ _ _ _ checked)
 roles parameters operand_prefix(protocol_post syntax))source_root row row_setup column dot extra index left right pitch output_position output_extent
 (writer_setup:checked_owned_parallel_writer_setup declarations parameters(protocol_setup syntax)(boolean_protocol_following syntax)
 source_root row row_setup column dot extra index left right pitch)
 (event_source:checked_boolean_event_source settings parameters schema syntax roles operand_prefix
 (fold_right RegionDo(boolean_protocol_following syntax)extra)index pitch extent output_position output_extent),
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller->
 attach_arguments parameters values=Returned arguments->initialize_owned_invocation _ _ _ realization capabilities source parameters values=Returned initial->
 phase_source_certificate initial.
Proof.
 intros settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial operand_prefix checked
 roles post_checked source_root row row_setup column dot extra index left right pitch output_position output_extent writer_setup event_source Contract Attached Initialized.
 set(origin:=owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization)).
 set(partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)).
 set(flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)).
 set(root:=fold_right RegionDo(boolean_protocol_following syntax)extra).
 destruct(actual_boolean_source_output_argument _ _ _ _ _ _ _ _ _ _(owned_boolean_parameters_unique _ _ _ _ _ _ _ entry)Contract Attached
 (event_source_output_parameter _ _ _ _ _ _ _ _ _ _ _ _ event_source))as[output[OutputBinding[OutputArgument[Element[Global[Offset[Extents Strides]]]]]]].
 destruct(initialized_owned_boolean_collective_invariants settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry
 initial operand_prefix checked roles operand_prefix post_checked Contract Attached Initialized)as[Positive[Valid[Disjoint[Layouts Mixed]]]].
 assert(Writers:deferred_writer_pool settings(protocol_setup syntax)(boolean_protocol_following syntax)origin index left right pitch root initial).
 { eapply(actual_owned_deferred_writer_pool settings declarations caller realization capabilities source parameters values arguments initial(protocol_setup syntax)(boolean_protocol_following syntax)
 source_root row row_setup column dot extra index left right pitch writer_setup);
 [exact(protocol_source_identity _ _ _ _ _ _ checked)|exact Attached|exact Initialized]. }
 assert(Sources:Forall(fun thread=>boolean_source_event_context settings syntax(owned_boolean_environment_frame origin)origin roles parameters values index left right pitch root output(thread_context(collective_thread thread)))(collective_threads initial)).
 { pose proof(actual_owned_deferred_writer_contexts settings declarations caller realization capabilities source parameters values arguments initial(protocol_setup syntax)(boolean_protocol_following syntax)
 source_root row row_setup column dot extra index left right pitch writer_setup(owned_boolean_parameters_unique _ _ _ _ _ _ _ entry)Attached Initialized)as Contexts.
 apply Forall_forall;intros thread Member.
 destruct(proj1(Forall_forall _ _)Contexts thread Member)as[Bound[Boundary Parameters]].
 split;[exact Boundary|];split.
 - intros env Frame;split;[eapply parameter_environment_preserved;[exact Frame|exact Parameters]|].
   apply Frame.
   destruct(actual_owned_member_context_and_binding _ _ _ _ _ _ _ _ _ _ _ Attached Initialized Member)as[participant[Thread[Owner[BoundAgain Binding]]]].
   subst thread;cbn[start_collective start_thread collective_thread thread_context seed_context];unfold origin.
   rewrite(actual_owned_boolean_origin _ _ _ _ _ Binding);eapply bind_attributions_keeps_existing;[exact Binding|exact OutputBinding].
 - destruct(check_bound_launch_context_sound _ _ _ Bound)as[Shape Rest];split;[rewrite Shape;exact(event_source_pitch _ _ _ _ _ _ _ _ _ _ _ _ event_source)|].
   split;[rewrite Shape;exact(event_source_flat _ _ _ _ _ _ _ _ _ _ _ _ event_source)|].
   eapply actual_bound_context_block_range;[exact Bound|exact(event_source_grid_safe _ _ _ _ _ _ _ _ _ _ _ _ event_source)]. }
 assert(CompleteExtent:extent=dimensions_volume(launch_block(settings_shape settings))).
 { unfold dimensions_volume;rewrite(owned_boolean_block_y _ _ _ _ _ _ _ entry),(owned_boolean_block_z _ _ _ _ _ _ _ entry).
   rewrite(owned_boolean_block_extent _ _ _ _ _ _ _ entry);ring. }
 eapply actual_boolean_pool_phase_source with(settings:=settings)(base:=collective_memory initial)(initial_facts:=initial_facts)(source:=source)(operand_prefix:=operand_prefix)
 (syntax:=syntax)(checked:=checked)(partial_view:=partial)(flag_view:=flag)(P:=owned_boolean_environment_frame origin)(origin:=origin)(extent:=extent)(roles:=roles)
 (parameters:=parameters)(post_checked:=post_checked)(schema:=schema)(values:=values)(entries:=caller)(index:=index)(left:=left)(right:=right)(pitch:=pitch)(writer_root:=root)(output:=output);
 [exact Contract|exact(event_source_partial_identity _ _ _ _ _ _ _ _ _ _ _ _ event_source)|exact(event_source_flag_identity _ _ _ _ _ _ _ _ _ _ _ _ event_source)|
 exact(event_source_tid_identity _ _ _ _ _ _ _ _ _ _ _ _ event_source)|exact(event_source_extent _ _ _ _ _ _ _ _ _ _ _ _ event_source)|exact CompleteExtent|
 exact(output_writer_operands_distinct _ _ _ _ _ _(owned_writer_certificate _ _ _ _ _ _ _ _ _ _ _ _ _ _ writer_setup))|
 exact(output_writer_checked _ _ _ _ _ _(owned_writer_certificate _ _ _ _ _ _ _ _ _ _ _ _ _ _ writer_setup))|
 exact(event_source_indices _ _ _ _ _ _ _ _ _ _ _ _ event_source)|exact Element|exact Offset|exact Strides|exact Global|
 exact Positive|exact Valid| |exact Layouts|exact Disjoint|].
 - split;[exact Mixed|];split;[exact Writers|exact Sources].
 - eapply checked_original_input_output_allocations_separated;[exact Contract|exact OutputArgument|exact(event_source_separated _ _ _ _ _ _ _ _ _ _ _ _ event_source)].
Qed.

End OutputProfile.
