(** Checked worker initialization derives the immutable source origin for every join strategy. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext KernelArguments StaticAttributions NormalizedInvocation
 Interleaving Barrier ThreadStep Invocation.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import FloatingObservation InputContract.
From Kcert.Analyses Require Import mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus admission.AdmissionCertificate prefix.PurePrefix correspondence.CanonicalParallelParentAgreement correspondence.OwnedOriginalEntryAgreement admission.MappedCollectiveAdmission.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.IterationControl.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization NestedHalfDotSourceFocus NestedHalfDotSourceAdmission SerialOutputFoldSourceFocus.
From Kcert.Analyses Require Import boolean.OwnedBooleanInitialContext.
From Kcert.Domains.halfdot Require Import OwnedParallelWriterSetup.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Domains.halfdot Require Import OriginalParallelLocalChecks.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate.
From Kcert.Domains.halfdot Require Import OriginalParallelEntryFreshness ParallelPhaseCandidate CheckedParallelWorker CheckedParallelWorkerEntry.
From Kcert.Domains.halfdot Require Import ActualOriginalParallelSetupAgreement.
From Kcert.Domains.halfdot Require Import ActualSourceBlockCoordinateMatch.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation local_parallel_extra_readset := (local_parallel_extra_readset (product_cap:=product_cap)).
Section OriginalOwnedEntry.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable phase:checked_parallel_phase_candidate target session bound initialized lanes source.
Variable entry:checked_parallel_worker_entry(product_cap:=product_cap)target session bound initialized lanes source phase.
Let candidate:=phase.
Let worker:=worker_entry_checked _ _ _ _ _ _ phase entry.
Let preparation:=phase_candidate_preparation _ _ _ _ _ _ candidate.
Let shape:=original_parallel_shape target session bound initialized lanes.
Let settings:=baseline_settings target shape.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let site:=initialized_nested_site _ _ _ initialized.
Let controls:=initialized_nested_controls _ _ _ initialized.
Let syntax:=phase_candidate_syntax _ _ _ _ _ _ candidate.

Theorem worker_parameters_are_immutable:
 decoded_function_parameters kernel=decoded_function_parameters(nested_source_kernel _ _ _ _ site).
Proof.
 unfold kernel,preparation.
 rewrite(phase_candidate_signature _ _ _ _ _ _ candidate).
 change(decoded_function_parameters(admitted_nested_source_kernel _ _ _ _(session_admission _ session))=
 decoded_function_parameters(nested_source_kernel _ _ _ _ site)).
 rewrite(admitted_nested_selected_kernel _ _ _ _ bound(session_admission _ session)site);reflexivity.
Qed.

Theorem worker_initial_member_has_attached_origin:forall input
 (focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input)
 (Finite:check_finite_memory(settings_memory settings)(input_caller input)=true)(Global:caller_globalsb(input_caller input)=true)
 capabilities initial physical origin,
 initialize_owned_candidate _ _ _ plan(input_caller input)Finite Global capabilities(input_values input)=Returned initial->
 In(start_collective(start_thread{|seed_context:=physical;seed_body:=decoded_body(decoded_function_region kernel);seed_environment:=origin|}))
 (collective_threads initial)->
 check_bound_launch_context(settings_limits settings)shape physical=Returned tt/\
 bind_attributions(argument_environment(ordinary_source_arguments focus))(decoded_function_attributions kernel)
 (realized_owned_instances _ _ _(realize_owned_candidate _ _ _ plan(input_caller input)Finite Global))(physical_access_context physical)=Returned origin.
Proof.
 intros input focus Finite Global capabilities initial physical origin Initialized Member.
 assert(Attached:attach_arguments(decoded_function_parameters kernel)(input_values input)=Returned(ordinary_source_arguments focus)).
 { rewrite worker_parameters_are_immutable;exact(ordinary_source_attached focus). }
 unfold initialize_owned_candidate in Initialized.
 destruct(actual_owned_member_context_and_binding settings(decoded_function_attributions kernel)(input_caller input)
 (realize_owned_candidate _ _ _ plan(input_caller input)Finite Global)capabilities(decoded_body(decoded_function_region kernel))
 (decoded_function_parameters kernel)(input_values input)(ordinary_source_arguments focus)initial
 (start_collective(start_thread{|seed_context:=physical;seed_body:=decoded_body(decoded_function_region kernel);seed_environment:=origin|}))
 Attached Initialized Member)as[participant[Thread[Owner[Context Bind]]]].
 inversion Thread;subst;auto.
Qed.

Theorem worker_initial_member_has_checked_block_coordinates:forall input
 (focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input)
 (Finite:check_finite_memory(settings_memory settings)(input_caller input)=true)(Global:caller_globalsb(input_caller input)=true)
 capabilities initial physical origin,
 initialize_owned_candidate _ _ _ plan(input_caller input)Finite Global capabilities(input_values input)=Returned initial->
 In(start_collective(start_thread{|seed_context:=physical;seed_body:=decoded_body(decoded_function_region kernel);seed_environment:=origin|}))
 (collective_threads initial)->
 check_execution_context(source_contract_index target)(PhysicalContext(settings_limits settings)physical)=Returned tt/\
 0<=gpu_identity_value physical GpuBlockId AxisY<original_parallel_rows _ _ _ initialized/\
 0<=gpu_identity_value physical GpuBlockId AxisX<original_parallel_columns _ _ _ initialized.
Proof.
 intros input focus Finite Global capabilities initial physical origin Initialized Member.
 destruct(worker_initial_member_has_attached_origin input focus Finite Global capabilities initial physical origin Initialized Member)
 as[Bound Origin].
 pose proof(bound_context_execution _ _ _ Bound)as Context.
 destruct(check_bound_launch_context_sound _ _ _ Bound)as[Shape Valid].
 destruct Valid as[Launch[ShapeValid[Blocks Threads]]].
 pose proof(axis_coordinates_range _ _ AxisY Blocks)as Rows.
 pose proof(axis_coordinates_range _ _ AxisX Blocks)as Columns.
 rewrite Shape in Rows,Columns.
 split;[exact Context|]. split;[exact Rows|exact Columns].
Qed.

Theorem worker_reached_frame_has_original_parameters:forall input
 (focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input)row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column)),
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local->
 parameter_environment(decoded_function_parameters kernel)(input_values input)(focused_dot_parent frame).
Proof.
 intros input focus row column local frame Row Column Bound.
 rewrite worker_parameters_are_immutable.
 destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[reached[Reached[Same Valid]]].
 eapply parameter_environment_preserved;[|exact(admitted_focus_original_parameters _ _ _ _ _ _ _ _ _ focus)].
 intros id value Known;eapply instruction_prefix_preserves_existing;[exact(focused_dot_prefix_reached frame)|].
 eapply source_rectangular_focus_preserves_existing;[exact Valid|exact Bound|].
 eapply instruction_prefix_preserves_existing;[exact(ordinary_source_prefix focus)|exact Known].
Qed.

Theorem worker_setup_derives_source_entry_facts:forall input
 (focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input)row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column))
 (Finite:check_finite_memory(settings_memory settings)(input_caller input)=true)(Global:caller_globalsb(input_caller input)=true)
 capabilities initial physical origin env(candidate_memory:byte_memory),
 serial_source_contract _ _ _ _(session_admission _ session)input->
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local->
 0<=gpu_identity_value physical GpuBlockId AxisX<ordinary_source_columns focus->
 output_offset(original_reached_column_slot focus row column)=
 2*(gpu_identity_value physical GpuBlockId AxisY*ordinary_source_columns focus+gpu_identity_value physical GpuBlockId AxisX)->
 initialize_owned_candidate _ _ _ plan(input_caller input)Finite Global capabilities(input_values input)=Returned initial->
 In(start_collective(start_thread{|seed_context:=physical;seed_body:=decoded_body(decoded_function_region kernel);seed_environment:=origin|}))
 (collective_threads initial)->
 eval_pure_prefix(source_contract_index target)(PhysicalContext(settings_limits settings)physical)(protocol_setup syntax)origin=Returned env->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (listed_memory(input_caller input))(parallel_chain_next_facts _ _ _ _ _ _ _ _ _(worker_parent _ _ _ _ _ _ phase worker))
 (focused_dot_parent frame)/\
 environments_agree_on(original_operand_entry_ids(nested_dot_form _ _ _ _ site))(focused_dot_parent frame)env/\
 env(nested_dot_upper _ _ _ _ site)=Some(ScalarBinding(Bits Index(Z.of_nat(Z.to_nat(ordinary_source_count focus)))))/\
 parameter_environment(decoded_function_parameters kernel)(input_values input)(focused_dot_parent frame).
Proof.
 intros input focus row column local frame Finite Global capabilities initial physical origin env candidate_memory
 Caller Row Column Bound SelectedColumn Offset Initialized Member History.
 destruct(actual_source_slot_and_candidate_block_have_equal_coordinates _ _ _ _ _ _ _ _ _ focus row column physical Row Column SelectedColumn Offset)
 as[RowCoordinate ColumnCoordinate].
 destruct(worker_initial_member_has_attached_origin input focus Finite Global capabilities initial physical origin Initialized Member)
 as[PhysicalBound Origin].
 destruct(worker_initial_member_has_checked_block_coordinates input focus Finite Global capabilities initial physical origin Initialized Member)
 as[Context[RowRange ColumnRange]].
 pose proof(owned_writer_setup_syntax _ _ _ _ _ _ _ _ _ _ _ _ _ _ (phase_candidate_writer _ _ _ _ _ _ candidate))as SetupSyntax.
 pose proof(owned_writer_setup_pure _ _ _ _ _ _ _ _ _ _ _ _ _ _ (phase_candidate_writer _ _ _ _ _ _ candidate))as Pure.
 change(protocol_setup syntax=canonical_parallel_parent_prefix(parallel_original_root site)(parallel_original_row site)
 (parallel_original_row_setup site)(parallel_original_column site)(nested_dot_prefix _ _ _ _ site)++original_parallel_extra site syntax)in SetupSyntax.
 change(forallb pure_prefix_instruction(protocol_setup syntax)=true)in Pure.
 rewrite SetupSyntax in Pure,History.
 assert(Parameters:parameter_environment(decoded_function_parameters kernel)(input_values input)(focused_dot_parent frame)).
 { exact(worker_reached_frame_has_original_parameters input focus row column local frame Row Column Bound). }
 assert(Facts:admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (listed_memory(input_caller input))(parallel_chain_next_facts _ _ _ _ _ _ _ _ _(worker_parent _ _ _ _ _ _ phase worker))(focused_dot_parent frame)/\
 environments_agree_on(original_operand_entry_ids(nested_dot_form _ _ _ _ site))(focused_dot_parent frame)env/\
 env(nested_dot_upper _ _ _ _ site)=Some(ScalarBinding(Bits Index(Z.of_nat(Z.to_nat(ordinary_source_count focus)))))).
 {
 eapply actual_original_frame_and_attributed_setup_derive_entry_agreement with
 (chain:=worker_parent _ _ _ _ _ _ phase worker).
 - exact candidate_memory.
 - exact Caller.
 - exact Row.
 - exact Column.
 - exact Bound.
 - exact RowCoordinate.
 - exact ColumnCoordinate.
 - exact RowRange.
 - exact ColumnRange.
 - exact Context.
 - exact Origin.
 - exact(worker_entry_exact_attribution_disjointness _ _ _ _ _ _ phase entry).
 - exact(local_parallel_extra_readset _ _ _ _ _ _ _ _(worker_local _ _ _ _ _ _ phase worker)).
 - exact Pure.
 - exact History.
 }
 destruct Facts as[Model[Agree Count]];split;[exact Model|]. split;[exact Agree|]. split;assumption.
Qed.
End OriginalOwnedEntry.

End CapacityProductCap.
