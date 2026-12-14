(** Owned initialization and the unchanged signature derive the actual source
    argument origin. No origin or agreement callback is supplied by a caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext KernelArguments StaticAttributions NormalizedInvocation
 Interleaving Barrier ThreadStep Invocation.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import FloatingObservation InputContract.
From Kcert.Analyses Require Import mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus admission.AdmissionCertificate prefix.PurePrefix correspondence.CanonicalParallelParentAgreement correspondence.OwnedOriginalEntryAgreement admission.MappedCollectiveAdmission.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport prefix.PrefixExecution execution.IterationControl.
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
From Kcert.Domains.halfdot Require Import OriginalParallelEntryFreshness.
From Kcert.Domains.halfdot Require Import ActualOriginalParallelSetupAgreement.
From Kcert.Domains.halfdot Require Import ActualSourceBlockCoordinateMatch ActualParallelWorkerEntry CheckedParallelWorkerEntry ParallelPhaseCandidate.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation local_parallel_extra_readset := (local_parallel_extra_readset (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation original_entry_has_exact_attribution_disjointness := (original_entry_has_exact_attribution_disjointness (product_cap:=product_cap)).
Local Notation parallel_candidate_local := (parallel_candidate_local (product_cap:=product_cap)).
Local Notation parallel_candidate_parent := (parallel_candidate_parent (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation parallel_candidate_signature := (parallel_candidate_signature (product_cap:=product_cap)).
Local Notation parallel_candidate_syntax := (parallel_candidate_syntax (product_cap:=product_cap)).
Local Notation parallel_candidate_writer := (parallel_candidate_writer (product_cap:=product_cap)).
Section OriginalOwnedEntry.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable entry:checked_original_parallel_entry target session bound initialized lanes source.
Let candidate:=original_entry_candidate _ _ _ _ _ _ entry.
Let preparation:=parallel_candidate_preparation _ _ _ _ _ _ candidate.
Let shape:=original_parallel_shape target session bound initialized lanes.
Let settings:=baseline_settings target shape.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let site:=initialized_nested_site _ _ _ initialized.
Let controls:=initialized_nested_controls _ _ _ initialized.
Let syntax:=parallel_candidate_syntax _ _ _ _ _ _ candidate.

Theorem actual_original_parallel_parameters_are_immutable:
 decoded_function_parameters kernel=decoded_function_parameters(nested_source_kernel _ _ _ _ site).
Proof.
 exact (@worker_parameters_are_immutable target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate)).
Qed.

Theorem actual_owned_initial_member_has_original_attached_origin:forall input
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
 exact (@worker_initial_member_has_attached_origin target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate)).
Qed.

Theorem actual_owned_initial_member_has_checked_block_coordinates:forall input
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
 exact (@worker_initial_member_has_checked_block_coordinates target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate)).
Qed.

Theorem actual_same_reached_frame_has_original_parameters:forall input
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
 exact (@worker_reached_frame_has_original_parameters target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate)).
Qed.

Theorem actual_original_based_owned_setup_derives_source_entry_facts:forall input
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
 (listed_memory(input_caller input))(parallel_chain_next_facts _ _ _ _ _ _ _ _ _(parallel_candidate_parent _ _ _ _ _ _ candidate))
 (focused_dot_parent frame)/\
 environments_agree_on(original_operand_entry_ids(nested_dot_form _ _ _ _ site))(focused_dot_parent frame)env/\
 env(nested_dot_upper _ _ _ _ site)=Some(ScalarBinding(Bits Index(Z.of_nat(Z.to_nat(ordinary_source_count focus)))))/\
 parameter_environment(decoded_function_parameters kernel)(input_values input)(focused_dot_parent frame).
Proof.
 exact (@worker_setup_derives_source_entry_facts product_cap target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) (original_parallel_worker_entry target session bound initialized lanes source entry)).
Qed.
End OriginalOwnedEntry.

End CapacityProductCap.
