From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate CheckedParallelWorkerEntry ParallelWorkerNumericalChecks ParallelWorkerResultBindings.
(** Actual source and retained publication executions bind leader operands. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext KernelArguments StaticAttributions NormalizedInvocation Invocation Interleaving Barrier ThreadStep Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Analyses Require Import execution.IterationControl readonly.ReadonlyGlobalPrefixContext.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax.
From Kcert.Analyses Require Import memory.ModeledExactReadset publication.ActualOrdinaryPublicationFrame execution.ParallelCoordinateExecution.
From Kcert.Domains.halfdot Require Import LeaderDecodedLoop.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import CheckedParallelOutputBindings OwnedParallelWriterSetup.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus mapping.RectangularLaneOwners admission.MappedCollectiveAdmission correspondence.CanonicalParallelParentAgreement halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport prefix.PurePrefix.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Analyses Require Import correspondence.OriginalInputOutputEvents collective.BlockPoolConflicts correspondence.OwnedScratchConstruction.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores NestedHalfDotContextInitialization OriginalParallelSyntax OriginalParallelLocalChecks OriginalParallelCandidate OriginalParallelEntryFreshness OriginalParallelNumericalChecks ActualOriginalOwnedEntry OriginalParallelCallerBounds OriginalColumnInitialBaseFrame ActualOriginalColumnInputFrames.
From Kcert.Analyses Require Import boolean.OwnedBooleanInitialContext boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanDenseViews boolean.OwnedBooleanEntryFactory.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity boolean.RetainedCanonicalCapacity.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic ActualOwnedSourcePublicationArithmetic.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation actual_original_based_owned_setup_derives_source_entry_facts := (actual_original_based_owned_setup_derives_source_entry_facts (product_cap:=product_cap)).
Local Notation actual_original_parallel_parameters_are_immutable := (actual_original_parallel_parameters_are_immutable (product_cap:=product_cap)).
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation checked_original_parallel_numerical_entry := (checked_original_parallel_numerical_entry (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation original_numerical_publication_absence_closed := (original_numerical_publication_absence_closed (product_cap:=product_cap)).
Local Notation original_numerical_setup := (original_numerical_setup (product_cap:=product_cap)).
Local Notation parallel_candidate_entry := (parallel_candidate_entry (product_cap:=product_cap)).
Local Notation parallel_candidate_initial_facts := (parallel_candidate_initial_facts (product_cap:=product_cap)).
Local Notation parallel_candidate_parent := (parallel_candidate_parent (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation parallel_candidate_protocol := (parallel_candidate_protocol (product_cap:=product_cap)).
Local Notation parallel_candidate_syntax := (parallel_candidate_syntax (product_cap:=product_cap)).
Local Notation parallel_candidate_writer := (parallel_candidate_writer (product_cap:=product_cap)).
Lemma actual_scalar_binding_returns_lookup:forall env id value,
 env id=Some(ScalarBinding value)->lookup_scalar env id=Returned value.
Proof. intros env id value Binding;unfold lookup_scalar;rewrite Binding;reflexivity. Qed.
Section ResultBindings.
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
Let checked:=parallel_candidate_protocol _ _ _ _ _ _ candidate.
Let parameters:=decoded_function_parameters kernel.
Let declarations:=decoded_function_attributions kernel.
Variable input:normalized_invocation_input.
Variable focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input.
Variable Finite:check_finite_memory(settings_memory settings)(input_caller input)=true.
Variable Global:caller_globalsb(input_caller input)=true.
Let realization:=realize_owned_candidate _ _ _ plan(input_caller input)Finite Global.
Let origin:=owned_boolean_origin(ordinary_source_arguments focus)declarations(realized_owned_instances _ _ _ realization).
Variable capabilities:barrier_capabilities.
Variable initial:barrier_state.
Variable fuel:nat.
Let evidence:=retained_capacity_result_evidence settings declarations(input_caller input)realization
 (decoded_body(decoded_function_region kernel))parameters(session_schema _ session)(ordinary_source_arguments focus)
 (parallel_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes(parallel_candidate_entry _ _ _ _ _ _ candidate)initial
 (half_dot_prefix(nested_dot_form _ _ _ _ site))checked fuel.
Theorem actual_original_parallel_result_derives_output_bindings:forall row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column))result,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 initialize_owned_candidate _ _ _ plan(input_caller input)Finite Global capabilities(input_values input)=Returned initial->
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local->
 evidence result->
 source_entry_index(focused_source_row_entry row)=gpu_identity_value(thread_context(collective_thread(capacity_result_original result)))GpuBlockId AxisY->
 source_entry_index column=gpu_identity_value(thread_context(collective_thread(capacity_result_original result)))GpuBlockId AxisX->
 forall(numerical:checked_original_parallel_numerical_entry _ _ _ _ _ _ entry),
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (listed_memory(input_caller input))(parallel_chain_next_facts _ _ _ _ _ _ _ _ _(parallel_candidate_parent _ _ _ _ _ _ candidate))(focused_dot_parent frame)/\
 environments_agree_on(original_operand_entry_ids(nested_dot_form _ _ _ _ site))(focused_dot_parent frame)(capacity_result_publication result)/\
 parameter_environment parameters(input_values input)(focused_dot_parent frame)/\
 capacity_result_publication result(nested_dot_upper _ _ _ _ site)=Some(ScalarBinding(Bits Index(ordinary_source_count focus)))/\
 capacity_result_publication result(output_lower_id(parallel_output_ids site syntax))=Some(ScalarBinding(Bits Index 0))/\
 capacity_result_publication result(output_stride_id(parallel_output_ids site syntax))=Some(ScalarBinding(Bits Index 1))/\
 capacity_result_publication result(output_upper_id(parallel_output_ids site syntax))=Some(ScalarBinding(Bits Index lanes))/\
 capacity_result_publication result(output_one_word_id(parallel_output_ids site syntax))=Some(leader_flag_binding true)/\
 capacity_result_publication result(output_zero_id(parallel_output_ids site syntax))=Some(FloatingBinding(FloatBits Binary32 0))/\
 capacity_result_publication result(parallel_original_row site)=Some(ScalarBinding(Bits Index(source_entry_index(focused_source_row_entry row))))/\
 capacity_result_publication result(parallel_original_column site)=Some(ScalarBinding(Bits Index(source_entry_index column))).
Proof.
 intros row column local frame result Caller Initialized Row Column Binding Evidence RowCoordinate ColumnCoordinate numerical.
 exact (@worker_result_derives_output_bindings product_cap target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) (original_parallel_worker_entry target session bound initialized lanes source entry) input focus Finite Global capabilities initial fuel row column local frame result Caller Initialized Row Column Binding Evidence RowCoordinate ColumnCoordinate (original_parallel_worker_numerical_entry target session bound initialized lanes source entry numerical)).
Qed.
End ResultBindings.

End CapacityProductCap.
