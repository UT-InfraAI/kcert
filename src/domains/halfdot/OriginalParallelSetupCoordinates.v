(** Every actual setup retains the original root values, including zero-row controls. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext KernelArguments StaticAttributions NormalizedInvocation Invocation Interleaving Barrier ThreadStep Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Analyses Require Import execution.SelectedCanonicalControl execution.ParallelCoordinateExecution prefix.PurePrefixPositiveAgreement execution.IterationFootprints admission.PairedPurePrefixAdmission publication.ActualOrdinaryPublicationFrame.
From Kcert.Domains.halfdot Require Import OwnedParallelWriterSetup.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus mapping.RectangularLaneOwners admission.MappedCollectiveAdmission correspondence.CanonicalParallelParentAgreement halfdot.FP32LocalTrace.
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
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic ActualOwnedSourcePublicationArithmetic OriginalParallelControlBindings.
From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate CheckedParallelWorkerEntry ParallelWorkerSetupCoordinates.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation parallel_candidate_parent := (parallel_candidate_parent (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation parallel_candidate_protocol := (parallel_candidate_protocol (product_cap:=product_cap)).
Local Notation parallel_candidate_syntax := (parallel_candidate_syntax (product_cap:=product_cap)).
Local Notation parallel_candidate_writer := (parallel_candidate_writer (product_cap:=product_cap)).
Section RootBindings.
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
Theorem actual_original_setup_retains_source_root:forall physical first env,
 bind_attributions(argument_environment(ordinary_source_arguments focus))declarations(realized_owned_instances _ _ _ realization)
 (physical_access_context physical)=Returned first->
 eval_pure_prefix(source_contract_index target)(PhysicalContext(settings_limits settings)physical)(protocol_setup syntax)first=Returned env->
 existing_bindings_preserved(ordinary_source_root focus)env.
Proof. exact(@worker_setup_retains_source_root product_cap target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) (original_parallel_worker_entry target session bound initialized lanes source entry) input focus Finite Global). Qed.
Theorem actual_original_setup_derives_selected_coordinates:forall physical first env,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 check_execution_context(source_contract_index target)(PhysicalContext(settings_limits settings)physical)=Returned tt->
 bind_attributions(argument_environment(ordinary_source_arguments focus))declarations(realized_owned_instances _ _ _ realization)
 (physical_access_context physical)=Returned first->
 eval_pure_prefix(source_contract_index target)(PhysicalContext(settings_limits settings)physical)(protocol_setup syntax)first=Returned env->
 selected_coordinate_bindings(parallel_post_roles site syntax lanes)
 (gpu_identity_value physical GpuBlockId AxisY)(ordinary_source_rows focus)
 (gpu_identity_value physical GpuBlockId AxisX)(ordinary_source_columns focus)env.
Proof. exact(@worker_setup_derives_selected_coordinates product_cap target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) (original_parallel_worker_entry target session bound initialized lanes source entry) input focus Finite Global). Qed.
End RootBindings.

End CapacityProductCap.
