(** Every actual setup retains the original root values, including zero-row controls. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext KernelArguments StaticAttributions NormalizedInvocation Invocation Interleaving Barrier ThreadStep Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Domains.halfdot Require Import DeferredEnvironmentFrame DeferredEnvironmentPool.
From Kcert.Analyses Require Import execution.SelectedCanonicalControl execution.ParallelCoordinateExecution prefix.PurePrefixPositiveAgreement execution.IterationFootprints admission.PairedPurePrefixAdmission publication.ActualOrdinaryPublicationFrame.
From Kcert.Domains.halfdot Require Import OwnedParallelWriterSetup.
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
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic ActualOwnedSourcePublicationArithmetic OriginalParallelControlBindings OriginalParallelSetupCoordinates.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockControl.
From Kcert.Domains.halfdot Require Import OriginalParallelActualCall.
From Kcert.Analyses Require Import boolean.OwnedBooleanCollectiveInitialization boolean.CheckedBooleanCollectiveAdmission collective.CheckedSelectedCanonicalPool.
From Kcert.Domains.halfdot Require Import CheckedSelectedCollectiveFrames OwnedBooleanEventSourceFactory.
From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate CheckedParallelWorkerEntry ParallelWorkerSelectedPool.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation actual_original_parallel_parameters_are_immutable := (actual_original_parallel_parameters_are_immutable (product_cap:=product_cap)).
Local Notation actual_original_setup_derives_selected_coordinates := (actual_original_setup_derives_selected_coordinates (product_cap:=product_cap)).
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation parallel_candidate_entry := (parallel_candidate_entry (product_cap:=product_cap)).
Local Notation parallel_candidate_initial_facts := (parallel_candidate_initial_facts (product_cap:=product_cap)).
Local Notation parallel_candidate_post := (parallel_candidate_post (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation parallel_candidate_protocol := (parallel_candidate_protocol (product_cap:=product_cap)).
Local Notation parallel_candidate_syntax := (parallel_candidate_syntax (product_cap:=product_cap)).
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
Variable capabilities:barrier_capabilities.
Variable initial:barrier_state.
Let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _(parallel_candidate_entry _ _ _ _ _ _ candidate))(realized_owned_instances _ _ _ realization).
Let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _(parallel_candidate_entry _ _ _ _ _ _ candidate))(realized_owned_instances _ _ _ realization).
Let roles:=parallel_post_roles site syntax lanes.
Let operand_prefix:=half_dot_prefix(nested_dot_form _ _ _ _ site).
Let post_checked:=parallel_candidate_post _ _ _ _ _ _ candidate.
Let row_coordinate physical:=gpu_identity_value physical GpuBlockId AxisY.
Let column_coordinate physical:=gpu_identity_value physical GpuBlockId AxisX.
Let coordinates physical:=selected_coordinate_bindings roles(row_coordinate physical)(ordinary_source_rows focus)(column_coordinate physical)(ordinary_source_columns focus).
Let P:=owned_boolean_environment_frame origin.
Local Notation Mixed:=(checked_boolean_collective_invariant settings(collective_memory initial)(parallel_candidate_initial_facts _ _ _ _ _ _ candidate)
 (decoded_body(decoded_function_region kernel))operand_prefix syntax checked partial flag P origin lanes roles parameters operand_prefix post_checked).
Local Notation Selected:=(checked_selected_post_pool settings(parallel_candidate_initial_facts _ _ _ _ _ _ candidate)
 (decoded_body(decoded_function_region kernel))operand_prefix syntax checked P roles parameters operand_prefix post_checked
 row_coordinate column_coordinate(ordinary_source_rows focus)(ordinary_source_columns focus)).
Theorem actual_original_parallel_reachable_selected_pool:
 serial_source_contract _ _ _ _(session_admission _ session)input->
 initialize_owned_candidate _ _ _ plan(input_caller input)Finite Global capabilities(input_values input)=Returned initial->
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters(input_values input)operand_prefix)
 (view_allocation(ordinary_source_view focus))(fun block=>Z.of_N block)current event)->
 forall state,reachable_collective initial state->Selected state /\
 Forall(fun thread=>check_bound_launch_context(settings_limits settings)shape(thread_context(collective_thread thread))=Returned tt)(collective_threads state).
Proof. exact(@worker_reachable_selected_pool product_cap target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) (original_parallel_worker_entry target session bound initialized lanes source entry) input focus Finite Global capabilities initial). Qed.
End RootBindings.

End CapacityProductCap.
