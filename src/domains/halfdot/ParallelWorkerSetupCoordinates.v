From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate CheckedParallelWorker CheckedParallelWorkerEntry ActualParallelWorkerEntry ParallelWorkerNumericalChecks ParallelPhaseActualCall.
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
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Section RootBindings.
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
Let checked:=phase_candidate_protocol _ _ _ _ _ _ candidate.
Let parameters:=decoded_function_parameters kernel.
Let declarations:=decoded_function_attributions kernel.
Variable input:normalized_invocation_input.
Variable focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input.
Variable Finite:check_finite_memory(settings_memory settings)(input_caller input)=true.
Variable Global:caller_globalsb(input_caller input)=true.
Let realization:=realize_owned_candidate _ _ _ plan(input_caller input)Finite Global.
Let origin:=owned_boolean_origin(ordinary_source_arguments focus)declarations(realized_owned_instances _ _ _ realization).
Theorem worker_setup_retains_source_root:forall physical first env,
 bind_attributions(argument_environment(ordinary_source_arguments focus))declarations(realized_owned_instances _ _ _ realization)
 (physical_access_context physical)=Returned first->
 eval_pure_prefix(source_contract_index target)(PhysicalContext(settings_limits settings)physical)(protocol_setup syntax)first=Returned env->
 existing_bindings_preserved(ordinary_source_root focus)env.
Proof.
 intros physical first env Attributions History.
 assert(Starting:existing_bindings_preserved(argument_environment(ordinary_source_arguments focus))first).
 { intros id value Known;eapply bind_attributions_keeps_existing;[exact Attributions|exact Known]. }
 pose proof(owned_writer_setup_syntax _ _ _ _ _ _ _ _ _ _ _ _ _ _(phase_candidate_writer _ _ _ _ _ _ candidate))as SetupSyntax.
 change(protocol_setup syntax=canonical_parallel_parent_prefix(parallel_original_root site)(parallel_original_row site)
 (parallel_original_row_setup site)(parallel_original_column site)(nested_dot_prefix _ _ _ _ site)++original_parallel_extra site syntax)in SetupSyntax.
 rewrite SetupSyntax in History;unfold canonical_parallel_parent_prefix in History.
 repeat rewrite <-app_assoc in History;rewrite pure_prefix_append in History.
 destruct(eval_pure_prefix(source_contract_index target)(PhysicalContext(settings_limits settings)physical)(parallel_original_root site)first)
 as[root_env|reason| |reason|reason]eqn:Root;cbn[bind_execution]in History;try discriminate.
 assert(SourceRoot:eval_pure_prefix(source_contract_index target)(admitted_nested_source_context target)(parallel_original_root site)
 (argument_environment(ordinary_source_arguments focus))=Returned(ordinary_source_root focus)).
 { eapply actual_pure_prefix_execution_has_history.
   - exact(paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _(worker_parent _ _ _ _ _ _ candidate worker))).
   - exact(ordinary_source_prefix focus). }
 assert(RootFrame:existing_bindings_preserved(ordinary_source_root focus)root_env).
 { eapply actual_paired_pure_prefix_preserves_values.
   - pose proof(paired_prefix_supported _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _(worker_parent _ _ _ _ _ _ candidate worker)))as Supported.
     apply readonly_prefix_checkb_sound in Supported;exact(proj1 Supported).
   - exact(paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _(worker_parent _ _ _ _ _ _ candidate worker))).
   - exact Starting.
   - exact SourceRoot.
   - exact Root. }
 intros id value Known;eapply pure_prefix_preserves_existing;[exact History|apply RootFrame;exact Known].
Qed.
Theorem worker_setup_derives_selected_coordinates:forall physical first env,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 check_execution_context(source_contract_index target)(PhysicalContext(settings_limits settings)physical)=Returned tt->
 bind_attributions(argument_environment(ordinary_source_arguments focus))declarations(realized_owned_instances _ _ _ realization)
 (physical_access_context physical)=Returned first->
 eval_pure_prefix(source_contract_index target)(PhysicalContext(settings_limits settings)physical)(protocol_setup syntax)first=Returned env->
 selected_coordinate_bindings(parallel_post_roles site syntax lanes)
 (gpu_identity_value physical GpuBlockId AxisY)(ordinary_source_rows focus)
 (gpu_identity_value physical GpuBlockId AxisX)(ordinary_source_columns focus)env.
Proof.
 intros physical first env Caller Context Attributions History.
 pose proof(worker_setup_retains_source_root _ _ _ Attributions History)as RootFrame.
 destruct(actual_original_caller_rectangle_control_bindings _ _ _ initialized input focus Caller)as[Rows[Columns Bounds]].
 pose proof(owned_writer_setup_syntax _ _ _ _ _ _ _ _ _ _ _ _ _ _(phase_candidate_writer _ _ _ _ _ _ candidate))as SetupSyntax.
 change(protocol_setup syntax=canonical_parallel_parent_prefix(parallel_original_root site)(parallel_original_row site)
 (parallel_original_row_setup site)(parallel_original_column site)(nested_dot_prefix _ _ _ _ site)++original_parallel_extra site syntax)in SetupSyntax.
 unfold selected_coordinate_bindings;cbn[parallel_post_roles].
 split.
 - eapply pure_prefix_axis_binding;[exact Context| |exact History].
   rewrite SetupSyntax;unfold canonical_parallel_parent_prefix;repeat rewrite in_app_iff;cbn;tauto.
 - split;[apply RootFrame;exact Rows|];split.
   + eapply pure_prefix_axis_binding;[exact Context| |exact History].
     rewrite SetupSyntax;unfold canonical_parallel_parent_prefix;repeat rewrite in_app_iff;cbn;tauto.
   + apply RootFrame;exact Columns.
Qed.
End RootBindings.

End CapacityProductCap.
