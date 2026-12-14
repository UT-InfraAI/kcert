(** Every actual worker setup retains the source root and physical coordinates,
    including inactive blocks and callers with zero runtime rows. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding MemoryTotality FiniteMemory Memref KernelArguments NormalizedInvocation Invocation LaunchContext StaticAttributions Interleaving Barrier Trace Progress ThreadStep ThreadCorrespondence.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Analyses.prefix Require Import PurePrefixPositiveAgreement.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Analyses.execution Require Import SelectedCanonicalControl.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.contextual Require Import ContextualAdmission.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.execution Require Import TerminalValueLoopExecution.
From Kcert.Analyses.halfdot Require Import HalfDotSourceContextTrace.
From Kcert.Analyses.publication Require Import BlockWordPublication.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Analyses.correspondence Require Import ObservedParentBindings.
From Kcert.Analyses.execution Require Import ParallelCoordinateExecution.
From Kcert.Analyses.correspondence Require Import CanonicalActiveGuard CanonicalPostSyntax.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract SourceLaunch OwnedSourcePreparation OwnedSourceStage.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarryCandidate IndependentCarryCandidateCoordinates IndependentCarryRuntimeNames IndependentCarryComponents IndependentCarrySourceResults IndependentCarrySourceControls IndependentCarrySourceParents IndependentCarryParentAgreement IndependentCarryActualLane IndependentCarrySetupInitial IndependentCarrySetupOrigin IndependentCarryWorkerControls.
From Kcert.Analyses.publication Require Import OwnedPublishedWordArray.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySetupAgreement IndependentCarryReduction.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanOrdinaryPublication OwnedBooleanCapacityStep BooleanLanePublication BooleanLanePublicationControl.
From Kcert.Analyses.vector Require Import LanePublicationControl.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SetupCoordinates.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let roles:=independent_front_roles _ _ _ _ _ _ _ front.
Let decoded:=carry_site_column _ _ _ _ _ site.
Let column:=carry_decoded_program _ decoded.
Let tail_ids:=proposed_carry_tail_results(decoded_carry_column_proposal _ _ _ decoded).
Let tail_count:=List.length tail_ids.
Let declarations:=decoded_function_attributions(owned_preparation_kernel _ _ _ _(readonly_phase_preparation _ _ _ _ phase)).
Let shape:=readonly_output_shape(independent_front_coordinates _ _ _ _ _ _ _ front).

Theorem actual_independent_setup_retains_source_root:forall input
 (focus:independent_source_focus target session bound rows columns site input)limits physical instances first setup,
 bind_attributions(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))declarations instances
   (physical_access_context physical)=Returned first->
 eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)(protocol_setup syntax)first=Returned setup->
 existing_bindings_preserved(source_boundary_environment(independent_source_boundary _ _ _ _ _ _ _ focus))setup.
Proof.
 intros input focus limits physical instances first setup Attributions History.
 assert(Starting:existing_bindings_preserved(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))first).
 { intros id value Known;eapply bind_attributions_keeps_existing;[exact Attributions|exact Known]. }
 pose proof(independent_candidate_setup_origin _ _ _ _ _ _ _ front)as SetupSyntax.
 change(protocol_setup syntax=independent_candidate_parent target session bound rows columns site++
   skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))in SetupSyntax.
 rewrite SetupSyntax in History;unfold independent_candidate_parent,canonical_parallel_parent_prefix in History.
 repeat rewrite <-app_assoc in History;rewrite pure_prefix_append in History.
 destruct(eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)
   (independent_candidate_root target session bound rows columns site)first)
   as[root_env|reason| |reason|reason]eqn:Root;cbn[bind_execution]in History;try discriminate.
 pose(root_checked:=parallel_root_checked _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site)).
 assert(SourceRoot:eval_pure_prefix(source_contract_index target)(carry_serial_context target)
   (independent_candidate_root target session bound rows columns site)(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))=
   Returned(source_boundary_environment(independent_source_boundary _ _ _ _ _ _ _ focus))).
 { eapply actual_pure_prefix_execution_has_history;[exact(paired_prefix_pure _ _ _ root_checked)|
     exact(independent_source_prefix _ _ _ _ _ _ _ focus)]. }
 assert(RootFrame:existing_bindings_preserved(source_boundary_environment(independent_source_boundary _ _ _ _ _ _ _ focus))root_env).
 { eapply actual_paired_pure_prefix_preserves_values.
   - pose proof(paired_prefix_supported _ _ _ root_checked)as Supported;apply readonly_prefix_checkb_sound in Supported;exact(proj1 Supported).
   - exact(paired_prefix_pure _ _ _ root_checked).
   - exact Starting.
   - exact SourceRoot.
   - exact Root. }
 intros id value Known;eapply pure_prefix_preserves_existing;[exact History|apply RootFrame;exact Known].
Qed.

Theorem actual_independent_setup_derives_selected_coordinates:forall input
 (focus:independent_source_focus target session bound rows columns site input)limits physical instances first setup,
 check_execution_context(source_contract_index target)(PhysicalContext limits physical)=Returned tt->
 bind_attributions(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))declarations instances
   (physical_access_context physical)=Returned first->
 eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)(protocol_setup syntax)first=Returned setup->
 selected_coordinate_bindings(readonly_output_roles(independent_front_coordinates _ _ _ _ _ _ _ front))
   (gpu_identity_value physical GpuBlockId AxisY)(independent_source_rows _ _ _ _ _ _ _ focus)
   (gpu_identity_value physical GpuBlockId AxisX)columns setup.
Proof.
 intros input focus limits physical instances first setup Context Attributions History.
 pose proof(actual_independent_setup_retains_source_root input focus limits physical instances first setup Attributions History)as RootFrame.
 destruct(actual_independent_source_root_controls target session bound rows columns site input focus)as[Rows[Columns Zero]].
 pose proof(independent_candidate_roles_origin target session bound rows columns site source candidate)as Roles.
 change(readonly_output_roles(independent_front_coordinates _ _ _ _ _ _ _ front)=
   independent_candidate_post_roles target session bound rows columns site syntax(independent_front_reduction _ _ _ _ _ _ _ front))in Roles.
 rewrite Roles.
 unfold selected_coordinate_bindings;cbn[independent_candidate_post_roles].
 pose proof(independent_candidate_setup_origin _ _ _ _ _ _ _ front)as SetupSyntax.
 change(protocol_setup syntax=independent_candidate_parent target session bound rows columns site++
   skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))in SetupSyntax.
 split.
 - eapply pure_prefix_axis_binding;[exact Context| |exact History].
   rewrite SetupSyntax;unfold independent_candidate_parent,canonical_parallel_parent_prefix;repeat rewrite in_app_iff;cbn;tauto.
 - split;[apply RootFrame;exact Rows|];split.
   + eapply pure_prefix_axis_binding;[exact Context| |exact History].
     rewrite SetupSyntax;unfold independent_candidate_parent,canonical_parallel_parent_prefix;repeat rewrite in_app_iff;cbn;tauto.
   + apply RootFrame;exact Columns.
Qed.
End SetupCoordinates.


End OutputProfile.
