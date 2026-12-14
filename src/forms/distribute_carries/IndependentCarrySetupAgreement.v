(** The complete executed setup agrees with the actual source parent on
    every admitted source name, before local arithmetic or publication. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding MemoryTotality FiniteMemory Memref KernelArguments NormalizedInvocation Invocation LaunchContext StaticAttributions Interleaving Barrier Trace Progress ThreadStep ThreadCorrespondence.
From Kcert.Spec.target Require Import Baseline Launch.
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
From Kcert.Forms.distribute_carries Require Import IndependentCarryReduction.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanOrdinaryPublication OwnedBooleanCapacityStep BooleanLanePublication BooleanLanePublicationControl.
From Kcert.Analyses.vector Require Import LanePublicationControl.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SetupAgreement.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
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

Theorem actual_independent_setup_parent_agreement:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry)
 limits physical instances origin setup,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 source_entry_index(focused_source_row_entry row)=gpu_identity_value physical GpuBlockId AxisY->
 source_entry_index column_entry=gpu_identity_value physical GpuBlockId AxisX->
 check_execution_context(source_contract_index target)(PhysicalContext limits physical)=Returned tt->
 bind_attributions(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))declarations instances(physical_access_context physical)=Returned origin->
 eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)(protocol_setup syntax)origin=Returned setup->
 environments_agree_on(independent_parent_observations target session bound rows columns site)
   (independent_observation_parent _ _ _ _ _ _ _ _ _ _ _ _ _ observation)setup.
Proof.
 intros input focus row column_entry observation limits physical instances origin setup Row Column RowCoordinate ColumnCoordinate Context Origin Setup.
 pose proof(independent_candidate_setup_origin _ _ _ _ _ _ _ front)as SetupOrigin.
 change(protocol_setup syntax=independent_candidate_parent target session bound rows columns site++
   skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))in SetupOrigin.
 eapply(actual_independent_source_worker_parent_agreement target session bound rows columns site input focus row column_entry
   (independent_observation_local _ _ _ _ _ _ _ _ _ _ _ _ _ observation)(focused_source_column_fuel row)
   (independent_observation_prefix_fuel _ _ _ _ _ _ _ _ _ _ _ _ _ observation)
   (independent_observation_parent _ _ _ _ _ _ _ _ _ _ _ _ _ observation)(source_entry_before column_entry)limits physical declarations instances origin
   (skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))setup(fun _=>None)
   (independent_parent_observations target session bound rows columns site));
   [exact Row|exact Column|exact(independent_observation_bound _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|
   exact(independent_observation_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|exact RowCoordinate|exact ColumnCoordinate|exact Context|exact Origin|
   exact(independent_names_attributed _ _ _ _ _ _ _ _ names)|exact(independent_names_extra _ _ _ _ _ _ _ _ names)| |].
 - change(forallb pure_prefix_instruction(independent_candidate_parent target session bound rows columns site++
     skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))=true).
   rewrite <-SetupOrigin;exact(protocol_setup_pure_checked _ _ _ _ _ _(readonly_phase_protocol _ _ _ _ phase)).
 - change(eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)
     (independent_candidate_parent target session bound rows columns site++
     skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))origin=Returned setup).
   rewrite <-SetupOrigin;exact Setup.
Qed.

Theorem independent_candidate_roles_origin:
 readonly_output_roles(independent_front_coordinates _ _ _ _ _ _ _ front)=
 independent_candidate_post_roles target session bound rows columns site syntax(independent_front_reduction _ _ _ _ _ _ _ front).
Proof.
 pose proof(independent_front_coordinate_origin _ _ _ _ _ _ _ front)as Origin.
 unfold propose_independent_candidate_coordinates in Origin.
 destruct(independent_reduction_indices(independent_front_reduction _ _ _ _ _ _ _ front))as[|index indices];[discriminate|].
 destruct indices;[|discriminate].
 destruct(parallel_writer_operands index(independent_reduction_prefix(independent_front_reduction _ _ _ _ _ _ _ front)))as[[left right]|];[|discriminate].
 destruct(independent_output_parameter _ _ _ _)as[position|];[|discriminate].
 injection Origin as Equal;rewrite <-Equal;reflexivity.
Qed.

Theorem actual_independent_setup_guard_controls:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry)
 limits physical instances origin setup,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 source_entry_index(focused_source_row_entry row)=gpu_identity_value physical GpuBlockId AxisY->
 source_entry_index column_entry=gpu_identity_value physical GpuBlockId AxisX->
 check_execution_context(source_contract_index target)(PhysicalContext limits physical)=Returned tt->
 bind_attributions(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))declarations instances(physical_access_context physical)=Returned origin->
 eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)(protocol_setup syntax)origin=Returned setup->
 let post_roles:=readonly_output_roles(independent_front_coordinates _ _ _ _ _ _ _ front)in
 setup(canonical_zero_id post_roles)=Some(ScalarBinding(Bits Index 0))/\
 setup(canonical_batch_id post_roles)=Some(ScalarBinding(Bits Index(gpu_identity_value physical GpuBlockId AxisY)))/\
 setup(canonical_batch_upper_id post_roles)=Some(ScalarBinding(Bits Index(independent_source_rows _ _ _ _ _ _ _ focus)))/\
 setup(canonical_column_id post_roles)=Some(ScalarBinding(Bits Index(gpu_identity_value physical GpuBlockId AxisX)))/\
 setup(canonical_column_upper_id post_roles)=Some(ScalarBinding(Bits Index columns)).
Proof.
 intros input focus row column_entry observation limits physical instances origin setup Row Column RowCoordinate ColumnCoordinate Context Origin Setup post_roles.
 pose proof(actual_independent_setup_parent_agreement input focus row column_entry observation limits physical instances origin setup
   Row Column RowCoordinate ColumnCoordinate Context Origin Setup)as Agree.
 pose proof(independent_observation_parent_models _ _ _ _ _ _ _ _ _ _ _ _ _ observation)as Models.
 destruct(actual_independent_source_root_controls target session bound rows columns site input focus)as[Rows[Columns Zero]].
 assert(Transfer:forall id value,source_boundary_environment(independent_source_boundary _ _ _ _ _ _ _ focus)id=Some value->setup id=Some value).
 { intros id value RootValue.
   eapply actual_admitted_parent_binding_agrees;[exact Models|exact Agree|].
   eapply(independent_source_root_binding_at_parent target session bound rows columns site input focus row column_entry
     (independent_observation_local _ _ _ _ _ _ _ _ _ _ _ _ _ observation)(focused_source_column_fuel row)
     (independent_observation_parent _ _ _ _ _ _ _ _ _ _ _ _ _ observation)(source_entry_before column_entry)
     (independent_observation_prefix_fuel _ _ _ _ _ _ _ _ _ _ _ _ _ observation)id value);
     [exact Row|exact Column|exact(independent_observation_bound _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|
      exact(independent_observation_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|exact RootValue]. }
 pose proof(independent_candidate_setup_origin _ _ _ _ _ _ _ front)as SetupOrigin.
 change(protocol_setup syntax=independent_candidate_parent target session bound rows columns site++
   skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))in SetupOrigin.
 assert(RowMember:In(parallel_axis_query GpuBlockId AxisY(independent_candidate_row target session bound rows columns site))(protocol_setup syntax)).
 { rewrite SetupOrigin;apply in_or_app;left;unfold independent_candidate_parent,canonical_parallel_parent_prefix;apply in_or_app;right;left;reflexivity. }
 assert(ColumnMember:In(parallel_axis_query GpuBlockId AxisX(independent_candidate_column target session bound rows columns site))(protocol_setup syntax)).
 { rewrite SetupOrigin;apply in_or_app;left;unfold independent_candidate_parent,canonical_parallel_parent_prefix;apply in_or_app;right;
   cbn[app];right;apply in_or_app;right;left;reflexivity. }
 pose proof(pure_prefix_axis_binding _ _ _ _ _ _ _ _ _ Context RowMember Setup)as RowValue.
 pose proof(pure_prefix_axis_binding _ _ _ _ _ _ _ _ _ Context ColumnMember Setup)as ColumnValue.
 unfold post_roles;rewrite independent_candidate_roles_origin.
 split;[apply Transfer;exact Zero|];split;[exact RowValue|];split;[apply Transfer;exact Rows|];split;[exact ColumnValue|apply Transfer;exact Columns].
Qed.

Theorem actual_independent_active_leader_guard:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry)
 limits physical instances origin setup publication memory guard_fuel guard_remaining after final,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 source_entry_index(focused_source_row_entry row)=gpu_identity_value physical GpuBlockId AxisY->
 source_entry_index column_entry=gpu_identity_value physical GpuBlockId AxisX->
 check_execution_context(source_contract_index target)(PhysicalContext limits physical)=Returned tt->
 bind_attributions(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))declarations instances(physical_access_context physical)=Returned origin->
 eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)(protocol_setup syntax)origin=Returned setup->
 setup(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index 0))->existing_bindings_preserved setup publication->
 let post_roles:=readonly_output_roles(independent_front_coordinates _ _ _ _ _ _ _ front)in
 eval_instruction_prefix guard_fuel(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)
   (canonical_guard_prefix post_roles)publication memory=Returned(guard_remaining,(after,final))->
 after(canonical_condition_id post_roles)=Some(ScalarBinding(Bits(Integer W1)1)).
Proof.
 intros input focus row column_entry observation limits physical instances origin setup publication memory guard_fuel guard_remaining after final
   Row Column RowCoordinate ColumnCoordinate Context Origin Setup Tid Frame post_roles Guard.
 destruct(actual_independent_setup_guard_controls input focus row column_entry observation limits physical instances origin setup
   Row Column RowCoordinate ColumnCoordinate Context Origin Setup)as[Zero[Batch[Rows[Col Columns]]]].
 assert(PostTid:setup(canonical_tid_id post_roles)=Some(ScalarBinding(Bits Index 0))).
 { unfold post_roles;rewrite independent_candidate_roles_origin;exact Tid. }
 destruct(independent_source_reached_ranges target session bound rows columns site input focus row column_entry Row Column)as[RowRange ColumnRange].
 rewrite RowCoordinate in RowRange;rewrite ColumnCoordinate in ColumnRange.
 eapply actual_canonical_active_guard;
   [apply Frame;exact PostTid|apply Frame;exact Zero|apply Frame;exact Batch|apply Frame;exact Rows|apply Frame;exact Col|apply Frame;exact Columns|
    exact RowRange|exact(proj2(independent_source_row_headroom _ _ _ _ _ _ _ focus))|exact ColumnRange|
    exact(proj2(independent_source_column_headroom _ _ _ _ _ _ _ focus))|exact Guard].
Qed.
End SetupAgreement.

End OutputProfile.
