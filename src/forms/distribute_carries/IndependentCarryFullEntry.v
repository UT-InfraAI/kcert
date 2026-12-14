(** Assemble a real lane entry from the executed serial parent, attributed
    worker origin, and complete worker setup. No numerical entry relation is
    supplied by the caller. The remaining memory premise is an allocation
    frame, which the complete collective comparison obtains from read roles. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory KernelArguments NormalizedInvocation LaunchContext StaticAttributions Invocation.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixHistory.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyFixedViews.
From Kcert.Analyses.correspondence Require Import ActualPrimitivePrefixFacts.
From Kcert.Analyses.admission Require Import PrimitivePrefixAdmissionControl.
From Kcert.Forms.distribute_carries Require Import CheckedCarryEntry.
From Kcert.Analyses.contextual Require Import ContextualAdmission.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceExecution IndependentCarrySourceFocus IndependentCarrySourceParents IndependentCarrySourceCaptures IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarrySetupOrigin IndependentCarryComponents IndependentCarryEntryFamilies IndependentCarryParentNames IndependentCarryRuntimeNames IndependentCarryFullPrefix IndependentCarryParentAgreement IndependentCarryWorkerCaptures.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceMemory.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixAdmissionFacts.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section FullEntry.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let lanes:=carry_site_lanes _ _ _ _ _ site.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let roles:=independent_front_roles _ _ _ _ _ _ _ front.
Let column:=carry_decoded_program _ (carry_site_column _ _ _ _ _ site).
Let views:=independent_candidate_input_views target session.
Let root:=independent_candidate_root target session bound rows columns site.
Let row_id:=independent_candidate_row target session bound rows columns site.
Let setup:=independent_candidate_row_setup target session bound rows columns site.
Let column_id:=independent_candidate_column target session bound rows columns site.
Let dot:=independent_candidate_prefix target session bound rows columns site.
Let source_facts:=parallel_chain_next_facts _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site).
Let worker_facts:=independent_front_facts _ _ _ _ _ _ _ front.
Let declarations:=decoded_function_attributions(owned_preparation_kernel _ _ _ _(readonly_phase_preparation _ _ _ _ phase)).
Let shape:=readonly_output_shape(independent_front_coordinates _ _ _ _ _ _ _ front).

Theorem actual_independent_full_lane_entry:forall input
 (focus:independent_source_focus target session bound rows columns site input)row_focus column_entry local
 source_fuel source_remaining parent source_final limits physical instances origin worker_parent base memory lane argument proposed
 (checked:checked_independent_parent_entry bound views root(carry_column_loop_body column)lane
   (carry_column_induction column)argument(protocol_local_body syntax)roles source_facts worker_facts
   (carry_column_induction column::carry_column_arguments column)
   (independent_parent_observations target session bound rows columns site)proposed),
 (lane<lanes)%nat->nth_error(carry_column_arguments column)lane=Some argument->
 In row_focus(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row_focus)->
 bind_runtime_values(focused_source_setup_environment row_focus)[column_id]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 eval_instruction_prefix source_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)dot
   local(source_entry_before column_entry)=Returned(source_remaining,(parent,source_final))->
 source_entry_index(focused_source_row_entry row_focus)=gpu_identity_value physical GpuBlockId AxisY->
 source_entry_index column_entry=gpu_identity_value physical GpuBlockId AxisX->
 launch_context_scope shape(PhysicalContext limits physical)->
 check_execution_context(source_contract_index target)(PhysicalContext limits physical)=Returned tt->
 bind_attributions(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))declarations instances
   (physical_access_context physical)=Returned origin->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(physical_access_context physical)base
   (readonly_phase_initial_facts _ _ _ _ phase)origin->
 memory_initialized_extension base memory->caller_globalsb(input_caller input)=true->
 fixed_views_memory_agree views parent(source_entry_before column_entry)memory->
 worker_parent(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index(Z.of_nat lane)))->
 eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)(protocol_setup syntax)origin=Returned worker_parent->
 independent_lane_parent_facts views lane(carry_column_induction column)argument roles proposed source_facts worker_facts
   (carry_column_arguments column)(independent_entry_partition _ _ _ _ _ _ _ _ _ _ _ _ _
     (independent_parent_component _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked))lanes
   (source_contract_index target)(source_contract_memory target)(carry_serial_context target)(PhysicalContext limits physical)
   (listed_memory(input_caller input))base(source_entry_before column_entry)memory parent worker_parent(Z.of_nat lanes)/\
 environments_agree_on(independent_parent_observations target session bound rows columns site)parent worker_parent.
Proof.
 intros input focus row_focus column_entry local source_fuel source_remaining parent source_final limits physical instances origin
 worker_parent base memory lane argument proposed checked Lane Argument Row Column Bound Source RowCoordinate ColumnCoordinate
 Scope Context Origin OriginModels Initialized Globals Allocations Tid SetupRun.
 pose proof(carry_site_lanes_range _ _ _ _ _ site)as Lanes.
 pose proof(actual_independent_source_before_global target session bound rows columns site source candidate names input focus row_focus column_entry Globals Row Column)as Global.
 pose(Component:=independent_parent_component _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked).
 pose proof(protocol_setup_pure_checked _ _ _ _ _ _(readonly_phase_protocol _ _ _ _ phase))as Pure.
 pose proof(independent_candidate_setup_origin _ _ _ _ _ _ _ front)as SetupOrigin.
 change(protocol_setup syntax=independent_candidate_parent target session bound rows columns site++
   skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))in SetupOrigin.
 assert(WorkerRun:eval_instruction_prefix(length(protocol_setup syntax)+0)(source_contract_index target)(source_contract_memory target)
   (PhysicalContext limits physical)(protocol_setup syntax)origin memory=Returned(0%nat,(worker_parent,memory))).
 { eapply pure_prefix_history_actual_prefix;[exact Pure|exact Context|exact SetupRun]. }
 destruct(actual_checked_readonly_primitive_prefix_facts _ _ _ _
   (protocol_setup_checked _ _ _ _ _ _(readonly_phase_protocol _ _ _ _ phase))_ _ _ _ _ _ _ _ _ Scope Context OriginModels Initialized WorkerRun)
   as[WorkerModel Extension].
 assert(CaptureRun:eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)
   (independent_capture_before _ _ _ _ _ _ _ front++independent_capture_program _ _ _ _ _ _ _ front)origin=Returned worker_parent).
 { unfold independent_capture_before,independent_capture_program;rewrite firstn_skipn;exact SetupRun. }
 assert(BeforePure:forallb pure_prefix_instruction(independent_capture_before _ _ _ _ _ _ _ front)=true).
 { unfold independent_capture_before;apply forallb_forall;intros instruction Member.
   apply forallb_forall with(x:=instruction)in Pure;[exact Pure|].
   change(In instruction(protocol_setup syntax)).
   rewrite <-(firstn_skipn (independent_capture_split target session bound rows columns site)(protocol_setup syntax));
   apply in_or_app;left;exact Member. }
 destruct(actual_complete_independent_worker_capture_setup _ _ _ _ _ _ _ _
   (independent_candidate_capture_prefix _ _ _ _ _ _ _ candidate)(independent_candidate_captures _ _ _ _ _ _ _ candidate)
   lane _ _ _ _ _ _ ltac:(exact(proj2 Lanes))Lane Scope Context OriginModels Initialized BeforePure
   (independent_names_tid _ _ _ _ _ _ _ _ names)Tid CaptureRun)as[WorkerGroup[WorkerShift[WorkerWidth WorkerElements]]].
 destruct(actual_independent_source_parent_captures target session bound rows columns site input focus row_focus column_entry local
   source_fuel parent source_final source_remaining lane proposed roles ltac:(exact(proj2 Lanes))Lane(independent_entry_literals _ _ _ _ _ _ _ _ _ _ _ _ _ Component)
   Row Column Bound Source)as[SourceWidth[SourceOffset[SourceGroup SourceShift]]].
 assert(ParentAgreement:environments_agree_on(independent_parent_observations target session bound rows columns site)parent worker_parent).
 {
   eapply(actual_independent_source_worker_parent_agreement target session bound rows columns site input focus row_focus column_entry local
     source_fuel source_remaining parent source_final limits physical declarations instances origin
     (skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))worker_parent memory);
     [exact Row|exact Column|exact Bound|exact Source|exact RowCoordinate|exact ColumnCoordinate|exact Context|exact Origin|
      exact(independent_names_attributed _ _ _ _ _ _ _ _ names)|exact(independent_names_extra _ _ _ _ _ _ _ _ names)| |].
   - change(forallb pure_prefix_instruction(independent_candidate_parent target session bound rows columns site++
         skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))=true).
       rewrite <-SetupOrigin;exact Pure.
   - change(eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)
         (independent_candidate_parent target session bound rows columns site++
         skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))origin=Returned worker_parent).
       rewrite <-SetupOrigin;exact SetupRun. }
 assert(Shared:environments_agree_on(carry_entry_shared _ _ _ _ _ _ _ _ _(independent_entry_partition _ _ _ _ _ _ _ _ _ _ _ _ _ Component))parent worker_parent).
 { eapply environments_agree_on_mono;
   [exact(checked_independent_parent_entry_shared_subset _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)|exact ParentAgreement]. }
 split;[|exact ParentAgreement].
 constructor;try assumption.
 - lia.
 - eapply actual_region_context_checked;exact(independent_source_complete _ _ _ _ _ _ _ focus).
 - assert(All:forall iw,32768<scalar_half iw Index)by(intros[];vm_compute;reflexivity).
   pose proof(All(source_contract_index target));unfold lanes;lia.
 - eapply independent_source_reached_parent_model;[exact Row|exact Column|exact Bound|exact Source].
 - exact(independent_entry_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Component).
Qed.
End FullEntry.

End OutputProfile.
