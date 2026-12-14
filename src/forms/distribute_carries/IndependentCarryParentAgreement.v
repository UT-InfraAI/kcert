(** Actual source coordinates and attributed candidate setup determine their
    shared carry-parent bindings. Freshness is a finite name check. The
    comparison uses the executed source prefixes and the copied candidate
    prefixes, without an assumed source/worker entry equivalence. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments NormalizedInvocation LaunchContext StaticAttributions.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PurePrefix PurePrefixHistory PrefixExecution.
From Kcert.Analyses.mapping Require Import SerialRectangularForm SerialOutputFoldForm.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Analyses.execution Require Import ParallelCoordinateExecution.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceExecution IndependentCarrySourceFocus IndependentCarrySourceParents CarryOutputSource.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixAdmissionFacts.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ActualParentAgreement.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Let rectangular:=carry_site_rectangular _ _ _ _ _ site.
Let description:=serial_output_fold_data _ _ rectangular.
Let row:=rectangular_row description.
Let source_root:=rectangular_prefix description.
Let row_id:=rectangular_row_induction description.
Let setup:=rectangular_setup row.
Let column_id:=rectangular_column_induction row.
Let dot:=carry_column_prefix(carry_decoded_program _ (carry_site_column _ _ _ _ _ site)).
Let parent:=canonical_parallel_parent_prefix source_root row_id setup column_id dot.
Let chain:=carry_site_parent_chain _ _ _ _ _ site.

Theorem actual_independent_source_worker_parent_agreement:forall input
 (focus:independent_source_focus target session bound rows columns site input)row_focus column_entry local
 source_fuel source_remaining source_parent source_final limits physical declarations instances origin extra worker_parent
 (candidate_memory:byte_memory)observations,
 In row_focus(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row_focus)->
 bind_runtime_values(focused_source_setup_environment row_focus)[column_id]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 eval_instruction_prefix source_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)dot
   local(source_entry_before column_entry)=Returned(source_remaining,(source_parent,source_final))->
 source_entry_index(focused_source_row_entry row_focus)=gpu_identity_value physical GpuBlockId AxisY->
 source_entry_index column_entry=gpu_identity_value physical GpuBlockId AxisX->
 check_execution_context(source_contract_index target)(PhysicalContext limits physical)=Returned tt->
 bind_attributions(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))declarations instances
   (physical_access_context physical)=Returned origin->
 result_ids_disjointb(paired_nested_entry_ids source_root row_id setup column_id dot observations)(map attribution_identity declarations)=true->
 result_ids_disjointb observations(runtime_prefix_result_ids extra)=true->
 forallb pure_prefix_instruction(parent++extra)=true->
 eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)(parent++extra)origin=Returned worker_parent->
 environments_agree_on observations source_parent worker_parent.
Proof.
 intros input focus row_focus column_entry local source_fuel source_remaining source_parent source_final limits physical
 declarations instances origin extra worker_parent candidate_memory observations Row Column Bound SourceDot RowCoordinate ColumnCoordinate
 Context Origin Attribution ExtraFresh Pure History.
 rewrite forallb_app in Pure;apply andb_true_iff in Pure as[ParentPure ExtraPure].
 rewrite pure_prefix_append in History.
 change(bind_execution(eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)parent origin)
   (fun after=>eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)extra after)=Returned worker_parent)in History.
 destruct(eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)parent origin)
   as[candidate_parent|reason| |reason|reason]eqn:ParentHistory;cbn[bind_execution]in History;try discriminate.
 assert(ParentRun:eval_instruction_prefix(length parent+0)(source_contract_index target)(source_contract_memory target)
   (PhysicalContext limits physical)parent origin candidate_memory=Returned(0%nat,(candidate_parent,candidate_memory))).
 { eapply pure_prefix_history_actual_prefix;[exact ParentPure|exact Context|exact ParentHistory]. }
 assert(ExtraRun:eval_instruction_prefix(length extra+0)(source_contract_index target)(source_contract_memory target)
   (PhysicalContext limits physical)extra candidate_parent candidate_memory=Returned(0%nat,(worker_parent,candidate_memory))).
 { eapply pure_prefix_history_actual_prefix;[exact ExtraPure|exact Context|exact History]. }
 assert(SourceContext:check_execution_context(source_contract_index target)(carry_serial_context target)=Returned tt).
 { exact(actual_region_context_checked _ _ _ _ _ _ _ _ _ _ _(independent_source_complete _ _ _ _ _ _ _ focus)). }
 assert(Starting:environments_agree_on(paired_nested_entry_ids source_root row_id setup column_id dot observations)
   (argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))origin).
 { intros id Member;symmetry;eapply bind_attributions_frame;[exact Origin|].
   exact(result_ids_disjointb_sound _ _ Attribution id Member). }
 destruct(forall2_source_focus_member _ _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Row)
   as[entry[Entry[Same[RowBound[SourceSetup Rest]]]]].
 fold row_id in RowBound;rewrite RowCoordinate in RowBound.
 rewrite ColumnCoordinate in Bound.
 destruct(independent_source_reached_ranges _ _ _ _ _ _ _ focus row_focus column_entry Row Column)as[RowRange ColumnRange].
 pose proof(independent_source_row_range _ _ _ _ _ _ _ focus)as Rows.
 assert(RowStatic:0<=gpu_identity_value physical GpuBlockId AxisY<rows)by(rewrite <-RowCoordinate;lia).
 assert(ColumnStatic:0<=gpu_identity_value physical GpuBlockId AxisX<columns)by(rewrite <-ColumnCoordinate;lia).
 destruct(actual_pure_prefix_memory_replay _ _ _ _ _ _ _ _ _ _(source_entry_before column_entry)
   (paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _ chain))(independent_source_prefix _ _ _ _ _ _ _ focus))as[_ SourceRoot].
 destruct(actual_pure_prefix_memory_replay _ _ _ _ _ _ _ _ _ _(source_entry_before column_entry)
   (paired_prefix_pure _ _ _(parallel_setup_checked _ _ _ _ _ _ _ _ _ chain))SourceSetup)as[_ SourceSetupReplay].
 assert(SourceMemory:source_final=source_entry_before column_entry).
 { exact(proj1(actual_pure_prefix_memory_replay _ _ _ _ _ _ _ _ _ _ candidate_memory
     (paired_prefix_pure _ _ _(parallel_dot_checked _ _ _ _ _ _ _ _ _ chain))SourceDot)). }
 subst source_final.
 destruct(actual_canonical_parallel_parent_prefix source_root row_id setup column_id dot(length parent+0)
   (source_contract_index target)(source_contract_memory target)limits physical origin candidate_memory 0 candidate_parent candidate_memory
   (paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _ chain))
   (paired_prefix_pure _ _ _(parallel_setup_checked _ _ _ _ _ _ _ _ _ chain))Context ParentRun)
   as(root_fuel&root_env&row_fuel&row_env&setup_fuel&setup_env&column_fuel&column_env&
     CandidateRoot&CandidateRow&CandidateSetup&CandidateColumn&CandidateDot&RestCandidate).
 destruct(compiled_paired_nested_prefixes(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)(PhysicalContext limits physical)(listed_memory(input_caller input))
   (carry_current_initial_facts target session)source_root row_id setup column_id dot
   (parallel_root_checked _ _ _ _ _ _ _ _ _ chain)(parallel_row_facts _ _ _ _ _ _ _ _ _ chain)
   (parallel_setup_checked _ _ _ _ _ _ _ _ _ chain)(parallel_column_facts _ _ _ _ _ _ _ _ _ chain)
   (parallel_dot_checked _ _ _ _ _ _ _ _ _ chain)rows columns
   (gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)
   (argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))origin
   (source_boundary_environment(independent_source_boundary _ _ _ _ _ _ _ focus))root_env
   (focused_source_row_environment row_focus)row_env(focused_source_setup_environment row_focus)setup_env local column_env
   source_parent candidate_parent(source_entry_before column_entry)candidate_memory
   (carry_serial_fuel target session)(length parent+0)(source_boundary_row_fuel(independent_source_boundary _ _ _ _ _ _ _ focus))row_fuel
   source_fuel column_fuel(S(source_boundary_row_fuel(independent_source_boundary _ _ _ _ _ _ _ focus)))root_fuel
   (S(focused_source_column_fuel row_focus))setup_fuel source_remaining 0 observations
   (parallel_row_bind _ _ _ _ _ _ _ _ _ chain)(parallel_column_bind _ _ _ _ _ _ _ _ _ chain)
   RowStatic(parallel_axis_value_range _ _ _ GpuBlockId AxisY Context)
   ColumnStatic(parallel_axis_value_range _ _ _ GpuBlockId AxisX Context)SourceContext Context
   (independent_source_initial_models _ _ _ _ _ _ _ focus)Starting SourceRoot CandidateRoot RowBound CandidateRow
   SourceSetupReplay CandidateSetup Bound CandidateColumn SourceDot CandidateDot)as[Models Agree].
 intros id Member;rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ ExtraRun id
   (result_ids_disjointb_sound _ _ ExtraFresh id Member));exact(Agree id Member).
Qed.
End ActualParentAgreement.

End OutputProfile.
