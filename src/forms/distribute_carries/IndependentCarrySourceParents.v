(** Exact facts and captures at every reached source carry parent. These
    facts follow from the admitted caller and the actual root, row, column,
    and output-prefix executions retained by the source focus. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory NormalizedInvocation KernelArguments LaunchContext.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Analyses.mapping Require Import SerialRectangularForm SerialOutputFoldForm.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixAdmissionFacts.
From Kcert.Analyses.execution Require Import StructuredBindingFrame.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceExecution IndependentCarrySourceFocus.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SourceParents.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Let rectangular:=carry_site_rectangular _ _ _ _ _ site.
Let description:=serial_output_fold_data _ _ rectangular.
Let row:=rectangular_row description.
Let column:=carry_decoded_program _ (carry_site_column _ _ _ _ _ site).
Let chain:=carry_site_parent_chain _ _ _ _ _ site.
Let parent_facts:=parallel_chain_next_facts _ _ _ _ _ _ _ _ _ chain.

Theorem independent_source_root_binding_at_column:forall input
 (focus:independent_source_focus target session bound rows columns site input)row_focus column_entry local id value,
 In row_focus(independent_source_foci _ _ _ _ _ _ _ focus)->
 In column_entry(focused_source_column_entries row_focus)->
 bind_runtime_values(focused_source_setup_environment row_focus)[rectangular_column_induction row]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 source_boundary_environment(independent_source_boundary _ _ _ _ _ _ _ focus)id=Some value->local id=Some value.
Proof.
 intros input focus row_focus column_entry local id value Row Column Bound Known.
 destruct(forall2_source_focus_member _ _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Row)
   as[entry[Entry[Same[RowBound[Setup Rest]]]]].
 eapply bind_runtime_values_preserves_existing;[exact Bound|].
 eapply instruction_prefix_preserves_existing;[exact Setup|].
 eapply bind_runtime_values_preserves_existing;[exact RowBound|exact Known].
Qed.

Theorem independent_source_reached_parent_model:forall input
 (focus:independent_source_focus target session bound rows columns site input)row_focus column_entry local
 fuel parent final remaining,
 In row_focus(independent_source_foci _ _ _ _ _ _ _ focus)->
 In column_entry(focused_source_column_entries row_focus)->
 bind_runtime_values(focused_source_setup_environment row_focus)[rectangular_column_induction row]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 eval_instruction_prefix fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (carry_column_prefix column)local(source_entry_before column_entry)=Returned(remaining,(parent,final))->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (listed_memory(input_caller input))parent_facts parent.
Proof.
 intros input focus row_focus column_entry local fuel parent final remaining Row Column Bound Prefix.
 pose proof(actual_region_context_checked _ _ _ _ _ _ _ _ _ _ _
   (independent_source_complete _ _ _ _ _ _ _ focus))as Context.
 destruct(independent_source_reached_ranges _ _ _ _ _ _ _ focus row_focus column_entry Row Column)as[RowRange ColumnRange].
 pose proof(independent_source_row_range _ _ _ _ _ _ _ focus)as Rows.
 pose proof(independent_source_row_headroom _ _ _ _ _ _ _ focus)as RowHeadroom.
 pose proof(independent_source_column_headroom _ _ _ _ _ _ _ focus)as ColumnHeadroom.
 destruct(forall2_source_focus_member _ _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Row)
   as[entry[Entry[Same[RowBound[Setup Rest]]]]].
 pose proof(admitted_pure_prefix_after_success _ _ _ (paired_prefix_admission _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _ chain))
   _ _ _ _ _ _ _ _ _ (paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _ chain))Context
   (independent_source_initial_models _ _ _ _ _ _ _ focus)(independent_source_prefix _ _ _ _ _ _ _ focus))as RootModel.
 pose proof(admitted_reached_index_bind _ _ _ _ _ _ _ _ _ (source_entry_index(focused_source_row_entry row_focus)) _ (parallel_row_bind _ _ _ _ _ _ _ _ _ chain)
   RootModel ltac:(lia)ltac:(lia)RowBound)as RowModel.
 pose proof(admitted_pure_prefix_after_success _ _ _(paired_prefix_admission _ _ _(parallel_setup_checked _ _ _ _ _ _ _ _ _ chain))
   _ _ _ _ _ _ _ _ _ (paired_prefix_pure _ _ _(parallel_setup_checked _ _ _ _ _ _ _ _ _ chain))Context RowModel Setup)as SetupModel.
 pose proof(admitted_reached_index_bind _ _ _ _ _ _ _ _ _ (source_entry_index column_entry) _(parallel_column_bind _ _ _ _ _ _ _ _ _ chain)
   SetupModel ltac:(lia)ltac:(lia)Bound)as ColumnModel.
 exact(admitted_pure_prefix_after_success _ _ _(paired_prefix_admission _ _ _(parallel_dot_checked _ _ _ _ _ _ _ _ _ chain))
   _ _ _ _ _ _ _ _ _ (paired_prefix_pure _ _ _(parallel_dot_checked _ _ _ _ _ _ _ _ _ chain))Context ColumnModel Prefix).
Qed.

Theorem independent_source_root_binding_at_parent:forall input
 (focus:independent_source_focus target session bound rows columns site input)row_focus column_entry local
 fuel parent final remaining id value,
 In row_focus(independent_source_foci _ _ _ _ _ _ _ focus)->
 In column_entry(focused_source_column_entries row_focus)->
 bind_runtime_values(focused_source_setup_environment row_focus)[rectangular_column_induction row]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 eval_instruction_prefix fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (carry_column_prefix column)local(source_entry_before column_entry)=Returned(remaining,(parent,final))->
 source_boundary_environment(independent_source_boundary _ _ _ _ _ _ _ focus)id=Some value->parent id=Some value.
Proof.
 intros input focus row_focus column_entry local fuel parent final remaining id value Row Column Bound Prefix Known.
 destruct(forall2_source_focus_member _ _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Row)
   as[entry[Entry[Same[RowBound[Setup Rest]]]]].
 eapply instruction_prefix_preserves_existing;[exact Prefix|].
 eapply bind_runtime_values_preserves_existing;[exact Bound|].
 eapply instruction_prefix_preserves_existing;[exact Setup|].
 eapply bind_runtime_values_preserves_existing;[exact RowBound|exact Known].
Qed.
End SourceParents.

End OutputProfile.
