(** Every source lane capture follows from its checked literal and the actual
    root, row, column, and output-prefix executions. Both full and static-tail
    components use this provenance. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments NormalizedInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Forms.distribute_carries Require Import AdmissionCarryEntry.
From Kcert.Analyses.mapping Require Import SerialRectangularForm SerialOutputFoldForm.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceExecution IndependentCarrySourceFocus IndependentCarrySourceParents IndependentCarryComponents IndependentCarryFamilies CarryOutputSource.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.correspondence Require Import OriginalSourceControls.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma independent_source_lane_bits_exact:forall iw lanes lane,(lanes<=1024)%nat->(lane<lanes)%nat->
 make_bits iw Index(Z.of_nat lanes*32)=Bits Index(Z.of_nat lanes*32)/\
 make_bits iw Index(32*Z.of_nat lane)=Bits Index(32*Z.of_nat lane).
Proof.
 intros iw lanes lane Lanes Lane.
 assert(Bounds:forall width,32768<scalar_modulus width Index)
   by(intros[];vm_compute;reflexivity).
 pose proof(Bounds iw)as IndexBound.
 repeat split;unfold make_bits;f_equal;apply normalize_bits_small;lia.
Qed.

Section SourceCaptures.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Let rectangular:=carry_site_rectangular _ _ _ _ _ site.
Let description:=serial_output_fold_data _ _ rectangular.
Let row:=rectangular_row description.
Let column:=carry_decoded_program _ (carry_site_column _ _ _ _ _ site).

Theorem actual_independent_source_parent_literal:forall input
 (focus:independent_source_focus target session bound rows columns site input)row_focus column_entry local
 fuel parent final remaining id literal,
 original_index_originb(source_contract_index target)(carry_current_initial_facts target session)(rectangular_prefix description)id
   (OriginalLiteralIndex literal)=true->
 In row_focus(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row_focus)->
 bind_runtime_values(focused_source_setup_environment row_focus)[rectangular_column_induction row]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 eval_instruction_prefix fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (carry_column_prefix column)local(source_entry_before column_entry)=Returned(remaining,(parent,final))->
 parent id=Some(ScalarBinding(Bits Index literal))/\0<=literal<scalar_half(source_contract_index target)Index.
Proof.
 intros input focus row_focus column_entry local fuel parent final remaining id literal Origin Row Column Bound Prefix.
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _
   (independent_source_initial_models _ _ _ _ _ _ _ focus)
   (paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site)))
   Origin(independent_source_prefix _ _ _ _ _ _ _ focus))as[actual[Known[Range Literal]]].
 cbn[original_index_lower original_index_upper]in Literal;assert(actual=literal)by lia;subst actual.
 split;[eapply independent_source_root_binding_at_parent;[exact Row|exact Column|exact Bound|exact Prefix|exact Known]|exact Range].
Qed.

Theorem actual_independent_source_parent_captures:forall input
 (focus:independent_source_focus target session bound rows columns site input)row_focus column_entry local
 fuel parent final remaining lane proposed roles,
 (independent_worker_lane_count roles<=1024)%nat->(lane<independent_worker_lane_count roles)%nat->
 independent_component_literalsb roles(rectangular_prefix description)lane proposed=true->
 In row_focus(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row_focus)->
 bind_runtime_values(focused_source_setup_environment row_focus)[rectangular_column_induction row]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 eval_instruction_prefix fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (carry_column_prefix column)local(source_entry_before column_entry)=Returned(remaining,(parent,final))->
 parent(independent_source_width proposed)=Some(ScalarBinding(Bits Index(Z.of_nat(independent_worker_lane_count roles)*32)))/\
 parent(independent_source_offset proposed)=Some(ScalarBinding(Bits Index(32*Z.of_nat lane)))/\
 parent(independent_source_group proposed)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)))/\
 parent(independent_source_shift proposed)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane))).
Proof.
 intros input focus row_focus column_entry local fuel parent final remaining lane proposed roles Lanes Lane Literals Row Column Bound Prefix.
 pose proof(paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site)))as Pure.
 pose proof(proj1(actual_pure_instruction_prefix _ _ _ _ _ _ _ _ _ _ Pure
   (independent_source_prefix _ _ _ _ _ _ _ focus)))as Root.
 destruct(checked_independent_component_root_captures _ _ _ _ _ _ _ _ Literals Root)as[Width[Offset[Group Shift]]].
 destruct(independent_source_lane_bits_exact(source_contract_index target)_ lane Lanes Lane)as[W O].
 rewrite W in Width;rewrite O in Offset.
 assert(Frame:forall id value,
   source_boundary_environment(independent_source_boundary _ _ _ _ _ _ _ focus)id=Some value->parent id=Some value).
 { intros id value Known;eapply independent_source_root_binding_at_parent;
     [exact Row|exact Column|exact Bound|exact Prefix|exact Known]. }
 repeat split;apply Frame;assumption.
Qed.
End SourceCaptures.

End OutputProfile.
