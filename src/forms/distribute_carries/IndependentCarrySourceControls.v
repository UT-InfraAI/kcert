(** Runtime source bounds come from its executed root and actual rectangular
    boundary. These bindings determine the candidate's active output guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments NormalizedInvocation LaunchContext.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Analyses.correspondence Require Import OriginalSourceControls.
From Kcert.Analyses.mapping Require Import SerialRectangularForm SerialOutputFoldForm.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Domains.halfdot Require Import NestedHalfDotSiteCertification.
From Kcert.Analyses.mapping Require Import NestedRowExecution.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource IndependentCarrySourceSite IndependentCarrySourceExecution IndependentCarrySourceFocus.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus HalfDotSourceNumericalContext NestedHalfDotSourceAdmission.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SourceControls.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Let rectangular:=carry_site_rectangular _ _ _ _ _ site.
Let description:=serial_output_fold_data _ _ rectangular.
Let row:=rectangular_row description.
Let root:=rectangular_prefix description.
Let column:=carry_decoded_program _ (carry_site_column _ _ _ _ _ site).
Theorem actual_independent_source_root_controls:forall input
 (focus:independent_source_focus target session bound rows columns site input),
 let env:=source_boundary_environment(independent_source_boundary _ _ _ _ _ _ _ focus)in
 env(rectangular_rows description)=Some(ScalarBinding(Bits Index(independent_source_rows _ _ _ _ _ _ _ focus)))/\
 env(rectangular_columns row)=Some(ScalarBinding(Bits Index columns))/\
 env(carry_column_lower column)=Some(ScalarBinding(Bits Index 0)).
Proof.
 intros input focus env.
 pose proof(independent_source_prefix _ _ _ _ _ _ _ focus)as Prefix.
 pose proof(independent_source_initial_models _ _ _ _ _ _ _ focus)as Models.
 pose proof(paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site)))as Pure.
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _ Models Pure(carry_site_rows _ _ _ _ _ site)Prefix)
   as[actual_rows[RowBinding[RowHeadroom RowRange]]].
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _ Models Pure(carry_site_columns _ _ _ _ _ site)Prefix)
   as[actual_columns[ColumnBinding[ColumnHeadroom ColumnRange]]].
 assert(ColumnValue:actual_columns=columns)by(cbn[original_index_lower original_index_upper]in ColumnRange;lia);subst actual_columns.
 destruct(checked_serial_output_fold_components _ _ rectangular)
   as[PrefixBound[Ids[InnerLower[InnerStep[Distinct[SetupReadonly[SetupBound[SetupFrame[RootRow[RootColumn[Body[Zero Step]]]]]]]]]]]].
 destruct(actual_source_zero_unit_constants _ _ _ _ _ _ _ _ _ _ _ _ Pure Zero Step Prefix)as[Lower StepValue].
 assert(RowBounds:original_half_dot_source_bounds(source_contract_index target)env(rectangular_lower description)
   (rectangular_rows description)(rectangular_step description)=Returned(0,actual_rows)).
 { eapply actual_source_zero_unit_bounds;[exact Lower|exact RowBinding|exact StepValue|exact RowHeadroom]. }
 assert(ColumnBounds:original_half_dot_source_bounds(source_contract_index target)env(rectangular_lower description)
   (rectangular_columns row)(rectangular_step description)=Returned(0,columns)).
 { eapply actual_source_zero_unit_bounds;[exact Lower|exact ColumnBinding|exact StepValue|exact ColumnHeadroom]. }
 pose proof(independent_source_boundary_run _ _ _ _ _ _ _ focus)as Boundary.
 unfold produce_original_rectangular_source_entries in Boundary.
 rewrite Prefix in Boundary;cbv beta iota zeta delta [bind_execution Nat.pred]in Boundary.
 fold description row env in Boundary.
 cbv beta iota zeta delta [row description rectangular]in RowBounds,ColumnBounds.
 rewrite RowBounds,ColumnBounds in Boundary;cbn[bind_execution Z.eqb andb]in Boundary.
 destruct(collect_empty_source_loop _ _ _ _ _ _)as[[entries final]|reason| |reason|reason]eqn:Collected;
   cbn[bind_execution]in Boundary;try discriminate.
 injection Boundary as Equal.
 pose proof(f_equal source_boundary_rows Equal)as Rows.
 cbn[source_boundary_rows]in Rows;rewrite(independent_source_boundary_rows _ _ _ _ _ _ _ focus)in Rows.
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _ Models Pure(carry_site_zero _ _ _ _ _ site)Prefix)
   as[zero[ZeroBinding[ZeroHeadroom ZeroRange]]].
 assert(ZeroValue:zero=0)by(cbn[original_index_lower original_index_upper]in ZeroRange;lia);subst zero.
 split;[rewrite <-Rows;exact RowBinding|split;[exact ColumnBinding|exact ZeroBinding]].
Qed.
End SourceControls.

End OutputProfile.
