(** Original caller controls remain within the static parallel launch bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome.
From Kcert.Analyses Require Import mapping.SerialRectangularForm correspondence.OriginalSourceControls.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextInitialization OriginalParallelSyntax.
Open Scope Z_scope.
Theorem actual_original_caller_count_within_static_parallel_limit:forall target session bound
 (initialized:compiled_halfdot_initialization target session bound)input
 (focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)(initialized_nested_site _ _ _ initialized)(initialized_nested_controls _ _ _ initialized)input),
 serial_source_contract _ _ _ _(session_admission _ session)input->
 0<=ordinary_source_count focus<scalar_half(source_contract_index target)Index /\
 ordinary_source_count focus<=original_parallel_count _ _ _ initialized.
Proof.
 intros target session bound initialized input focus Caller.
 pose(site:=initialized_nested_site _ _ _ initialized).
 pose(controls:=initialized_nested_controls _ _ _ initialized).
 destruct(nested_source_literal_controls_sound _ _ _ _ site(admitted_source_literals_checked _ _ _ _ _ _ _ controls))
 as[Pure Literals].
 destruct(nested_source_origin_controls_sound _ _ _ _ site _ _ _ _
 (admitted_source_origins_checked _ _ _ _ _ _ _ controls))as[Rows[Columns[Count Limits]]].
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _
 (admitted_focus_initial_model _ _ _ _ _ _ _ _ _ focus Caller)Pure Count(ordinary_source_prefix focus))
 as[value[Binding[Range Bound]]].
 unfold site in Binding;rewrite(ordinary_source_dot_count focus)in Binding;injection Binding as Same;subst value.
 split;[exact Range|].
 change(original_index_lower(admitted_source_count _ _ _ _ _ _ _ controls)<=ordinary_source_count focus<
 original_index_upper(admitted_source_count _ _ _ _ _ _ _ controls))in Bound.
 change(ordinary_source_count focus<=original_index_upper(admitted_source_count _ _ _ _ _ _ _ controls)-1);lia.
Qed.
Theorem actual_original_caller_rectangle_within_static_parallel_shape:forall target session bound
 (initialized:compiled_halfdot_initialization target session bound)input
 (focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)(initialized_nested_site _ _ _ initialized)(initialized_nested_controls _ _ _ initialized)input),
 serial_source_contract _ _ _ _(session_admission _ session)input->
 0<=ordinary_source_rows focus<=original_parallel_rows _ _ _ initialized /\
 0<ordinary_source_columns focus<=original_parallel_columns _ _ _ initialized.
Proof.
 intros target session bound initialized input focus Caller.
 pose(site:=initialized_nested_site _ _ _ initialized).
 pose(controls:=initialized_nested_controls _ _ _ initialized).
 destruct(nested_source_literal_controls_sound _ _ _ _ site(admitted_source_literals_checked _ _ _ _ _ _ _ controls))
 as[Pure[Lower[Step DotLiterals]]].
 destruct(nested_source_origin_controls_sound _ _ _ _ site _ _ _ _
 (admitted_source_origins_checked _ _ _ _ _ _ _ controls))as[Rows[Columns Limits]].
 pose proof(admitted_focus_initial_model _ _ _ _ _ _ _ _ _ focus Caller)as Models.
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _ Models Pure Rows(ordinary_source_prefix focus))
 as[rows[RowsBinding[RowsRange RowsBounds]]].
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _ Models Pure Columns(ordinary_source_prefix focus))
 as[columns[ColumnsBinding[ColumnsRange ColumnsBounds]]].
 destruct(actual_source_zero_unit_constants _ _ _ _ _ _ _ _ _ _ _ _ Pure Lower Step(ordinary_source_prefix focus))as[Lo Delta].
 pose proof(actual_source_zero_unit_bounds _ _ _ _ _ _ Lo RowsBinding Delta RowsRange)as ActualRows.
 pose proof(actual_source_zero_unit_bounds _ _ _ _ _ _ Lo ColumnsBinding Delta ColumnsRange)as ActualColumns.
 change(original_half_dot_source_bounds(source_contract_index target)(ordinary_source_root focus)
 (rectangular_lower(admitted_nested_description(initialized_nested_site _ _ _ initialized)))
 (rectangular_rows(admitted_nested_description(initialized_nested_site _ _ _ initialized)))
 (rectangular_step(admitted_nested_description(initialized_nested_site _ _ _ initialized)))=Returned(0,rows))in ActualRows.
 change(original_half_dot_source_bounds(source_contract_index target)(ordinary_source_root focus)
 (rectangular_lower(admitted_nested_description(initialized_nested_site _ _ _ initialized)))
 (rectangular_columns(rectangular_row(admitted_nested_description(initialized_nested_site _ _ _ initialized))))
 (rectangular_step(admitted_nested_description(initialized_nested_site _ _ _ initialized)))=Returned(0,columns))in ActualColumns.
 rewrite(ordinary_source_row_bounds focus)in ActualRows;
 rewrite(ordinary_source_column_bounds focus)in ActualColumns.
 injection ActualRows as SameRows;injection ActualColumns as SameColumns;subst rows columns.
 change(original_index_lower(admitted_source_rows _ _ _ _ _ _ _ controls)<=ordinary_source_rows focus<
 original_index_upper(admitted_source_rows _ _ _ _ _ _ _ controls))in RowsBounds.
 change(original_index_lower(admitted_source_columns _ _ _ _ _ _ _ controls)<=ordinary_source_columns focus<
 original_index_upper(admitted_source_columns _ _ _ _ _ _ _ controls))in ColumnsBounds.
 change(0<=ordinary_source_rows focus<=original_index_upper(admitted_source_rows _ _ _ _ _ _ _ controls)-1 /\
 0<ordinary_source_columns focus<=original_index_upper(admitted_source_columns _ _ _ _ _ _ _ controls)-1).
 pose proof(ordinary_source_rows_nonnegative focus);pose proof(ordinary_source_columns_positive focus);lia.
Qed.
Theorem actual_original_caller_has_checked_column_pitch:forall target session bound
 (initialized:compiled_halfdot_initialization target session bound)input
 (focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)(initialized_nested_site _ _ _ initialized)(initialized_nested_controls _ _ _ initialized)input),
 serial_source_contract _ _ _ _(session_admission _ session)input->
 original_index_lower(admitted_source_columns _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized))=original_parallel_columns _ _ _ initialized->
 ordinary_source_columns focus=original_parallel_columns _ _ _ initialized.
Proof.
 intros target session bound initialized input focus Caller Pitch.
 pose(site:=initialized_nested_site _ _ _ initialized).
 pose(controls:=initialized_nested_controls _ _ _ initialized).
 destruct(nested_source_literal_controls_sound _ _ _ _ site(admitted_source_literals_checked _ _ _ _ _ _ _ controls))as[Pure[Lower[Step Rest]]].
 destruct(nested_source_origin_controls_sound _ _ _ _ site _ _ _ _(admitted_source_origins_checked _ _ _ _ _ _ _ controls))as[Rows[Columns Limits]].
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _
 (admitted_focus_initial_model _ _ _ _ _ _ _ _ _ focus Caller)Pure Columns(ordinary_source_prefix focus))
 as[value[Binding[Range Bounds]]].
 destruct(actual_source_zero_unit_constants _ _ _ _ _ _ _ _ _ _ _ _ Pure Lower Step(ordinary_source_prefix focus))as[Lo Delta].
 pose proof(actual_source_zero_unit_bounds _ _ _ _ _ _ Lo Binding Delta Range)as Actual.
 change(original_half_dot_source_bounds(source_contract_index target)(ordinary_source_root focus)
 (rectangular_lower(admitted_nested_description(initialized_nested_site _ _ _ initialized)))
 (rectangular_columns(rectangular_row(admitted_nested_description(initialized_nested_site _ _ _ initialized))))
 (rectangular_step(admitted_nested_description(initialized_nested_site _ _ _ initialized)))=Returned(0,value))in Actual.
 rewrite(ordinary_source_column_bounds focus)in Actual;injection Actual as Same;subst value.
 change(original_index_lower(admitted_source_columns _ _ _ _ _ _ _ controls)<=ordinary_source_columns focus<
 original_index_upper(admitted_source_columns _ _ _ _ _ _ _ controls))in Bounds.
 change(original_index_lower(admitted_source_columns _ _ _ _ _ _ _ controls)=original_index_upper(admitted_source_columns _ _ _ _ _ _ _ controls)-1)in Pitch.
 change(ordinary_source_columns focus=original_index_upper(admitted_source_columns _ _ _ _ _ _ _ controls)-1);lia.
Qed.
