(** Recover every reached output body from the complete admitted source. The
    row count comes from the caller's actual scalar binding. Coordinates and
    executions are retained; no mathematical output oracle is introduced. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments NormalizedInvocation LaunchContext.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Analyses.mapping Require Import SerialRectangularForm SerialOutputFoldForm.
From Kcert.Analyses.correspondence Require Import OriginalSourceControls CanonicalParallelParentAgreement.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.mapping Require Import NestedRowExecution.
From Kcert.Framework Require Import SourceApi SourceInputContract SourceFamily.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceExecution.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus NestedHalfDotSourceAdmission HalfDotSourceNumericalContext.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SourceFocus.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Let rectangular:=carry_site_rectangular _ _ _ _ _ site.
Let description:=serial_output_fold_data _ _ rectangular.
Let row:=rectangular_row description.
Definition independent_source_focus_relation boundary entry focus:=
 focused_source_row_entry focus=entry/\
 source_rectangular_row_focus_valid(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (source_boundary_row_fuel boundary)(source_boundary_environment boundary)(rectangular_row_induction description)
   (rectangular_setup row)(rectangular_lower description)(rectangular_columns row)(rectangular_step description)
   (rectangular_column_induction row)(rectangular_body row)columns focus.
Record independent_source_focus input:={
 independent_source_arguments:list kernel_argument;
 independent_source_attached:attach_arguments(decoded_function_parameters(carry_current_kernel target session))
   (input_values input)=Returned independent_source_arguments;
 independent_source_final:byte_memory;
 independent_source_complete:eval_region_in_context(carry_serial_fuel target session)(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)ReturnExit[](carry_current_region target session)(argument_environment independent_source_arguments)
   (listed_memory(input_caller input))=Returned([],independent_source_final);
 independent_source_initial_models:admission_environment_models(source_contract_index target)(source_contract_memory target)
   (execution_access_context(carry_serial_context target))(listed_memory(input_caller input))(carry_current_initial_facts target session)
   (argument_environment independent_source_arguments);
 independent_source_rows:Z;
 independent_source_row_range:0<=independent_source_rows<=rows;
 independent_source_row_headroom:0<=independent_source_rows<scalar_half(source_contract_index target)Index;
 independent_source_column_headroom:0<=columns<scalar_half(source_contract_index target)Index;
 independent_source_boundary:source_rectangular_execution_boundary;
 independent_source_prefix:eval_instruction_prefix(carry_serial_fuel target session)(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)(rectangular_prefix description)(argument_environment independent_source_arguments)(listed_memory(input_caller input))=
   Returned(S(source_boundary_row_fuel independent_source_boundary),
     (source_boundary_environment independent_source_boundary,source_boundary_memory independent_source_boundary));
 independent_source_collection:collect_empty_source_loop(source_boundary_row_fuel independent_source_boundary)(source_contract_index target)
   (empty_source_region_body(source_boundary_row_fuel independent_source_boundary)(source_contract_index target)(source_contract_memory target)
     (carry_serial_context target)(source_boundary_environment independent_source_boundary)(rectangular_row_induction description)
     (readonly_row_region(rectangular_setup row)(rectangular_lower description)(rectangular_columns row)(rectangular_step description)
       (rectangular_column_induction row)(rectangular_body row)))0 independent_source_rows(source_boundary_memory independent_source_boundary)=
   Returned(source_boundary_entries independent_source_boundary,independent_source_final);
 independent_source_boundary_run:produce_original_rectangular_source_entries bound(carry_current_region target session)rectangular
   (source_contract_index target)(source_contract_memory target)(carry_serial_context target)(carry_serial_fuel target session)
   (argument_environment independent_source_arguments)(listed_memory(input_caller input))=Returned independent_source_boundary;
 independent_source_boundary_rows:source_boundary_rows independent_source_boundary=independent_source_rows;
 independent_source_boundary_columns:source_boundary_columns independent_source_boundary=columns;
 independent_source_boundary_final:source_boundary_final independent_source_boundary=independent_source_final;
 independent_source_foci:list source_rectangular_row_focus;
 independent_source_reached_foci:Forall2(independent_source_focus_relation independent_source_boundary)
   (source_boundary_entries independent_source_boundary)independent_source_foci;
 independent_source_coordinates:source_rectangular_coordinates independent_source_foci=
   source_rectangular_active_coordinates independent_source_rows columns
}.
Theorem admitted_independent_source_focus_complete:forall input,
 serial_source_contract _ _ _ _(session_admission _ session)input->exists focus:independent_source_focus input,True.
Proof.
 intros input Caller.
 destruct(admitted_carry_source_complete target session input Caller)as[arguments[final[Attached[Complete[Models Typed]]]]].
 pose proof Complete as Source.
 rewrite(checked_serial_output_fold_canonical_shape _ _ rectangular)in Source.
 unfold iteration_prefix_region in Source.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Source)as[remaining[first[state[Prefix Following]]]].
 change(eval_instruction_prefix(carry_serial_fuel target session)(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)(rectangular_prefix description)(argument_environment arguments)(listed_memory(input_caller input))=
   Returned(remaining,(first,state)))in Prefix.
 pose proof(parallel_root_checked _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site))as RootChecked.
 pose proof(paired_prefix_pure _ _ _ RootChecked)as Pure.
 destruct(checked_serial_output_fold_components _ _ rectangular)
   as[PrefixBound[Ids[InnerLower[InnerStep[Distinct[SetupReadonly[SetupBound[SetupFrame[RootRow[RootColumn[Body[Zero Step]]]]]]]]]]]].
 destruct(actual_source_zero_unit_constants _ _ _ _ _ _ _ _ _ _ _ _ Pure Zero Step Prefix)as[Lower Stride].
 destruct(actual_original_index_origin _ _ _(carry_current_initial_facts target session)(rectangular_prefix description)
   (rectangular_rows description)(OriginalAdmittedIndex 0(rows+1))_ _ _ _ _ _ Models Pure(carry_site_rows _ _ _ _ _ site)Prefix)
   as[actual_rows[RowsBinding[RowsHeadroom RowsRange]]].
 destruct(actual_original_index_origin _ _ _(carry_current_initial_facts target session)(rectangular_prefix description)
   (rectangular_columns row)(OriginalLiteralIndex columns)_ _ _ _ _ _ Models Pure(carry_site_columns _ _ _ _ _ site)Prefix)
   as[actual_columns[ColumnsBinding[ColumnsHeadroom ColumnsRange]]].
 assert(ColumnValue:actual_columns=columns)by(cbn[original_index_lower original_index_upper]in ColumnsRange;lia);subst actual_columns.
 assert(RowBounds:original_half_dot_source_bounds(source_contract_index target)first(rectangular_lower description)
   (rectangular_rows description)(rectangular_step description)=Returned(0,actual_rows)).
 { eapply actual_source_zero_unit_bounds;[exact Lower|exact RowsBinding|exact Stride|exact RowsHeadroom]. }
 assert(ColumnBounds:original_half_dot_source_bounds(source_contract_index target)first(rectangular_lower description)
   (rectangular_columns row)(rectangular_step description)=Returned(0,columns)).
 { eapply actual_source_zero_unit_bounds;[exact Lower|exact ColumnsBinding|exact Stride|exact ColumnsHeadroom]. }
 assert(Controls:forall rest local memory,
   eval_instruction_prefix(carry_serial_fuel target session)(source_contract_index target)(source_contract_memory target)
     (carry_serial_context target)(rectangular_prefix description)(argument_environment arguments)(listed_memory(input_caller input))=
     Returned(rest,(local,memory))->
   original_half_dot_source_bounds(source_contract_index target)local(rectangular_lower description)(rectangular_rows description)
     (rectangular_step description)=Returned(0,actual_rows)/\
   original_half_dot_source_bounds(source_contract_index target)local(rectangular_lower description)(rectangular_columns row)
     (rectangular_step description)=Returned(0,columns)).
 { intros rest local memory Other;rewrite Prefix in Other;injection Other as <- <- <-;auto. }
 destruct(checked_serial_source_focus_complete bound(carry_current_region target session)rectangular
   (source_contract_index target)(source_contract_memory target)(carry_serial_context target)(carry_serial_fuel target session)
   (argument_environment arguments)(listed_memory(input_caller input))[]final actual_rows columns Controls Complete)
   as[_[row_fuel[root[state0[entries[foci[RootPrefix[Collected[Reached Coordinates]]]]]]]]].
 pose(boundary:={|source_boundary_rows:=actual_rows;source_boundary_columns:=columns;source_boundary_row_fuel:=row_fuel;
   source_boundary_environment:=root;source_boundary_memory:=state0;source_boundary_entries:=entries;source_boundary_final:=final|}).
 assert(Boundary:produce_original_rectangular_source_entries bound(carry_current_region target session)rectangular
   (source_contract_index target)(source_contract_memory target)(carry_serial_context target)(carry_serial_fuel target session)
   (argument_environment arguments)(listed_memory(input_caller input))=Returned boundary).
 { unfold produce_original_rectangular_source_entries;rewrite RootPrefix;cbn[bind_execution].
   destruct(Controls _ _ _ RootPrefix)as[RB CB];fold description;fold row;
   rewrite RB,CB;cbn[bind_execution Nat.pred];fold description row in Collected;rewrite Collected;reflexivity. }
 assert(RowRange:0<=actual_rows<=rows)by(cbn[original_index_lower original_index_upper]in RowsRange;lia).
 exists{|independent_source_arguments:=arguments;independent_source_attached:=Attached;
   independent_source_final:=final;independent_source_complete:=Complete;independent_source_initial_models:=Models;
   independent_source_rows:=actual_rows;independent_source_row_range:=RowRange;independent_source_boundary:=boundary;
   independent_source_row_headroom:=RowsHeadroom;independent_source_column_headroom:=ColumnsHeadroom;
   independent_source_prefix:=RootPrefix;independent_source_collection:=Collected;
   independent_source_boundary_run:=Boundary;independent_source_boundary_rows:=eq_refl;
   independent_source_boundary_columns:=eq_refl;independent_source_boundary_final:=eq_refl;
   independent_source_foci:=foci;independent_source_reached_foci:=Reached;independent_source_coordinates:=Coordinates|};exact I.
Qed.

Theorem independent_source_reached_ranges:forall input(focus:independent_source_focus input)row_focus column,
 In row_focus(independent_source_foci _ focus)->In column(focused_source_column_entries row_focus)->
 0<=source_entry_index(focused_source_row_entry row_focus)<independent_source_rows _ focus/\
 0<=source_entry_index column<columns.
Proof.
 intros input focus row_focus column Row Column.
 destruct(forall2_source_focus_member _ _ _ _ _ _(independent_source_reached_foci _ focus)Row)
   as[entry[Entry[Same Valid]]].
 destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _(independent_source_collection _ focus))as[_[Trace _]].
 split.
 - rewrite Same;eapply empty_source_loop_entry_range;eassumption.
 - destruct Valid as[_[_[_ Collection]]].
   destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collection)as[_[ColumnTrace _]].
   eapply empty_source_loop_entry_range;eassumption.
Qed.

Theorem independent_source_reached_column:forall input(focus:independent_source_focus input)row_focus column,
 In row_focus(independent_source_foci _ focus)->In column(focused_source_column_entries row_focus)->
 exists local,
 bind_runtime_values(focused_source_setup_environment row_focus)[rectangular_column_induction row]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local/\
 eval_region_in_context(focused_source_column_fuel row_focus)(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)YieldExit[](rectangular_body row)local(source_entry_before column)=
   Returned([],source_entry_after column).
Proof.
 intros input focus row_focus column Row Column.
 destruct(forall2_source_focus_member _ _ _ _ _ _(independent_source_reached_foci _ focus)Row)
   as[entry[Entry[Same Valid]]].
 eapply source_rectangular_focused_body;[exact Valid|exact Column].
Qed.
End SourceFocus.

End OutputProfile.
