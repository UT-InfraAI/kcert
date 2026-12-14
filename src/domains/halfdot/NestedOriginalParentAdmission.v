(** Static admission chains reconstruct models at actual reached original dot
    parents. Root, row setup, and output prefix are conservatively pure. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext KernelArguments FiniteMemory NormalizedInvocation.
From Kcert.Analyses Require Import admission.AdmissionCertificate prefix.PurePrefix prefix.PrefixExecution correspondence.SourcePrefixAffine correspondence.OriginalSourceControls readonly.ReadonlyPrefixReadSetTransport execution.IterationControl execution.StructuredBindingFrame mapping.SerialRectangularForm mapping.SerialOutputFoldForm halfdot.SerialOutputFoldSourceFocus halfdot.HalfDotLoopCoverage memory.RankOneAccess.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceAdmission.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceAdmission NestedHalfDotSourceFocus SerialOutputFoldSourceFocus.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixAdmissionFacts.
Import ListNotations.
Open Scope Z_scope.

Record checked_nested_parent_admission target source selector schema bound
 (checked:checked_serial_source target source selector schema)
 (site:checked_nested_original_half_dot_site source(source_contract_index target)selector bound)
 (controls:checked_admitted_nested_controls target source selector schema bound checked site):={
 parent_root_admission:checked_readonly_prefix_facts(source_contract_index target)(admitted_nested_initial_facts _ _ _ _ checked)
   (rectangular_prefix(admitted_nested_description site));
 parent_row_facts:admission_facts;
 parent_row_bind:admission_bind(readonly_prefix_next_facts _ _ _ parent_root_admission)(rectangular_row_induction(admitted_nested_description site))
   (AdmissionIndex 0(original_index_upper(admitted_source_rows _ _ _ _ _ _ _ controls)))=Some parent_row_facts;
 parent_setup_admission:checked_readonly_prefix_facts(source_contract_index target)parent_row_facts
   (rectangular_setup(rectangular_row(admitted_nested_description site)));
 parent_column_facts:admission_facts;
 parent_column_bind:admission_bind(readonly_prefix_next_facts _ _ _ parent_setup_admission)
   (rectangular_column_induction(rectangular_row(admitted_nested_description site)))
   (AdmissionIndex 0(original_index_upper(admitted_source_columns _ _ _ _ _ _ _ controls)))=Some parent_column_facts;
 parent_dot_admission:checked_readonly_prefix_facts(source_contract_index target)parent_column_facts(nested_dot_prefix _ _ _ _ site);
 parent_setup_pure:forallb pure_prefix_instruction(rectangular_setup(rectangular_row(admitted_nested_description site)))=true;
 parent_dot_pure:forallb pure_prefix_instruction(nested_dot_prefix _ _ _ _ site)=true
}.

Definition certify_nested_parent_admission(rules:list admission_rule)target source selector schema bound checked site controls:
 option(checked_nested_parent_admission target source selector schema bound checked site controls).
Proof.
 destruct(certify_readonly_prefix_facts rules(source_contract_index target)(admitted_nested_initial_facts _ _ _ _ checked)
   (rectangular_prefix(admitted_nested_description site)))as[root|];[|exact None].
 destruct(admission_bind(readonly_prefix_next_facts _ _ _ root)(rectangular_row_induction(admitted_nested_description site))
   (AdmissionIndex 0(original_index_upper(admitted_source_rows _ _ _ _ _ _ _ controls))))as[row|]eqn:Row;[|exact None].
 destruct(certify_readonly_prefix_facts rules(source_contract_index target)row
   (rectangular_setup(rectangular_row(admitted_nested_description site))))as[setup|];[|exact None].
 destruct(admission_bind(readonly_prefix_next_facts _ _ _ setup)(rectangular_column_induction(rectangular_row(admitted_nested_description site)))
   (AdmissionIndex 0(original_index_upper(admitted_source_columns _ _ _ _ _ _ _ controls))))as[column|]eqn:Column;[|exact None].
 destruct(certify_readonly_prefix_facts rules(source_contract_index target)column(nested_dot_prefix _ _ _ _ site))as[dot|];[|exact None].
 destruct(forallb pure_prefix_instruction(rectangular_setup(rectangular_row(admitted_nested_description site))))eqn:Setup;[|exact None].
 destruct(forallb pure_prefix_instruction(nested_dot_prefix _ _ _ _ site))eqn:Dot;[|exact None].
 exact(Some{|parent_root_admission:=root;parent_row_facts:=row;parent_row_bind:=Row;parent_setup_admission:=setup;
 parent_column_facts:=column;parent_column_bind:=Column;parent_dot_admission:=dot;parent_setup_pure:=Setup;parent_dot_pure:=Dot|}).
Defined.

Theorem admitted_focus_initial_model:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input),
 serial_source_contract _ _ _ _ checked input ->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (listed_memory(input_caller input))(admitted_nested_initial_facts _ _ _ _ checked)(argument_environment(ordinary_source_arguments focus)).
Proof.
 intros target source selector schema bound checked site controls input focus Caller.
 destruct(admitted_nested_original_complete _ _ _ _ _ checked site input Caller)as[arguments[final[Attached[Complete[Model Typed]]]]].
 pose proof(ordinary_source_attached focus)as Other;rewrite Attached in Other;inversion Other;subst;exact Model.
Qed.

Theorem admitted_focus_origin_ranges:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input),
 serial_source_contract _ _ _ _ checked input ->
 ordinary_source_rows focus<original_index_upper(admitted_source_rows _ _ _ _ _ _ _ controls) /\
 ordinary_source_columns focus<original_index_upper(admitted_source_columns _ _ _ _ _ _ _ controls).
Proof.
 intros target source selector schema bound checked site controls input focus Caller.
 pose proof(admitted_focus_initial_model _ _ _ _ _ _ _ _ _ focus Caller)as Model.
 destruct(nested_source_literal_controls_sound _ _ _ _ site(admitted_source_literals_checked _ _ _ _ _ _ _ controls))as[Pure[Lower[Step Rest]]].
 destruct(nested_source_origin_controls_sound _ _ _ _ site _ _ _ _(admitted_source_origins_checked _ _ _ _ _ _ _ controls))as[Rows[Columns RestOrigins]].
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _ Model Pure Rows(ordinary_source_prefix focus))as[rows[RowBinding[RowHead RowRange]]].
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _ Model Pure Columns(ordinary_source_prefix focus))as[columns[ColumnBinding[ColumnHead ColumnRange]]].
 destruct(actual_source_zero_unit_constants _ _ _ _ _ _ _ _ _ _ _ _ Pure Lower Step(ordinary_source_prefix focus))as[Lo Delta].
 pose proof(actual_source_zero_unit_bounds _ _ _ _ _ _ Lo RowBinding Delta RowHead)as RowBounds.
 pose proof(actual_source_zero_unit_bounds _ _ _ _ _ _ Lo ColumnBinding Delta ColumnHead)as ColumnBounds.
 fold(admitted_nested_description site)in RowBounds,ColumnBounds.
 rewrite(ordinary_source_row_bounds focus)in RowBounds;inversion RowBounds;subst rows.
 rewrite(ordinary_source_column_bounds focus)in ColumnBounds;inversion ColumnBounds;subst columns;lia.
Qed.

Theorem admitted_focus_reached_ranges:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 0<=source_entry_index(focused_source_row_entry row)<ordinary_source_rows focus /\
 0<=source_entry_index column<ordinary_source_columns focus.
Proof.
 intros target source selector schema bound checked site controls input focus row column Row Column.
 destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[entry[Entry[Same Valid]]].
 destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _(ordinary_source_entry_collection focus))as[_[Trace _]].
 split.
 - rewrite Same;eapply empty_source_loop_entry_range;eassumption.
 - destruct Valid as[_[_[_ Collection]]];destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collection)as[_[TraceColumn _]].
   eapply empty_source_loop_entry_range;eassumption.
Qed.

Theorem admitted_focus_reached_parent_model:forall target source selector schema bound checked site controls
 (certificate:checked_nested_parent_admission target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column)),
 serial_source_contract _ _ _ _ checked input ->In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local ->
 check_execution_context(source_contract_index target)(admitted_nested_source_context target)=Returned tt ->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (listed_memory(input_caller input))(readonly_prefix_next_facts _ _ _(parent_dot_admission _ _ _ _ _ _ _ _ certificate))(focused_dot_parent frame).
Proof.
 intros target source selector schema bound checked site controls certificate input focus row column local frame Caller Row Column Bound Context.
 pose proof(admitted_focus_initial_model _ _ _ _ _ _ _ _ _ focus Caller)as Initial.
 destruct(nested_source_literal_controls_sound _ _ _ _ site(admitted_source_literals_checked _ _ _ _ _ _ _ controls))as[Pure Rest].
 pose proof(admitted_pure_prefix_after_success _ _ _(parent_root_admission _ _ _ _ _ _ _ _ certificate)_ _ _ _ _ _ _ _ _
 Pure Context Initial(ordinary_source_prefix focus))as Root.
 destruct(admitted_focus_origin_ranges _ _ _ _ _ _ _ _ _ focus Caller)as[RowMax ColumnMax].
 destruct(admitted_focus_reached_ranges _ _ _ _ _ _ _ _ _ focus row column Row Column)as[RowRange ColumnRange].
 pose proof(ordinary_source_active_headroom focus)as Headroom;pose proof(ordinary_source_columns_positive focus)as Positive.
 assert(RowHead:0<=source_entry_index(focused_source_row_entry row)<scalar_half(source_contract_index target)Index)by nia.
 assert(ColumnHead:0<=source_entry_index column<scalar_half(source_contract_index target)Index)by nia.
 destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[entry[Entry[Same[RowBound[Setup RestSetup]]]]].
 assert(RowStatic:0<=source_entry_index(focused_source_row_entry row)<original_index_upper(admitted_source_rows _ _ _ _ _ _ _ controls))by lia.
 assert(ColumnStatic:0<=source_entry_index column<original_index_upper(admitted_source_columns _ _ _ _ _ _ _ controls))by lia.
 pose proof(admitted_reached_index_bind _ _ _ _ _ _ _ _ _ _ _(parent_row_bind _ _ _ _ _ _ _ _ certificate)Root RowStatic RowHead RowBound)as RowModel.
 pose proof(admitted_pure_prefix_after_success _ _ _(parent_setup_admission _ _ _ _ _ _ _ _ certificate)_ _ _ _ _ _ _ _ _
 (parent_setup_pure _ _ _ _ _ _ _ _ certificate)Context RowModel Setup)as SetupModel.
 pose proof(admitted_reached_index_bind _ _ _ _ _ _ _ _ _ _ _(parent_column_bind _ _ _ _ _ _ _ _ certificate)SetupModel ColumnStatic ColumnHead Bound)as ColumnModel.
 exact(admitted_pure_prefix_after_success _ _ _(parent_dot_admission _ _ _ _ _ _ _ _ certificate)_ _ _ _ _ _ _ _ _
 (parent_dot_pure _ _ _ _ _ _ _ _ certificate)Context ColumnModel(focused_dot_prefix_reached frame)).
Qed.

Theorem compiled_focus_reached_parent_model:forall target source selector schema bound checked site controls
 (certificate:checked_nested_parent_admission target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column)),
 serial_source_contract _ _ _ _ checked input ->In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local ->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (listed_memory(input_caller input))(readonly_prefix_next_facts _ _ _(parent_dot_admission _ _ _ _ _ _ _ _ certificate))(focused_dot_parent frame).
Proof.
 intros target source selector schema bound checked site controls certificate input focus row column local frame Caller Row Column Bound.
 exact(admitted_focus_reached_parent_model _ _ _ _ _ _ _ _ certificate _ focus _ _ _ frame Caller Row Column Bound
   (actual_region_context_checked _ _ _ _ _ _ _ _ _ _ _(ordinary_source_complete focus))).
Qed.

Theorem admitted_focus_original_parameters:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input),
 parameter_environment(NormalizedDeclarations.decoded_function_parameters(nested_source_kernel _ _ _ _ site))(input_values input)
   (argument_environment(ordinary_source_arguments focus)).
Proof.
 intros target source selector schema bound checked site controls input focus.
 destruct(serial_kernel_check_sound _ _(serial_source_checked _ _ _ _ checked))as[_[Unique Rest]].
 change(NoDup(map fst(NormalizedDeclarations.decoded_function_parameters(admitted_nested_source_kernel _ _ _ _ checked))))in Unique.
 rewrite(admitted_nested_selected_kernel _ _ _ _ _ checked site)in Unique.
 exact(attached_parameter_environment _ _ _ Unique(ordinary_source_attached focus)).
Qed.

Theorem compiled_focus_reached_parent_parameters:forall target source selector schema bound checked site controls
 (certificate:checked_nested_parent_admission target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column)),
In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local ->
 parameter_environment(NormalizedDeclarations.decoded_function_parameters(nested_source_kernel _ _ _ _ site))(input_values input)
   (focused_dot_parent frame).
Proof.
 intros target source selector schema bound checked site controls certificate input focus row column local frame Row Column Bound.
 destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[entry[Entry[Same Valid]]].
 eapply parameter_environment_preserved;[|exact(admitted_focus_original_parameters _ _ _ _ _ _ _ _ _ focus)].
 intros id value Known;eapply instruction_prefix_preserves_existing;[exact(focused_dot_prefix_reached frame)|].
 eapply source_rectangular_focus_preserves_existing;[exact Valid|exact Bound|].
 eapply instruction_prefix_preserves_existing;[exact(ordinary_source_prefix focus)|exact Known].
Qed.
