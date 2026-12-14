(** * Check the actual admitted source skeleton and decoded lane candidate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory KernelArguments LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace Progress FixedViews SingleThread.
From Kcert.Analyses Require Import mapping.SerialRectangularForm mapping.SerialOutputFoldForm mapping.RectangularCallerIdentities
 execution.StructuredEquality prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.ConstantPrefixBindings
 mapping.LaneGroupPrefix mapping.RectangularLaneGroups memory.GlobalMemoryContext.
From Kcert.Analyses.mapping Require Import LaneGroupMapping.
Import ListNotations.
Open Scope Z_scope.
Definition lane_decoded_mapping base groups tiles lane_rows lane_columns description:=
 let row:=rectangular_row description in
 lane_mapped_region(rectangular_prefix description)base groups tiles lane_rows lane_columns
  (rectangular_rows description)(rectangular_row_induction description)(rectangular_setup row)
  (rectangular_columns row)(rectangular_column_induction row)(rectangular_body row).
Record checked_lane_decoded_mapping base site groups tiles lane_rows lane_columns original candidate:={
 lane_original_form:checked_serial_output_fold_form base original;
 lane_original_site:site=List.length(rectangular_prefix(serial_output_fold_data _ _ lane_original_form));
 lane_candidate_shape:candidate=lane_decoded_mapping base groups tiles lane_rows lane_columns(serial_output_fold_data _ _ lane_original_form)
}.
Definition certify_lane_decoded_mapping base site groups tiles lane_rows lane_columns original candidate:
 option(checked_lane_decoded_mapping base site groups tiles lane_rows lane_columns original candidate).
Proof.
 destruct(certify_serial_output_fold_form base original)as[form|];[|exact None].
 destruct(Nat.eqb site(List.length(rectangular_prefix(serial_output_fold_data _ _ form))))eqn:Site;[|exact None].
 destruct(structured_region_equalb candidate(lane_decoded_mapping base groups tiles lane_rows lane_columns(serial_output_fold_data _ _ form)))eqn:Shape;[|exact None].
 exact(Some{|lane_original_form:=form;lane_original_site:=proj1(Nat.eqb_eq _ _)Site;
  lane_candidate_shape:=proj1(structured_region_equalb_spec _ _)Shape|}).
Defined.
Theorem checked_lane_mapping_complete : forall base site groups tiles lane_rows lane_columns original candidate
 (checked:checked_lane_decoded_mapping base site groups tiles lane_rows lane_columns original candidate)
 settings P parameters values arguments first source_context fuel rows columns state final,
 let description:=serial_output_fold_data _ _(lane_original_form _ _ _ _ _ _ _ _ checked)in let row:=rectangular_row description in
 settings_shape settings=lane_group_launch groups tiles lane_rows lane_columns->
 check_launch(settings_limits settings)(lane_group_launch groups tiles lane_rows lane_columns)=Returned tt->
 check_execution_context(launch_index_width(settings_limits settings))source_context=Returned tt->
 rectangular_parameter_identities_check base(rectangular_row_induction description)(rectangular_column_induction row)parameters=true->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 groups*tiles<scalar_half(launch_index_width(settings_limits settings))Index->lane_rows*lane_columns<scalar_half(launch_index_width(settings_limits settings))Index->
 (forall context,check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
  exists local,eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)context)
   (rectangular_prefix description++lane_generated_prefix base groups tiles lane_rows lane_columns)(argument_environment arguments)=Returned local)->
 attach_arguments parameters values=Returned arguments->
 eval_pure_prefix(launch_index_width(settings_limits settings))source_context(rectangular_prefix description)(argument_environment arguments)=Returned first->
 first(rectangular_rows description)=Some(ScalarBinding(Bits Index rows))->first(rectangular_columns row)=Some(ScalarBinding(Bits Index columns))->
 0<=columns->0<tiles*lane_columns<scalar_half(launch_index_width(settings_limits settings))Index->
 columns+tiles*lane_columns<=scalar_half(launch_index_width(settings_limits settings))Index->
 0<=rows->0<groups*lane_rows<scalar_half(launch_index_width(settings_limits settings))Index->
 rows+groups*lane_rows<=scalar_half(launch_index_width(settings_limits settings))Index->
 memory_global_domains(collective_memory state)->control_views P(initial_thread_control candidate(argument_environment arguments))->
 collective_settings state=settings->
 collective_threads state=map(fun context=>single_thread context(initial_thread_control candidate(argument_environment arguments)))
  (materialize_participants(lane_group_launch groups tiles lane_rows lane_columns)CompleteLaunchParticipants)->
 eval_region_in_context fuel(launch_index_width(settings_limits settings))(settings_memory settings)source_context ReturnExit[]
  original(argument_environment arguments)(collective_memory state)=Returned([],final)->
 exists schedule events next,run_trace schedule state=Returned(next,events)/\collective_finished next/\collective_memory next=final.
Proof.
 intros base site groups tiles lane_rows lane_columns original candidate checked settings P parameters values arguments first source_context fuel rows columns state final.
 cbn zeta;intros Shape Launch Source Parameters Groups Tiles LaneRows LaneColumns PhysicalGrid PhysicalBlock Total Arguments Prefix RowsValue ColumnsValue
 Columns ColumnStride ColumnLast Rows RowStride RowLast Global Views Settings Threads Reference.
 set(form:=lane_original_form _ _ _ _ _ _ _ _ checked).
 set(description:=serial_output_fold_data _ _ form).
 set(row:=rectangular_row description).
 destruct(checked_serial_output_fold_components _ _ form)as[BoundedPrefix[Ids[Lower[Step[Distinct[Read[Bounded[Frame[RowFrame[ColumnFrame[Body[Zero One]]]]]]]]]]]].
 destruct(checked_rectangular_caller_fresh _ _ _ _ _ _ Parameters Arguments)as[RowFresh[ColumnFresh Generated]].
 destruct(checked_serial_output_fold_prefix_fresh _ _ form _ _ _ _ RowFresh ColumnFresh Prefix)as[RowMissing ColumnMissing].
 assert(ZeroValue:first(rectangular_lower description)=Some(ScalarBinding(Bits Index 0))).
 { pose proof(checked_prefix_constant_runtime _ _ _ _ _ _ _ Zero Prefix)as Constant;rewrite(proj1(zero_unit_index_bits _))in Constant;exact Constant. }
 assert(OneValue:first(rectangular_step description)=Some(ScalarBinding(Bits Index 1))).
 { pose proof(checked_prefix_constant_runtime _ _ _ _ _ _ _ One Prefix)as Constant;rewrite(proj2(zero_unit_index_bits _))in Constant;exact Constant. }
 assert(Pure:forallb pure_prefix_instruction(rectangular_prefix description)=true)by(eapply bounded_scalar_prefix_pure;exact BoundedPrefix).
 rewrite(checked_serial_output_fold_canonical_shape _ _ form)in Reference.
 destruct(successful_pure_prefix_entry(rectangular_prefix description)_ _ _ _ _ _ _ _ _ _ _ Source Pure Reference)as[remaining[local[Local Outer]]].
 change(eval_pure_prefix(launch_index_width(settings_limits settings))source_context(rectangular_prefix description)(argument_environment arguments)=Returned first)in Prefix.
 change(eval_pure_prefix(launch_index_width(settings_limits settings))source_context(rectangular_prefix description)(argument_environment arguments)=Returned local)in Local.
 rewrite Prefix in Local;injection Local as <-.
 pose proof(lane_candidate_shape _ _ _ _ _ _ _ _ checked)as Candidate;unfold lane_decoded_mapping in Candidate;rewrite Candidate in Views,Threads.
 eapply lane_mapping_complete_with_body with(base:=base)(settings:=settings)(P:=P)(prefix:=rectangular_prefix description)
  (initial:=argument_environment arguments)(first:=first)(row_induction:=rectangular_row_induction description)
  (column_induction:=rectangular_column_induction row)(instructions:=rectangular_setup row)(source_lower:=rectangular_lower description)
  (rows_id:=rectangular_rows description)(columns_id:=rectangular_columns row)(source_step:=rectangular_step description)
  (body:=rectangular_body row)(columns:=columns)(rows:=rows)(groups:=groups)(tiles:=tiles)(lane_rows:=lane_rows)(lane_columns:=lane_columns)
  (source_context:=source_context)(fuel:=remaining);try eassumption;
  apply(proj1(Forall_forall _ _)Ids);cbn;intuition.
Qed.

From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.mapping Require Import RectangularBounds.
Theorem checked_lane_caller_mapping_complete : forall base site groups tiles lane_rows lane_columns original candidate
 (checked:checked_lane_decoded_mapping base site groups tiles lane_rows lane_columns original candidate)settings P parameters schema
 (bounds:let description:=serial_output_fold_data _ _(lane_original_form _ _ _ _ _ _ _ _ checked)in
  checked_rectangular_bounds(launch_index_width(settings_limits settings))(settings_memory settings)schema parameters
   (rectangular_prefix description)(rectangular_rows description)(rectangular_columns(rectangular_row description))
   (groups*lane_rows)(tiles*lane_columns))values entries arguments source_context fuel state final,
 let description:=serial_output_fold_data _ _(lane_original_form _ _ _ _ _ _ _ _ checked)in let row:=rectangular_row description in
 settings_shape settings=lane_group_launch groups tiles lane_rows lane_columns->
 check_launch(settings_limits settings)(lane_group_launch groups tiles lane_rows lane_columns)=Returned tt->
 check_execution_context(launch_index_width(settings_limits settings))source_context=Returned tt->
 rectangular_parameter_identities_check base(rectangular_row_induction description)(rectangular_column_induction row)parameters=true->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 groups*tiles<scalar_half(launch_index_width(settings_limits settings))Index->lane_rows*lane_columns<scalar_half(launch_index_width(settings_limits settings))Index->
 (forall context,check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
  exists local,eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)context)
   (rectangular_prefix description++lane_generated_prefix base groups tiles lane_rows lane_columns)(argument_environment arguments)=Returned local)->
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries->
 attach_arguments parameters values=Returned arguments->memory_global_domains(collective_memory state)->
 control_views P(initial_thread_control candidate(argument_environment arguments))->collective_settings state=settings->
 collective_threads state=map(fun context=>single_thread context(initial_thread_control candidate(argument_environment arguments)))
  (materialize_participants(lane_group_launch groups tiles lane_rows lane_columns)CompleteLaunchParticipants)->
 eval_region_in_context fuel(launch_index_width(settings_limits settings))(settings_memory settings)source_context ReturnExit[]
  original(argument_environment arguments)(collective_memory state)=Returned([],final)->
 exists schedule events next,run_trace schedule state=Returned(next,events)/\collective_finished next/\collective_memory next=final.
Proof.
 intros base site groups tiles lane_rows lane_columns original candidate checked settings P parameters schema bounds values entries arguments source_context fuel state final.
 cbn zeta;intros Shape Launch Source Parameters Groups Tiles Rows Columns PhysicalGrid PhysicalBlock Total Caller Arguments Global Views Settings Threads Reference.
 destruct(rectangular_bounds_from_caller _ _ _ _ _ _ _ _ _ bounds source_context values entries arguments Caller Arguments Source)
  as[first[rows[columns[Prefix[RowsValue[ColumnsValue[RowBound[RowStride[RowLast[ColumnBound[ColumnStride ColumnLast]]]]]]]]]]].
 eapply checked_lane_mapping_complete with(checked:=checked)(settings:=settings)(P:=P)(parameters:=parameters)(values:=values)
  (arguments:=arguments)(first:=first)(source_context:=source_context)(fuel:=fuel)(rows:=rows)(columns:=columns)
  (groups:=groups)(tiles:=tiles)(lane_rows:=lane_rows)(lane_columns:=lane_columns);eassumption.
Qed.
