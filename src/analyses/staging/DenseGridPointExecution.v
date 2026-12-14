(** Assembly: completed real source output loops produce the nested
    coordinate callbacks, with exactly the source row/column control values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix execution.TerminalValueLoopExecution execution.ScopedReadonlyLoopFusion
 execution.IterationControl readonly.ReadonlyRegion mapping.SerialRectangularForm staging.DenseOutputSource staging.FiniteMemberExpansion memory.RankOneAccess.
From Kcert.Analyses.staging Require Import PurePrefixActualRegion DensePointEnvironment DenseRowPointExecution FinitePointEnumeration.
Import ListNotations.
Definition source_grid_output_for description:=
 let grid:=dense_output_grid description in
 ForInstruction(rectangular_lower grid)(rectangular_rows grid)(rectangular_step grid)(rectangular_row_induction grid)[][][][]
  (described_rectangular_row(rectangular_row grid)).
Definition coordinate_row_loop point_fuel iw cfg context description root column_lower columns column_step row(values:list runtime_binding)memory:=
 run_runtime_for(S point_fuel)iw[]
  (fun column values state=>coordinate_source_point point_fuel iw cfg context description root(row,column)state)
  column_lower columns column_step values memory.
Theorem actual_source_grid_has_coordinate_loops : forall point_fuel iw cfg context description root memory local final
 row_lower rows row_step column_lower columns column_step,
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in
 check_execution_context iw context=Returned tt->forallb pure_prefix_instruction(rectangular_setup source_row)=true->
 rectangular_body source_row=described_dense_output_reduction(dense_output_inner description)->
 root(rectangular_lower grid)=Some(ScalarBinding(Bits Index row_lower))->
 root(rectangular_rows grid)=Some(ScalarBinding(Bits Index rows))->
 root(rectangular_step grid)=Some(ScalarBinding(Bits Index row_step))->
 root(rectangular_inner_lower source_row)=Some(ScalarBinding(Bits Index column_lower))->
 root(rectangular_columns source_row)=Some(ScalarBinding(Bits Index columns))->
 root(rectangular_inner_step source_row)=Some(ScalarBinding(Bits Index column_step))->
 eval_instruction_in_context iw cfg context(length(rectangular_setup source_row)+S(S point_fuel))
  (eval_region_in_context(length(rectangular_setup source_row)+S(S point_fuel))iw cfg context)
  (source_grid_output_for description)root memory=Returned(local,final)->
 run_runtime_for(length(rectangular_setup source_row)+S(S point_fuel))iw[]
  (coordinate_row_loop point_fuel iw cfg context description root(signed_bits iw Index column_lower)
   (signed_bits iw Index columns)(signed_bits iw Index column_step))
  (signed_bits iw Index row_lower)(signed_bits iw Index rows)(signed_bits iw Index row_step)[]memory=Returned([],final).
Proof.
 intros point_fuel iw cfg context description root memory local final row_lower rows row_step column_lower columns column_step;cbn zeta.
 intros Context Pure Body RowLower Rows RowStep ColumnLower Columns ColumnStep Source.
 pose proof(actual_void_for_runtime _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RowLower Rows RowStep Source)as Run.
 eapply typed_for_checked_body_transport with(source_fuel:=(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S point_fuel))%nat);
 [lia| |reflexivity|exact Run].
 intros row values state out written Typed Actual;destruct values;[|discriminate].
 pose proof(ordinary_void_callback_returns_empty _ _ _ _ _ _ _ _ _ _ _ _ Actual)as Empty;subst out.
 unfold coordinate_row_loop.
 eapply(actual_source_row_has_coordinate_runtime point_fuel iw cfg context description root row state written column_lower columns column_step);
 eassumption.
Qed.

Theorem actual_grid_is_ordered_active_points : forall point_fuel row_count column_count iw cfg context description root memory local final
 row_lower rows row_step column_lower columns column_step,
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in
 check_execution_context iw context=Returned tt->forallb pure_prefix_instruction(rectangular_setup source_row)=true->
 rectangular_body source_row=described_dense_output_reduction(dense_output_inner description)->
 root(rectangular_lower grid)=Some(ScalarBinding(Bits Index row_lower))->
 root(rectangular_rows grid)=Some(ScalarBinding(Bits Index rows))->
 root(rectangular_step grid)=Some(ScalarBinding(Bits Index row_step))->
 root(rectangular_inner_lower source_row)=Some(ScalarBinding(Bits Index column_lower))->
 root(rectangular_columns source_row)=Some(ScalarBinding(Bits Index columns))->
 root(rectangular_inner_step source_row)=Some(ScalarBinding(Bits Index column_step))->
 0<=row_lower<scalar_half iw Index->0<=rows<scalar_half iw Index->0<row_step<scalar_half iw Index->
 0<=column_lower<scalar_half iw Index->0<=columns<scalar_half iw Index->0<column_step<scalar_half iw Index->
 (row_count<=length(rectangular_setup source_row)+S(S point_fuel))%nat->(column_count<=S point_fuel)%nat->
 rows<=row_lower+Z.of_nat row_count*row_step->columns<=column_lower+Z.of_nat column_count*column_step->
 (forall current,0<=current<rows->signed_index_rangeb iw(current+row_step)=true)->
 (forall current,0<=current<columns->signed_index_rangeb iw(current+column_step)=true)->
 eval_instruction_in_context iw cfg context(length(rectangular_setup source_row)+S(S point_fuel))
  (eval_region_in_context(length(rectangular_setup source_row)+S(S point_fuel))iw cfg context)
  (source_grid_output_for description)root memory=Returned(local,final)->
 source_point_sequence(runtime_arguments_check iw[])
  (fun row column values state=>coordinate_source_point point_fuel iw cfg context description root(row,column)state)
  (active_rectangle_members row_count column_count row_lower rows row_step column_lower columns column_step)[]memory=Returned([],final).
Proof.
 intros point_fuel row_count column_count iw cfg context description root memory local final row_lower rows row_step column_lower columns column_step;cbn zeta.
 intros Context Pure Body RowLower Rows RowStep ColumnLower Columns ColumnStep
 RowStartRange RowsRange RowStepRange ColumnStartRange ColumnsRange ColumnStepRange RowFuel ColumnFuel RowCover ColumnCover RowUpdate ColumnUpdate Source.
 pose proof(actual_source_grid_has_coordinate_loops _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  Context Pure Body RowLower Rows RowStep ColumnLower Columns ColumnStep Source)as Run.
 rewrite(signed_nonnegative_index iw row_lower RowStartRange),(signed_nonnegative_index iw rows RowsRange),
  (signed_nonnegative_index iw row_step ltac:(lia)),(signed_nonnegative_index iw column_lower ColumnStartRange),
  (signed_nonnegative_index iw columns ColumnsRange),(signed_nonnegative_index iw column_step ltac:(lia))in Run.
 unfold coordinate_row_loop,run_runtime_for in Run.
 pose proof(fixed_rectangle_is_actual_nested_loops row_count column_count
  (length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S point_fuel))%nat(S point_fuel)iw(runtime_arguments_check iw[])
  (fun row column values state=>coordinate_source_point point_fuel iw cfg context description root(row,column)state)
  row_lower rows row_step column_lower columns column_step[]memory RowFuel ColumnFuel
  ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)RowCover ColumnCover RowUpdate ColumnUpdate)as Rectangle.
 rewrite <-Rectangle in Run.
 rewrite finite_rectangle_is_ordered_source_points in Run by reflexivity;exact Run.
Qed.
Theorem completed_prefixed_source_has_actual_grid_for : forall point_fuel iw cfg context description initial root memory final,
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in
 check_execution_context iw context=Returned tt->forallb pure_prefix_instruction(rectangular_prefix grid)=true->
 eval_pure_prefix iw context(rectangular_prefix grid)initial=Returned root->
 eval_region_in_context(length(rectangular_prefix grid)+S(length(rectangular_setup source_row)+S(S point_fuel)))iw cfg context ReturnExit[]
  (described_rectangular_region grid)initial memory=Returned([],final)->
 exists local,eval_instruction_in_context iw cfg context(length(rectangular_setup source_row)+S(S point_fuel))
  (eval_region_in_context(length(rectangular_setup source_row)+S(S point_fuel))iw cfg context)
  (source_grid_output_for description)root memory=Returned(local,final).
Proof.
 intros point_fuel iw cfg context description initial root memory final;cbn zeta.
 intros Context Pure Prefix Source.
 unfold described_rectangular_region,iteration_prefix_region in Source.
 rewrite(actual_pure_prefix_region_equation _ _ _ _ _ _ _ _ _ _ Context Pure),Prefix in Source;cbn[bind_execution]in Source.
 change(bind_execution(check_execution_context iw context)(fun _=>
  bind_execution(eval_instruction_in_context iw cfg context(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S point_fuel))
   (eval_region_in_context(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S point_fuel))iw cfg context)
   (source_grid_output_for description)root memory)
   (fun '(local,written)=>eval_region_in_context(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S point_fuel))
    iw cfg context ReturnExit[](RegionEnd ReturnExit[])local written))=Returned([],final))in Source.
 rewrite Context in Source;cbn[bind_execution]in Source.
 destruct(eval_instruction_in_context iw cfg context(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S point_fuel))
   (eval_region_in_context(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S point_fuel))iw cfg context)
   (source_grid_output_for description)root memory)as[[local written]|reason| |reason|reason]eqn:For;
 cbn[bind_execution]in Source;try discriminate.
 pose proof(readonly_region_memory _ _ _ _ _ _ (RegionEnd ReturnExit[])local written[]final eq_refl Source)as Memory;subst written.
 exists local;reflexivity.
Qed.
