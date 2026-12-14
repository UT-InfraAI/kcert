(** Actual guarded publication selects its retained source point once, or
    performs no Store. Selection follows both real For controllers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.StructuredBindingFrame readonly.ReadonlyPairedCarriedLoops execution.ScopedReadonlyLoopFusion prefix.PurePrefix execution.TerminalValueLoopExecution execution.RuntimeResultReadFrames
 staging.DenseMemberCallback staging.DenseOutputSource staging.RegisterProductRegion staging.GuardedMemberYield
 staging.PurePrefixActualRegion mapping.SerialRectangularForm.
Import ListNotations.
Open Scope Z_scope.

Definition selected_guarded_store_point fuel iw cfg context description environment row column memory:=
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in
 bind_execution(bind_runtime_values environment[rectangular_row_induction grid][ScalarBinding(make_bits iw Index row)])
 (fun local=>bind_execution(eval_pure_prefix iw context(rectangular_setup source_row)local)
 (fun setup=>bind_execution(bind_runtime_values setup[rectangular_column_induction source_row][ScalarBinding(make_bits iw Index column)])
 (fun point=>eval_region_in_context(S fuel)iw cfg context YieldExit[]
  (described_dense_output_store(dense_inner_result(dense_output_inner description))(dense_inner_store(dense_output_inner description)))point memory))).

Theorem completed_guarded_store_selects_actual_point : forall base geometry description member fuel iw cfg context environment memory final
 row rows column columns,
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in let controls:=product_member_controls base geometry member in
 check_execution_context iw context=Returned tt->
 forallb pure_prefix_instruction(rectangular_setup source_row)=true->
 environment(member_row_start controls)=Some(ScalarBinding(Bits Index row))->
 environment(rectangular_rows grid)=Some(ScalarBinding(Bits Index rows))->
 environment(member_row_step controls)=Some(ScalarBinding(Bits Index(product_maximum_rows geometry+1)))->
 environment(member_column_start controls)=Some(ScalarBinding(Bits Index column))->
 environment(rectangular_columns source_row)=Some(ScalarBinding(Bits Index columns))->
 environment(member_column_step controls)=Some(ScalarBinding(Bits Index(product_maximum_columns geometry+1)))->
 0<=row<scalar_half iw Index->0<=rows<=product_maximum_rows geometry->2*product_maximum_rows geometry+1<scalar_half iw Index->
 0<=column<scalar_half iw Index->0<=columns<=product_maximum_columns geometry->2*product_maximum_columns geometry+1<scalar_half iw Index->
 eval_region_in_context(S(S(length(rectangular_setup source_row)+S fuel)))iw cfg context YieldExit[]
  (product_member_store_body base geometry description member)environment memory=Returned([],final)->
 (if(row<?rows)&&(column<?columns)then selected_guarded_store_point fuel iw cfg context description environment row column memory
  else Returned([],memory))=Returned([],final).
Proof.
 intros base geometry description member fuel iw cfg context environment memory final row rows column columns.
 cbn zeta;intros Context Pure Row Rows RowStep Column Columns ColumnStep RowValid RowsBound RowCapacity ColumnValid ColumnsBound ColumnCapacity Execute.
 unfold product_member_store_body in Execute.
 pose proof(actual_member_yield_has_selected_body(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S fuel)
  iw cfg context _ _ _ _ [] [] [] [] _ environment memory final(product_maximum_rows geometry)rows row[][]
  Context Row Rows RowStep eq_refl RowValid RowsBound RowCapacity Execute)as SelectedRow.
 destruct(row<?rows)eqn:RowActive;cbn[andb];[|exact SelectedRow].
 destruct(checked_carried_result _ _ _ _ SelectedRow)as[RowBody RowTypes].
 unfold ordinary_terminal_loop_body in RowBody.
 destruct(bind_runtime_values environment[rectangular_row_induction(dense_output_grid description)][ScalarBinding(make_bits iw Index row)])
  as[row_environment|reason| |reason|reason]eqn:RowBind;cbn[bind_execution]in RowBody;try discriminate.
 assert(ColumnHere:row_environment(member_column_start(product_member_controls base geometry member))=Some(ScalarBinding(Bits Index column))).
 { eapply bind_runtime_values_preserves_existing;[exact RowBind|exact Column]. }
 assert(ColumnsHere:row_environment(rectangular_columns(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index columns))).
 { eapply bind_runtime_values_preserves_existing;[exact RowBind|exact Columns]. }
 assert(StepHere:row_environment(member_column_step(product_member_controls base geometry member))=Some(ScalarBinding(Bits Index(product_maximum_columns geometry+1))))
  by(eapply bind_runtime_values_preserves_existing;[exact RowBind|exact ColumnStep]).
 replace(S(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S fuel))
  with(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S fuel))%nat in RowBody by lia.
 rewrite actual_pure_prefix_region_equation in RowBody;[|exact Context|exact Pure].
 destruct(eval_pure_prefix iw context(rectangular_setup(rectangular_row(dense_output_grid description)))row_environment)
  as[setup|reason| |reason|reason]eqn:Setup;cbn[bind_execution]in RowBody;try discriminate.
 pose proof(pure_prefix_preserves_existing _ _ _ _ _ Setup)as Frame.
 pose proof(actual_member_yield_has_selected_body fuel iw cfg context _ _ _ _ [] [] [] [] _ setup memory final
  (product_maximum_columns geometry)columns column[][]Context(Frame _ _ ColumnHere)(Frame _ _ ColumnsHere)(Frame _ _ StepHere)
  eq_refl ColumnValid ColumnsBound ColumnCapacity RowBody)as SelectedColumn.
 destruct(column<?columns)eqn:ColumnActive;[|exact SelectedColumn].
 unfold selected_guarded_store_point;rewrite RowBind;cbn[bind_execution];rewrite Setup;cbn[bind_execution].
 unfold ordinary_terminal_loop_body in SelectedColumn.
 destruct(bind_runtime_values setup[rectangular_column_induction(rectangular_row(dense_output_grid description))][ScalarBinding(make_bits iw Index column)])
  as[point|reason| |reason|reason]eqn:ColumnBind;cbn[bind_execution]in SelectedColumn|-*;try discriminate.
 exact(proj1(checked_carried_result _ _ _ _ SelectedColumn)).
Qed.
