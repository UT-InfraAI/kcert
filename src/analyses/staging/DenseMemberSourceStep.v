(** * A completed guarded member executes the original source dot callback.
    This couples actual source bindings/setup/execution to actual candidate
    execution. It is independent of the selected floating arithmetic form. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment scheduling.ScopedIdentityAgreement
 staging.DenseOutputSource staging.DenseDotSourceBody staging.DenseMemberCallback staging.DenseMemberSourceBinding
 mapping.SerialRectangularForm readonly.ReadonlySetup execution.StructuredBodyCorrespondence execution.StructuredFuelTransport.
Import ListNotations.
Open Scope Z_scope.
Theorem active_member_callback_matches_actual_source : forall description controls bound fuel source_fuel iw cfg context
 source_root target_root source_row source_setup source_column source_dot memory source_out source_final target_out target_final
 maximum_rows maximum_columns row_start column_start rows columns inner value,
 let grid:=dense_output_grid description in let row:=rectangular_row grid in let reduction:=dense_output_inner description in
 check_execution_context iw context=Returned tt->
 environments_agree_in_scope(source_dot_scope bound(dense_inner_induction reduction)(dense_inner_argument reduction))source_root target_root->
 (bound<=member_row_argument controls)%nat->
 Forall(scoped_structured_instruction(source_dot_scope bound(dense_inner_induction reduction)(dense_inner_argument reduction)))(rectangular_setup row)->
 forallb readonly_setup_instructionb(rectangular_setup row)=true->
 bounded_structured_regionb bound(described_dense_dot_body(dense_inner_argument reduction)(dense_inner_dot reduction))=true->
 target_root(dense_inner_induction reduction)=Some(ScalarBinding(make_bits iw Index inner))->
 target_root(member_row_start controls)=Some(ScalarBinding(Bits Index row_start))->
 target_root(rectangular_rows grid)=Some(ScalarBinding(Bits Index rows))->
 target_root(member_row_step controls)=Some(ScalarBinding(Bits Index(maximum_rows+1)))->
 target_root(member_column_start controls)=Some(ScalarBinding(Bits Index column_start))->
 target_root(rectangular_columns row)=Some(ScalarBinding(Bits Index columns))->
 target_root(member_column_step controls)=Some(ScalarBinding(Bits Index(maximum_columns+1)))->
 target_root(member_initial controls)=Some value->
 0<=row_start<rows->0<=rows<=maximum_rows->2*maximum_rows+1<scalar_half iw Index->
 0<=column_start<columns->0<=columns<=maximum_columns->2*maximum_columns+1<scalar_half iw Index->
 bind_runtime_values source_root[rectangular_row_induction grid][ScalarBinding(make_bits iw Index row_start)]=Returned source_row->
 eval_readonly_setup iw cfg context(rectangular_setup row)source_row memory=Returned(source_setup,memory)->
 bind_runtime_values source_setup[rectangular_column_induction row][ScalarBinding(make_bits iw Index column_start)]=Returned source_column->
 bind_runtime_values source_column[dense_inner_induction reduction;dense_inner_argument reduction]
  [ScalarBinding(make_bits iw Index inner);value]=Returned source_dot->
 eval_region_in_context source_fuel iw cfg context YieldExit[FloatingType Binary32]
  (described_dense_dot_body(dense_inner_argument reduction)(dense_inner_dot reduction))source_dot memory=Returned(source_out,source_final)->
 eval_region_in_context(S(S fuel))iw cfg context YieldExit[FloatingType Binary32]
  (dense_member_callback description controls)target_root memory=Returned(target_out,target_final)->
 source_out=target_out/\source_final=target_final.
Proof.
 intros description controls bound fuel source_fuel iw cfg context source_root target_root source_row source_setup source_column source_dot
 memory source_out source_final target_out target_final maximum_rows maximum_columns row_start column_start rows columns inner value.
 cbn zeta;intros Context Agree Argument Scoped Setup Body Inner RowStart Rows RowStep ColumnStart Columns ColumnStep Initial
 RowActive RowsBound RowCapacity ColumnActive ColumnsBound ColumnCapacity SourceRow SourceSetup SourceColumn SourceDot SourceRun TargetRun.
 destruct(active_dense_member_has_actual_source_dot description controls fuel iw cfg context target_root memory target_out target_final
  maximum_rows maximum_columns row_start column_start rows columns value Context RowStart Rows RowStep ColumnStart Columns ColumnStep Initial
  RowActive RowsBound RowCapacity ColumnActive ColumnsBound ColumnCapacity Setup TargetRun)
  as[target_row[target_setup[target_dot[remaining[TargetRow[TargetSetup[TargetColumn TargetDot]]]]]]].
 eapply actual_source_and_member_dot_same_results;try eassumption.
Qed.
