(** * Productive ordinary SSA construction of an active guarded callback.
    A successful source dot execution, transported to the bound member dot
    environment, constructs both actual guards and their typed SSA results. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.TerminalValueLoopExecution execution.ScopedPairedRegion execution.StructuredFuelMonotonicity
 execution.StructuredBindingFrame execution.IterationFootprints readonly.ReadonlySetup staging.SourceMemberEnvironment
 staging.GuardedMemberYield staging.DenseMemberCallback staging.DenseOutputSource staging.DenseDotSourceBody mapping.SerialRectangularForm.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_dot_constructs_active_member : forall description controls dot_fuel iw cfg context parent row_environment setup_environment dot_environment
 memory out final maximum_rows maximum_columns row_start column_start rows columns seed,
 check_execution_context iw context=Returned tt->
 parent(member_row_start controls)=Some(ScalarBinding(Bits Index row_start))->
 parent(rectangular_rows(dense_output_grid description))=Some(ScalarBinding(Bits Index rows))->
 parent(member_row_step controls)=Some(ScalarBinding(Bits Index(maximum_rows+1)))->
 parent(member_column_start controls)=Some(ScalarBinding(Bits Index column_start))->
 parent(rectangular_columns(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index columns))->
 parent(member_column_step controls)=Some(ScalarBinding(Bits Index(maximum_columns+1)))->
 parent(member_initial controls)=Some seed->
 0<=row_start<rows->0<=rows<=maximum_rows->2*maximum_rows+1<scalar_half iw Index->
 0<=column_start<columns->0<=columns<=maximum_columns->2*maximum_columns+1<scalar_half iw Index->
 forallb readonly_setup_instructionb(rectangular_setup(rectangular_row(dense_output_grid description)))=true->
 runtime_arguments_check iw[FloatingType Binary32][seed]=true->
 setup_environment(dense_inner_result(dense_output_inner description))=None->parent(member_result controls)=None->
 bind_runtime_values parent[rectangular_row_induction(dense_output_grid description);member_row_argument controls]
  [ScalarBinding(make_bits iw Index row_start);seed]=Returned row_environment->
 eval_readonly_setup iw cfg context(rectangular_setup(rectangular_row(dense_output_grid description)))
  row_environment memory=Returned(setup_environment,memory)->
 bind_runtime_values setup_environment
  [rectangular_column_induction(rectangular_row(dense_output_grid description));dense_inner_argument(dense_output_inner description)]
  [ScalarBinding(make_bits iw Index column_start);seed]=Returned dot_environment->
 eval_region_in_context dot_fuel iw cfg context YieldExit[FloatingType Binary32]
  (described_dense_dot_body(dense_inner_argument(dense_output_inner description))(dense_inner_dot(dense_output_inner description)))
  dot_environment memory=Returned(out,final)->
 eval_region_in_context(S(S(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S dot_fuel))))
  iw cfg context YieldExit[FloatingType Binary32](dense_member_callback description controls)parent memory=Returned(out,final).
Proof.
 intros description controls dot_fuel iw cfg context parent row_environment setup_environment dot_environment memory out final
 maximum_rows maximum_columns row_start column_start rows columns seed Context RowStart Rows RowStep ColumnStart Columns ColumnStep Initial
 RowActive RowsBound RowCapacity ColumnActive ColumnsBound ColumnCapacity Setup SeedType ColumnResultFresh RowResultFresh RowBind SetupRun DotBind DotRun.
 assert(OutType:runtime_arguments_check iw[FloatingType Binary32]out=true)by(eapply eval_region_in_context_result_typed;exact DotRun).
 assert(OutLength:length out=1%nat)by(pose proof(runtime_arguments_length _ _ _ OutType);cbn[length]in H;lia).
 assert(Preserve:existing_bindings_preserved parent setup_environment).
 { intros id value Known;eapply readonly_setup_preserves_existing;[exact Setup|exact SetupRun|].
   eapply bind_runtime_values_preserves_existing;[exact RowBind|exact Known]. }
 assert(ColumnInitial:lookup_bindings setup_environment[member_row_argument controls]=Returned[seed]).
 { cbn[lookup_bindings];rewrite(readonly_setup_preserves_existing _ _ _ _ _ _ _ _ Setup SetupRun
   _ _ (bind_two_values_second _ _ _ _ _ _ RowBind));reflexivity. }
 destruct(runtime_fresh_results_complete[dense_inner_result(dense_output_inner description)]setup_environment out
  ltac:(repeat constructor;cbn;tauto)ltac:(intros id[<-|Impossible];[exact ColumnResultFresh|contradiction])ltac:(cbn[length];lia))
  as[column_after ColumnAfter].
 assert(ColumnRun:eval_region_in_context(S(S dot_fuel))iw cfg context YieldExit[FloatingType Binary32]
  (dense_member_column_region description controls)setup_environment memory=Returned(out,final)).
 { eapply selected_member_constructs_actual_yield with(maximum:=maximum_columns)(active:=columns)(start:=column_start)
    (values:=[seed])(local:=column_after);try eassumption;try reflexivity;try lia.
   - apply Preserve;exact ColumnStart.
   - apply Preserve;exact Columns.
   - apply Preserve;exact ColumnStep.
   - rewrite(proj2(Z.ltb_lt column_start columns)ltac:(lia)).
     unfold ordinary_terminal_loop_body;rewrite DotBind;cbn[bind_execution].
     assert(Body:eval_region_in_context(S dot_fuel)iw cfg context YieldExit[FloatingType Binary32]
      (described_dense_dot_body(dense_inner_argument(dense_output_inner description))(dense_inner_dot(dense_output_inner description)))
      dot_environment memory=Returned(out,final))by(eapply region_complete_more_fuel with(first_fuel:=dot_fuel);[lia|exact DotRun]).
     rewrite Body;cbn[check_typed_region_result bind_execution];rewrite OutType;reflexivity. }
 assert(RowBody:eval_region_in_context(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S dot_fuel))
  iw cfg context YieldExit[FloatingType Binary32](dense_member_row_region description controls)row_environment memory=Returned(out,final)).
 { eapply readonly_setup_constructs_actual_region;[exact Context|exact Setup|exact SetupRun|exact ColumnRun]. }
 destruct(runtime_fresh_results_complete[member_result controls]parent out
  ltac:(repeat constructor;cbn;tauto)ltac:(intros id[<-|Impossible];[exact RowResultFresh|contradiction])ltac:(cbn[length];lia))
  as[row_after RowAfter].
 eapply selected_member_constructs_actual_yield with(maximum:=maximum_rows)(active:=rows)(start:=row_start)(values:=[seed])(local:=row_after);
  try eassumption;try reflexivity;try lia.
 - cbn[lookup_bindings];rewrite Initial;reflexivity.
 - rewrite(proj2(Z.ltb_lt row_start rows)ltac:(lia));unfold ordinary_terminal_loop_body;rewrite RowBind;cbn[bind_execution].
   set(row_budget:=(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S dot_fuel))%nat).
   assert(Body:eval_region_in_context(S row_budget)iw cfg context YieldExit[FloatingType Binary32]
    (dense_member_row_region description controls)row_environment memory=Returned(out,final)).
   { eapply region_complete_more_fuel with(first_fuel:=row_budget);[lia|exact RowBody]. }
   rewrite Body;cbn[check_typed_region_result bind_execution];rewrite OutType;reflexivity.
Qed.
