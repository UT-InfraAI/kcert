(** Assembly: actual ordered source-point/member K coupling. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment scheduling.ScopedIdentityAgreement
 execution.CompletedCarriedLoops execution.TerminalValueLoopExecution execution.RuntimeResultReadFrames
 execution.StructuredBindingFrame execution.IterationFootprints execution.StructuredBodyCorrespondence
 staging.DenseOutputSource staging.DenseDotSourceBody staging.DenseMemberCallback staging.DenseMemberSourceBinding
 staging.DenseMemberSourceStep staging.SourceMemberEnvironment mapping.SerialRectangularForm readonly.ReadonlySetup.
Import ListNotations.
Open Scope Z_scope.
Lemma binding_values_same_length : forall ids values environment local,
 bind_runtime_values environment ids values=Returned local->length ids=length values.
Proof.
 induction ids as[|id rest IH];intros[|value values]environment local Bind;cbn[bind_runtime_values]in Bind;try discriminate;[reflexivity|].
 destruct(bind_fresh environment id value)as[middle|reason| |reason|reason]eqn:Head;cbn[bind_execution]in Bind;try discriminate.
 simpl;f_equal;eapply IH;exact Bind.
Qed.
Theorem active_source_member_dot_loop : forall description controls bound source_fuel target_fuel iw cfg context
 source_root target_root source_row source_setup source_column memory left first_final right second_final
 maximum_rows maximum_columns row_start column_start rows columns lower upper stride initial,
 let grid:=dense_output_grid description in let row:=rectangular_row grid in let reduction:=dense_output_inner description in
 check_execution_context iw context=Returned tt->
 environments_agree_in_scope(source_dot_scope bound(dense_inner_induction reduction)(dense_inner_argument reduction))source_root target_root->
 (bound<=member_row_argument controls)%nat->(bound<=member_initial controls)%nat->
 Forall(scoped_structured_instruction(source_dot_scope bound(dense_inner_induction reduction)(dense_inner_argument reduction)))(rectangular_setup row)->
 forallb readonly_setup_instructionb(rectangular_setup row)=true->
 bounded_structured_regionb bound(described_dense_dot_body(dense_inner_argument reduction)(dense_inner_dot reduction))=true->
 target_root(member_row_start controls)=Some(ScalarBinding(Bits Index row_start))->
 target_root(rectangular_rows grid)=Some(ScalarBinding(Bits Index rows))->
 target_root(member_row_step controls)=Some(ScalarBinding(Bits Index(maximum_rows+1)))->
 target_root(member_column_start controls)=Some(ScalarBinding(Bits Index column_start))->
 target_root(rectangular_columns row)=Some(ScalarBinding(Bits Index columns))->
 target_root(member_column_step controls)=Some(ScalarBinding(Bits Index(maximum_columns+1)))->
 0<=row_start<rows->0<=rows<=maximum_rows->2*maximum_rows+1<scalar_half iw Index->
 0<=column_start<columns->0<=columns<=maximum_columns->2*maximum_columns+1<scalar_half iw Index->
 bind_runtime_values source_root[rectangular_row_induction grid][ScalarBinding(make_bits iw Index row_start)]=Returned source_row->
 (forall current,eval_readonly_setup iw cfg context(rectangular_setup row)source_row current=Returned(source_setup,current))->
 bind_runtime_values source_setup[rectangular_column_induction row][ScalarBinding(make_bits iw Index column_start)]=Returned source_column->
 run_runtime_for source_fuel iw[FloatingType Binary32]
  (ordinary_terminal_loop_body source_fuel iw cfg context source_column(dense_inner_induction reduction)[dense_inner_argument reduction]
   [FloatingType Binary32](described_dense_dot_body(dense_inner_argument reduction)(dense_inner_dot reduction)))
  lower upper stride initial memory=Returned(left,first_final)->
 run_runtime_for(S(S target_fuel))iw[FloatingType Binary32]
  (ordinary_terminal_loop_body(S(S target_fuel))iw cfg context target_root(dense_inner_induction reduction)[member_initial controls]
   [FloatingType Binary32](dense_member_callback description controls))
  lower upper stride initial memory=Returned(right,second_final)->
 left=right/\first_final=second_final.
Proof.
 intros description controls bound source_fuel target_fuel iw cfg context source_root target_root source_row source_setup source_column
 memory left first_final right second_final maximum_rows maximum_columns row_start column_start rows columns lower upper stride initial.
 cbn zeta;intros Context Agree Argument InitialFresh Scoped Setup Body RowStart Rows RowStep ColumnStart Columns ColumnStep
 RowActive RowsBound RowCapacity ColumnActive ColumnsBound ColumnCapacity SourceRow SourceSetup SourceColumn SourceRun TargetRun.
 eapply completed_carried_loops_same_result;[|exact SourceRun|exact TargetRun].
 intros index values current source_out source_final target_out target_final Source Target.
 unfold ordinary_terminal_loop_body in Source,Target.
 destruct(bind_runtime_values source_column[dense_inner_induction(dense_output_inner description);dense_inner_argument(dense_output_inner description)]
  (ScalarBinding(make_bits iw Index index)::values))as[source_dot|reason| |reason|reason]eqn:SourceDot;
 cbn[bind_execution]in Source;try discriminate.
 pose proof(binding_values_same_length _ _ _ _ SourceDot)as Length.
 destruct values as[|value[|extra rest]];cbn[length]in Length;try lia.
 destruct(bind_runtime_values target_root[dense_inner_induction(dense_output_inner description);member_initial controls]
  [ScalarBinding(make_bits iw Index index);value])as[target_dot|reason| |reason|reason]eqn:TargetDot;
 cbn[bind_execution]in Target;try discriminate.
 assert(Frame:existing_bindings_preserved target_root target_dot)by(eapply bind_runtime_values_preserves_existing;exact TargetDot).
 assert(Inner:target_dot(dense_inner_induction(dense_output_inner description))=Some(ScalarBinding(make_bits iw Index index)))
  by(eapply bind_runtime_head_lookup;exact TargetDot).
 assert(Seed:target_dot(member_initial controls)=Some value)by(eapply bind_two_values_second;exact TargetDot).
 assert(Scope:environments_agree_in_scope(source_dot_scope bound(dense_inner_induction(dense_output_inner description))
  (dense_inner_argument(dense_output_inner description)))source_root target_dot).
 { eapply environments_agree_in_scope_trans;[exact Agree|].
   eapply scope_frame_runtime_bindings;[|exact TargetDot].
   intros id[Below Missing]Member;cbn in Member;destruct Member as[Same|[Same|Impossible]];[subst;apply Missing;cbn;auto|subst;lia|contradiction]. }
 eapply active_member_callback_matches_actual_source with
  (maximum_rows:=maximum_rows)(maximum_columns:=maximum_columns)(row_start:=row_start)(column_start:=column_start)
  (rows:=rows)(columns:=columns)(source_root:=source_root)(target_root:=target_dot)
  (source_row:=source_row)(source_setup:=source_setup)(source_column:=source_column)(source_dot:=source_dot)(inner:=index)(value:=value);
  try eassumption;try(apply Frame;assumption).
 apply SourceSetup.
Qed.
