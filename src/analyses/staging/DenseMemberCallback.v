(** * Guarded private member callbacks retain the actual source dot body.
    The two ordinary For regions also isolate the source-local SSA names.
    Inactive guards do not execute the guarded source dot body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import staging.DenseOutputSource staging.DenseDotSourceBody mapping.SerialRectangularForm
 staging.GuardedMemberYield execution.TerminalValueLoopExecution execution.BoundedStraightRegion
 readonly.ReadonlyPairedCarriedLoops execution.StructuredBindingFrame execution.IterationFootprints readonly.ReadonlySetup.
Import ListNotations.
Open Scope Z_scope.
Record dense_member_controls := {
 member_row_start:nat;member_column_start:nat;
 member_row_step:nat;member_column_step:nat;
 member_row_argument:nat;member_initial:nat;member_result:nat
}.
Definition dense_member_column_region description controls:=
 let row:=rectangular_row(dense_output_grid description)in let inner:=dense_output_inner description in
 RegionDo(ForInstruction(member_column_start controls)(rectangular_columns row)(member_column_step controls)
  (rectangular_column_induction row)[dense_inner_argument inner][member_row_argument controls]
  [dense_inner_result inner][FloatingType Binary32]
  (described_dense_dot_body(dense_inner_argument inner)(dense_inner_dot inner)))
  (RegionEnd YieldExit[dense_inner_result inner]).
Definition dense_member_row_region description controls:=
 fold_right RegionDo(dense_member_column_region description controls)
  (rectangular_setup(rectangular_row(dense_output_grid description))).
Definition dense_member_callback description controls:=
 let grid:=dense_output_grid description in
 RegionDo(ForInstruction(member_row_start controls)(rectangular_rows grid)(member_row_step controls)
  (rectangular_row_induction grid)[member_row_argument controls][member_initial controls]
  [member_result controls][FloatingType Binary32](dense_member_row_region description controls))
  (RegionEnd YieldExit[member_result controls]).

Lemma bind_two_values_second : forall env first second a b local,
 bind_runtime_values env[first;second][a;b]=Returned local->local second=Some b.
Proof.
 intros env first second a b local Bind.
 pose proof(successful_runtime_results_readback _ _ _ _ Bind)as Lookup.
 cbn[lookup_bindings]in Lookup;destruct(local first);cbn[bind_execution]in Lookup;try discriminate.
 destruct(local second);cbn[bind_execution]in Lookup;try discriminate.
 injection Lookup as _ <-;reflexivity.
Qed.

Theorem inactive_row_member_has_no_body_effect : forall description controls fuel iw cfg context parent memory out final
 maximum_rows row_start rows seed,
 check_execution_context iw context=Returned tt->
 parent(member_row_start controls)=Some(ScalarBinding(Bits Index row_start))->
 parent(rectangular_rows(dense_output_grid description))=Some(ScalarBinding(Bits Index rows))->
 parent(member_row_step controls)=Some(ScalarBinding(Bits Index(maximum_rows+1)))->
 parent(member_initial controls)=Some seed->
 0<=row_start<scalar_half iw Index->rows<=row_start->0<=rows<=maximum_rows->
 2*maximum_rows+1<scalar_half iw Index->
 eval_region_in_context(S(S fuel))iw cfg context YieldExit[FloatingType Binary32]
  (dense_member_callback description controls)parent memory=Returned(out,final)->
 out=[seed]/\final=memory.
Proof.
 intros description controls fuel iw cfg context parent memory out final maximum_rows row_start rows seed
 Context Start Upper Step Seed Range Inactive Bound Capacity Execute.
 assert(Initial:lookup_bindings parent[member_initial controls]=Returned[seed])by(cbn[lookup_bindings];rewrite Seed;reflexivity).
 pose proof(actual_member_yield_has_selected_body fuel iw cfg context(member_row_start controls)
  (rectangular_rows(dense_output_grid description))(member_row_step controls)(rectangular_row_induction(dense_output_grid description))
  [member_row_argument controls][member_initial controls][member_result controls][FloatingType Binary32]
  (dense_member_row_region description controls)parent memory final maximum_rows rows row_start[seed]out
  Context Start Upper Step Initial Range Bound Capacity Execute)as Selected.
 rewrite(proj2(Z.ltb_ge row_start rows)Inactive)in Selected.
 injection Selected as <- <-;split;reflexivity.
Qed.

Theorem active_dense_member_has_actual_source_dot : forall description controls fuel iw cfg context parent memory out final
 maximum_rows maximum_columns row_start column_start rows columns seed,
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
 eval_region_in_context(S(S fuel))iw cfg context YieldExit[FloatingType Binary32]
  (dense_member_callback description controls)parent memory=Returned(out,final)->
 exists row_environment setup_environment dot_environment remaining,
 bind_runtime_values parent[rectangular_row_induction(dense_output_grid description);member_row_argument controls]
  [ScalarBinding(make_bits iw Index row_start);seed]=Returned row_environment/\
 eval_readonly_setup iw cfg context(rectangular_setup(rectangular_row(dense_output_grid description)))
  row_environment memory=Returned(setup_environment,memory)/\
 bind_runtime_values setup_environment
  [rectangular_column_induction(rectangular_row(dense_output_grid description));dense_inner_argument(dense_output_inner description)]
  [ScalarBinding(make_bits iw Index column_start);seed]=Returned dot_environment/\
 eval_region_in_context remaining iw cfg context YieldExit[FloatingType Binary32]
  (described_dense_dot_body(dense_inner_argument(dense_output_inner description))(dense_inner_dot(dense_output_inner description)))
  dot_environment memory=Returned(out,final).
Proof.
 intros description controls fuel iw cfg context parent memory out final maximum_rows maximum_columns row_start column_start rows columns seed
 Context RowStart Rows RowStep ColumnStart Columns ColumnStep Seed RowActive RowsBound RowCapacity ColumnActive ColumnsBound ColumnCapacity Setup Execute.
 assert(Initial:lookup_bindings parent[member_initial controls]=Returned[seed])by(cbn[lookup_bindings];rewrite Seed;reflexivity).
 pose proof(actual_member_yield_has_selected_body fuel iw cfg context(member_row_start controls)
  (rectangular_rows(dense_output_grid description))(member_row_step controls)(rectangular_row_induction(dense_output_grid description))
  [member_row_argument controls][member_initial controls][member_result controls][FloatingType Binary32]
  (dense_member_row_region description controls)parent memory final maximum_rows rows row_start[seed]out
  Context RowStart Rows RowStep Initial ltac:(lia)RowsBound RowCapacity Execute)as SelectedRow.
 rewrite(proj2(Z.ltb_lt row_start rows)ltac:(lia))in SelectedRow.
 destruct(checked_carried_result _ _ _ _ SelectedRow)as[RowBody RowTypes].
 unfold ordinary_terminal_loop_body in RowBody.
 destruct(bind_runtime_values parent[rectangular_row_induction(dense_output_grid description);member_row_argument controls]
  [ScalarBinding(make_bits iw Index row_start);seed])as[row_environment|reason| |reason|reason]eqn:RowBind;
 cbn[bind_execution]in RowBody;try discriminate.
 unfold dense_member_row_region in RowBody.
 destruct(readonly_setup_source_prefix _ _ _ _ _ _ _ _ _ _ _ _ Context Setup RowBody)
  as[setup_environment[remaining[SetupRun ColumnRun]]].
 assert(Preserve:existing_bindings_preserved parent setup_environment).
 { intros id value Known;eapply readonly_setup_preserves_existing;[exact Setup|exact SetupRun|].
   eapply bind_runtime_values_preserves_existing;[exact RowBind|exact Known]. }
 assert(ColumnInitial:lookup_bindings setup_environment[member_row_argument controls]=Returned[seed]).
 { cbn[lookup_bindings];rewrite(readonly_setup_preserves_existing _ _ _ _ _ _ _ _ Setup SetupRun
   _ _ (bind_two_values_second _ _ _ _ _ _ RowBind));reflexivity. }
 pose proof(successful_region_sequence_budget _ _ _ _ _ _ _ _ _ _ _ Context ColumnRun)as Budget.
 cbn[dense_member_column_region straight_value_region_budget]in Budget.
 destruct remaining as[|[|remaining]];try lia.
 pose proof(actual_member_yield_has_selected_body remaining iw cfg context(member_column_start controls)
  (rectangular_columns(rectangular_row(dense_output_grid description)))(member_column_step controls)
  (rectangular_column_induction(rectangular_row(dense_output_grid description)))
  [dense_inner_argument(dense_output_inner description)][member_row_argument controls][dense_inner_result(dense_output_inner description)]
  [FloatingType Binary32](described_dense_dot_body(dense_inner_argument(dense_output_inner description))(dense_inner_dot(dense_output_inner description)))
  setup_environment memory final maximum_columns columns column_start[seed]out Context
  (Preserve _ _ ColumnStart)(Preserve _ _ Columns)(Preserve _ _ ColumnStep)ColumnInitial ltac:(lia)ColumnsBound ColumnCapacity ColumnRun)as SelectedColumn.
 rewrite(proj2(Z.ltb_lt column_start columns)ltac:(lia))in SelectedColumn.
 destruct(checked_carried_result _ _ _ _ SelectedColumn)as[DotBody DotTypes].
 unfold ordinary_terminal_loop_body in DotBody.
 destruct(bind_runtime_values setup_environment
  [rectangular_column_induction(rectangular_row(dense_output_grid description));dense_inner_argument(dense_output_inner description)]
  [ScalarBinding(make_bits iw Index column_start);seed])as[dot_environment|reason| |reason|reason]eqn:ColumnBind;
 cbn[bind_execution]in DotBody;try discriminate.
 exists row_environment,setup_environment,dot_environment,(S remaining);repeat split;assumption.
Qed.

Theorem inactive_column_member_retains_exact_carry : forall description controls fuel iw cfg context parent memory out final
 maximum_rows maximum_columns row_start column_start rows columns seed,
 check_execution_context iw context=Returned tt->
 parent(member_row_start controls)=Some(ScalarBinding(Bits Index row_start))->
 parent(rectangular_rows(dense_output_grid description))=Some(ScalarBinding(Bits Index rows))->
 parent(member_row_step controls)=Some(ScalarBinding(Bits Index(maximum_rows+1)))->
 parent(member_column_start controls)=Some(ScalarBinding(Bits Index column_start))->
 parent(rectangular_columns(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index columns))->
 parent(member_column_step controls)=Some(ScalarBinding(Bits Index(maximum_columns+1)))->
 parent(member_initial controls)=Some seed->
 0<=row_start<rows->0<=rows<=maximum_rows->2*maximum_rows+1<scalar_half iw Index->
 0<=column_start<scalar_half iw Index->columns<=column_start->0<=columns<=maximum_columns->
 2*maximum_columns+1<scalar_half iw Index->
 forallb readonly_setup_instructionb(rectangular_setup(rectangular_row(dense_output_grid description)))=true->
 eval_region_in_context(S(S fuel))iw cfg context YieldExit[FloatingType Binary32]
  (dense_member_callback description controls)parent memory=Returned(out,final)->
 out=[seed]/\final=memory.
Proof.
 intros description controls fuel iw cfg context parent memory out final maximum_rows maximum_columns row_start column_start rows columns seed
 Context RowStart Rows RowStep ColumnStart Columns ColumnStep Seed RowActive RowsBound RowCapacity ColumnRange ColumnInactive ColumnsBound ColumnCapacity Setup Execute.
 assert(Initial:lookup_bindings parent[member_initial controls]=Returned[seed])by(cbn[lookup_bindings];rewrite Seed;reflexivity).
 pose proof(actual_member_yield_has_selected_body fuel iw cfg context(member_row_start controls)
  (rectangular_rows(dense_output_grid description))(member_row_step controls)(rectangular_row_induction(dense_output_grid description))
  [member_row_argument controls][member_initial controls][member_result controls][FloatingType Binary32]
  (dense_member_row_region description controls)parent memory final maximum_rows rows row_start[seed]out
  Context RowStart Rows RowStep Initial ltac:(lia)RowsBound RowCapacity Execute)as SelectedRow.
 rewrite(proj2(Z.ltb_lt row_start rows)ltac:(lia))in SelectedRow.
 destruct(checked_carried_result _ _ _ _ SelectedRow)as[RowBody RowTypes].
 unfold ordinary_terminal_loop_body in RowBody.
 destruct(bind_runtime_values parent[rectangular_row_induction(dense_output_grid description);member_row_argument controls]
  [ScalarBinding(make_bits iw Index row_start);seed])as[row_environment|reason| |reason|reason]eqn:RowBind;
 cbn[bind_execution]in RowBody;try discriminate.
 unfold dense_member_row_region in RowBody.
 destruct(readonly_setup_source_prefix _ _ _ _ _ _ _ _ _ _ _ _ Context Setup RowBody)
  as[setup_environment[remaining[SetupRun ColumnRun]]].
 assert(Preserve:existing_bindings_preserved parent setup_environment).
 { intros id value Known;eapply readonly_setup_preserves_existing;[exact Setup|exact SetupRun|].
   eapply bind_runtime_values_preserves_existing;[exact RowBind|exact Known]. }
 assert(ColumnInitial:lookup_bindings setup_environment[member_row_argument controls]=Returned[seed]).
 { cbn[lookup_bindings];rewrite(readonly_setup_preserves_existing _ _ _ _ _ _ _ _ Setup SetupRun
   _ _ (bind_two_values_second _ _ _ _ _ _ RowBind));reflexivity. }
 pose proof(successful_region_sequence_budget _ _ _ _ _ _ _ _ _ _ _ Context ColumnRun)as Budget.
 cbn[dense_member_column_region straight_value_region_budget]in Budget.
 destruct remaining as[|[|remaining]];try lia.
 pose proof(actual_member_yield_has_selected_body remaining iw cfg context(member_column_start controls)
  (rectangular_columns(rectangular_row(dense_output_grid description)))(member_column_step controls)
  (rectangular_column_induction(rectangular_row(dense_output_grid description)))
  [dense_inner_argument(dense_output_inner description)][member_row_argument controls][dense_inner_result(dense_output_inner description)]
  [FloatingType Binary32](described_dense_dot_body(dense_inner_argument(dense_output_inner description))(dense_inner_dot(dense_output_inner description)))
  setup_environment memory final maximum_columns columns column_start[seed]out Context
  (Preserve _ _ ColumnStart)(Preserve _ _ Columns)(Preserve _ _ ColumnStep)ColumnInitial ColumnRange ColumnsBound ColumnCapacity ColumnRun)as SelectedColumn.
 rewrite(proj2(Z.ltb_ge column_start columns)ColumnInactive)in SelectedColumn.
 injection SelectedColumn as <- <-;split;reflexivity.
Qed.
