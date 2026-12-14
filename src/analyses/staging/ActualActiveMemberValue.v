(** Completed active source point reads equal their actual private carry,
    with unchanged arithmetic order and independently bounded loop budgets. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment scheduling.ScopedIdentityAgreement execution.StructuredBodyCorrespondence execution.BoundedStructured execution.TerminalValueLoopExecution
 prefix.PurePrefix readonly.ReadonlySetup readonly.ReadonlyRegion readonly.ReadonlyPairedCarriedLoops
 staging.DenseOutputSource staging.DenseDotSourceBody staging.DenseMemberCallback staging.DenseMemberSourceBinding
 staging.DenseSourceMemberLoop staging.DensePointEvaluation staging.DensePointEnvironment staging.DenseMemberRuntime staging.RegisterProductRegion
 staging.ReadonlyRegisterProduct staging.ScopedRegisterProduct mapping.SerialRectangularForm.
From Kcert.Analyses.staging Require Import ActualPointReadRuntime.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_active_point_value_is_private_carry : forall base geometry description member bound source_fuel target_fuel iw cfg context
 source_root target_root source_row source_setup source_column memory source_value private_value
 row_start column_start rows columns lower upper stride seed,
 let grid:=dense_output_grid description in let row:=rectangular_row grid in let reduction:=dense_output_inner description in
 let controls:=product_member_controls base geometry member in
 check_execution_context iw context=Returned tt->(2<=target_fuel)%nat->
 environments_agree_in_scope(source_dot_scope bound(dense_inner_induction reduction)(dense_inner_argument reduction))source_root target_root->
 (bound<=member_row_argument controls)%nat->(bound<=member_initial controls)%nat->
 Forall(scoped_structured_instruction(source_dot_scope bound(dense_inner_induction reduction)(dense_inner_argument reduction)))(rectangular_setup row)->
 forallb pure_prefix_instruction(rectangular_setup row)=true->
 forallb readonly_setup_instructionb(rectangular_setup row)=true->
 bounded_structured_regionb bound(described_dense_dot_body(dense_inner_argument reduction)(dense_inner_dot reduction))=true->
 readonly_regionb(described_dense_dot_body(dense_inner_argument reduction)(dense_inner_dot reduction))=true->
 readonly_regionb(dense_member_callback description controls)=true->
 target_root(member_row_start controls)=Some(ScalarBinding(Bits Index row_start))->
 target_root(rectangular_rows grid)=Some(ScalarBinding(Bits Index rows))->
 target_root(member_row_step controls)=Some(ScalarBinding(Bits Index(product_maximum_rows geometry+1)))->
 target_root(member_column_start controls)=Some(ScalarBinding(Bits Index column_start))->
 target_root(rectangular_columns row)=Some(ScalarBinding(Bits Index columns))->
 target_root(member_column_step controls)=Some(ScalarBinding(Bits Index(product_maximum_columns geometry+1)))->
 0<=row_start<rows->0<=rows<=product_maximum_rows geometry->2*product_maximum_rows geometry+1<scalar_half iw Index->
 0<=column_start<columns->0<=columns<=product_maximum_columns geometry->2*product_maximum_columns geometry+1<scalar_half iw Index->
 bind_runtime_values source_root[rectangular_row_induction grid][ScalarBinding(make_bits iw Index row_start)]=Returned source_row->
 eval_pure_prefix iw context(rectangular_setup row)source_row=Returned source_setup->
 bind_runtime_values source_setup[rectangular_column_induction row][ScalarBinding(make_bits iw Index column_start)]=Returned source_column->
 source_column(dense_inner_lower reduction)=Some(ScalarBinding(Bits Index lower))->
 source_column(dense_inner_upper reduction)=Some(ScalarBinding(Bits Index upper))->
 source_column(dense_inner_step reduction)=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings source_column[dense_inner_initial reduction]=Returned[seed]->
 dense_point_read source_fuel iw cfg context reduction source_column memory=Returned[source_value]->
 register_member_run target_fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)memory
  (source_register_runtime_member target_fuel iw cfg context target_root(FloatingType Binary32)
   (dense_product_source_member base geometry description seed member))private_value->
 source_value=private_value.
Proof.
 intros base geometry description member bound source_fuel target_fuel iw cfg context source_root target_root source_row source_setup source_column memory
 source_value private_value row_start column_start rows columns lower upper stride seed.
 cbn zeta;intros Context Fuel Agree RowArgument Initial Scope Pure SetupReadonly DotBound SourceReadonly TargetReadonly RowStart Rows RowStep ColumnStart Columns ColumnStep
 RowActive RowsBound RowCapacity ColumnActive ColumnsBound ColumnCapacity SourceRow Setup SourceColumn Lower Upper Stride Seed Read Private.
 destruct target_fuel as[|[|target_fuel]];try lia.
 pose proof(completed_dense_point_read_has_actual_runtime source_fuel iw cfg context(dense_output_inner description)source_column memory[source_value]
  lower upper stride seed Context SourceReadonly Lower Upper Stride Seed Read)as SourceRun.
 destruct Private as[written Private].
 assert(PrivateReadonly:readonly_carried_body(register_member_body(source_register_runtime_member(S(S target_fuel))iw cfg context target_root(FloatingType Binary32)
  (dense_product_source_member base geometry description seed member))))
  by(eapply source_register_callback_readonly;exact TargetReadonly).
 pose proof(readonly_runtime_for_frames_memory _ _ _ _ _ _ _ _ _ _ _ PrivateReadonly Private)as SameMemory;subst written.
 pose proof(completed_runtime_for_exposes_ordered_run _ _ _ _ _ _ _ _ _ _ _ Private)as TargetRun.
 assert(AllSetup:forall current,eval_readonly_setup iw cfg context(rectangular_setup(rectangular_row(dense_output_grid description)))source_row current=Returned(source_setup,current)).
 { intros;rewrite actual_pure_setup_equation by exact Pure;rewrite Setup;reflexivity. }
 destruct(active_source_member_dot_loop description(product_member_controls base geometry member)bound source_fuel target_fuel iw cfg context
  source_root target_root source_row source_setup source_column memory[source_value]memory[private_value]memory
  (product_maximum_rows geometry)(product_maximum_columns geometry)row_start column_start rows columns
  (signed_bits iw Index lower)(signed_bits iw Index upper)(signed_bits iw Index stride)[seed]
  Context Agree RowArgument Initial Scope SetupReadonly DotBound RowStart Rows RowStep ColumnStart Columns ColumnStep
  RowActive RowsBound RowCapacity ColumnActive ColumnsBound ColumnCapacity SourceRow AllSetup SourceColumn SourceRun TargetRun)as[Values Memory].
 injection Values;auto.
Qed.
