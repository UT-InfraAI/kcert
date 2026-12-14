(** Actual deferred coordinate reads select the same executed private carry. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.StructuredBodyCorrespondence execution.IterationFootprints execution.StructuredBindingFrame
 scheduling.ScopedIdentityAgreement prefix.PurePrefix readonly.ReadonlySetup readonly.ReadonlyRegion
 staging.DenseOutputSource staging.DenseDotSourceBody staging.DenseMemberCallback staging.DenseMemberSourceBinding
 staging.DensePointEnvironment staging.DenseMemberRuntime staging.RegisterProductRegion staging.DeferredMemberStores
 staging.ReadonlyRegisterProduct staging.ScopedRegisterProduct mapping.SerialRectangularForm.
From Kcert.Analyses.staging Require Import ActualPointReadRuntime ActualActiveMemberValue.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_coordinate_read_equals_private_carry : forall base geometry description member bound source_fuel target_fuel iw cfg context
 source_root target_root memory source_values private_value row_start column_start rows columns lower upper stride seed,
 let grid:=dense_output_grid description in let row:=rectangular_row grid in let reduction:=dense_output_inner description in
 let controls:=product_member_controls base geometry member in
 check_execution_context iw context=Returned tt->(2<=target_fuel)%nat->
 environments_agree_in_scope(source_dot_scope bound(dense_inner_induction reduction)(dense_inner_argument reduction))source_root target_root->
 (bound<=member_row_argument controls)%nat->(bound<=member_initial controls)%nat->
 Forall(scoped_structured_instruction(source_dot_scope bound(dense_inner_induction reduction)(dense_inner_argument reduction)))(rectangular_setup row)->
 forallb pure_prefix_instruction(rectangular_setup row)=true->forallb readonly_setup_instructionb(rectangular_setup row)=true->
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
 source_root(dense_inner_lower reduction)=Some(ScalarBinding(Bits Index lower))->
 source_root(dense_inner_upper reduction)=Some(ScalarBinding(Bits Index upper))->
 source_root(dense_inner_step reduction)=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings source_root[dense_inner_initial reduction]=Returned[seed]->
 deferred_read(coordinate_source_member source_fuel iw cfg context description source_root(row_start,column_start))memory=Returned source_values->
 register_member_run target_fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)memory
  (source_register_runtime_member target_fuel iw cfg context target_root(FloatingType Binary32)
   (dense_product_source_member base geometry description seed member))private_value->source_values=[private_value].
Proof.
 intros base geometry description member bound source_fuel target_fuel iw cfg context source_root target_root memory source_values private_value
 row_start column_start rows columns lower upper stride seed;cbn zeta.
 intros Context Fuel Agree Argument Initial Scope Pure SetupReadonly DotBound SourceReadonly TargetReadonly RowStart Rows RowStep ColumnStart Columns ColumnStep
 RowActive RowsBound RowCapacity ColumnActive ColumnsBound ColumnCapacity Lower Upper Stride Seed Read Private.
 unfold coordinate_source_member in Read;cbn[deferred_read fst snd]in Read.
 destruct(source_point_environment iw context description source_root row_start column_start)as[environment|reason| |reason|reason]eqn:Environment;
 cbn[bind_execution]in Read;try discriminate.
 pose proof(source_point_environment_preserves_actual_root _ _ _ _ _ _ _ Environment)as Frame.
 unfold source_point_environment in Environment.
 destruct(bind_runtime_values source_root[rectangular_row_induction(dense_output_grid description)][ScalarBinding(make_bits iw Index row_start)])
  as[source_row|reason| |reason|reason]eqn:SourceRow;cbn[bind_execution]in Environment;try discriminate.
 destruct(eval_pure_prefix iw context(rectangular_setup(rectangular_row(dense_output_grid description)))source_row)
  as[source_setup|reason| |reason|reason]eqn:SourceSetup;cbn[bind_execution]in Environment;try discriminate.
 destruct(completed_dense_point_read_is_single_value _ _ _ _ _ _ _ _ Read)as[source_value ->].
 assert(SeedHere:lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]).
 { cbn[lookup_bindings]in Seed|-*.
   destruct(source_root(dense_inner_initial(dense_output_inner description)))as[binding|]eqn:Known;cbn[bind_execution]in Seed;try discriminate.
   injection Seed as <-;rewrite(Frame _ _ Known);reflexivity. }
 assert(Same:source_value=private_value).
 { eapply(actual_active_point_value_is_private_carry base geometry description member bound source_fuel target_fuel iw cfg context
   source_root target_root source_row source_setup environment memory source_value private_value
   row_start column_start rows columns lower upper stride seed);try eassumption;apply Frame;assumption. }
 rewrite Same;reflexivity.
Qed.
