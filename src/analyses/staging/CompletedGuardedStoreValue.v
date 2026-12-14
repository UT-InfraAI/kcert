(** The actual completed guarded slot publishes its selected source carry,
    and inactive slots leave the whole caller memory unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment scheduling.ScopedIdentityAgreement
 execution.StructuredBodyCorrespondence execution.StructuredFuelTransport execution.StructuredBindingFrame
 prefix.PurePrefix staging.DenseOutputSource staging.DensePointEnvironment staging.CapturedPointStore
 staging.GuardedStoreSelection staging.DeferredMemberStores staging.RegisterProductRegion staging.DenseMemberCallback
 staging.CandidatePublication mapping.SerialRectangularForm.
From Kcert.Analyses.execution Require Import CompletedScopedPublication.
From Kcert.Analyses.staging Require Import PointStoreRootTransport.
Import ListNotations.
Open Scope Z_scope.

Theorem completed_private_slot_has_exact_source_store : forall base geometry bound description member fuel iw cfg context
 root common memory after final value row rows column columns,
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in let reduction:=dense_output_inner description in
 let controls:=product_member_controls base geometry member in
 check_execution_context iw context=Returned tt->
 environments_agree_below bound root common->
 identities_in_scope(point_capture_scope bound(dense_inner_result reduction))[rectangular_row_induction grid;rectangular_column_induction source_row]->
 Forall(scoped_structured_instruction(point_capture_scope bound(dense_inner_result reduction)))(rectangular_setup source_row)->
 forallb pure_prefix_instruction(rectangular_setup source_row)=true->
 (dense_inner_result reduction<bound)%nat->
 bounded_structured_regionb bound(described_dense_output_store(dense_inner_result reduction)(dense_inner_store reduction))=true->
 lookup_scalar common(base+2)%nat=Returned(Bits(Integer W1)1)->
 common(product_final_result base geometry member)=Some value->
 common(member_row_start controls)=Some(ScalarBinding(Bits Index row))->
 common(rectangular_rows grid)=Some(ScalarBinding(Bits Index rows))->
 common(member_row_step controls)=Some(ScalarBinding(Bits Index(product_maximum_rows geometry+1)))->
 common(member_column_start controls)=Some(ScalarBinding(Bits Index column))->
 common(rectangular_columns source_row)=Some(ScalarBinding(Bits Index columns))->
 common(member_column_step controls)=Some(ScalarBinding(Bits Index(product_maximum_columns geometry+1)))->
 0<=row<scalar_half iw Index->0<=rows<=product_maximum_rows geometry->2*product_maximum_rows geometry+1<scalar_half iw Index->
 0<=column<scalar_half iw Index->0<=columns<=product_maximum_columns geometry->2*product_maximum_columns geometry+1<scalar_half iw Index->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (product_member_store base geometry description member)common memory=Returned(after,final)->
 after=common/\
 if(row<?rows)&&(column<?columns)then
 (forall source_fuel source_final,
  deferred_store(coordinate_source_member(S source_fuel)iw cfg context description root(row,column))[value]memory=Returned source_final->
  final=source_final)
 else final=memory.
Proof.
 intros base geometry bound description member fuel iw cfg context root common memory after final value row rows column columns;cbn zeta.
 intros Context Agree Ids Scoped Pure Result Bounded Flag Value Row Rows RowStep Column Columns ColumnStep RowRange RowsBound RowCapacity
 ColumnRange ColumnsBound ColumnCapacity Execute.
 destruct(completed_scoped_void_application_exposes_body fuel iw cfg context _ _ _ _ _ common memory after final Context Flag Execute)
  as[-> [body_fuel[values[captured[Lookup[Typed[Capture Body]]]]]]].
 cbn[lookup_bindings]in Lookup;rewrite Value in Lookup;cbn[bind_execution]in Lookup;injection Lookup as <-.
 assert(Frame:execution.IterationFootprints.existing_bindings_preserved common captured)
  by(intros id binding Known;eapply bind_runtime_values_preserves_existing;[exact Capture|exact Known]).
 pose proof(structured_region_budget_transport body_fuel(S(S(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S body_fuel)))
  iw cfg context YieldExit[](product_member_store_body base geometry description member)captured memory[]final ltac:(lia)Body)as Wide.
 pose proof(completed_guarded_store_selects_actual_point base geometry description member body_fuel iw cfg context captured memory final
  row rows column columns Context Pure(Frame _ _ Row)(Frame _ _ Rows)(Frame _ _ RowStep)(Frame _ _ Column)(Frame _ _ Columns)(Frame _ _ ColumnStep)
  RowRange RowsBound RowCapacity ColumnRange ColumnsBound ColumnCapacity Wide)as Selected.
 split;[reflexivity|].
 destruct((row<?rows)&&(column<?columns))eqn:Active.
 - intros source_fuel source_final Store.
   pose proof(completed_transported_store_constructs_captured_point bound source_fuel iw cfg context description root common captured value row column memory source_final
    Context Agree Ids Scoped Pure Result Bounded Capture Store)as SourcePoint.
   symmetry;eapply completed_selected_points_have_same_memory;[exact Context|exact Bounded|exact SourcePoint|exact Selected].
 - injection Selected as <-;reflexivity.
Qed.
