(** Complete publication, retaining the original order of active Stores and
    all inactive boundary actions. Memory equality is over the entire caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment scheduling.ScopedIdentityAgreement execution.StructuredBodyCorrespondence
 prefix.PurePrefix mapping.SerialRectangularForm mapping.NestedOwnership
 staging.DenseOutputSource staging.DensePointEnvironment staging.CapturedPointStore staging.DeferredMemberStores
 staging.RegisterProductRegion staging.DenseMemberCallback staging.ProductPublicationShape.
From Kcert.Analyses.staging Require Import CompletedGuardedStoreValue ActiveValueProjection ActiveMemberEnumeration.
Import ListNotations.
Open Scope Z_scope.

Theorem completed_publication_tail_matches_ordered_source_stores : forall members outputs point base geometry bound description
 source_fuel target_fuel iw cfg context root common rows columns memory source_final target_final,
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in let reduction:=dense_output_inner description in
 check_execution_context iw context=Returned tt->environments_agree_below bound root common->
 identities_in_scope(point_capture_scope bound(dense_inner_result reduction))[rectangular_row_induction grid;rectangular_column_induction source_row]->
 Forall(scoped_structured_instruction(point_capture_scope bound(dense_inner_result reduction)))(rectangular_setup source_row)->
 forallb pure_prefix_instruction(rectangular_setup source_row)=true->(dense_inner_result reduction<bound)%nat->
 bounded_structured_regionb bound(described_dense_output_store(dense_inner_result reduction)(dense_inner_store reduction))=true->
 lookup_scalar common(base+2)%nat=Returned(Bits(Integer W1)1)->
 common(rectangular_rows grid)=Some(ScalarBinding(Bits Index rows))->
 common(rectangular_columns source_row)=Some(ScalarBinding(Bits Index columns))->
 0<=rows<=product_maximum_rows geometry->2*product_maximum_rows geometry+1<scalar_half iw Index->
 0<=columns<=product_maximum_columns geometry->2*product_maximum_columns geometry+1<scalar_half iw Index->
 (forall member,In member members->
  nested_mapping_environment(product_publication_ids base geometry description member)(fst(point member))(product_maximum_rows geometry+1)
   (snd(point member))(product_maximum_columns geometry+1)common/\
  0<=fst(point member)<scalar_half iw Index/\0<=snd(point member)<scalar_half iw Index)->
 Forall2(fun member value=>common(product_final_result base geometry member)=Some value)members outputs->
 store_member_values(map(coordinate_source_member(S source_fuel)iw cfg context description root)(map point(filter(fun member=>point_is_active rows columns(point member))members)))
  (map(fun value=>[value])(selected_carry_values(fun member=>point_is_active rows columns(point member))members outputs))memory=Returned source_final->
 eval_region_in_context target_fuel iw cfg context ReturnExit[]
  (fold_right RegionDo(RegionEnd ReturnExit[])(map(product_member_store base geometry description)members))common memory=Returned([],target_final)->
 source_final=target_final.
Proof.
 intros members outputs point base geometry bound description source_fuel target_fuel iw cfg context root common rows columns memory source_final target_final;
 cbn zeta;intros Context Agree Ids Scoped Pure Result StoreBound Flag Rows Columns RowsBound RowCapacity ColumnsBound ColumnCapacity Coordinates Values.
 revert target_fuel memory source_final target_final Coordinates.
 induction Values as[|member value members outputs Value Values IH];intros target_fuel memory source_final target_final Coordinates Stores Target.
 - cbn[store_member_values selected_carry_values]in Stores;injection Stores as <-.
   destruct target_fuel;cbn[eval_region_in_context]in Target;rewrite Context in Target;cbn[bind_execution exit_eqb lookup_bindings runtime_arguments_check]in Target;try discriminate.
   injection Target as <-;reflexivity.
 - destruct target_fuel as[|target_fuel];cbn[map fold_right eval_region_in_context]in Target;
   rewrite Context in Target;cbn[bind_execution]in Target;try discriminate.
   destruct(eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
    (product_member_store base geometry description member)common memory)as[[after written]|reason| |reason|reason]eqn:Head;
   cbn[bind_execution]in Target;try discriminate.
   destruct(Coordinates member ltac:(cbn;auto))as[Mapping[RowRange ColumnRange]].
   unfold nested_mapping_environment,product_publication_ids in Mapping;cbn in Mapping.
   destruct Mapping as[RowStart[RowStep[ColumnStart ColumnStep]]].
   destruct(completed_private_slot_has_exact_source_store base geometry bound description member target_fuel iw cfg context
    root common memory after written value(fst(point member))rows(snd(point member))columns
    Context Agree Ids Scoped Pure Result StoreBound Flag Value RowStart Rows RowStep ColumnStart Columns ColumnStep
    RowRange RowsBound RowCapacity ColumnRange ColumnsBound ColumnCapacity Head)as[-> Selected].
   unfold selected_carry_values in Stores;cbn[combine filter fst snd map]in Stores.
   destruct(point_is_active rows columns(point member))eqn:Active.
   + unfold point_is_active in Active;rewrite Active in Selected.
     cbn[map snd fst store_member_values]in Stores.
     destruct(deferred_store(coordinate_source_member(S source_fuel)iw cfg context description root(point member))[value]memory)
      as[source_written|reason| |reason|reason]eqn:SourceHead;cbn[bind_execution]in Stores;try discriminate.
     pose proof(Selected source_fuel source_written SourceHead)as Same;subst written.
     eapply IH;[intros index Inside;apply Coordinates;cbn;auto|exact Stores|exact Target].
   + unfold point_is_active in Active;rewrite Active in Selected;subst written.
     eapply IH;[intros index Inside;apply Coordinates;cbn;auto|exact Stores|exact Target].
Qed.
