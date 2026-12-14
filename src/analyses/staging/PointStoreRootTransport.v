(** Original-coordinate publication transports through the executed fresh prefix.
    The source Store and complete byte memory are retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedSameContext
 scheduling.ScopedIdentityAgreement scheduling.ScopedIdentityExecution
 execution.StructuredBodyCorrespondence execution.StructuredFuelTransport execution.StructuredBindingFrame execution.TerminalValueLoopExecution
 prefix.PurePrefix readonly.ReadonlySetup staging.SourceMemberEnvironment staging.DenseOutputSource staging.DensePointEnvironment
 staging.DensePointEvaluation staging.CapturedPointStore staging.GuardedStoreSelection staging.DeferredMemberStores
 staging.RegisterProductRegion mapping.SerialRectangularForm.
From Kcert.Analyses.staging Require Import SourceScopeAndGeneratedFrame.
Import ListNotations.

Theorem actual_point_environment_transports_scope : forall scope iw(cfg:byte_memory_config)context description root other row column point(memory:byte_memory),
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in
 environments_agree_in_scope scope root other->
 identities_in_scope scope[rectangular_row_induction grid;rectangular_column_induction source_row]->
 Forall(scoped_structured_instruction scope)(rectangular_setup source_row)->
 forallb pure_prefix_instruction(rectangular_setup source_row)=true->
 source_point_environment iw context description root row column=Returned point->
 exists after,source_point_environment iw context description other row column=Returned after/\
 environments_agree_in_scope scope point after.
Proof.
 intros scope iw cfg context description root other row column point memory;cbn zeta.
 intros Agree Ids Scoped Pure Point.
 inversion Ids as[|row_id ids RowScope Rest];subst;inversion Rest as[|column_id ids ColumnScope Empty];subst.
 unfold source_point_environment in Point.
 destruct(bind_runtime_values root[rectangular_row_induction(dense_output_grid description)][ScalarBinding(make_bits iw Index row)])
  as[source_row|reason| |reason|reason]eqn:SourceRow;cbn[bind_execution]in Point;try discriminate.
 destruct(eval_pure_prefix iw context(rectangular_setup(rectangular_row(dense_output_grid description)))source_row)
  as[source_setup|reason| |reason|reason]eqn:SourceSetup;cbn[bind_execution]in Point;try discriminate.
 destruct(scoped_bind_runtime_values _ _ _ _ _ _ Agree ltac:(constructor;[exact RowScope|constructor])SourceRow)
  as[target_row[TargetRow RowAgree]].
 assert(SourceReadonly:eval_readonly_setup iw cfg context(rectangular_setup(rectangular_row(dense_output_grid description)))source_row memory
  =Returned(source_setup,memory)).
 { rewrite actual_pure_setup_equation;[rewrite SourceSetup;reflexivity|exact Pure]. }
 destruct(scoped_source_setup_complete _ _ _ _ _ _ _ _ _ _ Scoped RowAgree SourceReadonly)
  as[target_setup[TargetReadonly SetupAgree]].
 rewrite actual_pure_setup_equation in TargetReadonly;[|exact Pure].
 destruct(eval_pure_prefix iw context(rectangular_setup(rectangular_row(dense_output_grid description)))target_row)
  as[mapped_setup|reason| |reason|reason]eqn:TargetSetup;cbn[bind_execution]in TargetReadonly;try discriminate.
 injection TargetReadonly as Same;subst mapped_setup.
 destruct(scoped_bind_runtime_values _ _ _ _ _ _ SetupAgree ltac:(constructor;[exact ColumnScope|constructor])Point)
  as[after[TargetColumn ColumnAgree]].
 exists after;split.
 - unfold source_point_environment;rewrite TargetRow;cbn[bind_execution];rewrite TargetSetup;cbn[bind_execution];exact TargetColumn.
 - exact ColumnAgree.
Qed.

Theorem completed_coordinate_store_transports_root : forall bound fuel iw cfg context description root other row column values memory final,
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in let result:=dense_inner_result(dense_output_inner description)in
 check_execution_context iw context=Returned tt->environments_agree_below bound root other->
 identities_in_scope(fun id=>(id<bound)%nat)[rectangular_row_induction grid;rectangular_column_induction source_row;result]->
 Forall(scoped_structured_instruction(fun id=>(id<bound)%nat))(rectangular_setup source_row)->
 forallb pure_prefix_instruction(rectangular_setup source_row)=true->
 bounded_structured_regionb bound(described_dense_output_store result(dense_inner_store(dense_output_inner description)))=true->
 deferred_store(coordinate_source_member fuel iw cfg context description root(row,column))values memory=Returned final->
 deferred_store(coordinate_source_member fuel iw cfg context description other(row,column))values memory=Returned final.
Proof.
 intros bound fuel iw cfg context description root other row column values memory final;cbn zeta.
 intros Context Agree Ids Scoped Pure Bounded Store.
 inversion Ids as[|row_id ids RowScope Rest];subst;inversion Rest as[|column_id ids ColumnScope Rest'];subst;
 inversion Rest' as[|result ids ResultScope Empty];subst.
 unfold coordinate_source_member in Store|-*;cbn[deferred_store fst snd]in Store|-*.
 destruct(source_point_environment iw context description root row column)as[point|reason| |reason|reason]eqn:Point;
 cbn[bind_execution]in Store;try discriminate.
 destruct(actual_point_environment_transports_scope(fun id=>(id<bound)%nat)iw cfg context description root other row column point memory
  Agree ltac:(constructor;[exact RowScope|constructor;[exact ColumnScope|constructor]])Scoped Pure Point)
  as[after[After PointAgree]].
 rewrite After;cbn[bind_execution].
 unfold dense_point_store in Store|-*.
 destruct(bind_runtime_values point[dense_inner_result(dense_output_inner description)]values)as[stored|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Store;try discriminate.
 destruct(scoped_bind_runtime_values _ _ _ _ _ _ PointAgree ltac:(constructor;[exact ResultScope|constructor])Bind)
  as[mapped[Mapped StoreAgree]].
 rewrite Mapped;cbn[bind_execution].
 destruct(eval_region_in_context fuel iw cfg context YieldExit[]
  (described_dense_output_store(dense_inner_result(dense_output_inner description))(dense_inner_store(dense_output_inner description)))stored memory)
  as[[outputs written]|reason| |reason|reason]eqn:Execute;cbn[bind_execution]in Store;try discriminate.
 injection Store as <-.
 rewrite(bounded_region_same_context fuel bound iw cfg context YieldExit[] _ stored mapped memory outputs written Context StoreAgree Bounded Execute);reflexivity.
Qed.

Theorem completed_original_store_constructs_actual_captured_point : forall base geometry bound fuel iw cfg context description root generated captured value row column memory final,
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in let result:=dense_inner_result(dense_output_inner description)in
 check_execution_context iw context=Returned tt->(bound<=base)%nat->
 eval_pure_prefix iw context(product_generated_prefix base geometry description)root=Returned generated->
 identities_in_scope(point_capture_scope bound result)[rectangular_row_induction grid;rectangular_column_induction source_row]->
 Forall(scoped_structured_instruction(point_capture_scope bound result))(rectangular_setup source_row)->
 forallb pure_prefix_instruction(rectangular_setup source_row)=true->
 (result<bound)%nat->
 bounded_structured_regionb bound(described_dense_output_store result(dense_inner_store(dense_output_inner description)))=true->
 bind_runtime_values generated[result][value]=Returned captured->
 deferred_store(coordinate_source_member(S fuel)iw cfg context description root(row,column))[value]memory=Returned final->
 selected_guarded_store_point fuel iw cfg context description captured row column memory=Returned([],final).
Proof.
 intros base geometry bound fuel iw cfg context description root generated captured value row column memory final;cbn zeta.
 intros Context Bound Generated Ids Scoped Pure Result Bounded Capture Store.
 eapply completed_deferred_store_constructs_captured_point with(bound:=bound)(root:=generated);try eassumption.
 eapply completed_coordinate_store_transports_root with(bound:=bound)(root:=root);try eassumption.
 - intros id Below;eapply actual_generated_prefix_preserves_source_scope;[exact Generated|lia].
 - change(Forall(fun id=>(id<bound)%nat)
    ([rectangular_row_induction(dense_output_grid description);rectangular_column_induction(rectangular_row(dense_output_grid description))]++[dense_inner_result(dense_output_inner description)])).
   apply Forall_app;split;[|constructor;[exact Result|constructor]].
   change(identities_in_scope(fun id=>(id<bound)%nat)
    ([rectangular_row_induction(dense_output_grid description);rectangular_column_induction(rectangular_row(dense_output_grid description))])).
   apply Forall_forall;intros id Inside;apply Forall_forall with(x:=id)in Ids;[exact(proj1 Ids)|exact Inside].
 - apply Forall_forall;intros instruction Inside;apply Forall_forall with(x:=instruction)in Scoped;[|exact Inside].
   apply Forall_forall;intros id Member;apply Forall_forall with(x:=id)in Scoped;[exact(proj1 Scoped)|exact Member].
Qed.

Theorem completed_transported_store_constructs_captured_point : forall bound fuel iw cfg context description root other captured value row column memory final,
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in let result:=dense_inner_result(dense_output_inner description)in
 check_execution_context iw context=Returned tt->environments_agree_below bound root other->
 identities_in_scope(point_capture_scope bound result)[rectangular_row_induction grid;rectangular_column_induction source_row]->
 Forall(scoped_structured_instruction(point_capture_scope bound result))(rectangular_setup source_row)->
 forallb pure_prefix_instruction(rectangular_setup source_row)=true->
 (result<bound)%nat->
 bounded_structured_regionb bound(described_dense_output_store result(dense_inner_store(dense_output_inner description)))=true->
 bind_runtime_values other[result][value]=Returned captured->
 deferred_store(coordinate_source_member(S fuel)iw cfg context description root(row,column))[value]memory=Returned final->
 selected_guarded_store_point fuel iw cfg context description captured row column memory=Returned([],final).
Proof.
 intros bound fuel iw cfg context description root other captured value row column memory final;cbn zeta.
 intros Context Agree Ids Scoped Pure Result Bounded Capture Store.
 eapply completed_deferred_store_constructs_captured_point with(bound:=bound)(root:=other);try eassumption.
 eapply completed_coordinate_store_transports_root with(bound:=bound)(root:=root);try eassumption.
 - change(Forall(fun id=>(id<bound)%nat)
    ([rectangular_row_induction(dense_output_grid description);rectangular_column_induction(rectangular_row(dense_output_grid description))]++[dense_inner_result(dense_output_inner description)])).
   apply Forall_app;split;[|constructor;[exact Result|constructor]].
   apply Forall_forall;intros id Inside;apply Forall_forall with(x:=id)in Ids;[exact(proj1 Ids)|exact Inside].
 - apply Forall_forall;intros instruction Inside;apply Forall_forall with(x:=instruction)in Scoped;[|exact Inside].
   apply Forall_forall;intros id Member;apply Forall_forall with(x:=id)in Scoped;[exact(proj1 Scoped)|exact Member].
Qed.

Theorem completed_selected_points_have_same_memory : forall first_fuel second_fuel bound iw cfg context description captured row column memory first_final second_final,
 check_execution_context iw context=Returned tt->
 bounded_structured_regionb bound(described_dense_output_store(dense_inner_result(dense_output_inner description))(dense_inner_store(dense_output_inner description)))=true->
 selected_guarded_store_point first_fuel iw cfg context description captured row column memory=Returned([],first_final)->
 selected_guarded_store_point second_fuel iw cfg context description captured row column memory=Returned([],second_final)->
 first_final=second_final.
Proof.
 intros first_fuel second_fuel bound iw cfg context description captured row column memory first_final second_final Context Bounded First Second.
 rewrite !selected_store_is_actual_point_environment in First,Second.
 destruct(source_point_environment iw context description captured row column)as[point|reason| |reason|reason]eqn:Point;
 cbn[bind_execution]in First,Second;try discriminate.
 exact(proj2(execution.StructuredFuelTransport.bounded_structured_region_joint_completion bound _ _ iw cfg context YieldExit[] _ point point memory
  []first_final[]second_final Context ltac:(intros id Below;reflexivity)Bounded First Second)).
Qed.
