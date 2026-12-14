(** Move the actual completed source result capture before index-only setup.
    The copied source Store then executes with the same complete memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment scheduling.ScopedIdentityAgreement scheduling.ScopedIdentityExecution
 execution.RuntimeResultReadFrames execution.StructuredBindingFrame execution.TerminalValueLoopExecution execution.StructuredBodyCorrespondence base.BoundedSameContext
 prefix.PurePrefix readonly.ReadonlySetup staging.SourceMemberEnvironment staging.DenseOutputSource staging.DensePointEvaluation
 staging.DensePointEnvironment staging.DeferredMemberStores staging.GuardedStoreSelection mapping.SerialRectangularForm.
Import ListNotations.
Definition point_capture_scope bound result id:=(id<bound)%nat/\~In id[result].

Theorem actual_point_capture_moves_before_indices : forall bound iw(cfg:byte_memory_config)context description root captured value row column point(memory:byte_memory),
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in let result:=dense_inner_result(dense_output_inner description)in
 identities_in_scope(point_capture_scope bound result)[rectangular_row_induction grid;rectangular_column_induction source_row]->
 Forall(scoped_structured_instruction(point_capture_scope bound result))(rectangular_setup source_row)->
 forallb pure_prefix_instruction(rectangular_setup source_row)=true->
 bind_runtime_values root[result][value]=Returned captured->
 source_point_environment iw context description root row column=Returned point->
 exists after,source_point_environment iw context description captured row column=Returned after/\
 environments_agree_in_scope(point_capture_scope bound result)point after/\after result=Some value.
Proof.
 intros bound iw cfg context description root captured value row column point memory.
 cbn zeta;intros Ids Scoped Pure Capture Point.
 inversion Ids as[|row_id ids RowScope Rest];subst;inversion Rest as[|column_id ids ColumnScope Empty];subst.
 assert(Agree:environments_agree_in_scope(point_capture_scope bound(dense_inner_result(dense_output_inner description)))root captured).
 { eapply scope_frame_runtime_bindings;[|exact Capture].
   intros id[Below Missing];exact Missing. }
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
 - split;[exact ColumnAgree|].
   eapply bind_runtime_values_preserves_existing;[exact TargetColumn|].
   eapply pure_prefix_preserves_existing;[exact TargetSetup|].
   eapply bind_runtime_values_preserves_existing;[exact TargetRow|].
   eapply bind_runtime_head_lookup;exact Capture.
Qed.

Lemma selected_store_is_actual_point_environment : forall fuel iw cfg context description environment row column memory,
 selected_guarded_store_point fuel iw cfg context description environment row column memory=
 bind_execution(source_point_environment iw context description environment row column)
  (fun point=>eval_region_in_context(S fuel)iw cfg context YieldExit[]
   (described_dense_output_store(dense_inner_result(dense_output_inner description))(dense_inner_store(dense_output_inner description)))point memory).
Proof.
 intros;unfold selected_guarded_store_point,source_point_environment.
 destruct(bind_runtime_values environment[rectangular_row_induction(dense_output_grid description)][ScalarBinding(make_bits iw Index row)])
  as[first|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 destruct(eval_pure_prefix iw context(rectangular_setup(rectangular_row(dense_output_grid description)))first)
  as[setup|reason| |reason|reason];cbn[bind_execution];try reflexivity.
Qed.

Theorem completed_deferred_store_constructs_captured_point : forall bound fuel iw cfg context description root captured value row column memory final,
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in let result:=dense_inner_result(dense_output_inner description)in
 check_execution_context iw context=Returned tt->
 identities_in_scope(point_capture_scope bound result)[rectangular_row_induction grid;rectangular_column_induction source_row]->
 Forall(scoped_structured_instruction(point_capture_scope bound result))(rectangular_setup source_row)->
 forallb pure_prefix_instruction(rectangular_setup source_row)=true->
 bounded_structured_regionb bound(described_dense_output_store result(dense_inner_store(dense_output_inner description)))=true->
 bind_runtime_values root[result][value]=Returned captured->
 deferred_store(coordinate_source_member(S fuel)iw cfg context description root(row,column))[value]memory=Returned final->
 selected_guarded_store_point fuel iw cfg context description captured row column memory=Returned([],final).
Proof.
 intros bound fuel iw cfg context description root captured value row column memory final.
 cbn zeta;intros Context Ids Scoped Pure Bounded Capture Store.
 unfold coordinate_source_member in Store;cbn[deferred_store fst snd]in Store.
 destruct(source_point_environment iw context description root row column)as[point|reason| |reason|reason]eqn:Point;
 cbn[bind_execution]in Store;try discriminate.
 unfold dense_point_store in Store.
 destruct(bind_runtime_values point[dense_inner_result(dense_output_inner description)][value])as[stored|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Store;try discriminate.
 destruct(eval_region_in_context(S fuel)iw cfg context YieldExit[]
  (described_dense_output_store(dense_inner_result(dense_output_inner description))(dense_inner_store(dense_output_inner description)))stored memory)
  as[[out written]|reason| |reason|reason]eqn:Execute;cbn[bind_execution]in Store;try discriminate.
 injection Store as <-.
 assert(OutTyped:runtime_arguments_check iw[]out=true)by(eapply eval_region_in_context_result_typed;exact Execute).
 destruct out;[|discriminate].
 destruct(actual_point_capture_moves_before_indices bound iw cfg context description root captured value row column point memory
  Ids Scoped Pure Capture Point)as[after[After[Agreement Value]]].
 assert(Below:environments_agree_below bound stored after).
 { eapply finish_delayed_source_bindings;[exact Agreement|exact Bind|].
   cbn[lookup_bindings];rewrite Value;reflexivity. }
 rewrite selected_store_is_actual_point_environment,After;cbn[bind_execution].
 eapply bounded_region_same_context;[exact Context|exact Below|exact Bounded|exact Execute].
Qed.
