(** Assembly: the real row setup and column For produce exactly
    the coordinate-derived source callbacks at a fixed sufficient budget. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix execution.OrdinaryLoopResults execution.TerminalValueLoopExecution
 execution.ScopedReadonlyLoopFusion execution.StructuredBindingFrame execution.IterationFootprints
 readonly.ReadonlyRegion mapping.NestedRowExecution mapping.SerialRectangularForm staging.DenseOutputSource.
From Kcert.Analyses.staging Require Import PurePrefixActualRegion DensePointEnvironment.
Import ListNotations.
Theorem actual_void_for_runtime : forall fuel iw cfg context lower upper stride induction body environment memory local final lo hi step,
 check_execution_context iw context=Returned tt->
 environment lower=Some(ScalarBinding(Bits Index lo))->environment upper=Some(ScalarBinding(Bits Index hi))->
 environment stride=Some(ScalarBinding(Bits Index step))->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (ForInstruction lower upper stride induction[][][][]body)environment memory=Returned(local,final)->
 run_runtime_for fuel iw[](ordinary_terminal_loop_body fuel iw cfg context environment induction[][]body)
  (signed_bits iw Index lo)(signed_bits iw Index hi)(signed_bits iw Index step)[]memory=Returned([],final).
Proof.
 intros fuel iw cfg context lower upper stride induction body environment memory local final lo hi step Context Lower Upper Step Execute.
 destruct(actual_loop_runtime_result fuel iw cfg context lower upper stride induction[][][][]body environment memory local final
  lo hi step[]Context Lower Upper Step eq_refl Execute)as[values[Run Bind]].
 destruct values;cbn[bind_runtime_values]in Bind;try discriminate;exact Run.
Qed.
Lemma ordinary_void_callback_returns_empty : forall fuel iw cfg context parent induction body index values memory out final,
 ordinary_terminal_loop_body fuel iw cfg context parent induction[][]body index values memory=Returned(out,final)->out=[].
Proof.
 intros fuel iw cfg context parent induction body index values memory out final Source.
 unfold ordinary_terminal_loop_body in Source.
 destruct(bind_runtime_values parent[induction](ScalarBinding(make_bits iw Index index)::values))
 as[environment|reason| |reason|reason];cbn[bind_execution]in Source;try discriminate.
 pose proof(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Source)as Typed.
 destruct out;[reflexivity|discriminate].
Qed.
Theorem captured_column_body_is_coordinate : forall fuel iw cfg context description root row row_environment setup column memory,
 bind_runtime_values root[rectangular_row_induction(dense_output_grid description)][ScalarBinding(make_bits iw Index row)]=Returned row_environment->
 eval_pure_prefix iw context(rectangular_setup(rectangular_row(dense_output_grid description)))row_environment=Returned setup->
 ordinary_terminal_loop_body(S fuel)iw cfg context setup(rectangular_column_induction(rectangular_row(dense_output_grid description)))[][]
  (described_dense_output_reduction(dense_output_inner description))column[]memory=
 coordinate_source_point fuel iw cfg context description root(row,column)memory.
Proof.
 intros;unfold coordinate_source_point,source_point_environment,ordinary_terminal_loop_body;cbn[fst snd].
 rewrite H;cbn[bind_execution];rewrite H0;reflexivity.
Qed.
Theorem actual_source_row_has_coordinate_runtime : forall point_fuel iw cfg context description root row memory final column_lower columns column_step,
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in
 check_execution_context iw context=Returned tt->forallb pure_prefix_instruction(rectangular_setup source_row)=true->
 rectangular_body source_row=described_dense_output_reduction(dense_output_inner description)->
 root(rectangular_inner_lower source_row)=Some(ScalarBinding(Bits Index column_lower))->
 root(rectangular_columns source_row)=Some(ScalarBinding(Bits Index columns))->
 root(rectangular_inner_step source_row)=Some(ScalarBinding(Bits Index column_step))->
 ordinary_terminal_loop_body(length(rectangular_setup source_row)+S(S point_fuel))iw cfg context root(rectangular_row_induction grid)[][]
  (described_rectangular_row source_row)row[]memory=Returned([],final)->
 run_runtime_for(S point_fuel)iw[]
  (fun column values state=>coordinate_source_point point_fuel iw cfg context description root(row,column)state)
  (signed_bits iw Index column_lower)(signed_bits iw Index columns)(signed_bits iw Index column_step)[]memory=Returned([],final).
Proof.
 intros point_fuel iw cfg context description root row memory final column_lower columns column_step;cbn zeta.
 intros Context Pure Body Lower Upper Step Source.
 unfold ordinary_terminal_loop_body in Source.
 destruct(bind_runtime_values root[rectangular_row_induction(dense_output_grid description)][ScalarBinding(make_bits iw Index row)])
  as[row_environment|reason| |reason|reason]eqn:Row;cbn[bind_execution]in Source;try discriminate.
 unfold described_rectangular_row,readonly_row_region in Source;rewrite Body in Source.
 rewrite(actual_pure_prefix_region_equation _ _ _ _ _ _ _ _ _ _ Context Pure)in Source.
 destruct(eval_pure_prefix iw context(rectangular_setup(rectangular_row(dense_output_grid description)))row_environment)
  as[setup|reason| |reason|reason]eqn:Setup;cbn[bind_execution]in Source;try discriminate.
 change(bind_execution(check_execution_context iw context)(fun _=>
  bind_execution(eval_instruction_in_context iw cfg context(S point_fuel)(eval_region_in_context(S point_fuel)iw cfg context)
   (ForInstruction(rectangular_inner_lower(rectangular_row(dense_output_grid description)))
    (rectangular_columns(rectangular_row(dense_output_grid description)))(rectangular_inner_step(rectangular_row(dense_output_grid description)))
    (rectangular_column_induction(rectangular_row(dense_output_grid description)))[][][][]
    (described_dense_output_reduction(dense_output_inner description)))setup memory)
   (fun '(local,written)=>eval_region_in_context(S point_fuel)iw cfg context YieldExit[](RegionEnd YieldExit[])local written))=Returned([],final))in Source.
 rewrite Context in Source;cbn[bind_execution]in Source.
 destruct(eval_instruction_in_context iw cfg context(S point_fuel)(eval_region_in_context(S point_fuel)iw cfg context)
   (ForInstruction(rectangular_inner_lower(rectangular_row(dense_output_grid description)))
    (rectangular_columns(rectangular_row(dense_output_grid description)))(rectangular_inner_step(rectangular_row(dense_output_grid description)))
    (rectangular_column_induction(rectangular_row(dense_output_grid description)))[][][][]
    (described_dense_output_reduction(dense_output_inner description)))setup memory)
  as[[local written]|reason| |reason|reason]eqn:Column;cbn[bind_execution]in Source;try discriminate.
 pose proof(readonly_region_memory(S point_fuel)iw cfg context YieldExit[](RegionEnd YieldExit[])local written[]final eq_refl Source)as Memory;subst written.
 assert(Frame:existing_bindings_preserved root setup).
 { intros id value Known;eapply pure_prefix_preserves_existing;[exact Setup|].
   eapply bind_runtime_values_preserves_existing;[exact Row|exact Known]. }
 pose proof(actual_void_for_runtime _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context(Frame _ _ Lower)(Frame _ _ Upper)(Frame _ _ Step)Column)as Run.
 eapply typed_for_checked_body_transport with(source_fuel:=S point_fuel);[lia| |reflexivity|exact Run].
 intros column values current out next Typed Actual;destruct values;[|discriminate].
 rewrite <-(captured_column_body_is_coordinate point_fuel iw cfg context description root row row_environment setup column current Row Setup).
 exact Actual.
Qed.
