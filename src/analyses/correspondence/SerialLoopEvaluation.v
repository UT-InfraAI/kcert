(** * Exact zero-based unit-step loop effects in successful source evaluation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.IterationControl memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Theorem serial_empty_loop_evaluation : forall fuel iw cfg context expected lower upper step induction body env memory bound final,
  check_execution_context iw context=Returned tt ->
  env lower=Some (ScalarBinding (Bits Index 0)) -> env upper=Some (ScalarBinding (Bits Index bound)) ->
  env step=Some (ScalarBinding (Bits Index 1)) -> 0<=bound<scalar_half iw Index ->
  eval_region_in_context fuel iw cfg context expected [] (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd expected [])) env memory=Returned ([],final) ->
  exists body_fuel,run_runtime_for body_fuel iw []
    (loop_region_body iw (iteration_parent env) induction [] [] body (eval_region_in_context body_fuel iw cfg context))
    0 bound 1 [] memory=Returned ([],final).
Proof.
  intros [|fuel] iw cfg context expected lower upper step induction body env memory bound final Hcontext Hlower Hupper Hstep Hbound E;
    cbn [eval_region_in_context] in E;rewrite Hcontext in E;cbn [bind_execution iteration_loop_region] in E;[discriminate|].
  unfold eval_instruction_in_context in E;rewrite Hcontext in E;cbn [bind_execution] in E;unfold lookup_scalar in E;
    rewrite Hlower in E;cbn [bind_execution] in E;rewrite Hupper in E;cbn [bind_execution] in E;rewrite Hstep in E;
    cbn [bind_execution lookup_bindings length Nat.eqb andb] in E.
  unfold eval_runtime_for,eval_typed_for in E.
  assert (Hhalf:1<scalar_half iw Index) by (pose proof (index_half_modulus iw);destruct iw;cbn;lia).
  assert (Hvalid:forall value,0<=value<scalar_half iw Index -> value_well_formed iw (Bits Index value)).
  { intros value Hvalue;unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Harguments:scalar_arguments_check iw [Index;Index;Index] [Bits Index 0;Bits Index bound;Bits Index 1]=true).
  { cbn [scalar_arguments_check value_type];rewrite (proj2 (value_wfb_spec _ _) (Hvalid 0 ltac:(lia))),
      (proj2 (value_wfb_spec _ _) (Hvalid _ Hbound)),(proj2 (value_wfb_spec _ _) (Hvalid 1 ltac:(lia)));reflexivity. }
  rewrite Harguments in E;cbn [runtime_arguments_check andb] in E.
  rewrite (signed_nonnegative_index iw 0 ltac:(lia)),(signed_nonnegative_index iw bound Hbound),
    (signed_nonnegative_index iw 1 ltac:(lia)) in E;rewrite (proj2 (Z.ltb_lt 0 1) ltac:(lia)) in E.
  unfold bind_instruction_results in E.
  repeat rewrite bind_execution_associative in E.
  change (bind_execution (run_runtime_for fuel iw []
    (loop_region_body iw (iteration_parent env) induction [] [] body (eval_region_in_context fuel iw cfg context))
    0 bound 1 [] memory)
    (fun result=>bind_execution
      (let '(values,next_memory):=result in bind_execution (bind_runtime_values env [] values) (fun local=>Returned (local,next_memory)))
      (fun '(local,memory)=>eval_region_in_context fuel iw cfg context expected [] (RegionEnd expected []) local memory))=
    Returned ([],final)) in E.
  destruct (run_runtime_for fuel iw []
    (loop_region_body iw (iteration_parent env) induction [] [] body (eval_region_in_context fuel iw cfg context))
    0 bound 1 [] memory) as [[values next_memory]|r| |r|r] eqn:Eloop;cbn [bind_execution] in E;try discriminate.
  destruct values;[|discriminate];cbn [bind_runtime_values bind_execution] in E.
  destruct fuel as [|fuel];cbn [eval_region_in_context] in E;rewrite Hcontext in E;cbn in E;try discriminate.
  destruct expected;cbn in E;inversion E;subst next_memory;exists (S fuel);exact Eloop.
Qed.

(** The top-level entry point retains its existing signature. *)
Theorem serial_void_loop_evaluation : forall fuel iw cfg context lower upper step induction body env memory bound final,
  check_execution_context iw context=Returned tt ->
  env lower=Some (ScalarBinding (Bits Index 0)) -> env upper=Some (ScalarBinding (Bits Index bound)) ->
  env step=Some (ScalarBinding (Bits Index 1)) -> 0<=bound<scalar_half iw Index ->
  eval_region_in_context fuel iw cfg context ReturnExit [] (iteration_loop_region lower upper step induction body) env memory=Returned ([],final) ->
  exists body_fuel,run_runtime_for body_fuel iw []
    (loop_region_body iw (iteration_parent env) induction [] [] body (eval_region_in_context body_fuel iw cfg context))
    0 bound 1 [] memory=Returned ([],final).
Proof. intros;eapply serial_empty_loop_evaluation;eassumption. Qed.
