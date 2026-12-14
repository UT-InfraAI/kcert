(** * Source evidence for a readonly setup followed by a unit-step loop.
    The proof extracts the setup and loop effects from the source evaluator.
    Existing loop bounds retain their bindings through the setup. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadCorrespondence.
From Kcert.Analyses Require Import execution.IterationControl readonly.ReadonlySetup correspondence.SerialLoopEvaluation.
Import ListNotations.
Open Scope Z_scope.
Theorem serial_readonly_loop_evaluation : forall instructions fuel iw cfg context expected lower upper step induction body env memory bound final,
  check_execution_context iw context=Returned tt -> forallb readonly_setup_instructionb instructions=true ->
  env lower=Some (ScalarBinding (Bits Index 0)) -> env upper=Some (ScalarBinding (Bits Index bound)) ->
  env step=Some (ScalarBinding (Bits Index 1)) -> 0<=bound<scalar_half iw Index ->
  eval_region_in_context fuel iw cfg context expected []
    (fold_right RegionDo (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd expected [])) instructions)
    env memory=Returned ([],final) ->
  exists local body_fuel,eval_readonly_setup iw cfg context instructions env memory=Returned (local,memory) /\
    run_runtime_for body_fuel iw []
      (loop_region_body iw (iteration_parent local) induction [] [] body (eval_region_in_context body_fuel iw cfg context))
      0 bound 1 [] memory=Returned ([],final).
Proof.
  intros instructions fuel iw cfg context expected lower upper step induction body env memory bound final
    Hcontext Hread Hlower Hupper Hstep Hbound E.
  destruct (readonly_setup_source_prefix instructions iw cfg context fuel expected [] _ env memory [] final Hcontext Hread E)
    as [local [remaining [Esetup Eloop]]].
  pose proof (readonly_setup_preserves_existing instructions iw cfg context env memory local memory Hread Esetup) as Hbindings.
  destruct (serial_empty_loop_evaluation remaining iw cfg context expected lower upper step induction body local memory bound final
    Hcontext (Hbindings _ _ Hlower) (Hbindings _ _ Hupper) (Hbindings _ _ Hstep) Hbound Eloop) as [body_fuel Ebody].
  exists local,body_fuel;auto.
Qed.
