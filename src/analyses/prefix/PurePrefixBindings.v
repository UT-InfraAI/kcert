(** * Successful pure SSA prefixes retain the exact value of each operation.
    Later fresh bindings preserve its operands and result. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix memory.StoreScheduling mapping.RectangularPrefixBindings.
Import ListNotations.
Theorem pure_prefix_scalar_binding : forall prefix iw context first final result operation operands args value,
  In (ScalarInstruction result operation operands) prefix ->
  eval_pure_prefix iw context prefix first=Returned final ->
  lookup_scalars final operands=Returned args -> eval_scalar iw operation args=Returned value ->
  final result=Some (ScalarBinding value).
Proof.
  induction prefix as [|instruction following IH];intros iw context first final result operation operands args value Hin E Eargs Evalue;
    [contradiction|].
  cbn [eval_pure_prefix] in E;destruct (eval_pure_instruction _ _ _ first) as [local|r| |r|r] eqn:Elocal;
    cbn [bind_execution] in E;try discriminate.
  pose proof (pure_instruction_preserves_existing _ _ _ _ _ Elocal) as Hpreserves.
  destruct Hin as [Ehead|Hin];[subst instruction|eapply IH;eassumption].
  unfold eval_pure_instruction in Elocal;destruct (check_execution_context _ _) as [[]|r| |r|r];
    cbn [bind_execution] in Elocal;try discriminate.
  destruct (lookup_scalars first operands) as [actual|r| |r|r] eqn:Eactual;
    cbn [bind_execution] in Elocal;try discriminate.
  assert (Efinal:lookup_scalars final operands=Returned actual).
  { eapply existing_scalars_lookup;[|exact Eactual].
    intros id binding Hbinding;eapply pure_prefix_preserves_existing;[exact E|].
    apply Hpreserves;exact Hbinding. }
  rewrite Eargs in Efinal;inversion Efinal;subst actual.
  rewrite Evalue in Elocal;cbn [bind_execution] in Elocal.
  eapply pure_prefix_preserves_existing;[exact E|eapply bind_fresh_lookup;exact Elocal].
Qed.
Theorem pure_prefix_identity_binding : forall prefix iw limits context first final kind result,
  check_execution_context iw (PhysicalContext limits context)=Returned tt ->
  In (generated_identity_instruction kind result) prefix ->
  eval_pure_prefix iw (PhysicalContext limits context) prefix first=Returned final ->
  final result=Some (ScalarBinding (Bits Index (gpu_identity_value context kind AxisX))).
Proof.
  induction prefix as [|instruction following IH];intros iw limits context first final kind result Hcontext Hin E;
    [contradiction|].
  cbn [eval_pure_prefix] in E;destruct (eval_pure_instruction _ _ _ first) as [local|r| |r|r] eqn:Elocal;
    cbn [bind_execution] in E;try discriminate.
  destruct Hin as [Ehead|Hin];[subst instruction|eapply IH;eassumption].
  rewrite (generated_identity_pure_exact _ _ _ _ _ _ Hcontext) in Elocal.
  eapply pure_prefix_preserves_existing;[exact E|eapply bind_fresh_lookup;exact Elocal].
Qed.
