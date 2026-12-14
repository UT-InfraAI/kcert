(** * Caller bindings across structured instructions.
    Fresh SSA results preserve every existing binding. Structured results are
    bound in the saved caller environment after the local body returns. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.IterationFootprints.
Import ListNotations.

Theorem bind_runtime_values_preserves_existing : forall ids env values next,
  bind_runtime_values env ids values=Returned next -> existing_bindings_preserved env next.
Proof.
  induction ids as [|id ids IH];intros env [|value values] next E;cbn in E;try discriminate.
  - inversion E;subst;intros other held H;exact H.
  - destruct (bind_fresh env id value) as [local|reason| |reason|reason] eqn:Ebind;
      cbn [bind_execution] in E;try discriminate.
    intros other held H;eapply IH;[exact E|].
    eapply bind_fresh_preserves_existing;[exact Ebind|exact H].
Qed.
Theorem bind_binding_result_preserves_existing : forall env id outcome memory local final,
  bind_binding_result env id outcome memory=Returned (local,final) -> existing_bindings_preserved env local.
Proof.
  intros env id outcome memory local final E;unfold bind_binding_result in E.
  destruct outcome as [value|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (bind_fresh env id value) as [next|reason| |reason|reason] eqn:Ebind;
    cbn [bind_execution] in E;try discriminate.
  inversion E;subst;eapply bind_fresh_preserves_existing;exact Ebind.
Qed.
Theorem bind_instruction_results_preserves_existing : forall env ids outcome local final,
  bind_instruction_results env ids outcome=Returned (local,final) -> existing_bindings_preserved env local.
Proof.
  intros env ids outcome local final E;unfold bind_instruction_results in E.
  destruct outcome as [[values memory]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (bind_runtime_values env ids values) as [next|reason| |reason|reason] eqn:Ebind;
    cbn [bind_execution] in E;try discriminate.
  inversion E;subst;eapply bind_runtime_values_preserves_existing;exact Ebind.
Qed.

Theorem structured_instruction_preserves_existing : forall iw cfg context fuel run instruction env memory local final,
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  existing_bindings_preserved env local.
Proof.
  intros iw cfg context fuel run instruction env memory local final E.
  destruct instruction;unfold eval_instruction_in_context in E;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];
    cbn [bind_execution] in E;try discriminate.
  all:try (eapply bind_binding_result_preserves_existing;exact E).
  all:try (destruct context;[discriminate|]).
  all:repeat match type of E with
    | context [bind_execution ?outcome _]=>let value:=fresh "value" in let reason:=fresh "reason" in let equation:=fresh "Epart" in
      destruct outcome as [value|reason| |reason|reason] eqn:equation;cbn [bind_execution] in E;try discriminate end.
  all:try (eapply bind_instruction_results_preserves_existing;exact E).
  all:try (destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));
    [eapply bind_instruction_results_preserves_existing;exact E|discriminate]).
  all:inversion E;subst;intros other held H;try exact H.
  all:eapply bind_fresh_preserves_existing;eassumption.
Qed.
