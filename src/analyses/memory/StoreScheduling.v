(** * Move a completed store across memory-independent SSA computation.
    Existing bindings supply the store's operands in both schedules.
    The conclusion retains exact memory and the same final environment. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.IterationFootprints prefix.PurePrefix.
Import ListNotations.

Theorem existing_scalar_lookup : forall first second id value,
  existing_bindings_preserved first second -> lookup_scalar first id=Returned value ->
  lookup_scalar second id=Returned value.
Proof.
  intros first second id value Hframe E;unfold lookup_scalar in E |- *.
  destruct (first id) as [[scalar|view|floating|format view]|] eqn:Ebinding;try discriminate.
  rewrite (Hframe _ _ Ebinding);exact E.
Qed.
Theorem existing_scalars_lookup : forall ids first second values,
  existing_bindings_preserved first second -> lookup_scalars first ids=Returned values ->
  lookup_scalars second ids=Returned values.
Proof.
  induction ids as [|id ids IH];intros first second values Hframe E;cbn [lookup_scalars] in E |- *.
  - exact E.
  - destruct (first id) as [[scalar|view|floating|format view]|] eqn:Ebinding;try discriminate.
    destruct (lookup_scalars first ids) as [tail|r| |r|r] eqn:Etail;cbn [bind_execution] in E;try discriminate.
    rewrite (Hframe _ _ Ebinding),(IH _ _ _ Hframe Etail);exact E.
Qed.
Theorem existing_binding_lookup : forall first second id value,
  existing_bindings_preserved first second -> lookup_binding first id=Returned value ->
  lookup_binding second id=Returned value.
Proof.
  intros first second id value Hframe E;unfold lookup_binding in E |- *.
  destruct (first id) as [[scalar|view|floating|format view]|] eqn:Ebinding;try discriminate;
    rewrite (Hframe _ _ Ebinding);exact E.
Qed.
Theorem existing_view_lookup : forall first second id value,
  existing_bindings_preserved first second -> lookup_runtime_view first id=Returned value ->
  lookup_runtime_view second id=Returned value.
Proof.
  intros first second id value Hframe E;unfold lookup_runtime_view in E |- *.
  destruct (first id) as [[scalar|view|floating|format view]|] eqn:Ebinding;try discriminate;
    rewrite (Hframe _ _ Ebinding);exact E.
Qed.
Theorem completed_store_existing_environment : forall iw cfg context fuel run view value indices env memory local final,
  existing_bindings_preserved env local ->
  eval_instruction_in_context iw cfg context fuel run (StoreInstruction view value indices) env memory=Returned (env,final) ->
  eval_instruction_in_context iw cfg context fuel run (StoreInstruction view value indices) local memory=Returned (local,final).
Proof.
  intros iw cfg context fuel run view value indices env memory local final Hframe E.
  unfold eval_instruction_in_context in E |- *.
  destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution] in E |- *;try discriminate.
  destruct (lookup_runtime_view env view) as [descriptor|r| |r|r] eqn:Eview;cbn [bind_execution] in E;try discriminate.
  destruct (lookup_binding env value) as [stored|r| |r|r] eqn:Evalue;cbn [bind_execution] in E;try discriminate.
  destruct (lookup_scalars env indices) as [arguments|r| |r|r] eqn:Eindices;cbn [bind_execution] in E;try discriminate.
  rewrite (existing_view_lookup _ _ _ _ Hframe Eview),(existing_binding_lookup _ _ _ _ Hframe Evalue),
    (existing_scalars_lookup _ _ _ _ Hframe Eindices).
  cbn [bind_execution].
  destruct (eval_runtime_memref_store iw cfg (execution_access_context context) memory descriptor arguments stored)
    as [state|r| |r|r];cbn [bind_execution] in E |- *;try discriminate.
  inversion E;reflexivity.
Qed.
Theorem completed_store_environment : forall iw cfg context fuel run view value indices env memory local final,
  eval_instruction_in_context iw cfg context fuel run (StoreInstruction view value indices) env memory=Returned (local,final) -> local=env.
Proof.
  intros iw cfg context fuel run view value indices env memory local final E.
  unfold eval_instruction_in_context in E.
  repeat match type of E with
    | context [bind_execution ?outcome _]=>let payload:=fresh "payload" in let reason:=fresh "reason" in
      destruct outcome as [payload|reason| |reason|reason];cbn [bind_execution] in E;try discriminate end.
  inversion E;reflexivity.
Qed.
Theorem store_pure_instruction_movement : forall iw cfg context fuel run view value indices instruction
    env memory stored local final,
  pure_prefix_instruction instruction=true ->
  eval_instruction_in_context iw cfg context fuel run (StoreInstruction view value indices) env memory=Returned (env,stored) ->
  eval_instruction_in_context iw cfg context fuel run instruction env stored=Returned (local,final) ->
  final=stored /\
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,memory) /\
  eval_instruction_in_context iw cfg context fuel run (StoreInstruction view value indices) local memory=Returned (local,stored).
Proof.
  intros iw cfg context fuel run view value indices instruction env memory stored local final Hpure Estore Epure.
  rewrite (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hpure) in Epure.
  destruct (eval_pure_instruction iw context instruction env) as [after|r| |r|r] eqn:Eafter;
    cbn [bind_execution] in Epure;try discriminate.
  inversion Epure;subst after final;split;[reflexivity|];split.
  - rewrite (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hpure),Eafter;reflexivity.
  - eapply completed_store_existing_environment;[eapply pure_instruction_preserves_existing;exact Eafter|exact Estore].
Qed.
