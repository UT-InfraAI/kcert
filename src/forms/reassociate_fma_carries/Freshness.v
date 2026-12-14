(** * A completed instruction finds its result identities unbound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.prefix Require Import PrefixExecution.
Import ListNotations.

Lemma bind_fresh_unbound : forall env id value next,bind_fresh env id value=Returned next -> env id=None.
Proof. intros env id value next H;unfold bind_fresh in H;destruct (env id);[discriminate|reflexivity]. Qed.
Lemma bind_runtime_values_unbound : forall ids env values next,
  bind_runtime_values env ids values=Returned next -> forall id,In id ids -> env id=None.
Proof.
  induction ids as [|head tail IH];intros env [|value values] next Bind id Inside;cbn in Bind;try discriminate;[contradiction|].
  destruct (bind_fresh env head value) as [middle| | | |] eqn:Fresh;cbn [bind_execution] in Bind;try discriminate.
  destruct Inside as [<-|Inside];[eapply bind_fresh_unbound;exact Fresh|].
  pose proof (IH middle values next Bind id Inside) as Middle.
  destruct (env id) as [held|] eqn:Held;[|reflexivity].
  rewrite (bind_fresh_preserves_existing env head value middle Fresh id held Held) in Middle;discriminate.
Qed.
Theorem instruction_results_unbound : forall iw cfg context fuel run instruction env memory local final,
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  forall id,In id (instruction_result_ids instruction) -> env id=None.
Proof.
  intros iw cfg context fuel run instruction env memory local final Run id Inside.
  destruct instruction;cbn [instruction_result_ids] in Inside;try contradiction;
    unfold eval_instruction_in_context in Run;unfold bind_binding_result in Run;
    destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Run;try discriminate.
  all:try (destruct Inside as [<-|[]]).
  all:try (destruct context;[discriminate|]).
  all:repeat match type of Run with
    | context [bind_execution ?outcome _]=>let v:=fresh "v" in let E:=fresh "E" in
      destruct outcome as [v| | | |] eqn:E;cbn [bind_execution] in Run;try discriminate end.
  all:try (eapply bind_fresh_unbound;eassumption).
  all:try (unfold bind_binding_result in Run;
    match type of Run with context [bind_execution ?outcome _]=>destruct outcome;cbn [bind_execution] in Run;try discriminate end;
    eapply bind_fresh_unbound;eassumption).
  all:try (unfold bind_instruction_results in Run;
    match type of Run with context [bind_execution ?outcome _]=>destruct outcome as [[vs m]| | | |];cbn [bind_execution] in Run;try discriminate end;
    match type of Run with context [bind_runtime_values ?e ?ids ?vals]=>
      destruct (bind_runtime_values e ids vals) eqn:B;cbn [bind_execution] in Run;try discriminate;
      eapply bind_runtime_values_unbound;[exact B|exact Inside] end).
  all:try (match type of Run with context [if ?c then _ else _]=>destruct c;[|discriminate] end;unfold bind_instruction_results in Run;
    match type of Run with context [bind_execution ?outcome _]=>destruct outcome as [[vs m]| | | |];cbn [bind_execution] in Run;try discriminate end;
    match type of Run with context [bind_runtime_values ?e ?ids ?vals]=>
      destruct (bind_runtime_values e ids vals) eqn:B;cbn [bind_execution] in Run;try discriminate;
      eapply bind_runtime_values_unbound;[exact B|exact Inside] end).
Qed.
Theorem prefix_results_unbound : forall instructions fuel iw cfg context env memory remaining local final,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
  forall id,In id (runtime_prefix_result_ids instructions) -> env id=None.
Proof.
  induction instructions as [|instruction following IH];intros fuel iw cfg context env memory remaining local final Run id Inside;
    cbn [runtime_prefix_result_ids flat_map] in Inside;[contradiction|].
  cbn [eval_instruction_prefix] in Run.
  destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Run;try discriminate.
  destruct fuel as [|fuel];[discriminate|].
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
    as [[next state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
  apply in_app_or in Inside as [Head|Tail];[eapply instruction_results_unbound;eassumption|].
  pose proof (IH _ _ _ _ _ _ _ _ _ Run id Tail) as Next.
  destruct (env id) as [held|] eqn:Held;[|reflexivity].
  rewrite (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Step id held Held) in Next;discriminate.
Qed.
