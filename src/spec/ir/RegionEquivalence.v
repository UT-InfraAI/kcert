(** * Compositional semantic equality for primitive and loop AST rewrites.
    Equality is pointwise over interpreter inputs and does not use an
    extensionality axiom. Failed executions also remain equal. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes Structured
  RuntimeStructured StructuredIR LoopTotality.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
Import ListNotations.

Lemma primitive_runner_independent : forall instruction iw cfg context fuel first second env memory,
  primitive_instruction instruction=true ->
  eval_instruction_in_context iw cfg context fuel first instruction env memory=
  eval_instruction_in_context iw cfg context fuel second instruction env memory.
Proof. intros instruction;destruct instruction;intros;cbn [primitive_instruction] in H;try discriminate;reflexivity. Qed.

Theorem for_body_equivalent : forall iw cfg context fuel first second lower upper step induction arguments initial results types
  first_body second_body env memory,
  (forall local state,first YieldExit types first_body local state=second YieldExit types second_body local state) ->
  eval_instruction_in_context iw cfg context fuel first
    (ForInstruction lower upper step induction arguments initial results types first_body) env memory=
  eval_instruction_in_context iw cfg context fuel second
    (ForInstruction lower upper step induction arguments initial results types second_body) env memory.
Proof.
  intros iw cfg context fuel first second lower upper step induction arguments initial results types first_body second_body env memory Hbody.
  unfold eval_instruction_in_context.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
  destruct (lookup_scalar env lower) as [lo|reason| |reason|reason];cbn [bind_execution];try reflexivity.
  destruct (lookup_scalar env upper) as [hi|reason| |reason|reason];cbn [bind_execution];try reflexivity.
  destruct (lookup_scalar env step) as [delta|reason| |reason|reason];cbn [bind_execution];try reflexivity.
  destruct (lookup_bindings env initial) as [values|reason| |reason|reason];cbn [bind_execution];try reflexivity.
  destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));[|reflexivity].
  assert (Hrunners:forall index carried state,
    bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
      (fun local=>first YieldExit types first_body local state)=
    bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
      (fun local=>second YieldExit types second_body local state)).
  { intros;destruct (bind_runtime_values _ _ _) as [local|reason| |reason|reason];cbn [bind_execution];try reflexivity;apply Hbody. }
  unfold eval_runtime_for,eval_typed_for.
  destruct (scalar_arguments_check iw [Index;Index;Index] [lo;hi;delta] && runtime_arguments_check iw types values);[|reflexivity].
  destruct lo,hi,delta;try reflexivity.
  destruct (0 <? signed_bits iw Index bits1)%Z;[|reflexivity].
  rewrite (run_typed_for_extensional runtime_binding fuel iw (runtime_arguments_check iw types) _ _
    (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) values memory Hrunners).
  reflexivity.
Qed.

Inductive regions_equivalent : structured_region->structured_region->Prop :=
  | EquivalentEnd : forall kind values,regions_equivalent (RegionEnd kind values) (RegionEnd kind values)
  | EquivalentPrimitive : forall first second following next,
      primitive_instruction first=true -> primitive_instruction second=true ->
      (forall iw cfg context fuel run env memory,eval_instruction_in_context iw cfg context fuel run first env memory=
        eval_instruction_in_context iw cfg context fuel run second env memory) ->
      regions_equivalent following next -> regions_equivalent (RegionDo first following) (RegionDo second next)
  | EquivalentFor : forall lower upper step induction arguments initial results types first_body second_body following next,
      regions_equivalent first_body second_body -> regions_equivalent following next ->
      regions_equivalent (RegionDo (ForInstruction lower upper step induction arguments initial results types first_body) following)
        (RegionDo (ForInstruction lower upper step induction arguments initial results types second_body) next).

Theorem equivalent_regions_execute_identically : forall fuel first second,
  regions_equivalent first second -> forall iw cfg context expected types env memory,
  eval_region_in_context fuel iw cfg context expected types first env memory=
  eval_region_in_context fuel iw cfg context expected types second env memory.
Proof.
  induction fuel as [|fuel IH];intros first second H iw cfg context expected types env memory;[reflexivity|].
  destruct H as [kind values|first second following next Hfirst Hsecond Hequivalent Hfollowing|
    lower upper step induction arguments initial results looptypes first_body second_body following next Hbody Hfollowing];
    [reflexivity| |];cbn [eval_region_in_context];
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Econtext;
    cbn [bind_execution];try reflexivity.
  - rewrite (Hequivalent iw cfg context fuel (eval_region_in_context fuel iw cfg context) env memory).
    destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local state]|reason| |reason|reason];
      cbn [bind_execution];try reflexivity;eapply IH;eassumption.
  - rewrite (for_body_equivalent iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (eval_region_in_context fuel iw cfg context) lower upper step induction arguments initial results looptypes
      first_body second_body env memory ltac:(intros;eapply IH;eassumption)).
    destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local state]|reason| |reason|reason];
      cbn [bind_execution];try reflexivity;eapply IH;eassumption.
Qed.
