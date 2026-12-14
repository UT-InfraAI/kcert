(** * Pointwise SSA agreement without an extensionality axiom.
    Complete execution transports through fresh bindings, branches, and typed
    loops. The relation includes absent bindings and exact floating bits. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeMemory RuntimeStructured MixedOperands StructuredIR RegionEquivalence.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import rewrite.SequenceScheduling.
Import ListNotations.
Definition environments_agree (first second:runtime_environment) := forall id,first id=second id.
Lemma environments_agree_refl : forall env,environments_agree env env.
Proof. intros env id;reflexivity. Qed.
Lemma environments_agree_sym : forall first second,environments_agree first second -> environments_agree second first.
Proof. intros first second H id;symmetry;apply H. Qed.
Lemma agree_lookup_scalar : forall first second id,environments_agree first second -> lookup_scalar first id=lookup_scalar second id.
Proof. intros;unfold lookup_scalar;rewrite H;reflexivity. Qed.
Lemma agree_lookup_binding : forall first second id,environments_agree first second -> lookup_binding first id=lookup_binding second id.
Proof. intros;unfold lookup_binding;rewrite H;reflexivity. Qed.
Lemma agree_lookup_view : forall first second id,environments_agree first second -> lookup_runtime_view first id=lookup_runtime_view second id.
Proof. intros;unfold lookup_runtime_view;rewrite H;reflexivity. Qed.
Lemma agree_lookup_scalars : forall ids first second,environments_agree first second -> lookup_scalars first ids=lookup_scalars second ids.
Proof. induction ids;intros;cbn [lookup_scalars];[reflexivity|rewrite H,(IHids _ _ H);reflexivity]. Qed.
Lemma agree_lookup_bindings : forall ids first second,environments_agree first second -> lookup_bindings first ids=lookup_bindings second ids.
Proof. induction ids;intros;cbn [lookup_bindings];[reflexivity|rewrite H,(IHids _ _ H);reflexivity]. Qed.
Lemma agree_index_operands : forall operands iw first second,environments_agree first second ->
  resolve_index_operands iw first operands=resolve_index_operands iw second operands.
Proof.
  induction operands as [|[value|id] rest IH];intros iw first second H;cbn [resolve_index_operands resolve_index_operand];
    try rewrite H;rewrite ?(IH iw first second H);reflexivity.
Qed.
Theorem agree_bind_fresh : forall first second id value local,
  environments_agree first second -> bind_fresh first id value=Returned local ->
  exists after,bind_fresh second id value=Returned after /\ environments_agree local after.
Proof.
  intros first second id value local H E;unfold bind_fresh in E.
  destruct (first id) eqn:Ef;[discriminate|];inversion E;subst local.
  exists (fun other=>if Nat.eqb other id then Some value else second other);split.
  - unfold bind_fresh;rewrite <-(H id),Ef;reflexivity.
  - intros other;destruct (Nat.eqb other id);[reflexivity|apply H].
Qed.
Theorem agree_bind_runtime_values : forall ids first second values local,
  environments_agree first second -> bind_runtime_values first ids values=Returned local ->
  exists after,bind_runtime_values second ids values=Returned after /\ environments_agree local after.
Proof.
  induction ids as [|id ids IH];intros first second [|value values] local H E;cbn [bind_runtime_values] in E|-*;try discriminate.
  - inversion E;subst;exists second;auto.
  - destruct (bind_fresh first id value) as [middle|reason| |reason|reason] eqn:Eb;cbn [bind_execution] in E;try discriminate.
    destruct (agree_bind_fresh _ _ _ _ _ H Eb) as [next [En Hn]];rewrite En;cbn [bind_execution];eapply IH;eassumption.
Qed.
Theorem agree_bind_instruction_results : forall ids first second outcome local final,
  environments_agree first second -> bind_instruction_results first ids outcome=Returned (local,final) ->
  exists after,bind_instruction_results second ids outcome=Returned (after,final) /\ environments_agree local after.
Proof.
  intros ids first second outcome local final H E;unfold bind_instruction_results in E|-*.
  destruct outcome as [[values memory]|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
  destruct (bind_runtime_values first ids values) as [next|reason| |reason|reason] eqn:Eb;cbn [bind_execution] in E;try discriminate.
  inversion E;subst;destruct (agree_bind_runtime_values _ _ _ _ _ H Eb) as [after [Ea Ha]];exists after;rewrite Ea;auto.
Qed.
Definition agreeing_region_runners (first second:region_runner) := forall expected types body env other memory values final,
  environments_agree env other -> first expected types body env memory=Returned (values,final) ->
  second expected types body other memory=Returned (values,final).

Theorem agreeing_instruction_complete : forall iw cfg context fuel first_run second_run instruction first second memory local final,
  environments_agree first second -> agreeing_region_runners first_run second_run ->
  eval_instruction_in_context iw cfg context fuel first_run instruction first memory=Returned (local,final) ->
  exists after,eval_instruction_in_context iw cfg context fuel second_run instruction second memory=Returned (after,final) /\
    environments_agree local after.
Proof.
  intros iw cfg context fuel first_run second_run instruction first second memory local final Henv Hrun E.
  destruct instruction;
    unfold eval_instruction_in_context in E|-*;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
  all:try (destruct context;[discriminate|]).
  all:unfold bind_binding_result,eval_runtime_view_cast,eval_runtime_view_subview in E|-*.
  all:match goal with Henv:environments_agree ?first ?second |- _=>repeat match goal with
    | |- context [lookup_scalar second ?id]=>rewrite <-(agree_lookup_scalar first second id Henv)
    | |- context [lookup_binding second ?id]=>rewrite <-(agree_lookup_binding first second id Henv)
    | |- context [lookup_runtime_view second ?id]=>rewrite <-(agree_lookup_view first second id Henv)
    | |- context [lookup_scalars second ?ids]=>rewrite <-(agree_lookup_scalars ids first second Henv)
    | |- context [lookup_bindings second ?ids]=>rewrite <-(agree_lookup_bindings ids first second Henv)
    | |- context [resolve_index_operands ?iw second ?ops]=>rewrite <-(agree_index_operands ops iw first second Henv)
    end end.
  all:try (repeat match type of E with
    | context [bind_execution ?outcome _]=>
        lazymatch outcome with
        | bind_fresh _ _ _=>fail
        | bind_runtime_values _ _ _=>fail
        | _=>let payload:=fresh "payload" in let reason:=fresh "reason" in let equation:=fresh "Epart" in
          destruct outcome as [payload|reason| |reason|reason] eqn:equation;cbn [bind_execution] in E|-*;try discriminate end
    end;
    try solve [inversion E;subst;exists second;auto];
    match type of E with
      | context [bind_fresh ?base ?id ?value]=>
        destruct (bind_fresh first id value) as [next|reason| |reason|reason] eqn:Eb;cbn [bind_execution] in E;try discriminate;
        inversion E;subst;destruct (agree_bind_fresh _ _ _ _ _ Henv Eb) as [after [Ea Ha]];
        exists after;rewrite Ea;auto
    end).
  - (* Conditional results are bound in the parent environment. *)
    destruct (lookup_scalar first condition) as [value|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
    unfold bind_instruction_results,eval_runtime_if,eval_typed_if in E|-*.
    destruct (scalar_arguments_check iw [Integer W1] [value]);[|discriminate].
    destruct value as [ty bits|ty];[|discriminate].
    destruct (bits=?0)%Z;unfold check_typed_region_result in E|-*.
    all:match type of E with
      | context [?runner YieldExit ?ts ?body ?base ?initial_memory]=>
        destruct (runner YieldExit ts body first memory) as [[values state]|reason| |reason|reason] eqn:Ebranch;
        cbn [bind_execution] in E;try discriminate;
        rewrite (Hrun YieldExit ts body first second memory values state Henv Ebranch);cbn [bind_execution]
      end.
    all:destruct (runtime_arguments_check iw types values);cbn [bind_execution] in E|-*;[|discriminate].
    all:destruct (bind_runtime_values first results values) as [next|reason| |reason|reason] eqn:Eb;
      cbn [bind_execution] in E;try discriminate;inversion E;subst;
      destruct (agree_bind_runtime_values _ _ _ _ _ Henv Eb) as [after [Ea Ha]];exists after;rewrite Ea;auto.
  - (* Typed loop bodies use pointwise agreement for their local bindings. *)
    destruct (lookup_scalar first lower) as [lo|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_scalar first upper) as [hi|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_scalar first step) as [delta|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_bindings first initial) as [values|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));[|discriminate].
    unfold eval_runtime_for,eval_typed_for in E|-*.
    destruct (scalar_arguments_check iw [Index;Index;Index] [lo;hi;delta] && runtime_arguments_check iw types values);[|discriminate].
    destruct lo,hi,delta;try discriminate.
    destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
    destruct (run_typed_for fuel iw (runtime_arguments_check iw types) _ _ _ _ _ memory) as [[out state]|reason| |reason|reason] eqn:Eloop;
      try (unfold bind_instruction_results in E;cbn [bind_execution] in E;discriminate).
    assert (Enext:run_typed_for fuel iw (runtime_arguments_check iw types)
      (fun index carried state=>bind_execution (bind_runtime_values second (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
        (fun after=>second_run YieldExit types body after state))
      (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) values memory=Returned (out,state)).
    { eapply scheduling_run_typed_for_complete with (first:=fun index carried state=>
        bind_execution (bind_runtime_values first (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
          (fun after=>first_run YieldExit types body after state));[|exact Eloop].
      intros index carried current returned finalstate Eb.
      destruct (bind_runtime_values first (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
        as [bound|reason| |reason|reason] eqn:Ebind;cbn [bind_execution] in Eb|-*;try discriminate.
      destruct (agree_bind_runtime_values _ _ _ _ _ Henv Ebind) as [mapped [Em Hm]];rewrite Em;cbn [bind_execution];eapply Hrun;eassumption. }
    rewrite Enext;eapply agree_bind_instruction_results;[exact Henv|exact E].
Qed.

Theorem agreeing_region_complete : forall fuel iw cfg context expected types body first second memory values final,
  environments_agree first second ->
  eval_region_in_context fuel iw cfg context expected types body first memory=Returned (values,final) ->
  eval_region_in_context fuel iw cfg context expected types body second memory=Returned (values,final).
Proof.
  induction fuel as [|fuel IH];intros iw cfg context expected types body first second memory values final Henv E;
    cbn [eval_region_in_context] in E|-*;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
  destruct body as [kind ids|instruction following].
  - rewrite <-(agree_lookup_bindings ids first second Henv);exact E.
  - destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction first memory)
      as [[local state]|reason| |reason|reason] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
    destruct (agreeing_instruction_complete iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (eval_region_in_context fuel iw cfg context) instruction first second memory local state Henv
      ltac:(intros e ts b f s m vs n Ha Er;eapply IH;eassumption) Ehead) as [after [Ea Ha]].
    rewrite Ea;cbn [bind_execution];eapply IH;eassumption.
Qed.
