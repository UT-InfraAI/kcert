(** Exact structured execution needs agreement only on its checked identities.
    The rule covers reads, definitions, nested binders, and region results. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeMemory RuntimeStructured MixedOperands StructuredIR RegionEquivalence.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import rewrite.SequenceScheduling execution.BoundedStructured scheduling.ScopedIdentityAgreement.
Import ListNotations.
Lemma scoped_index_operands : forall operands scope iw first second,
  environments_agree_in_scope scope first second -> identities_in_scope scope (dynamic_index_identities operands) ->
  resolve_index_operands iw first operands=resolve_index_operands iw second operands.
Proof.
  induction operands as [|[value|id] rest IH];intros scope iw first second Henv Hids;
    cbn [dynamic_index_identities] in Hids;cbn [resolve_index_operands resolve_index_operand].
  - reflexivity.
  - rewrite (IH scope iw first second Henv Hids);reflexivity.
  - inversion Hids as [|? ? Hid Hrest];subst.
    rewrite (Henv id Hid),(IH scope iw first second Henv Hrest);reflexivity.
Qed.
Theorem scoped_bind_runtime_values : forall ids scope first second values local,
  environments_agree_in_scope scope first second -> identities_in_scope scope ids -> bind_runtime_values first ids values=Returned local ->
  exists after,bind_runtime_values second ids values=Returned after /\ environments_agree_in_scope scope local after.
Proof.
  induction ids as [|id ids IH];intros scope first second [|value values] local H Hids E;cbn [bind_runtime_values] in E|-*;try discriminate.
  - inversion E;subst;exists second;auto.
  - destruct (bind_fresh first id value) as [middle|reason| |reason|reason] eqn:Eb;cbn [bind_execution] in E;try discriminate.
    inversion Hids as [|? ? Hid Hrest];subst;destruct (scoped_bind_fresh _ _ _ _ _ _ H Hid Eb) as [next [En Hn]];rewrite En;cbn [bind_execution];eapply IH;eassumption.
Qed.
Theorem scoped_bind_instruction_results : forall ids scope first second outcome local final,
  environments_agree_in_scope scope first second -> identities_in_scope scope ids -> bind_instruction_results first ids outcome=Returned (local,final) ->
  exists after,bind_instruction_results second ids outcome=Returned (after,final) /\ environments_agree_in_scope scope local after.
Proof.
  intros ids scope first second outcome local final H Hids E;unfold bind_instruction_results in E|-*.
  destruct outcome as [[values memory]|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
  destruct (bind_runtime_values first ids values) as [next|reason| |reason|reason] eqn:Eb;cbn [bind_execution] in E;try discriminate.
  inversion E;subst;destruct (scoped_bind_runtime_values _ _ _ _ _ _ H Hids Eb) as [after [Ea Ha]];exists after;rewrite Ea;auto.
Qed.
Definition scoped_region_runners scope (first second:region_runner) := forall expected types body env other memory values final,
  scoped_structured_region scope body -> environments_agree_in_scope scope env other -> first expected types body env memory=Returned (values,final) ->
  second expected types body other memory=Returned (values,final).

Theorem scoped_instruction_complete : forall scope iw cfg context fuel first_run second_run instruction first second memory local final,
  scoped_structured_instruction scope instruction -> environments_agree_in_scope scope first second -> scoped_region_runners scope first_run second_run ->
  eval_instruction_in_context iw cfg context fuel first_run instruction first memory=Returned (local,final) ->
  exists after,eval_instruction_in_context iw cfg context fuel second_run instruction second memory=Returned (after,final) /\
    environments_agree_in_scope scope local after.
Proof.
  intros scope iw cfg context fuel first_run second_run instruction first second memory local final Hscopes Henv Hrun E.
  destruct instruction;
    unfold eval_instruction_in_context in E|-*;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
  all:unfold scoped_structured_instruction,identities_in_scope in Hscopes;
    cbn [structured_instruction_identities] in Hscopes;
    repeat rewrite Forall_app in Hscopes;
    repeat match goal with
      | H:_ /\ _ |- _=>destruct H
      | H:Forall _ (_++_) |- _=>apply Forall_app in H as [? ?]
      | H:Forall _ (_::_) |- _=>inversion H;clear H;subst
    end.
  all:try (destruct context;[discriminate|]).
  all:unfold bind_binding_result,eval_runtime_view_cast,eval_runtime_view_subview in E|-*.
  all:match goal with Henv:environments_agree_in_scope ?cutoff ?first ?second |- _=>repeat match goal with
    | |- context [lookup_scalar second ?id]=>rewrite <-(scoped_lookup_scalar cutoff first second id Henv ltac:(assumption))
    | |- context [lookup_binding second ?id]=>rewrite <-(scoped_lookup_binding cutoff first second id Henv ltac:(assumption))
    | |- context [lookup_runtime_view second ?id]=>rewrite <-(scoped_lookup_view cutoff first second id Henv ltac:(assumption))
    | |- context [lookup_scalars second ?ids]=>rewrite <-(scoped_lookup_scalars ids cutoff first second Henv ltac:(assumption))
    | |- context [lookup_bindings second ?ids]=>rewrite <-(scoped_lookup_bindings ids cutoff first second Henv ltac:(assumption))
    | |- context [resolve_index_operands ?iw second ?ops]=>rewrite <-(scoped_index_operands ops cutoff iw first second Henv ltac:(assumption))
    end end.
  all:try solve [repeat match type of E with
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
        destruct (bind_fresh base id value) as [next|reason| |reason|reason] eqn:Eb;cbn [bind_execution] in E;try discriminate;
        inversion E;subst;
        match goal with Henv:environments_agree_in_scope ?cutoff ?original ?other |- _=>
          destruct (scoped_bind_fresh cutoff original other id value _ Henv ltac:(assumption) Eb) as [after [Ea Ha]] end;
        exists after;rewrite Ea;auto
    end].
  - (* Conditional results are scope in the parent environment. *)
    destruct (lookup_scalar first condition) as [value|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
    unfold bind_instruction_results,eval_runtime_if,eval_typed_if in E|-*.
    destruct (scalar_arguments_check iw [Integer W1] [value]);[|discriminate].
    destruct value as [ty bits|ty];[|discriminate].
    destruct (bits=?0)%Z;unfold check_typed_region_result in E|-*.
    all:match type of E with
      | context [?runner YieldExit ?ts ?body ?base ?initial_memory]=>
        destruct (runner YieldExit ts body first memory) as [[values state]|reason| |reason|reason] eqn:Ebranch;
        cbn [bind_execution] in E;try discriminate;
        rewrite (Hrun YieldExit ts body first second memory values state ltac:(assumption) Henv Ebranch);cbn [bind_execution]
      end.
    all:destruct (runtime_arguments_check iw types values);cbn [bind_execution] in E|-*;[|discriminate].
    all:destruct (bind_runtime_values first results values) as [next|reason| |reason|reason] eqn:Eb;
      cbn [bind_execution] in E;try discriminate;inversion E;subst;
      destruct (scoped_bind_runtime_values results scope first second values local Henv H Eb) as [after [Ea Ha]];exists after;rewrite Ea;auto.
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
        as [scope_env|reason| |reason|reason] eqn:Ebind;cbn [bind_execution] in Eb|-*;try discriminate.
      destruct (scoped_bind_runtime_values (induction::arguments) scope first second (ScalarBinding (make_bits iw Index index)::carried) scope_env Henv ltac:(constructor;assumption) Ebind) as [mapped [Em Hm]];rewrite Em;cbn [bind_execution];eapply Hrun;eassumption. }
    rewrite Enext;eapply scoped_bind_instruction_results;[exact Henv|assumption|exact E].
Qed.

Theorem scoped_region_complete : forall fuel scope iw cfg context expected types body first second memory values final,
  scoped_structured_region scope body -> environments_agree_in_scope scope first second ->
  eval_region_in_context fuel iw cfg context expected types body first memory=Returned (values,final) ->
  eval_region_in_context fuel iw cfg context expected types body second memory=Returned (values,final).
Proof.
  induction fuel as [|fuel IH];intros scope iw cfg context expected types body first second memory values final Hscopes Henv E;
    cbn [eval_region_in_context] in E|-*;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
  destruct body as [kind ids|instruction following].
  - rewrite <-(scoped_lookup_bindings ids scope first second Henv Hscopes);exact E.
  - apply scoped_structured_do in Hscopes as [Hhead Htail].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction first memory)
      as [[local state]|reason| |reason|reason] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
    destruct (scoped_instruction_complete scope iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (eval_region_in_context fuel iw cfg context) instruction first second memory local state Hhead Henv
      ltac:(intros e ts b f s m vs n Hb Ha Er;eapply IH;eassumption) Ehead) as [after [Ea Ha]].
    rewrite Ea;cbn [bind_execution];eapply IH;eassumption.
Qed.

Theorem scoped_region_completion_equivalent : forall fuel scope iw cfg context expected types body first second memory values final,
  scoped_structured_region scope body -> environments_agree_in_scope scope first second ->
  (eval_region_in_context fuel iw cfg context expected types body first memory=Returned (values,final) <->
   eval_region_in_context fuel iw cfg context expected types body second memory=Returned (values,final)).
Proof.
  intros;split;intros E;eapply scoped_region_complete;[exact H|exact H0|exact E|exact H| |exact E].
  apply environments_agree_in_scope_sym;exact H0.
Qed.
