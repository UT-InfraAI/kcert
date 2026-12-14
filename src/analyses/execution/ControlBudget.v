(** * Compose body transformations with a larger structured budget.
    The original controller checks, carried values, parent bindings, and final
    memory are retained. A stable property supplies scoped source facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeStructured Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.ExecutionBudget execution.StructuredBindingFrame execution.StructuredControlFrame base.BoundedEnvironment base.BoundedBindingDomain.
Import ListNotations.

Theorem for_body_budget_complete_scoped : forall (P Q:runtime_environment->Prop) iw cfg context fuel next_fuel first second lower upper step induction arguments initial results types
    first_body second_body env memory local final,
  (fuel<=next_fuel)%nat -> P env ->
  (forall index carried bound,P env ->
    bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried)=Returned bound -> Q bound) ->
  (forall local state out final,Q local -> first YieldExit types first_body local state=Returned (out,final) ->
    second YieldExit types second_body local state=Returned (out,final)) ->
  eval_instruction_in_context iw cfg context fuel first
    (ForInstruction lower upper step induction arguments initial results types first_body) env memory=Returned (local,final) ->
  eval_instruction_in_context iw cfg context next_fuel second
    (ForInstruction lower upper step induction arguments initial results types second_body) env memory=Returned (local,final).
Proof.
  intros P Q iw cfg context fuel next_fuel first second lower upper step induction arguments initial results types first_body second_body env memory local final
    Hfuel Henv Hentry Hbody E.
  unfold eval_instruction_in_context in E |- *.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  destruct (lookup_scalar env lower) as [lo|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  destruct (lookup_scalar env upper) as [hi|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  destruct (lookup_scalar env step) as [delta|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  destruct (lookup_bindings env initial) as [values|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));[|discriminate].
  unfold eval_runtime_for,eval_typed_for in E |- *.
  destruct (scalar_arguments_check iw [Index;Index;Index] [lo;hi;delta] && runtime_arguments_check iw types values);[|discriminate].
  destruct lo,hi,delta;try discriminate.
  destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
  destruct (run_typed_for fuel iw (runtime_arguments_check iw types) _ _ _ _ _ memory)
    as [[out state]|reason| |reason|reason] eqn:Eloop;cbn [bind_instruction_results bind_execution] in E;try discriminate.
  assert (Enext:run_typed_for next_fuel iw (runtime_arguments_check iw types)
    (fun index carried state=>bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
      (fun after=>second YieldExit types second_body after state))
    (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) values memory=Returned (out,state)).
  { eapply run_typed_for_budget_complete with (first:=fun index carried before=>
      bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
        (fun bound=>first YieldExit types first_body bound before));[exact Hfuel| |exact Eloop].
    intros index carried before returned after Ebody.
    destruct (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
      as [bound|reason| |reason|reason] eqn:Ebind;cbn [bind_execution] in Ebody |- *;try discriminate.
    eapply Hbody;[eapply Hentry;[exact Henv|exact Ebind]|exact Ebody]. }
  eapply eq_trans;[exact (f_equal (bind_instruction_results env results) Enext)|exact E].
Qed.

Theorem for_body_budget_complete : forall P iw cfg context fuel next_fuel first second lower upper step induction arguments initial results types
    first_body second_body env memory local final,
  (fuel<=next_fuel)%nat -> environment_frame_property P -> P env ->
  (forall local state out final,P local -> first YieldExit types first_body local state=Returned (out,final) ->
    second YieldExit types second_body local state=Returned (out,final)) ->
  eval_instruction_in_context iw cfg context fuel first
    (ForInstruction lower upper step induction arguments initial results types first_body) env memory=Returned (local,final) ->
  eval_instruction_in_context iw cfg context next_fuel second
    (ForInstruction lower upper step induction arguments initial results types second_body) env memory=Returned (local,final).
Proof.
  intros P iw cfg context fuel next_fuel first second lower upper step induction arguments initial results types first_body second_body env memory local final
    Hfuel Hstable Henv Hbody E.
  eapply for_body_budget_complete_scoped with (P:=P) (Q:=P);[exact Hfuel|exact Henv| |exact Hbody|exact E].
  intros index carried bound Hp Ebind;eapply Hstable;[eapply bind_runtime_values_preserves_existing;exact Ebind|exact Hp].
Qed.

Theorem if_body_budget_complete : forall P iw cfg context fuel next_fuel first second condition results types
    first_yes first_no second_yes second_no env memory local final,
  P env ->
  (forall body next, (body=first_yes /\ next=second_yes) \/ (body=first_no /\ next=second_no) ->
    forall local state out final,P local -> first YieldExit types body local state=Returned (out,final) ->
      second YieldExit types next local state=Returned (out,final)) ->
  eval_instruction_in_context iw cfg context fuel first
    (IfInstruction condition results types first_yes first_no) env memory=Returned (local,final) ->
  eval_instruction_in_context iw cfg context next_fuel second
    (IfInstruction condition results types second_yes second_no) env memory=Returned (local,final).
Proof.
  intros P iw cfg context fuel next_fuel first second condition results types first_yes first_no second_yes second_no
    env memory local final Henv Hbody E.
  unfold eval_instruction_in_context in E |- *.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  destruct (lookup_scalar env condition) as [value|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  unfold bind_instruction_results,eval_runtime_if,eval_typed_if in E |- *.
  destruct (scalar_arguments_check iw [Integer W1] [value]);[|discriminate].
  destruct value as [ty bits|ty];[|discriminate].
  destruct (bits=?0)%Z;unfold check_typed_region_result in E |- *.
  all:match type of E with
    | context [?runner YieldExit ?ts ?body ?base ?initial]=>
      destruct (runner YieldExit ts body base initial) as [[values state]|reason| |reason|reason] eqn:Ebranch;
      cbn [bind_execution] in E;try discriminate
    end.
  - rewrite (Hbody first_no second_no ltac:(right;auto) _ _ _ _ Henv Ebranch);cbn [bind_execution];exact E.
  - rewrite (Hbody first_yes second_yes ltac:(left;auto) _ _ _ _ Henv Ebranch);cbn [bind_execution];exact E.
Qed.

Theorem for_bounded_body_budget_complete : forall P bound iw cfg context fuel next_fuel first second lower upper step induction arguments initial results types
    first_body second_body env memory local final,
  (fuel<=next_fuel)%nat -> environment_frame_property P -> P env -> environment_absent_above bound env ->
  identities_below bound (induction::arguments) ->
  (forall local state out final,P local -> environment_absent_above bound local ->
    first YieldExit types first_body local state=Returned (out,final) ->
    second YieldExit types second_body local state=Returned (out,final)) ->
  eval_instruction_in_context iw cfg context fuel first
    (ForInstruction lower upper step induction arguments initial results types first_body) env memory=Returned (local,final) ->
  eval_instruction_in_context iw cfg context next_fuel second
    (ForInstruction lower upper step induction arguments initial results types second_body) env memory=Returned (local,final).
Proof.
  intros P bound iw cfg context fuel next_fuel first second lower upper step induction arguments initial results types first_body second_body env memory local final
    Hfuel Hstable Henv Habsent Hids Hbody E.
  eapply for_body_budget_complete_scoped with (P:=fun env=>P env /\ environment_absent_above bound env)
    (Q:=fun env=>P env /\ environment_absent_above bound env);[exact Hfuel|split;assumption| | |exact E].
  - intros index carried bound_env [Hp Ha] Ebind;split.
    + eapply Hstable;[eapply bind_runtime_values_preserves_existing;exact Ebind|exact Hp].
    + eapply bounded_runtime_values_absent_above;[exact Hids|exact Ha|exact Ebind].
  - intros body_env state out after [Hp Ha] Ebody;eapply Hbody;eassumption.
Qed.
