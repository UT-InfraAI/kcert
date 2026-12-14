(** * Transport completed structured executions to larger budgets.
    Only completion is transported. Values, environment, execution context,
    and the complete final byte memory remain exact. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeStructured Structured StructuredIR RegionEquivalence.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
Import ListNotations.

Theorem run_typed_for_budget_complete : forall A fuel next_fuel iw check (first second:typed_loop_body A),
  (fuel<=next_fuel)%nat ->
  (forall index values memory out final,first index values memory=Returned (out,final) ->
    second index values memory=Returned (out,final)) ->
  forall index upper step values memory out final,
  run_typed_for fuel iw check first index upper step values memory=Returned (out,final) ->
  run_typed_for next_fuel iw check second index upper step values memory=Returned (out,final).
Proof.
  intros A fuel;induction fuel as [|fuel IH];intros next_fuel iw check first second Hfuel Hbody index upper step values memory out final E.
  - cbn [run_typed_for] in E;destruct (index <? upper)%Z eqn:Eactive;[discriminate|].
    destruct next_fuel;cbn [run_typed_for];rewrite Eactive;exact E.
  - destruct next_fuel as [|next_fuel];[lia|].
    cbn [run_typed_for] in E |- *;destruct (index <? upper)%Z;[|exact E].
    destruct (signed_index_rangeb iw (index+step));[|discriminate].
    unfold check_typed_region_result in E |- *.
    destruct (first index values memory) as [[next state]|reason| |reason|reason] eqn:Ebody;
      cbn [bind_execution] in E;try discriminate.
    rewrite (Hbody _ _ _ _ _ Ebody);cbn [bind_execution].
    destruct (check next);cbn [bind_execution] in E |- *;[eapply IH;[lia|exact Hbody|exact E]|discriminate].
Qed.

Definition complete_region_runners (first second:region_runner) := forall expected types body env memory out final,
  first expected types body env memory=Returned (out,final) ->
  second expected types body env memory=Returned (out,final).

Theorem instruction_budget_complete : forall iw cfg context fuel next_fuel first second instruction env memory local final,
  (fuel<=next_fuel)%nat -> complete_region_runners first second ->
  eval_instruction_in_context iw cfg context fuel first instruction env memory=Returned (local,final) ->
  eval_instruction_in_context iw cfg context next_fuel second instruction env memory=Returned (local,final).
Proof.
  intros iw cfg context fuel next_fuel first second instruction env memory local final Hfuel Hrun E.
  destruct instruction;try exact E.
  - unfold eval_instruction_in_context in E |- *.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
    destruct (lookup_scalar env condition) as [value|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
    unfold bind_instruction_results,eval_runtime_if,eval_typed_if in E |- *.
    destruct (scalar_arguments_check iw [Integer W1] [value]);[|discriminate].
    destruct value as [ty bits|ty];[|discriminate].
    destruct (bits=?0)%Z;unfold check_typed_region_result in E |- *.
    all:match type of E with
      | context [?runner YieldExit ?ts ?body ?base ?initial]=>
        destruct (runner YieldExit ts body base initial) as [[values state]|reason| |reason|reason] eqn:Ebranch;
        cbn [bind_execution] in E;try discriminate;
        rewrite (Hrun _ _ _ _ _ _ _ Ebranch);cbn [bind_execution];exact E
      end.
  - unfold eval_instruction_in_context in E |- *.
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
        (fun after=>second YieldExit types body after state))
      (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) values memory=Returned (out,state)).
    { eapply run_typed_for_budget_complete with (first:=fun index carried before=>
        bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
          (fun bound=>first YieldExit types body bound before));[exact Hfuel| |exact Eloop].
      intros index carried before returned after Ebody.
      destruct (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
        as [bound|reason| |reason|reason] eqn:Ebind;try rewrite Ebind in Ebody;cbn [bind_execution] in Ebody |- *;try discriminate.
      eapply Hrun;exact Ebody. }
    eapply eq_trans;[exact (f_equal (bind_instruction_results env results) Enext)|exact E].
Qed.

Theorem region_budget_complete : forall fuel next_fuel iw cfg context expected types body env memory out final,
  (fuel<=next_fuel)%nat ->
  eval_region_in_context fuel iw cfg context expected types body env memory=Returned (out,final) ->
  eval_region_in_context next_fuel iw cfg context expected types body env memory=Returned (out,final).
Proof.
  induction fuel as [|fuel IH];intros next_fuel iw cfg context expected types body env memory out final Hfuel E.
  - cbn [eval_region_in_context] in E;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason];discriminate.
  - destruct next_fuel as [|next_fuel];[lia|].
    cbn [eval_region_in_context] in E |- *.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
    destruct body as [kind ids|instruction following];[exact E|].
    destruct (eval_instruction_in_context iw cfg context fuel _ instruction env memory)
      as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E;try discriminate.
    assert (Enext:eval_instruction_in_context iw cfg context next_fuel (eval_region_in_context next_fuel iw cfg context)
      instruction env memory=Returned (local,state)).
    { eapply instruction_budget_complete with (fuel:=fuel) (first:=eval_region_in_context fuel iw cfg context);[lia| |exact Estep].
      intros kind ts region body_env before values after Ebody;eapply IH;[lia|exact Ebody]. }
    rewrite Enext;cbn [bind_execution];eapply IH;[lia|exact E].
Qed.
