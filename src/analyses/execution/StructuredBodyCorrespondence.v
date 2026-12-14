(** * Exact context transport for structured scalar and global-memory bodies.
    The checked source identities stay below generated mapping identities.
    Loops retain their original order and carry the same runtime values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence.
Import ListNotations.
Open Scope Z_scope.

Definition bounded_identitiesb bound ids := forallb (fun id=>Nat.ltb id bound) ids.
Lemma bounded_identitiesb_sound : forall bound ids,
  bounded_identitiesb bound ids=true -> identities_below bound ids.
Proof.
  intros bound ids H;apply Forall_forall;intros id Hin.
  apply forallb_forall with (x:=id) in H;[apply Nat.ltb_lt;exact H|exact Hin].
Qed.
Fixpoint bounded_structured_regionb bound region := match region with
  | RegionEnd _ ids=>bounded_identitiesb bound ids
  | RegionDo instruction following=>
      (match instruction with
       | ForInstruction lower upper step induction arguments initial results _ body=>
           bounded_identitiesb bound (lower::upper::step::induction::arguments++initial++results) &&
           bounded_structured_regionb bound body
       | IfInstruction condition results _ yes no=>
           bounded_identitiesb bound (condition::results) &&
           bounded_structured_regionb bound yes && bounded_structured_regionb bound no
       | _=>bounded_elementwise_instructionb bound instruction end) && bounded_structured_regionb bound following end.
Definition bounded_structured_instructionb bound instruction := match instruction with
  | ForInstruction lower upper step induction arguments initial results _ body=>
      bounded_identitiesb bound (lower::upper::step::induction::arguments++initial++results) &&
      bounded_structured_regionb bound body
  | IfInstruction condition results _ yes no=>bounded_identitiesb bound (condition::results) &&
      bounded_structured_regionb bound yes && bounded_structured_regionb bound no
  | _=>bounded_elementwise_instructionb bound instruction end.
Lemma bounded_structured_region_head : forall bound instruction following,
  bounded_structured_regionb bound (RegionDo instruction following)=true ->
  bounded_structured_instructionb bound instruction=true /\ bounded_structured_regionb bound following=true.
Proof. intros;apply Bool.andb_true_iff in H;exact H. Qed.

Theorem bounded_bind_runtime_values : forall ids bound first second values local,
  identities_below bound ids -> environments_agree_below bound first second ->
  bind_runtime_values first ids values=Returned local ->
  exists after,bind_runtime_values second ids values=Returned after /\ environments_agree_below bound local after.
Proof.
  induction ids as [|id ids IH];intros bound first second [|value values] local Hids Hagree E;
    cbn [bind_runtime_values] in E|-*;try discriminate.
  - inversion E;subst;exists second;auto.
  - inversion Hids as [|head tail Hid Htail];subst.
    destruct (bind_fresh first id value) as [middle|reason| |reason|reason] eqn:Ebind;
      cbn [bind_execution] in E;try discriminate.
    destruct (bounded_bind_fresh _ _ _ _ _ _ Hagree Hid Ebind) as [mapped [Emapped Hmapped]].
    rewrite Emapped;cbn [bind_execution];eapply IH;eassumption.
Qed.

Theorem run_runtime_for_transport : forall iterations iw types first_body second_body P index upper step values memory out final,
  (forall i carried current next state,P current -> first_body i carried current=Returned (next,state) ->
    second_body i carried current=Returned (next,state) /\ P state) ->
  P memory -> run_runtime_for iterations iw types first_body index upper step values memory=Returned (out,final) ->
  run_runtime_for iterations iw types second_body index upper step values memory=Returned (out,final) /\ P final.
Proof.
  induction iterations as [|iterations IH];intros iw types first_body second_body P index upper step values memory out final Hbody Hp E;
    cbn [run_runtime_for run_typed_for] in E|-*;destruct (index <? upper) eqn:Eactive.
  - discriminate.
  - inversion E;subst;auto.
  - destruct (signed_index_rangeb iw (index+step));[|discriminate].
  unfold check_typed_region_result in E|-*.
  destruct (first_body index values memory) as [[next state]|reason| |reason|reason] eqn:Ebody;
    cbn [bind_execution] in E;try discriminate.
  destruct (Hbody _ _ _ _ _ Hp Ebody) as [Emapped Hstate];rewrite Emapped;cbn [bind_execution].
  destruct (runtime_arguments_check iw types next);cbn [bind_execution] in E|-*;[|discriminate].
    exact (IH iw types first_body second_body P (index+step) upper step next state out final Hbody Hstate E).
  - inversion E;subst;auto.
Qed.
Theorem eval_runtime_for_transport : forall iterations iw types first_body second_body P lower upper step values memory out final,
  (forall i carried current next state,P current -> first_body i carried current=Returned (next,state) ->
    second_body i carried current=Returned (next,state) /\ P state) ->
  P memory -> eval_runtime_for iterations iw types first_body lower upper step values memory=Returned (out,final) ->
  eval_runtime_for iterations iw types second_body lower upper step values memory=Returned (out,final) /\ P final.
Proof.
  intros iterations iw types first_body second_body P lower upper step values memory out final Hbody Hp E.
  unfold eval_runtime_for,eval_typed_for in E|-*.
  destruct (scalar_arguments_check iw [Index;Index;Index] [lower;upper;step] && runtime_arguments_check iw types values);[|discriminate].
  destruct lower,upper,step;try discriminate.
  destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
  eapply run_runtime_for_transport;eassumption.
Qed.

Definition bounded_region_runner_transport bound (iw:index_width) (first_run second_run:region_runner) :=
  forall expected types body first second memory values final,
    bounded_structured_regionb bound body=true -> environments_agree_below bound first second ->
    memory_global_domains memory -> first_run expected types body first memory=Returned (values,final) ->
    second_run expected types body second memory=Returned (values,final) /\ memory_global_domains final.

Theorem bounded_structured_instruction_correspondence : forall bound iw cfg first_context second_context fuel first_run second_run
    instruction first second memory local final,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  memory_global_domains memory -> environments_agree_below bound first second ->
  bounded_structured_instructionb bound instruction=true -> bounded_region_runner_transport bound iw first_run second_run ->
  eval_instruction_in_context iw cfg first_context fuel first_run instruction first memory=Returned (local,final) ->
  exists after,eval_instruction_in_context iw cfg second_context fuel second_run instruction second memory=Returned (after,final) /\
    environments_agree_below bound local after /\ memory_global_domains final.
Proof.
  intros bound iw cfg first_context second_context fuel first_run second_run instruction first second memory local final
    Hfirst Hsecond Hglobal Hagree Hchecked Hrun E.
  destruct (primitive_instruction instruction) eqn:Hprimitive.
  - eapply (bounded_elementwise_instruction_correspondence bound iw cfg first_context second_context fuel fuel
      first_run second_run instruction first second memory local final);
      [exact Hfirst|exact Hsecond|exact Hglobal|exact Hagree| |exact E].
    apply bounded_elementwise_instructionb_sound.
    destruct instruction;cbn in Hprimitive,Hchecked|-*;try discriminate;exact Hchecked.
  - destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name];
      cbn [primitive_instruction] in Hprimitive;try discriminate;
      unfold eval_instruction_in_context in E|-*;rewrite Hfirst in E;rewrite Hsecond;cbn [bind_execution] in E|-*.
    + cbn [bounded_structured_instructionb] in Hchecked.
      apply Bool.andb_true_iff in Hchecked as [Hboth Hno];apply Bool.andb_true_iff in Hboth as [Hids Hyes].
      apply bounded_identitiesb_sound in Hids;inversion Hids as [|head tail Hcondition Hresults];subst.
      rewrite <-(bounded_lookup_scalar _ _ _ _ Hagree Hcondition).
      destruct (lookup_scalar first condition) as [value|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
      unfold bind_instruction_results,eval_runtime_if,eval_typed_if in E|-*.
      destruct (scalar_arguments_check iw [Integer W1] [value]);[|discriminate].
      destruct value as [ty bits|ty];[|discriminate].
      destruct (bits=?0)%Z;unfold check_typed_region_result in E|-*.
      all:match type of E with
        | context [?runner YieldExit ?branch_types ?branch_body ?branch_env ?branch_memory]=>
          destruct (runner YieldExit branch_types branch_body branch_env branch_memory) as [[values state]|reason| |reason|reason] eqn:Ebranch;
          cbn [bind_execution] in E;try discriminate;
          destruct (Hrun YieldExit branch_types branch_body first second memory values state ltac:(assumption) Hagree Hglobal Ebranch)
            as [Emapped Hstate];rewrite Emapped;cbn [bind_execution]
        end.
      all:destruct (runtime_arguments_check iw types values);cbn [bind_execution] in E|-*;[|discriminate].
      all:destruct (bind_runtime_values first results values) as [next|reason| |reason|reason] eqn:Ebind;
        cbn [bind_execution] in E;try discriminate;inversion E;subst local final.
      all:destruct (bounded_bind_runtime_values _ _ _ _ _ _ Hresults Hagree Ebind) as [after [Eafter Hafter]];
        exists after;rewrite Eafter;cbn [bind_execution];auto.
    + cbn [bounded_structured_instructionb] in Hchecked;apply Bool.andb_true_iff in Hchecked as [Hids Hbody].
      apply bounded_identitiesb_sound in Hids.
      inversion Hids as [|h t Hlower Htail];subst;inversion Htail as [|h t Hupper Htail2];subst;
        inversion Htail2 as [|h t Hstep Htail3];subst;inversion Htail3 as [|h t Hinduction Hlists];subst.
      apply Forall_app in Hlists as [Harguments Hlists];apply Forall_app in Hlists as [Hinitial Hresults].
      rewrite <-(bounded_lookup_scalar _ _ _ _ Hagree Hlower),<-(bounded_lookup_scalar _ _ _ _ Hagree Hupper),
        <-(bounded_lookup_scalar _ _ _ _ Hagree Hstep),<-(bounded_lookup_bindings _ _ _ _ Hagree Hinitial).
      destruct (lookup_scalar first lower) as [lo|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
      destruct (lookup_scalar first upper) as [hi|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
      destruct (lookup_scalar first step) as [delta|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
      destruct (lookup_bindings first initial) as [values|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
      destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));[|discriminate].
      unfold bind_instruction_results in E|-*.
      match type of E with
        | context [eval_runtime_for ?loop_fuel ?loop_iw ?loop_types ?first_body ?loop_lo ?loop_hi ?loop_delta ?loop_values ?loop_memory]=>
          let Ef := fresh "Efor" in
          destruct (eval_runtime_for fuel iw types first_body lo hi delta values memory) as [[out state]|reason| |reason|reason] eqn:Ef;
          cbn [bind_execution] in E;try discriminate;
          assert (Htransport:eval_runtime_for fuel iw types
            (fun index carried current=>bind_execution
              (bind_runtime_values second (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
              (fun mapped=>second_run YieldExit types body mapped current)) lo hi delta values memory=Returned (out,state) /\
            memory_global_domains state)
          by (eapply eval_runtime_for_transport;[|exact Hglobal|exact Ef];
            intros index carried current next finalstate Hcurrent Ebody;
            cbn beta in Ebody|-*;
            destruct (bind_runtime_values first (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
              as [bodyenv|reason| |reason|reason] eqn:Ebindings;cbn [bind_execution] in Ebody;try discriminate;
            destruct (bounded_bind_runtime_values (induction::arguments) bound first second
              (ScalarBinding (make_bits iw Index index)::carried) bodyenv ltac:(constructor;assumption) Hagree Ebindings)
              as [mapped [Emapped Hmapped]];rewrite Emapped;cbn [bind_execution];
            eapply Hrun;[exact Hbody|exact Hmapped|exact Hcurrent|exact Ebody])
      end.
      destruct Htransport as [Emapped Hstate];rewrite Emapped;cbn [bind_execution].
      destruct (bind_runtime_values first results out) as [next|reason| |reason|reason] eqn:Ebind;
        cbn [bind_execution] in E;try discriminate;inversion E;subst local final.
      destruct (bounded_bind_runtime_values _ _ _ _ _ _ Hresults Hagree Ebind) as [after [Eafter Hafter]].
      exists after;rewrite Eafter;cbn [bind_execution];auto.
Qed.

Theorem bounded_structured_region_correspondence_global : forall fuel bound iw cfg first_context second_context
    expected types body first second memory values final,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  memory_global_domains memory -> environments_agree_below bound first second -> bounded_structured_regionb bound body=true ->
  eval_region_in_context fuel iw cfg first_context expected types body first memory=Returned (values,final) ->
  eval_region_in_context fuel iw cfg second_context expected types body second memory=Returned (values,final) /\ memory_global_domains final.
Proof.
  induction fuel as [|fuel IH];intros bound iw cfg first_context second_context expected types body first second memory values final
    Hfirst Hsecond Hglobal Hagree Hbody E;
    cbn [eval_region_in_context] in E|-*;rewrite Hfirst in E;rewrite Hsecond;cbn [bind_execution] in E|-*;[discriminate|].
  destruct body as [kind ids|instruction following].
  - cbn [bounded_structured_regionb] in Hbody;apply bounded_identitiesb_sound in Hbody.
    rewrite <-(bounded_lookup_bindings _ _ _ _ Hagree Hbody).
    destruct (exit_eqb kind expected);[|discriminate].
    unfold check_runtime_region_result,check_typed_region_result in E|-*.
    destruct (lookup_bindings first ids) as [bindings|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
    destruct (runtime_arguments_check iw types bindings);[|discriminate].
    inversion E;subst;auto.
  - destruct (bounded_structured_region_head _ _ _ Hbody) as [Hinstruction Hfollowing].
    destruct (eval_instruction_in_context iw cfg first_context fuel (eval_region_in_context fuel iw cfg first_context) instruction first memory)
      as [[local next_memory]|reason| |reason|reason] eqn:Einstruction;cbn [bind_execution] in E;try discriminate.
    destruct (bounded_structured_instruction_correspondence bound iw cfg first_context second_context fuel
      (eval_region_in_context fuel iw cfg first_context) (eval_region_in_context fuel iw cfg second_context)
      instruction first second memory local next_memory Hfirst Hsecond Hglobal Hagree Hinstruction
      ltac:(intros e ts b f s m vs n Hb Ha Hm Er;
        exact (IH bound iw cfg first_context second_context e ts b f s m vs n Hfirst Hsecond Hm Ha Hb Er)) Einstruction)
      as [after [Eafter [Hafter Hnext]]].
    rewrite Eafter;cbn [bind_execution];
    exact (IH bound iw cfg first_context second_context expected types following local after next_memory values final
      Hfirst Hsecond Hnext Hafter Hfollowing E).
Qed.

(** A scheduler consumes this semantic interface. Source checkers can supply
    it with a structural query or with another proved analysis. *)
Definition context_independent_body bound body :=
  forall fuel iw cfg first_context second_context first second memory final,
    check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
    memory_global_domains memory -> environments_agree_below bound first second ->
    eval_region_in_context fuel iw cfg first_context YieldExit [] body first memory=Returned ([],final) ->
    eval_region_in_context fuel iw cfg second_context YieldExit [] body second memory=Returned ([],final) /\ memory_global_domains final.
Theorem bounded_structured_body_context_independent : forall bound body,
  bounded_structured_regionb bound body=true -> context_independent_body bound body.
Proof.
  intros bound body Hbody fuel iw cfg first_context second_context first second memory final Hfirst Hsecond Hglobal Hagree E.
  eapply (bounded_structured_region_correspondence_global fuel bound iw cfg first_context second_context
    YieldExit [] body first second memory [] final);eassumption.
Qed.
Theorem bounded_elementwise_body_context_independent : forall bound body,
  bounded_elementwise_region bound body -> context_independent_body bound body.
Proof.
  intros bound body Hbody fuel iw cfg first_context second_context first second memory final Hfirst Hsecond Hglobal Hagree E.
  eapply (bounded_elementwise_region_correspondence_global fuel bound iw cfg first_context second_context
    body first second memory final);eassumption.
Qed.
