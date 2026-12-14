(** Complete nested execution across physical threads in one workgroup.
    The syntax checker excludes GPU queries and collective operations here.
    Query prefixes have a separate exact virtual-context rewrite. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence execution.StructuredBodyCorrespondence scheduling.WorkgroupMemoryContext scheduling.WorkgroupPrimitiveCorrespondence.
Import ListNotations.
Open Scope Z_scope.
Definition workgroup_region_runner_transport bound (iw:index_width) (first_run second_run:region_runner) :=
  forall expected types body first second memory values final,
    bounded_structured_regionb bound body=true -> environments_agree_below bound first second ->
    memory_nonprivate_domains memory -> first_run expected types body first memory=Returned (values,final) ->
    second_run expected types body second memory=Returned (values,final) /\ memory_nonprivate_domains final.

Theorem workgroup_structured_instruction_correspondence : forall bound iw cfg first_context second_context fuel first_run second_run
    instruction first second memory local final,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
  memory_nonprivate_domains memory -> environments_agree_below bound first second ->
  bounded_structured_instructionb bound instruction=true -> workgroup_region_runner_transport bound iw first_run second_run ->
  eval_instruction_in_context iw cfg first_context fuel first_run instruction first memory=Returned (local,final) ->
  exists after,eval_instruction_in_context iw cfg second_context fuel second_run instruction second memory=Returned (after,final) /\
    environments_agree_below bound local after /\ memory_nonprivate_domains final.
Proof.
  intros bound iw cfg first_context second_context fuel first_run second_run instruction first second memory local final
    Hfirst Hsecond Hblock Hglobal Hagree Hchecked Hrun E.
  destruct (primitive_instruction instruction) eqn:Hprimitive.
  - eapply (workgroup_elementwise_instruction_correspondence bound iw cfg first_context second_context fuel fuel
      first_run second_run instruction first second memory local final);
      [exact Hfirst|exact Hsecond|exact Hblock|exact Hglobal|exact Hagree| |exact E].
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
            memory_nonprivate_domains state)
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

Theorem workgroup_structured_region_correspondence : forall fuel bound iw cfg first_context second_context
    expected types body first second memory values final,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
  memory_nonprivate_domains memory -> environments_agree_below bound first second -> bounded_structured_regionb bound body=true ->
  eval_region_in_context fuel iw cfg first_context expected types body first memory=Returned (values,final) ->
  eval_region_in_context fuel iw cfg second_context expected types body second memory=Returned (values,final) /\ memory_nonprivate_domains final.
Proof.
  induction fuel as [|fuel IH];intros bound iw cfg first_context second_context expected types body first second memory values final
    Hfirst Hsecond Hblock Hglobal Hagree Hbody E;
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
    destruct (workgroup_structured_instruction_correspondence bound iw cfg first_context second_context fuel
      (eval_region_in_context fuel iw cfg first_context) (eval_region_in_context fuel iw cfg second_context)
      instruction first second memory local next_memory Hfirst Hsecond Hblock Hglobal Hagree Hinstruction
      ltac:(intros e ts b f s m vs n Hb Ha Hm Er;
        exact (IH bound iw cfg first_context second_context e ts b f s m vs n Hfirst Hsecond Hblock Hm Ha Hb Er)) Einstruction)
      as [after [Eafter [Hafter Hnext]]].
    rewrite Eafter;cbn [bind_execution];
    exact (IH bound iw cfg first_context second_context expected types following local after next_memory values final
      Hfirst Hsecond Hblock Hnext Hafter Hfollowing E).
Qed.
