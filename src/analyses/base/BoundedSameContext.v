(** Fresh SSA bindings preserve bounded original bodies in one execution
    context. The memory can contain compiler-owned workgroup allocations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence execution.StructuredBodyCorrespondence.
Import ListNotations.
Open Scope Z_scope.
Theorem bounded_primitive_same_context : forall bound iw cfg context
    first_fuel second_fuel first_run second_run instruction first second memory local final,
  check_execution_context iw context=Returned tt -> environments_agree_below bound first second ->
  bounded_elementwise_instruction bound instruction ->
  eval_instruction_in_context iw cfg context first_fuel first_run instruction first memory=Returned (local,final) ->
  exists after,eval_instruction_in_context iw cfg context second_fuel second_run instruction second memory=Returned (after,final) /\
    environments_agree_below bound local after.
Proof.
  intros bound iw cfg context first_fuel second_fuel first_run second_run instruction first second memory local final
    Hcontext Hagree [ids [Eids Hids]] E.
  destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;injection Eids as <-.
  all:inversion Hids as [|head tail Hhead Htail];subst.
  all:unfold eval_instruction_in_context in E|-*;rewrite Hcontext in E;rewrite Hcontext;cbn [bind_execution] in E|-*.
  - rewrite <-(bounded_lookup_scalars _ _ _ _ Hagree Htail).
    destruct (lookup_scalars first operands) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_scalar iw operation args) as [value|r| |r|r] eqn:Evalue;cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh first result (ScalarBinding value)) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst local final.
    destruct (bounded_bind_fresh _ _ _ _ _ _ Hagree Hhead Ebind) as [after [Eafter Hafter]].
    exists after;rewrite Eafter;cbn [bind_execution];auto.
  - inversion Htail as [|head tail Hview Hindices];subst.
    rewrite <-(bounded_lookup_view _ _ _ _ Hagree Hview),<-(bounded_lookup_scalars _ _ _ _ Hagree Hindices).
    destruct (lookup_runtime_view first view) as [source|r| |r|r] eqn:Eview;cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_scalars first indices) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_runtime_memref_load iw cfg (execution_access_context context) memory source args) as [value|r| |r|r] eqn:Evalue;
      cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh first result value) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst local final.
    destruct (bounded_bind_fresh _ _ _ _ _ _ Hagree Hhead Ebind) as [after [Eafter Hafter]].
    exists after;rewrite Eafter;cbn [bind_execution];auto.
  - inversion Htail as [|head tail Hvalue Hindices];subst.
    rewrite <-(bounded_lookup_view _ _ _ _ Hagree Hhead),<-(bounded_lookup_binding _ _ _ _ Hagree Hvalue),
      <-(bounded_lookup_scalars _ _ _ _ Hagree Hindices).
    destruct (lookup_runtime_view first view) as [source|r| |r|r] eqn:Eview;cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_binding first value) as [binding|r| |r|r] eqn:Evalue;cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_scalars first indices) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_runtime_memref_store iw cfg (execution_access_context context) memory source args binding) as [next|r| |r|r] eqn:Estore;
      cbn [bind_execution] in E|-*;try discriminate.
    inversion E;subst local final;exists second;split;[reflexivity|exact Hagree].
  - rewrite <-(bounded_lookup_bindings _ _ _ _ Hagree Htail).
    destruct (lookup_bindings first operands) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_floating_in _ iw operation args) as [value|r| |r|r] eqn:Evalue;cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh first result value) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst local final.
    destruct (bounded_bind_fresh _ _ _ _ _ _ Hagree Hhead Ebind) as [after [Eafter Hafter]].
    exists after;rewrite Eafter;cbn [bind_execution];auto.
Qed.
Definition bounded_same_context_runner bound (iw:index_width) (first_run second_run:region_runner) :=
  forall expected types body first second memory values final,
    bounded_structured_regionb bound body=true -> environments_agree_below bound first second ->
    first_run expected types body first memory=Returned (values,final) ->
    second_run expected types body second memory=Returned (values,final).

Theorem bounded_instruction_same_context : forall bound iw cfg context fuel first_run second_run
    instruction first second memory local final,
  check_execution_context iw context=Returned tt ->
  environments_agree_below bound first second ->
  bounded_structured_instructionb bound instruction=true -> bounded_same_context_runner bound iw first_run second_run ->
  eval_instruction_in_context iw cfg context fuel first_run instruction first memory=Returned (local,final) ->
  exists after,eval_instruction_in_context iw cfg context fuel second_run instruction second memory=Returned (after,final) /\
    environments_agree_below bound local after.
Proof.
  intros bound iw cfg context fuel first_run second_run instruction first second memory local final
    Hcontext Hagree Hchecked Hrun E.
  destruct (primitive_instruction instruction) eqn:Hprimitive.
  - eapply (bounded_primitive_same_context bound iw cfg context fuel fuel
      first_run second_run instruction first second memory local final);
      [exact Hcontext|exact Hagree| |exact E].
    apply bounded_elementwise_instructionb_sound.
    destruct instruction;cbn in Hprimitive,Hchecked|-*;try discriminate;exact Hchecked.
  - destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name];
      cbn [primitive_instruction] in Hprimitive;try discriminate;
      unfold eval_instruction_in_context in E|-*;rewrite Hcontext in E;rewrite Hcontext;cbn [bind_execution] in E|-*.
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
          pose proof (Hrun YieldExit branch_types branch_body first second memory values state ltac:(assumption) Hagree Ebranch)
            as Emapped;rewrite Emapped;cbn [bind_execution]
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
            True)
          by (eapply eval_runtime_for_transport with (P:=fun _=>True);[|exact I|exact Ef];
            intros index carried current next finalstate Hcurrent Ebody;
            cbn beta in Ebody|-*;
            destruct (bind_runtime_values first (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
              as [bodyenv|reason| |reason|reason] eqn:Ebindings;cbn [bind_execution] in Ebody;try discriminate;
            destruct (bounded_bind_runtime_values (induction::arguments) bound first second
              (ScalarBinding (make_bits iw Index index)::carried) bodyenv ltac:(constructor;assumption) Hagree Ebindings)
              as [mapped [Emapped Hmapped]];rewrite Emapped;cbn [bind_execution];
            split;[eapply Hrun;[exact Hbody|exact Hmapped|exact Ebody]|exact I])
      end.
      destruct Htransport as [Emapped Hstate];rewrite Emapped;cbn [bind_execution].
      destruct (bind_runtime_values first results out) as [next|reason| |reason|reason] eqn:Ebind;
        cbn [bind_execution] in E;try discriminate;inversion E;subst local final.
      destruct (bounded_bind_runtime_values _ _ _ _ _ _ Hresults Hagree Ebind) as [after [Eafter Hafter]].
      exists after;rewrite Eafter;cbn [bind_execution];auto.
Qed.

Theorem bounded_region_same_context : forall fuel bound iw cfg context
    expected types body first second memory values final,
  check_execution_context iw context=Returned tt ->
  environments_agree_below bound first second -> bounded_structured_regionb bound body=true ->
  eval_region_in_context fuel iw cfg context expected types body first memory=Returned (values,final) ->
  eval_region_in_context fuel iw cfg context expected types body second memory=Returned (values,final).
Proof.
  induction fuel as [|fuel IH];intros bound iw cfg context expected types body first second memory values final
    Hcontext Hagree Hbody E;
    cbn [eval_region_in_context] in E|-*;rewrite Hcontext in E;rewrite Hcontext;cbn [bind_execution] in E|-*;[discriminate|].
  destruct body as [kind ids|instruction following].
  - cbn [bounded_structured_regionb] in Hbody;apply bounded_identitiesb_sound in Hbody.
    rewrite <-(bounded_lookup_bindings _ _ _ _ Hagree Hbody).
    destruct (exit_eqb kind expected);[|discriminate].
    unfold check_runtime_region_result,check_typed_region_result in E|-*.
    destruct (lookup_bindings first ids) as [bindings|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
    destruct (runtime_arguments_check iw types bindings);[|discriminate].
    inversion E;subst;auto.
  - destruct (bounded_structured_region_head _ _ _ Hbody) as [Hinstruction Hfollowing].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction first memory)
      as [[local next_memory]|reason| |reason|reason] eqn:Einstruction;cbn [bind_execution] in E;try discriminate.
    destruct (bounded_instruction_same_context bound iw cfg context fuel
      (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context)
      instruction first second memory local next_memory Hcontext Hagree Hinstruction
      ltac:(intros e ts b f s m vs n Hb Ha Er;
        exact (IH bound iw cfg context e ts b f s m vs n Hcontext Ha Hb Er)) Einstruction)
      as [after [Eafter Hafter]].
    rewrite Eafter;cbn [bind_execution];
    exact (IH bound iw cfg context expected types following local after next_memory values final
      Hcontext Hafter Hfollowing E).
Qed.

