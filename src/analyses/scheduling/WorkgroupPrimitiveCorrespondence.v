(** Exact primitive execution across threads in one workgroup. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence scheduling.WorkgroupMemoryContext.
Import ListNotations.
Theorem workgroup_elementwise_instruction_correspondence : forall bound iw cfg first_context second_context
    first_fuel second_fuel first_run second_run instruction first second memory local final,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
  memory_nonprivate_domains memory -> environments_agree_below bound first second ->
  bounded_elementwise_instruction bound instruction ->
  eval_instruction_in_context iw cfg first_context first_fuel first_run instruction first memory=Returned (local,final) ->
  exists after,eval_instruction_in_context iw cfg second_context second_fuel second_run instruction second memory=Returned (after,final) /\
    environments_agree_below bound local after /\ memory_nonprivate_domains final.
Proof.
  intros bound iw cfg first_context second_context first_fuel second_fuel first_run second_run instruction first second memory local final
    Hfirst Hsecond Hblock Hglobal Hagree [ids [Eids Hids]] E.
  destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;injection Eids as <-.
  all:inversion Hids as [|head tail Hhead Htail];subst.
  all:unfold eval_instruction_in_context in E|-*;rewrite Hfirst in E;rewrite Hsecond;cbn [bind_execution] in E|-*.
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
    rewrite <-(workgroup_runtime_load_context iw cfg (execution_access_context first_context) (execution_access_context second_context) memory source args Hglobal Hblock).
    destruct (eval_runtime_memref_load iw cfg (execution_access_context first_context) memory source args) as [value|r| |r|r] eqn:Evalue;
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
    rewrite <-(workgroup_runtime_store_context iw cfg (execution_access_context first_context) (execution_access_context second_context) memory source args binding Hglobal Hblock).
    destruct (eval_runtime_memref_store iw cfg (execution_access_context first_context) memory source args binding) as [next|r| |r|r] eqn:Estore;
      cbn [bind_execution] in E|-*;try discriminate.
    inversion E;subst local final;exists second;split;[reflexivity|];split;[exact Hagree|].
    eapply runtime_store_nonprivate_domains;[exact Hglobal|exact Estore].
  - rewrite <-(bounded_lookup_bindings _ _ _ _ Hagree Htail).
    destruct (lookup_bindings first operands) as [args|r| |r|r] eqn:Eargs;cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_floating_in _ iw operation args) as [value|r| |r|r] eqn:Evalue;cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh first result value) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst local final.
    destruct (bounded_bind_fresh _ _ _ _ _ _ Hagree Hhead Ebind) as [after [Eafter Hafter]].
    exists after;rewrite Eafter;cbn [bind_execution];auto.
Qed.
