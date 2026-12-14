(** * Exact transport of original prefixes and framing of fresh generated identities. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import prefix.PurePrefix base.BoundedEnvironment rewrite.BodyCorrespondence.
Import ListNotations.

Definition pure_instruction_result instruction := match instruction with
  | ScalarInstruction result _ _ | FloatingInstruction result _ _ | GpuIdentityInstruction result _ _=>Some result
  | _=>None end.
Definition fresh_pure_instructionb bound instruction := match pure_instruction_result instruction with
  | Some result=>Nat.leb bound result | None=>false end.
Theorem pure_instruction_preserves_below : forall bound iw context instruction first second,
  fresh_pure_instructionb bound instruction=true -> eval_pure_instruction iw context instruction first=Returned second ->
  environments_agree_below bound first second.
Proof.
  intros bound iw context instruction first second Hfresh E;unfold fresh_pure_instructionb in Hfresh.
  destruct instruction;cbn [pure_instruction_result] in Hfresh;try discriminate;apply Nat.leb_le in Hfresh.
  all:unfold eval_pure_instruction in E;destruct (check_execution_context _ _) as [[]|r| |r|r];
    cbn [bind_execution] in E;try discriminate.
  all:try (destruct context;[discriminate|]).
  all:repeat match type of E with
    | context[bind_execution ?outcome ?callback]=>let value:=fresh "value" in let reason:=fresh "reason" in
        destruct outcome as [value|reason| |reason|reason];cbn [bind_execution] in E;try discriminate
    end.
  all:eapply fresh_binding_preserves_below;[exact Hfresh|exact E].
Qed.

Theorem pure_prefix_preserves_below : forall prefix bound iw context first second,
  forallb (fresh_pure_instructionb bound) prefix=true -> eval_pure_prefix iw context prefix first=Returned second ->
  environments_agree_below bound first second.
Proof.
  induction prefix as [|instruction following IH];intros bound iw context first second Hfresh E;cbn [eval_pure_prefix] in E.
  - inversion E;subst;apply environments_agree_below_refl.
  - cbn [forallb] in Hfresh;apply Bool.andb_true_iff in Hfresh as [Hhead Htail].
    destruct (eval_pure_instruction _ _ _ _) as [local|r| |r|r] eqn:Elocal;cbn [bind_execution] in E;try discriminate.
    eapply environments_agree_below_trans.
    + eapply pure_instruction_preserves_below;[exact Hhead|exact Elocal].
    + eapply IH;[exact Htail|exact E].
Qed.

Definition bounded_scalar_prefix_instructionb bound instruction := match instruction with
  | ScalarInstruction _ _ _=>bounded_elementwise_instructionb bound instruction
  | FloatingInstruction _ operation _=>negb (floating_operation_hardware operation) && bounded_elementwise_instructionb bound instruction
  | _=>false end.
Lemma bounded_scalar_prefix_instruction_pure : forall bound instruction,
  bounded_scalar_prefix_instructionb bound instruction=true -> pure_prefix_instruction instruction=true.
Proof.
  intros bound instruction H;destruct instruction;try reflexivity;cbn in H;try discriminate.
  apply Bool.andb_true_iff in H as [H _];exact H.
Qed.
Lemma bounded_scalar_prefix_pure : forall prefix bound,
  forallb (bounded_scalar_prefix_instructionb bound) prefix=true -> forallb pure_prefix_instruction prefix=true.
Proof.
  intros prefix bound H;apply forallb_forall;intros instruction Hin.
  eapply bounded_scalar_prefix_instruction_pure;apply forallb_forall with (x:=instruction) in H;[exact H|exact Hin].
Qed.
Theorem bounded_scalar_prefix_instruction_correspondence : forall bound iw first_context second_context instruction first second local,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  environments_agree_below bound first second -> bounded_scalar_prefix_instructionb bound instruction=true ->
  eval_pure_instruction iw first_context instruction first=Returned local ->
  exists after,eval_pure_instruction iw second_context instruction second=Returned after /\ environments_agree_below bound local after.
Proof.
  intros bound iw first_context second_context instruction first second local Hfirst Hsecond Hagree Hbounded E.
  destruct instruction;cbn [bounded_scalar_prefix_instructionb] in Hbounded;try discriminate.
  2:apply Bool.andb_true_iff in Hbounded as [_ Hbounded].
  all:unfold bounded_elementwise_instructionb in Hbounded;cbn [elementwise_instruction_ids forallb] in Hbounded;
    apply Bool.andb_true_iff in Hbounded as [Hresult Hoperands];apply Nat.ltb_lt in Hresult.
  all:assert (Hids:identities_below bound operands) by
    (apply Forall_forall;intros id Hi;apply forallb_forall with (x:=id) in Hoperands;
      [apply Nat.ltb_lt;exact Hoperands|exact Hi]).
  all:unfold eval_pure_instruction in E|-*;rewrite Hfirst in E;rewrite Hsecond;cbn [bind_execution] in E|-*.
  - rewrite <-(bounded_lookup_scalars _ _ _ _ Hagree Hids).
    destruct (lookup_scalars first operands) as [args|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_scalar iw operation args) as [value|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    eapply bounded_bind_fresh;[exact Hagree|exact Hresult|exact E].
  - rewrite <-(bounded_lookup_bindings _ _ _ _ Hagree Hids).
    destruct (lookup_bindings first operands) as [args|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_floating iw operation args) as [value|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    eapply bounded_bind_fresh;[exact Hagree|exact Hresult|exact E].
Qed.
Theorem bounded_scalar_prefix_correspondence : forall prefix bound iw first_context second_context first second local,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  environments_agree_below bound first second -> forallb (bounded_scalar_prefix_instructionb bound) prefix=true ->
  eval_pure_prefix iw first_context prefix first=Returned local ->
  exists after,eval_pure_prefix iw second_context prefix second=Returned after /\ environments_agree_below bound local after.
Proof.
  induction prefix as [|instruction following IH];intros bound iw first_context second_context first second local Hfirst Hsecond Hagree Hbounded E;
    cbn [eval_pure_prefix] in E|-*.
  - inversion E;subst;exists second;auto.
  - cbn [forallb] in Hbounded;apply Bool.andb_true_iff in Hbounded as [Hhead Htail].
    destruct (eval_pure_instruction _ _ _ _) as [middle|r| |r|r] eqn:Emiddle;cbn [bind_execution] in E;try discriminate.
    destruct (bounded_scalar_prefix_instruction_correspondence _ _ _ _ _ _ _ _ Hfirst Hsecond Hagree Hhead Emiddle)
      as [after [Eafter Hafter]].
    destruct (IH bound iw first_context second_context middle after local Hfirst Hsecond Hafter Htail E)
      as [final [Efinal Hfinal]].
    exists final;rewrite Eafter;cbn [bind_execution];auto.
Qed.

Theorem successful_pure_prefix_entry : forall prefix fuel iw cfg context expected types following first memory values final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  eval_region_in_context fuel iw cfg context expected types (fold_right RegionDo following prefix) first memory=Returned (values,final) ->
  exists remaining local,eval_pure_prefix iw context prefix first=Returned local /\
    eval_region_in_context remaining iw cfg context expected types following local memory=Returned (values,final).
Proof.
  induction prefix as [|instruction rest IH];intros fuel iw cfg context expected types following first memory values final Hcontext Hpure E.
  - exists fuel,first;split;[reflexivity|exact E].
  - cbn [forallb] in Hpure;apply Bool.andb_true_iff in Hpure as [Hhead Htail].
    destruct fuel as [|fuel];cbn [fold_right eval_region_in_context] in E;rewrite Hcontext in E;cbn [bind_execution] in E;[discriminate|].
    rewrite (pure_instruction_memory_independent iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction first memory Hhead) in E.
    destruct (eval_pure_instruction iw context instruction first) as [middle|r| |r|r] eqn:Emiddle;
      cbn [bind_execution] in E;try discriminate.
    destruct (IH fuel iw cfg context expected types following middle memory values final Hcontext Htail E)
      as [remaining [local [Elocal Efollowing]]].
    exists remaining,local;split;[cbn [eval_pure_prefix];rewrite Emiddle;cbn [bind_execution];exact Elocal|exact Efollowing].
Qed.

Theorem pure_prefix_thread_execution : forall prefix iw cfg context expected types following first local memory continuation,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  eval_pure_prefix iw context prefix first=Returned local ->
  Kcert.Spec.machine.ThreadCorrespondence.thread_execution iw cfg context
    (ThreadRunning expected types (fold_right RegionDo following prefix) first continuation) memory
    (ThreadRunning expected types following local continuation) memory.
Proof.
  induction prefix as [|instruction rest IH];intros iw cfg context expected types following first local memory continuation Hcontext Hpure E.
  - cbn [eval_pure_prefix] in E;inversion E;subst;constructor.
  - cbn [forallb] in Hpure;apply Bool.andb_true_iff in Hpure as [Hhead Htail].
    cbn [eval_pure_prefix] in E;destruct (eval_pure_instruction _ _ _ _) as [middle|r| |r|r] eqn:Emiddle;
      cbn [bind_execution] in E;try discriminate.
    assert (Hprimitive:primitive_instruction instruction=true) by
      (destruct instruction;cbn [pure_prefix_instruction] in Hhead;try discriminate;reflexivity).
    eapply Kcert.Spec.machine.ThreadCorrespondence.thread_execution_step.
    + cbn [fold_right];rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext),
        (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hhead),Emiddle;reflexivity.
    + eapply IH;[exact Hcontext|exact Htail|exact E].
Qed.

Theorem retained_prefix_fresh_agreement : forall prefix generated bound iw first_context second_context initial first second,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  forallb (bounded_scalar_prefix_instructionb bound) prefix=true ->
  forallb (fresh_pure_instructionb bound) generated=true ->
  eval_pure_prefix iw first_context prefix initial=Returned first ->
  eval_pure_prefix iw second_context (prefix++generated) initial=Returned second ->
  environments_agree_below bound first second.
Proof.
  intros prefix generated bound iw first_context second_context initial first second Hfirst Hsecond Hprefix Hgenerated Efirst Esecond.
  rewrite pure_prefix_append in Esecond;destruct (eval_pure_prefix iw second_context prefix initial) as [middle|r| |r|r] eqn:Emiddle;
    cbn [bind_execution] in Esecond;try discriminate.
  destruct (bounded_scalar_prefix_correspondence prefix bound iw first_context second_context initial initial first
    Hfirst Hsecond (environments_agree_below_refl _ _) Hprefix Efirst) as [actual [Eactual Hagree]].
  rewrite Emiddle in Eactual;inversion Eactual;subst actual.
  eapply environments_agree_below_trans;[exact Hagree|eapply pure_prefix_preserves_below;[exact Hgenerated|exact Esecond]].
Qed.
