(** * Exact execution decomposition for a structured instruction prefix.
    This interpreter records the remaining fuel and environment at a boundary.
    It uses the same instruction executor and nested-region runner as the source. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses Require Import readonly.ReadonlyRegion.
From Kcert.Analyses Require Import execution.StructuredBindingFrame.
Import ListNotations.

Fixpoint eval_instruction_prefix fuel iw cfg context instructions env memory {struct instructions}
  : execution_outcome (nat * (runtime_environment * byte_memory)) :=
  match instructions with
  | []=>Returned (fuel,(env,memory))
  | instruction::following=>bind_execution (check_execution_context iw context) (fun _=>
      match fuel with
      | O=>Exhausted
      | S rest=>bind_execution (eval_instruction_in_context iw cfg context rest
          (eval_region_in_context rest iw cfg context) instruction env memory)
          (fun '(local,state)=>eval_instruction_prefix rest iw cfg context following local state)
      end)
  end.
Theorem region_prefix_execution : forall instructions fuel iw cfg context expected types tail env memory,
  eval_region_in_context fuel iw cfg context expected types (fold_right RegionDo tail instructions) env memory=
  bind_execution (eval_instruction_prefix fuel iw cfg context instructions env memory)
    (fun '(remaining,(local,state))=>eval_region_in_context remaining iw cfg context expected types tail local state).
Proof.
  induction instructions as [|instruction following IH];intros;[reflexivity|].
  destruct fuel as [|rest];cbn [fold_right eval_instruction_prefix eval_region_in_context];
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
  destruct (eval_instruction_in_context iw cfg context rest (eval_region_in_context rest iw cfg context) instruction env memory)
    as [[local state]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
  apply IH.
Qed.
Theorem instruction_prefix_preserves_existing : forall instructions fuel iw cfg context env memory remaining local final,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
  forall id value,env id=Some value -> local id=Some value.
Proof.
  induction instructions as [|instruction following IH];intros fuel iw cfg context env memory remaining local final E id value Hknown.
  - cbn [eval_instruction_prefix] in E;inversion E;subst;exact Hknown.
  - cbn [eval_instruction_prefix] in E.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    destruct fuel as [|rest];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context rest (eval_region_in_context rest iw cfg context) instruction env memory)
      as [[next state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E;try discriminate.
    eapply IH;[exact E|].
    eapply structured_instruction_preserves_existing;[exact Estep|exact Hknown].
Qed.
Theorem region_prefix_returned : forall instructions fuel iw cfg context expected types tail env memory values final,
  eval_region_in_context fuel iw cfg context expected types (fold_right RegionDo tail instructions) env memory=Returned (values,final) ->
  exists remaining local state,
    eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,state)) /\
    eval_region_in_context remaining iw cfg context expected types tail local state=Returned (values,final).
Proof.
  intros;rewrite region_prefix_execution in H.
  destruct (eval_instruction_prefix _ _ _ _ _ _ _) as [[remaining [local state]]|reason| |reason|reason] eqn:E;
    cbn [bind_execution] in H;try discriminate.
  exists remaining,local,state;auto.
Qed.
Theorem readonly_prefix_memory : forall instructions fuel iw cfg context env memory remaining local final,
  forallb readonly_primitiveb instructions=true ->
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) -> final=memory.
Proof.
  induction instructions as [|instruction following IH];intros fuel iw cfg context env memory remaining local final Hr E;
    cbn [eval_instruction_prefix] in E.
  - inversion E;reflexivity.
  - apply Bool.andb_true_iff in Hr as [Hhead Htail].
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    destruct fuel as [|rest];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context rest (eval_region_in_context rest iw cfg context) instruction env memory)
      as [[next state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E;try discriminate.
    pose proof (readonly_primitive_memory _ _ _ _ _ _ _ _ _ _ Hhead Estep) as ->.
    eapply IH;eassumption.
Qed.
