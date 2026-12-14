(** Primitive prefix success is the same sequence of actual thread steps. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR ExecutionOutcome RuntimeStructured.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import prefix.PrefixExecution.
Import ListNotations.
Theorem actual_primitive_prefix_control : forall instructions fuel iw cfg context env memory remaining local final expected types following rest,
 forallb primitive_instruction instructions=true ->check_execution_context iw context=Returned tt ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final)) ->
 thread_execution iw cfg context(ThreadRunning expected types(fold_right RegionDo following instructions)env rest)memory
 (ThreadRunning expected types following local rest)final.
Proof.
 induction instructions as[|instruction instructions IH];intros fuel iw cfg context env memory remaining local final expected types following rest Primitive Context Execute.
 - cbn[eval_instruction_prefix]in Execute;inversion Execute;subst;constructor.
 - apply andb_true_iff in Primitive as[Head Tail].
   cbn[eval_instruction_prefix]in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
   destruct fuel as[|fuel];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[middle state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
   eapply thread_execution_step with(middle:=ThreadRunning expected types(fold_right RegionDo following instructions)middle rest)(next_memory:=state).
   + cbn[fold_right];rewrite(step_thread_primitive_correspondence iw cfg context expected types instruction(fold_right RegionDo following instructions)env rest memory fuel
      (eval_region_in_context fuel iw cfg context)Head Context),Step;reflexivity.
   + eapply IH;eassumption.
Qed.
