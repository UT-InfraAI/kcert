(** Actual small-step pure-prefix history gives the exact executed guard prefix. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution.
Import ListNotations.
Theorem pure_prefix_history_actual_prefix :forall instructions iw cfg context initial local memory extra,
 forallb pure_prefix_instruction instructions=true ->check_execution_context iw context=Returned tt ->
 eval_pure_prefix iw context instructions initial=Returned local ->
 eval_instruction_prefix(length instructions+extra)iw cfg context instructions initial memory=
 Returned(extra,(local,memory)).
Proof.
 induction instructions as[|instruction instructions IH];intros iw cfg context initial local memory extra Pure Context Execute.
 - cbn[eval_pure_prefix]in Execute;inversion Execute;reflexivity.
 - cbn[forallb]in Pure;apply andb_true_iff in Pure as[First Rest].
   cbn[eval_pure_prefix]in Execute.
   destruct(eval_pure_instruction iw context instruction initial)as[middle|reason| |reason|reason]eqn:Head;
   cbn[bind_execution]in Execute;try discriminate.
   cbn[length Nat.add eval_instruction_prefix];rewrite Context;cbn[bind_execution].
   rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ First),Head;cbn[bind_execution].
   eapply IH;eassumption.
Qed.
Theorem pure_prefix_history_add_step :forall done instruction iw context initial env local,
 eval_pure_prefix iw context done initial=Returned env ->eval_pure_instruction iw context instruction env=Returned local ->
 eval_pure_prefix iw context(done++[instruction])initial=Returned local.
Proof. intros;rewrite pure_prefix_append,H;cbn[bind_execution eval_pure_prefix];rewrite H0;reflexivity. Qed.
Lemma pure_history_instruction_is_primitive :forall instruction,
 pure_prefix_instruction instruction=true ->primitive_instruction instruction=true.
Proof. intros instruction Pure;destruct instruction;cbn[pure_prefix_instruction]in Pure;try discriminate;reflexivity. Qed.
Theorem actual_pure_prefix_head_step :forall iw cfg context instruction following env rest memory active final,
 pure_prefix_instruction instruction=true ->check_execution_context iw context=Returned tt ->
 step_thread iw cfg context(ThreadRunning ReturnExit[](RegionDo instruction following)env rest)memory=Returned(active,final)->
 exists local,eval_pure_instruction iw context instruction env=Returned local /\final=memory /\
 active=ThreadRunning ReturnExit[]following local rest.
Proof.
 intros iw cfg context instruction following env rest memory active final Pure Context Step.
 rewrite(step_thread_primitive_correspondence iw cfg context ReturnExit[]instruction following env rest memory
 0 no_nested_runner(pure_history_instruction_is_primitive _ Pure)Context)in Step.
 rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Pure)in Step.
 destruct(eval_pure_instruction iw context instruction env)as[local|reason| |reason|reason]eqn:Execute;
 cbn[bind_execution]in Step;try discriminate.
 inversion Step;subst;exists local;auto.
Qed.
