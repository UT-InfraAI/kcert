(** Floating evaluation facts retained from actual decoded readonly runs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar StructuredIR FloatingOps RuntimeBinding ExecutionOutcome RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
Import ListNotations.
Lemma lookup_bindings_kept : forall before after ids values,
 existing_bindings_preserved before after -> lookup_bindings before ids=Returned values ->
 lookup_bindings after ids=Returned values.
Proof.
 intros before after ids;induction ids as[|id rest IH];intros values Preserved Found;[exact Found|].
 cbn in Found|-*;destruct(before id)as[value|]eqn:Bound;[|discriminate].
 rewrite(Preserved _ _ Bound).
 destruct(lookup_bindings before rest)as[tail| | | |]eqn:Tail;cbn in Found;try discriminate.
 rewrite(IH _ Preserved eq_refl);exact Found.
Qed.
Section Facts.
Context(iw:index_width)(cfg:byte_memory_config)(context:thread_execution_context).
(** Declared hardware arithmetic gives no fact: the facts have no hardware model (#370). *)
Definition floating_instruction_fact (env:runtime_environment) instruction:Prop:=match instruction with
 |FloatingInstruction id operation operands=>if floating_operation_hardware operation then True else exists args value,
  lookup_bindings env operands=Returned args /\ eval_floating iw operation args=Returned value /\ env id=Some value
 |_=>True end.
Definition complete_readonly_fact memory env instruction:=
 instruction_fact iw cfg context memory env instruction /\ floating_instruction_fact env instruction.
Lemma floating_instruction_fact_kept : forall before after instruction,
 existing_bindings_preserved before after ->floating_instruction_fact before instruction ->
 floating_instruction_fact after instruction.
Proof.
 intros before after instruction Preserved Fact;destruct instruction;cbn in Fact|-*;try exact I.
 destruct(floating_operation_hardware operation);[exact I|].
 destruct Fact as[args[value[Args[Eval Bound]]]].
 exists args,value;repeat split;[eapply lookup_bindings_kept;eassumption|exact Eval|apply Preserved;exact Bound].
Qed.
Lemma actual_floating_step_fact : forall fuel run instruction env memory local final,
 readonly_instruction instruction ->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final) ->
 floating_instruction_fact local instruction.
Proof.
 intros fuel run instruction env memory local final Readonly Step.
 pose proof(readonly_step iw cfg context _ _ _ _ _ _ _ Readonly Step)as[_[Preserved _]].
 destruct instruction;cbn;try exact I.
 destruct(floating_operation_hardware operation)eqn:Hardware;[exact I|].
 destruct(floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ Step)
 as[_[args[value[Args[Eval[Bound[Value _]]]]]]].
 rewrite(eval_floating_in_non_hardware _ _ _ _ Hardware)in Eval.
 exists args,value;repeat split;[eapply lookup_bindings_kept;eassumption|exact Eval|exact Value].
Qed.
Theorem actual_readonly_floating_run_facts : forall instructions env memory final last,
 Forall readonly_instruction instructions -> run_executes iw cfg context instructions env memory final last ->
 last=memory /\ existing_bindings_preserved env final /\
 Forall (complete_readonly_fact memory final) instructions.
Proof.
 intros instructions env memory final last Readonly Executes.
 induction Executes as[env memory|fuel run instruction rest env memory middle state final last Step Rest IH].
 - repeat split;try reflexivity;[intros id value Bound;exact Bound|constructor].
 - inversion Readonly as[|? ? Head Tail];subst.
   pose proof(actual_floating_step_fact _ _ _ _ _ _ _ Head Step)as FloatFact.
   destruct(readonly_step iw cfg context _ _ _ _ _ _ _ Head Step)as[-> [Preserved[Fact _]]].
   destruct(IH Tail)as[Last[Later Facts]].
   split;[exact Last|split;[intros id value Bound;apply Later,Preserved,Bound|]].
   constructor;[split|exact Facts].
   + eapply instruction_fact_preserved;eassumption.
   + eapply floating_instruction_fact_kept;eassumption.
Qed.
End Facts.
Print Assumptions actual_readonly_floating_run_facts.
