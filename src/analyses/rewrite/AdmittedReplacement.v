(** * Exact local replacements inside admitted serial regions.
    Facts come from the source, and completed evaluations may use different
    interpreter budgets. This interface is independent of the arithmetic body. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingTransportTotality StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmission
  execution.StructuredFuelMonotonicity rewrite.LocalReplacement.
Import ListNotations.

Lemma completed_instruction_unique : forall iw cfg context instruction env memory first_fuel second_fuel local final other last,
 eval_instruction_in_context iw cfg context first_fuel (eval_region_in_context first_fuel iw cfg context) instruction env memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context second_fuel (eval_region_in_context second_fuel iw cfg context) instruction env memory=Returned(other,last)->
 local=other /\ final=last.
Proof.
 intros iw cfg context instruction env memory first_fuel second_fuel local final other last First Second.
 pose proof(instruction_complete_more_fuel iw cfg context first_fuel (Nat.max first_fuel second_fuel)
  (eval_region_in_context first_fuel iw cfg context)(eval_region_in_context (Nat.max first_fuel second_fuel) iw cfg context)
  instruction env memory local final (Nat.le_max_l _ _)
  ltac:(unfold completed_region_runner_refinement;intros;eapply region_complete_more_fuel;[apply Nat.le_max_l|eassumption]) First)as A.
 pose proof(instruction_complete_more_fuel iw cfg context second_fuel (Nat.max first_fuel second_fuel)
  (eval_region_in_context second_fuel iw cfg context)(eval_region_in_context (Nat.max first_fuel second_fuel) iw cfg context)
  instruction env memory other last (Nat.le_max_r _ _)
  ltac:(unfold completed_region_runner_refinement;intros;eapply region_complete_more_fuel;[apply Nat.le_max_r|eassumption]) Second)as B.
 rewrite A in B;injection B;auto.
Qed.
Lemma completed_region_unique : forall iw cfg context expected types region env memory first_fuel second_fuel out final other last,
 eval_region_in_context first_fuel iw cfg context expected types region env memory=Returned(out,final)->
 eval_region_in_context second_fuel iw cfg context expected types region env memory=Returned(other,last)->
 out=other /\ final=last.
Proof.
 intros.
 pose proof(region_complete_more_fuel first_fuel (Nat.max first_fuel second_fuel) iw cfg context expected types region env memory out final (Nat.le_max_l _ _) H)as A.
 pose proof(region_complete_more_fuel second_fuel (Nat.max first_fuel second_fuel) iw cfg context expected types region env memory other last (Nat.le_max_r _ _) H0)as B.
 rewrite A in B;injection B;auto.
Qed.
Lemma completed_instruction_models : forall iw scope facts instruction
 (checked:contextual_instruction_admission iw scope facts instruction)
 cfg context base env memory fuel local final,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base facts env->
 memory_initialized_extension base memory->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(local,final)->
 admission_environment_models iw cfg(execution_access_context context)base(contextual_instruction_next _ _ _ _ checked)local /\
 memory_initialized_extension base final.
Proof.
 intros iw scope facts instruction checked cfg context base env memory fuel local final Scope Context Models Init Run.
 destruct(contextual_instruction_total _ _ _ _ checked cfg context base env memory
  (N.to_nat(contextual_instruction_budget _ _ _ _ checked)) Scope Context Models Init (Nat.le_refl _))
  as[other[last[Other[Next Last]]]].
 destruct(completed_instruction_unique _ _ _ _ _ _ _ _ _ _ _ _ Run Other)as[-> ->];auto.
Qed.
Lemma completed_value_region_models : forall iw scope expected facts types region
 (checked:contextual_value_region_admission iw scope expected facts types region)
 cfg context base env memory fuel out final,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base facts env->
 memory_initialized_extension base memory->
 eval_region_in_context fuel iw cfg context expected types region env memory=Returned(out,final)->
 Forall2(defined_runtime_value iw)types out /\ memory_initialized_extension base final.
Proof.
 intros iw scope expected facts types region checked cfg context base env memory fuel out final Scope Context Models Init Run.
 destruct(contextual_value_region_admission_total _ _ _ _ _ _ checked cfg context base env memory
  (N.to_nat(contextual_value_region_admission_budget _ _ _ _ _ _ checked)) Scope Context Models Init (Nat.le_refl _))
  as[other[last[Other[Types Last]]]].
 destruct(completed_region_unique iw cfg context expected types region env memory fuel _ out final other last Run Other)as[-> ->];auto.
Qed.

Section Replacements.
Context(iw:index_width)(scope:thread_execution_context->Prop).
Record admitted_instruction_rewrite facts source candidate := {
 rewrite_instruction_source:contextual_instruction_admission iw scope facts source;
 rewrite_instruction_joint:forall cfg context base env memory first_fuel second_fuel local final other last,
  scope context->check_execution_context iw context=Returned tt->
  admission_environment_models iw cfg(execution_access_context context)base facts env->memory_initialized_extension base memory->
  eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)source env memory=Returned(local,final)->
  eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)candidate env memory=Returned(other,last)->
  local=other /\ final=last
}.
Record admitted_region_rewrite expected facts types source candidate := {
 rewrite_region_source:contextual_value_region_admission iw scope expected facts types source;
 rewrite_region_joint:forall cfg context base env memory first_fuel second_fuel out final other last,
  scope context->check_execution_context iw context=Returned tt->
  admission_environment_models iw cfg(execution_access_context context)base facts env->memory_initialized_extension base memory->
  eval_region_in_context first_fuel iw cfg context expected types source env memory=Returned(out,final)->
  eval_region_in_context second_fuel iw cfg context expected types candidate env memory=Returned(other,last)->
  out=other /\ final=last
}.
Definition admitted_instruction_identity facts instruction(checked:contextual_instruction_admission iw scope facts instruction):
 admitted_instruction_rewrite facts instruction instruction.
Proof. refine {|rewrite_instruction_source:=checked|};intros;eapply completed_instruction_unique;eassumption. Defined.
Definition admitted_region_identity expected facts types region(checked:contextual_value_region_admission iw scope expected facts types region):
 admitted_region_rewrite expected facts types region region.
Proof. refine {|rewrite_region_source:=checked|};intros;eapply completed_region_unique;eassumption. Defined.
Definition admitted_local_replacement facts source candidate
 (checked:contextual_instruction_admission iw scope facts source)
 (local:checked_local_replacement iw scope facts source candidate):
 admitted_instruction_rewrite facts source candidate.
Proof.
 refine {|rewrite_instruction_source:=checked|}.
 intros cfg context base env memory first_fuel second_fuel out final other last Scope Context Models Init First Second.
 pose proof(replacement_evaluation _ _ _ _ _ local cfg context base env memory first_fuel
  (N.to_nat(contextual_instruction_budget _ _ _ _(replacement_admission _ _ _ _ _ local)))out final
  Scope Context Models Init(Nat.le_refl _)First)as Target.
 eapply completed_instruction_unique;[exact Target|exact Second].
Defined.
Definition admitted_sequence expected facts types source candidate following next
 (head:admitted_instruction_rewrite facts source candidate)
 (tail:admitted_region_rewrite expected(contextual_instruction_next _ _ _ _(rewrite_instruction_source _ _ _ head))types following next):
 admitted_region_rewrite expected facts types(RegionDo source following)(RegionDo candidate next).
Proof.
 refine {|rewrite_region_source:=contextual_value_sequence iw scope expected facts types source following
  (rewrite_instruction_source _ _ _ head)(rewrite_region_source _ _ _ _ _ tail)|}.
 intros cfg context base env memory[|first_fuel][|second_fuel]out final other last Scope Context Models Init First Second;
 cbn[eval_region_in_context]in First,Second;rewrite Context in First,Second;cbn[bind_execution]in First,Second;try discriminate.
 destruct(eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)source env memory)
  as[[local state]|r| |r|r]eqn:Head;cbn[bind_execution]in First;try discriminate.
 destruct(eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)candidate env memory)
  as[[after written]|r| |r|r]eqn:Candidate;cbn[bind_execution]in Second;try discriminate.
 destruct(rewrite_instruction_joint _ _ _ head cfg context base env memory first_fuel second_fuel local state after written
  Scope Context Models Init Head Candidate)as[<- <-].
 destruct(completed_instruction_models _ _ _ _(rewrite_instruction_source _ _ _ head) _ _ _ _ _ _ _ _
  Scope Context Models Init Head)as[Local State].
 eapply(rewrite_region_joint _ _ _ _ _ tail);eassumption.
Defined.
End Replacements.
