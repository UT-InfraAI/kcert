(** Reuse finite structured-prefix admission at the actual successful run.
    A common larger fuel identifies the exact resulting environment and
    memory. In particular, nested tail loops need no supplied result oracle. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import StructuredInstructionChain.
From Kcert.Analyses.fusion Require Import FusedSourceCompletion.
From Kcert.Analyses.contextual Require Import ContextualAdmission ContextualValuePrefix.

Theorem completed_structured_prefix_same_result:forall instructions first_fuel second_fuel iw cfg context environment memory
 first_remaining first_after first_final second_remaining second_after second_final,
 check_execution_context iw context=Returned tt->
 eval_instruction_prefix first_fuel iw cfg context instructions environment memory=Returned(first_remaining,(first_after,first_final))->
 eval_instruction_prefix second_fuel iw cfg context instructions environment memory=Returned(second_remaining,(second_after,second_final))->
 first_after=second_after/\first_final=second_final.
Proof.
 intros instructions first_fuel second_fuel iw cfg context environment memory
 first_remaining first_after first_final second_remaining second_after second_final Context First Second.
 pose proof(returned_prefix_completed_chain _ _ _ _ _ _ _ _ _ _ First)as FirstChain.
 pose proof(returned_prefix_completed_chain _ _ _ _ _ _ _ _ _ _ Second)as SecondChain.
 pose(common:=Nat.max first_fuel second_fuel).
 pose proof(completed_instruction_chain_more_fuel _ _ _ _ _ _ _ _ _ FirstChain common(Nat.le_max_l _ _))as FirstCommon.
 pose proof(completed_instruction_chain_more_fuel _ _ _ _ _ _ _ _ _ SecondChain common(Nat.le_max_r _ _))as SecondCommon.
 pose proof(completed_instruction_chain_prefix _ _ _ _ _ _ _ _ _ Context FirstCommon)as FirstPrefix.
 pose proof(completed_instruction_chain_prefix _ _ _ _ _ _ _ _ _ Context SecondCommon)as SecondPrefix.
 rewrite FirstPrefix in SecondPrefix;injection SecondPrefix;auto.
Qed.

Theorem contextual_value_prefix_facts_after_success:forall iw shape facts instructions
 (checked:checked_contextual_value_prefix iw shape facts instructions)cfg context base environment memory fuel remaining after final,
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base facts environment->
 memory_initialized_extension base memory->
 eval_instruction_prefix fuel iw cfg context instructions environment memory=Returned(remaining,(after,final))->
 admission_environment_models iw cfg(execution_access_context context)base(contextual_prefix_facts _ _ _ _ checked)after/\
 memory_initialized_extension base final.
Proof.
 intros iw shape facts instructions checked cfg context base environment memory fuel remaining after final Scope Context Models Initialized Actual.
 destruct(contextual_prefix_total _ _ _ _ checked cfg context base environment memory
   (N.to_nat(contextual_prefix_budget _ _ _ _ checked))Scope Context Models Initialized(Nat.le_refl _))
   as[other_remaining[other_after[other_final[Other[After Extension]]]]].
 destruct(completed_structured_prefix_same_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Actual Other)as[Same Memory].
 subst;auto.
Qed.
