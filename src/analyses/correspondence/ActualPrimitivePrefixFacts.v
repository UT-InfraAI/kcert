(** Actual setup evaluation reaches the exact facts retained by its checked
    primitive prefix. These facts include absence, not only known values. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.contextual Require Import ContextualAdmission ContextualSuccessfulFacts.
From Kcert.Analyses.admission Require Import PrimitivePrefixAdmissionControl.

Theorem actual_readonly_primitive_tree_facts:forall iw scope facts instructions final_facts
 (tree:contextual_readonly_primitive_prefix iw scope facts instructions final_facts)
 cfg context base environment memory fuel remaining after final,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base facts environment->
 memory_initialized_extension base memory->
 eval_instruction_prefix fuel iw cfg context instructions environment memory=Returned(remaining,(after,final))->
 admission_environment_models iw cfg(execution_access_context context)base final_facts after/\
 memory_initialized_extension base final.
Proof.
 intros iw scope facts instructions final_facts tree;induction tree;
 intros cfg context base environment memory fuel remaining after written Scope Context Models Initialized Actual.
 - cbn[eval_instruction_prefix]in Actual;injection Actual as <- <- <-;auto.
 - cbn[eval_instruction_prefix]in Actual;rewrite Context in Actual;cbn[bind_execution]in Actual.
   destruct fuel as[|fuel];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
     instruction environment memory)as[[local state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Actual;try discriminate.
   destruct(contextual_instruction_facts_after_success _ _ _ _ checked cfg context base environment memory fuel local state
     Scope Context Models Initialized Step)as[Next Extended].
   eapply IHtree;[exact Scope|exact Context|exact Next|exact Extended|exact Actual].
Qed.

Theorem actual_checked_readonly_primitive_prefix_facts:forall iw scope facts instructions
 (checked:checked_readonly_primitive_prefix iw scope facts instructions)cfg context base environment memory fuel remaining after final,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base facts environment->
 memory_initialized_extension base memory->
 eval_instruction_prefix fuel iw cfg context instructions environment memory=Returned(remaining,(after,final))->
 admission_environment_models iw cfg(execution_access_context context)base(readonly_primitive_final_facts _ _ _ _ checked)after/\
 memory_initialized_extension base final.
Proof.
 intros;eapply(actual_readonly_primitive_tree_facts _ _ _ _ _(readonly_primitive_prefix_tree _ _ _ _ checked));eassumption.
Qed.
