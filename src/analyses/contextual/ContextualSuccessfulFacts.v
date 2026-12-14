(** Successful source execution reuses an existing contextual fact certificate. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredFuelMonotonicity.
Theorem contextual_instruction_facts_after_success:forall iw scope facts instruction
 (checked:contextual_instruction_admission iw scope facts instruction)cfg context base env memory fuel local final,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base facts env->memory_initialized_extension base memory->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(local,final)->
 admission_environment_models iw cfg(execution_access_context context)base(contextual_instruction_next _ _ _ _ checked)local/\
 memory_initialized_extension base final.
Proof.
 intros iw scope facts instruction checked cfg context base env memory fuel local final Scope Context Models Extension Run.
 pose(larger:=Nat.max fuel(N.to_nat(contextual_instruction_budget _ _ _ _ checked))).
 destruct(contextual_instruction_total _ _ _ _ checked cfg context base env memory larger Scope Context Models Extension
 ltac:(unfold larger;apply Nat.le_max_r))as[after[state[Target[Next State]]]].
 assert(Source:eval_instruction_in_context iw cfg context larger(eval_region_in_context larger iw cfg context)instruction env memory=Returned(local,final)).
 { eapply instruction_complete_more_fuel;[unfold larger;apply Nat.le_max_l| |exact Run].
   unfold completed_region_runner_refinement;intros expected types body environment before values written Execute;
   eapply region_complete_more_fuel;[unfold larger;apply Nat.le_max_l|exact Execute]. }
 rewrite Source in Target;injection Target as <- <-;auto.
Qed.
