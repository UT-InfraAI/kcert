(** Complete local replacements compose with ordinary publication prefixes. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import contextual.ContextualAdmission base.OrdinaryTerminalSuffix prefix.PurePrefix prefix.PurePrefixCorrespondence.
Import ListNotations.
Section Local.
Context(iw:index_width)(scope:thread_execution_context->Prop)(facts:admission_facts).
Record checked_local_replacement(source candidate:structured_instruction):={
 replacement_admission:contextual_instruction_admission iw scope facts candidate;
 replacement_evaluation:forall cfg context base_memory env memory source_fuel target_fuel local final,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base_memory facts env->
 memory_initialized_extension base_memory memory->
 (N.to_nat(contextual_instruction_budget _ _ _ _ replacement_admission)<=target_fuel)%nat->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)source env memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)candidate env memory=Returned(local,final)
}.
Theorem checked_local_publication_prefix : forall source candidate(checked:checked_local_replacement source candidate)
 cfg context base_memory env memory source_fuel target_fuel local expected following_types following continuation
 terminal_expected terminal_types operation operands terminal_following terminal_env terminal_continuation final_memory,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base_memory facts env->memory_initialized_extension base_memory memory->
 (N.to_nat(contextual_instruction_budget _ _ _ _(replacement_admission _ _ checked))<=target_fuel)%nat->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)source env memory=Returned(local,memory)->
 thread_execution iw cfg context(ThreadRunning expected following_types(RegionDo source following)env continuation)memory
 (ThreadRunning terminal_expected terminal_types(RegionDo(BarrierInstruction operation operands)terminal_following)terminal_env terminal_continuation)final_memory->
 thread_execution iw cfg context(ThreadRunning expected following_types(RegionDo candidate following)env continuation)memory
 (ThreadRunning terminal_expected terminal_types(RegionDo(BarrierInstruction operation operands)terminal_following)terminal_env terminal_continuation)final_memory.
Proof.
 intros source candidate checked cfg context base_memory env memory source_fuel target_fuel local expected following_types following continuation
 terminal_expected terminal_types operation operands terminal_following terminal_env terminal_continuation final_memory Scope Context Models Extension Budget Source Full.
 pose proof(replacement_evaluation source candidate checked cfg context base_memory env memory source_fuel target_fuel local memory Scope Context Models Extension Budget Source)as Target.
 assert(SourcePrefix:thread_execution iw cfg context(ThreadRunning expected following_types(RegionDo source following)env continuation)memory
 (ThreadRunning expected following_types following local continuation)memory).
 { eapply instruction_thread_execution;[exact Context| |exact Source].
   unfold region_thread_correspondence;intros;eapply eval_region_thread_execution;eassumption. }
 pose proof(thread_execution_barrier_suffix iw cfg context _ _ _ _ terminal_expected terminal_types operation operands terminal_following terminal_env terminal_continuation final_memory SourcePrefix Full)as Suffix.
 eapply thread_execution_trans;[|exact Suffix].
 eapply instruction_thread_execution;[exact Context| |exact Target].
 unfold region_thread_correspondence;intros;eapply eval_region_thread_execution;eassumption.
Qed.
Theorem checked_local_full_publication_prefix : forall source candidate(checked:checked_local_replacement source candidate)
 cfg context base_memory origin env prefix memory source_fuel target_fuel local expected following_types following continuation
 terminal_expected terminal_types operation operands terminal_following terminal_env terminal_continuation final_memory,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base_memory facts env->memory_initialized_extension base_memory memory->
 (N.to_nat(contextual_instruction_budget _ _ _ _(replacement_admission _ _ checked))<=target_fuel)%nat->
 forallb pure_prefix_instruction prefix=true->eval_pure_prefix iw context prefix origin=Returned env->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)source env memory=Returned(local,memory)->
 thread_execution iw cfg context(ThreadRunning expected following_types(fold_right RegionDo(RegionDo source following)prefix)origin continuation)memory
 (ThreadRunning terminal_expected terminal_types(RegionDo(BarrierInstruction operation operands)terminal_following)terminal_env terminal_continuation)final_memory->
 thread_execution iw cfg context(ThreadRunning expected following_types(fold_right RegionDo(RegionDo candidate following)prefix)origin continuation)memory
 (ThreadRunning terminal_expected terminal_types(RegionDo(BarrierInstruction operation operands)terminal_following)terminal_env terminal_continuation)final_memory.
Proof.
 intros source candidate checked cfg context base_memory origin env prefix memory source_fuel target_fuel local expected following_types following continuation
 terminal_expected terminal_types operation operands terminal_following terminal_env terminal_continuation final_memory Scope Context Models Extension Budget Pure History Source Full.
 pose proof(pure_prefix_thread_execution prefix iw cfg context expected following_types(RegionDo source following)origin env memory continuation Context Pure History)as Setup.
 pose proof(thread_execution_barrier_suffix iw cfg context _ _ _ _ terminal_expected terminal_types operation operands terminal_following terminal_env terminal_continuation final_memory Setup Full)as LocalFull.
 eapply thread_execution_trans.
 - eapply pure_prefix_thread_execution;[exact Context|exact Pure|exact History].
 - eapply checked_local_publication_prefix;[exact Scope|exact Context|exact Models|exact Extension|exact Budget|exact Source|exact LocalFull].
Qed.

End Local.
