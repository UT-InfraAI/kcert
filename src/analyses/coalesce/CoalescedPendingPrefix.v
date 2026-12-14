(** Pending pure prefixes have a constructive boundary-or-advance rule. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixHistory coalesce.CoalescedMacroProgress coalesce.CoalescedMacroFrame coalesce.CoalescedCollectiveOrdinary.
Import ListNotations.
Theorem coalesced_prefix_boundary_or_progress:forall iw cfg context prefix following initial expected types rest control memory final,
 check_execution_context iw context=Returned tt->eval_pure_prefix iw context prefix initial=Returned final->
 coalesced_macro_history iw context prefix following initial expected types rest control->
 control=ThreadRunning expected types following final rest \/exists after,
 step_thread iw cfg context control memory=Returned(after,memory) /\
 coalesced_macro_history iw context prefix following initial expected types rest after /\
 coalesced_nonbarrier_control control /\thread_access iw cfg context control memory=Returned None.
Proof.
 intros iw cfg context prefix following initial expected types rest control memory final Context Complete
 [done[remaining[env[Syntax[Pure[Execute Shape]]]]]];subst control.
 rewrite Syntax,pure_prefix_append,Execute in Complete;cbn[bind_execution]in Complete.
 destruct remaining as[|instruction remaining].
 - cbn[eval_pure_prefix]in Complete;inversion Complete;subst env;now left.
 - cbn[eval_pure_prefix]in Complete.
   destruct(eval_pure_instruction iw context instruction env)as[local|reason| |reason|reason]eqn:Head;
   cbn[bind_execution]in Complete;try discriminate.
   cbn[forallb]in Pure;apply andb_true_iff in Pure as[First Rest].
   right;exists(ThreadRunning expected types(fold_right RegionDo following remaining)local rest);split.
   + cbn[fold_right];rewrite(step_thread_primitive_correspondence iw cfg context expected types instruction
     (fold_right RegionDo following remaining)env rest memory 0 no_nested_runner(pure_history_instruction_is_primitive _ First)Context),
     (pure_instruction_memory_independent _ _ _ _ _ _ _ _ First),Head;reflexivity.
   + split.
     * exists(done++[instruction]),remaining,local;split;[rewrite Syntax,<-app_assoc;reflexivity|].
       split;[exact Rest|];split;[eapply pure_prefix_history_add_step;eassumption|reflexivity].
     * split;[apply coalesced_pure_nonbarrier;exact First|].
       destruct instruction;cbn[pure_prefix_instruction]in First;try discriminate;reflexivity.
Qed.
