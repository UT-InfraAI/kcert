(** Partial address macros remain defined and silent inside structured control. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace ThreadCorrespondence.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixHistory prefix.PrefixExecution.
Import ListNotations.
Definition coalesced_macro_history iw context instructions following initial expected types rest control:=
 exists done remaining env,instructions=done++remaining /\forallb pure_prefix_instruction remaining=true /\
 eval_pure_prefix iw context done initial=Returned env /\
 control=ThreadRunning expected types(fold_right RegionDo following remaining)env rest.
Theorem coalesced_macro_history_initial:forall iw context instructions following initial expected types rest,
 forallb pure_prefix_instruction instructions=true->
 coalesced_macro_history iw context instructions following initial expected types rest
 (ThreadRunning expected types(fold_right RegionDo following instructions)initial rest).
Proof. intros;exists[],instructions,initial;cbn;auto. Qed.
Lemma coalesced_macro_pure_head_step:forall iw cfg context instruction following env expected types rest memory active final,
 pure_prefix_instruction instruction=true->check_execution_context iw context=Returned tt->
 step_thread iw cfg context(ThreadRunning expected types(RegionDo instruction following)env rest)memory=Returned(active,final)->
 exists local,eval_pure_instruction iw context instruction env=Returned local /\final=memory /\
 active=ThreadRunning expected types following local rest.
Proof.
 intros iw cfg context instruction following env expected types rest memory active final Pure Context Step.
 rewrite(step_thread_primitive_correspondence iw cfg context expected types instruction following env rest memory
 0 no_nested_runner(pure_history_instruction_is_primitive _ Pure)Context)in Step.
 rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Pure)in Step.
 destruct(eval_pure_instruction iw context instruction env)as[local|reason| |reason|reason]eqn:Execute;
 cbn[bind_execution]in Step;try discriminate;inversion Step;subst;exists local;auto.
Qed.
Theorem coalesced_macro_history_step:forall iw cfg context instructions following initial expected types rest control memory active final,
 check_execution_context iw context=Returned tt->
 coalesced_macro_history iw context instructions following initial expected types rest control->
 (forall env,control<>ThreadRunning expected types following env rest)->
 step_thread iw cfg context control memory=Returned(active,final)->
 final=memory /\coalesced_macro_history iw context instructions following initial expected types rest active.
Proof.
 intros iw cfg context instructions following initial expected types rest control memory active final Context
 [done[remaining[env[Syntax[Pure[Execute Shape]]]]]]NotReady Step;subst control.
 destruct remaining as[|instruction remaining];[exfalso;apply(NotReady env);reflexivity|].
 cbn[forallb]in Pure;apply andb_true_iff in Pure as[First Rest].
 cbn[fold_right]in Step.
 destruct(coalesced_macro_pure_head_step _ _ _ _ _ _ _ _ _ _ _ _ First Context Step)as[local[Head[Memory Active]]].
 split;[exact Memory|];exists(done++[instruction]),remaining,local;split.
 - rewrite Syntax,<-app_assoc;reflexivity.
 - split;[exact Rest|];split;[eapply pure_prefix_history_add_step;eassumption|exact Active].
Qed.
Theorem coalesced_macro_history_progress:forall iw cfg context instructions following initial expected types rest control memory final,
 check_execution_context iw context=Returned tt->eval_pure_prefix iw context instructions initial=Returned final->
 coalesced_macro_history iw context instructions following initial expected types rest control->
 (forall env,control<>ThreadRunning expected types following env rest)->
 exists active,step_thread iw cfg context control memory=Returned(active,memory) /\
 coalesced_macro_history iw context instructions following initial expected types rest active.
Proof.
 intros iw cfg context instructions following initial expected types rest control memory final Context Complete History NotReady.
 pose proof History as Past;destruct Past as[done[remaining[env[Syntax[Pure[Execute Shape]]]]]];subst control.
 rewrite Syntax,pure_prefix_append,Execute in Complete;cbn[bind_execution]in Complete.
 destruct remaining as[|instruction remaining];[exfalso;apply(NotReady env);reflexivity|].
 cbn[forallb]in Pure;apply andb_true_iff in Pure as[First Rest].
 cbn[eval_pure_prefix]in Complete.
 destruct(eval_pure_instruction iw context instruction env)as[local|reason| |reason|reason]eqn:Head;
 cbn[bind_execution]in Complete;try discriminate.
 assert(Step:step_thread iw cfg context
 (ThreadRunning expected types(fold_right RegionDo following(instruction::remaining))env rest)memory=
 Returned(ThreadRunning expected types(fold_right RegionDo following remaining)local rest,memory)).
 { cbn[fold_right];rewrite(step_thread_primitive_correspondence iw cfg context expected types instruction
 (fold_right RegionDo following remaining)env rest memory 0 no_nested_runner(pure_history_instruction_is_primitive _ First)Context),
 (pure_instruction_memory_independent _ _ _ _ _ _ _ _ First),Head;reflexivity. }
 eexists;split;[exact Step|].
 exact(proj2(coalesced_macro_history_step _ _ _ _ _ _ _ _ _ _ _ _ _ Context History NotReady Step)).
Qed.
Theorem coalesced_macro_history_silent:forall iw cfg context instructions following initial expected types rest control memory,
 coalesced_macro_history iw context instructions following initial expected types rest control->
 (forall env,control<>ThreadRunning expected types following env rest)->thread_access iw cfg context control memory=Returned None.
Proof.
 intros iw cfg context instructions following initial expected types rest control memory
 [done[remaining[env[Syntax[Pure[Execute Shape]]]]]]NotReady;subst control.
 destruct remaining as[|instruction remaining];[exfalso;apply(NotReady env);reflexivity|].
 cbn[forallb]in Pure;apply andb_true_iff in Pure as[First Rest].
 destruct instruction;cbn[pure_prefix_instruction]in First;try discriminate;reflexivity.
Qed.
