(** Finite silent controller paths remain valid while other threads change
    memory. Each edge is an actual step and has no memory-access event. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixHistory prefix.PurePrefixCorrespondence execution.VoidScopeControl.
Import ListNotations.

Inductive silent_thread_path iw cfg context:thread_control->nat->thread_control->Prop:=
 |SilentPathDone:forall control,silent_thread_path iw cfg context control 0 control
 |SilentPathStep:forall first middle count final,
 (forall memory,step_thread iw cfg context first memory=Returned(middle,memory) /\
 thread_access iw cfg context first memory=Returned None) ->
 silent_thread_path iw cfg context middle count final ->
 silent_thread_path iw cfg context first(S count)final.

Theorem silent_path_append : forall iw cfg context first count middle,
 silent_thread_path iw cfg context first count middle ->forall remaining final,
 silent_thread_path iw cfg context middle remaining final ->
 silent_thread_path iw cfg context first(count+remaining)final.
Proof. intros iw cfg context first count middle Path;induction Path;intros remaining last Later;cbn;[exact Later|econstructor;eauto]. Qed.

Theorem silent_path_run : forall iw cfg context first count final,
 silent_thread_path iw cfg context first count final ->forall memory,
 run_thread_steps count iw cfg context first memory=Returned(final,memory).
Proof.
 intros iw cfg context first count final Path;induction Path;intro memory;[reflexivity|].
 cbn[run_thread_steps];rewrite(proj1(H memory));cbn[bind_execution];apply IHPath.
Qed.

Theorem silent_path_execution : forall iw cfg context first count final,
 silent_thread_path iw cfg context first count final ->forall memory,
 thread_execution iw cfg context first memory final memory.
Proof. intros;eapply run_thread_steps_execution;eapply silent_path_run;exact H. Qed.

Theorem silent_path_step_inverse : forall iw cfg context first count final memory active written,
 silent_thread_path iw cfg context first(S count)final ->
 step_thread iw cfg context first memory=Returned(active,written) ->
 written=memory /\thread_access iw cfg context first memory=Returned None /\
 silent_thread_path iw cfg context active count final.
Proof.
 intros iw cfg context first count final memory active written Path Step.
 inversion Path as[|a middle n last Edge Tail];subst;destruct(Edge memory)as[Actual Silent];rewrite Actual in Step;injection Step as <- <-;auto.
Qed.

Theorem silent_path_enabled : forall iw cfg context first count final,
 silent_thread_path iw cfg context first(S count)final ->forall memory,
 exists active,step_thread iw cfg context first memory=Returned(active,memory) /\
 thread_access iw cfg context first memory=Returned None /\silent_thread_path iw cfg context active count final.
Proof. intros iw cfg context first count final Path memory;inversion Path as[|a middle n last Edge Tail];subst;exists middle;split;[exact(proj1(Edge memory))|];split;[exact(proj2(Edge memory))|exact Tail]. Qed.

Theorem pure_prefix_silent_path : forall prefix iw cfg context expected types following first local continuation,
 check_execution_context iw context=Returned tt ->forallb pure_prefix_instruction prefix=true ->
 eval_pure_prefix iw context prefix first=Returned local ->
 silent_thread_path iw cfg context
 (ThreadRunning expected types(fold_right RegionDo following prefix)first continuation)(length prefix)
 (ThreadRunning expected types following local continuation).
Proof.
 induction prefix as[|instruction rest IH];intros iw cfg context expected types following first local continuation Context Pure Run.
 - cbn[eval_pure_prefix]in Run;injection Run as <-;constructor.
 - cbn[forallb]in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
   cbn[eval_pure_prefix]in Run.
   destruct(eval_pure_instruction iw context instruction first)as[middle|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Run;try discriminate.
   cbn[fold_right length];econstructor.
   + intro memory;split.
     * rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner
       (pure_history_instruction_is_primitive _ Head)Context),
       (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Head),Step;reflexivity.
     * destruct instruction;cbn[pure_prefix_instruction]in Head;try discriminate;reflexivity.
   + eapply IH;eassumption.
Qed.

Theorem void_scope_entry_path : forall iw cfg context expected types truth yes no following env rest,
 check_execution_context iw context=Returned tt ->lookup_scalar env truth=Returned(Bits(Integer W1)1) ->
 silent_thread_path iw cfg context(ThreadRunning expected types(RegionDo(IfInstruction truth[][]yes no)following)env rest)1
 (ThreadRunning YieldExit[]yes env(ResumeBranch(void_scope_parent expected types following env)rest)).
Proof.
 intros iw cfg context expected types truth yes no following env rest Context Truth;econstructor;[|constructor].
 intro memory;split;[apply void_scope_entry;assumption|reflexivity].
Qed.

Theorem void_scope_exit_path : forall iw cfg context expected types following parent local rest,
 check_execution_context iw context=Returned tt ->
 silent_thread_path iw cfg context
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])local(ResumeBranch(void_scope_parent expected types following parent)rest))1
 (ThreadRunning expected types following parent rest).
Proof.
 intros iw cfg context expected types following parent local rest Context;econstructor;[|constructor].
 intro memory;split;[exact(void_scope_exit iw cfg context expected types following parent local rest memory Context)|reflexivity].
Qed.
