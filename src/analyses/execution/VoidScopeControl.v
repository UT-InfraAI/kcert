(** Enter and leave a void SCF scope with the actual resumable executor.
    The caller environment is restored even if the body has local bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace ThreadCorrespondence.
From Kcert.Analyses Require Import execution.ScopedRegionApplication scheduling.ThreadFragmentContext.
Import ListNotations.

Definition void_scope_parent expected types following env:region_resume:={|
 resume_exit:=expected;resume_types:=types;resume_results:=[];resume_region:=following;resume_environment:=env|}.
Definition void_scope_frame expected types following parent rest:thread_fragment_context:={|
 fragment_outer_exit:=YieldExit;fragment_outer_types:=[];fragment_outer_suffix:=RegionEnd YieldExit[];
 fragment_outer_continuation:=ResumeBranch(void_scope_parent expected types following parent)rest|}.

Theorem void_scope_entry : forall iw cfg context expected types truth yes no following env rest memory,
 check_execution_context iw context=Returned tt ->lookup_scalar env truth=Returned(Bits(Integer W1)1) ->
 step_thread iw cfg context(ThreadRunning expected types(RegionDo(IfInstruction truth[][]yes no)following)env rest)memory=
 Returned(ThreadRunning YieldExit[]yes env(ResumeBranch(void_scope_parent expected types following env)rest),memory).
Proof.
 intros iw cfg context expected types truth yes no following env rest memory Context Truth.
 unfold step_thread;rewrite Context;cbn[bind_execution];rewrite Truth;cbn[bind_execution].
 unfold begin_branch;rewrite scoped_true_scalar_check;reflexivity.
Qed.

Theorem void_scope_exit : forall iw cfg context expected types following parent local rest memory,
 check_execution_context iw context=Returned tt ->
 step_thread iw cfg context
 (fragment_control(void_scope_frame expected types following parent rest)(ThreadRunning YieldExit[](RegionEnd YieldExit[])local FinishThread))memory=
 Returned(ThreadRunning expected types following parent rest,memory).
Proof.
 intros iw cfg context expected types following parent local rest memory Context.
 unfold step_thread;cbn[fragment_control void_scope_frame fragment_replace_end].
 rewrite Context;reflexivity.
Qed.

Theorem void_scope_exit_is_silent : forall iw cfg context expected types following parent local rest memory,
 thread_access iw cfg context
 (fragment_control(void_scope_frame expected types following parent rest)(ThreadRunning YieldExit[](RegionEnd YieldExit[])local FinishThread))memory=
 Returned None.
Proof. reflexivity. Qed.

Theorem void_scope_wrap_body : forall iw cfg context expected types truth body no following parent rest memory local final,
 check_execution_context iw context=Returned tt ->lookup_scalar parent truth=Returned(Bits(Integer W1)1) ->
 thread_execution iw cfg context
 (ThreadRunning YieldExit[]body parent(ResumeBranch(void_scope_parent expected types following parent)rest))memory
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])local(ResumeBranch(void_scope_parent expected types following parent)rest))final ->
 thread_execution iw cfg context
 (ThreadRunning expected types(RegionDo(IfInstruction truth[][]body no)following)parent rest)memory
 (ThreadRunning expected types following parent rest)final.
Proof.
 intros iw cfg context expected types truth body no following parent rest memory local final Context Truth Body.
 eapply thread_execution_step;[eapply void_scope_entry;[exact Context|exact Truth]|].
 eapply thread_execution_trans;[exact Body|];apply thread_execution_once.
 exact(void_scope_exit iw cfg context expected types following parent local rest final Context).
Qed.
