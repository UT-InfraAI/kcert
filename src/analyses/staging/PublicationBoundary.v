(** Actual entry/exit for one member in a finite publication sequence. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace.
From Kcert.Analyses Require Import execution.ScopedRegionApplication staging.ScopedVoidEntry.
Import ListNotations.
Theorem successful_scoped_void_restores_parent : forall fuel iw cfg context condition arguments types operands body root memory local final,
 check_execution_context iw context=Returned tt->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (scoped_region_application condition arguments types operands[][]body[])root memory=Returned(local,final)->local=root.
Proof.
 intros fuel iw cfg context condition arguments types operands body root memory local final Context Execute.
 unfold scoped_region_application,eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
 destruct(lookup_scalar root condition)as[value|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 unfold bind_instruction_results in Execute.
 destruct(eval_runtime_if iw[]value _ _ memory)as[[values written]|reason| |reason|reason]eqn:Branch;
 cbn[bind_execution]in Execute;try discriminate.
 destruct values;cbn[bind_runtime_values bind_execution]in Execute;try discriminate.
 injection Execute as <- <-;reflexivity.
Qed.
Theorem actual_scoped_void_resume : forall iw cfg context expected types following root local rest memory,
 check_execution_context iw context=Returned tt->
 step_thread iw cfg context
  (ThreadRunning YieldExit[](RegionEnd YieldExit[])local(ResumeBranch(scoped_void_parent expected types following root)rest))memory=
 Returned(ThreadRunning expected types following root rest,memory).
Proof.
 intros;unfold step_thread;rewrite H;cbn[bind_execution exit_eqb lookup_bindings runtime_arguments_check].
 unfold resume_continuation,resume_parent,scoped_void_parent;
 cbn[resume_environment resume_results resume_exit resume_types resume_region bind_runtime_values bind_execution];reflexivity.
Qed.
Theorem actual_scoped_void_resume_has_no_access : forall iw cfg context expected types following root local rest memory,
 thread_access iw cfg context
  (ThreadRunning YieldExit[](RegionEnd YieldExit[])local(ResumeBranch(scoped_void_parent expected types following root)rest))memory=Returned None.
Proof. reflexivity. Qed.
