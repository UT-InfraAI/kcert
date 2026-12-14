(** Assembly: real entry into a scoped publication, including the
    actual two branch transitions and the exact captured-value resume. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.ScopedRegionApplication.
Import ListNotations.
Definition scoped_void_parent expected types following root:region_resume:=
 {|resume_exit:=expected;resume_types:=types;resume_results:=[];resume_region:=following;resume_environment:=root|}.
Theorem actual_scoped_void_entry : forall iw cfg context condition arguments input_types operands body expected types following root local rest values memory,
 check_execution_context iw context=Returned tt->lookup_scalar root condition=Returned(Bits(Integer W1)1%Z)->
 lookup_bindings root operands=Returned values->runtime_arguments_check iw input_types values=true->
 bind_runtime_values root arguments values=Returned local->
 thread_execution iw cfg context
  (ThreadRunning expected types(RegionDo(scoped_region_application condition arguments input_types operands[][]body[])following)root rest)memory
  (ThreadRunning YieldExit[]body local(ResumeBranch(scoped_void_parent expected types following root)rest))memory.
Proof.
 intros iw cfg context condition arguments input_types operands body expected types following root local rest values memory
 Context Condition Values Typed Bind.
 set(outer:=scoped_void_parent expected types following root).
 set(alias:={|resume_exit:=YieldExit;resume_types:=[];resume_results:=arguments;resume_region:=body;resume_environment:=root|}).
 eapply thread_execution_step with(middle:=ThreadRunning YieldExit[]
  (RegionDo(scoped_value_alias condition arguments input_types operands)body)root(ResumeBranch outer rest))(next_memory:=memory).
 - unfold step_thread,scoped_region_application;rewrite Context;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
   unfold begin_branch;rewrite scoped_true_scalar_check;reflexivity.
 - eapply thread_execution_step with(middle:=ThreadRunning YieldExit input_types(RegionEnd YieldExit operands)root
    (ResumeBranch alias(ResumeBranch outer rest)))(next_memory:=memory).
   + unfold step_thread,scoped_value_alias;rewrite Context;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
     unfold begin_branch;rewrite scoped_true_scalar_check;reflexivity.
   + eapply thread_execution_step with(middle:=ThreadRunning YieldExit[]body local(ResumeBranch outer rest))(next_memory:=memory).
     * unfold step_thread;rewrite Context;cbn[bind_execution exit_eqb];rewrite Values;cbn[bind_execution];rewrite Typed.
       unfold alias;cbn[resume_continuation];unfold resume_parent;cbn[resume_environment resume_results resume_exit resume_types resume_region bind_execution].
       rewrite Bind;reflexivity.
     * constructor.
Qed.
