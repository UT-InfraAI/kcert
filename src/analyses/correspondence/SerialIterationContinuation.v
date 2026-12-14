(** * Exact iteration execution with a saved following region.
    An empty-result loop restores its parent bindings at the boundary.
    The following region does not execute in these theorems. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.IterationControl execution.ParametricIterationContinuation.
Import ListNotations.
Open Scope Z_scope.

Definition iteration_parent_continuation env following :=
  {|resume_exit:=ReturnExit;resume_types:=[];resume_results:=[];
    resume_region:=following;resume_environment:=env|}.
Definition iteration_resume_continuation env following induction body index upper stride :=
  {|loop_parent:=iteration_parent_continuation env following;loop_induction:=induction;
    loop_arguments:=[];loop_types:=[];loop_region:=body;
    loop_next_index:=index+stride;loop_upper:=upper;loop_step:=stride|}.

Lemma continuation_enter_loop_total : forall iw parent following rest induction body index upper stride,
  parent induction=None -> (index<upper -> signed_index_range iw (index+stride)) ->
  exists control,enter_loop iw (iteration_parent_continuation parent following)
    induction [] [] body index upper stride [] rest=Returned control.
Proof. intros;eapply parametric_enter_loop_total;eassumption. Qed.

Lemma continuation_enter_loop_active_origin : forall iw parent following rest induction body index upper stride control,
  index<upper -> enter_loop iw (iteration_parent_continuation parent following)
    induction [] [] body index upper stride [] rest=Returned control ->
  exists local,bind_fresh parent induction (ScalarBinding (make_bits iw Index index))=Returned local /\
    control=ThreadRunning YieldExit [] body local
      (ResumeLoop (iteration_resume_continuation parent following induction body index upper stride) rest).
Proof. intros;eapply parametric_enter_loop_active_origin;eassumption. Qed.

Theorem continuation_enter_loop_boundary : forall iw parent following rest induction body index upper stride control,
  upper<=index -> enter_loop iw (iteration_parent_continuation parent following)
    induction [] [] body index upper stride [] rest=Returned control ->
  control=ThreadRunning ReturnExit [] following parent rest.
Proof. intros;eapply parametric_enter_loop_boundary;eassumption. Qed.

Theorem serial_body_mapped_iteration_continuation : forall bound fuel iw cfg serial_context mapped_context
    first second following rest induction body index upper stride control memory final,
  check_execution_context iw serial_context=Returned tt -> check_execution_context iw mapped_context=Returned tt ->
  memory_global_domains memory -> environments_agree_below bound first second -> (induction<bound)%nat ->
  bounded_elementwise_region bound body -> index<upper ->
  (forall next,index<=next<upper -> signed_index_range iw (next+stride)) ->
  0<stride -> enter_loop iw (iteration_parent_continuation second following)
    induction [] [] body index upper stride [] rest=Returned control ->
  loop_region_body iw (iteration_parent first) induction [] [] body
    (eval_region_in_context fuel iw cfg serial_context) index [] memory=Returned ([],final) ->
  exists next,enter_loop iw (iteration_parent_continuation second following)
    induction [] [] body (index+stride) upper stride [] rest=Returned next /\
    thread_execution iw cfg mapped_context control memory next final /\ memory_global_domains final.
Proof.
  intros bound fuel iw cfg serial_context mapped_context first second following rest induction body index upper stride control memory final.
  intros;eapply (serial_body_parametric_iteration bound fuel iw cfg serial_context mapped_context ReturnExit
    first second following rest induction body index upper stride control memory final);eassumption.
Qed.
