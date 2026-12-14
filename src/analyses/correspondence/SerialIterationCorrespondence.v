(** * One serial iteration executes in its owning physical participant.
    Its parent bindings and saved continuation retain exact values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.IterationControl.
Import ListNotations.
Open Scope Z_scope.

Lemma void_enter_loop_total : forall iw parent induction body index upper stride,
  parent induction=None -> (index<upper -> signed_index_range iw (index+stride)) ->
  exists control,enter_loop iw (iteration_parent parent) induction [] [] body index upper stride [] FinishThread=Returned control.
Proof.
  intros iw parent induction body index upper stride Hfresh Hrange;unfold enter_loop;cbn [runtime_arguments_check].
  destruct (index <? upper) eqn:Eactive.
  - apply Z.ltb_lt in Eactive;rewrite (proj2 (signed_index_rangeb_spec _ _) (Hrange Eactive)).
    cbn [bind_runtime_values iteration_parent resume_environment];unfold bind_fresh;rewrite Hfresh;cbn [bind_execution bind_runtime_values];eexists;reflexivity.
  - unfold resume_parent;cbn [iteration_parent bind_runtime_values bind_execution];eexists;reflexivity.
Qed.
Lemma void_enter_loop_active_origin : forall iw parent induction body index upper stride control,
  index<upper -> enter_loop iw (iteration_parent parent) induction [] [] body index upper stride [] FinishThread=Returned control ->
  exists local,bind_fresh parent induction (ScalarBinding (make_bits iw Index index))=Returned local /\
    control=ThreadRunning YieldExit [] body local (ResumeLoop (iteration_resume parent induction body index upper stride) FinishThread).
Proof.
  intros iw parent induction body index upper stride control Hactive E;unfold enter_loop in E;cbn [runtime_arguments_check] in E.
  rewrite (proj2 (Z.ltb_lt _ _) Hactive) in E;destruct (signed_index_rangeb iw (index+stride));[|discriminate].
  cbn [iteration_parent resume_environment bind_runtime_values] in E.
  destruct (bind_fresh parent induction (ScalarBinding (make_bits iw Index index))) as [local|r| |r|r] eqn:Elocal;
    cbn [bind_execution bind_runtime_values] in E;try discriminate.
  inversion E;subst control;exists local;split;reflexivity.
Qed.

Theorem serial_body_mapped_iteration : forall bound fuel iw cfg serial_context mapped_context first second induction body index upper stride
    control memory final,
  check_execution_context iw serial_context=Returned tt -> check_execution_context iw mapped_context=Returned tt ->
  memory_global_domains memory -> environments_agree_below bound first second -> (induction<bound)%nat ->
  bounded_elementwise_region bound body -> index<upper ->
  (forall next, index<=next<upper -> signed_index_range iw (next+stride)) ->
  0<stride -> enter_loop iw (iteration_parent second) induction [] [] body index upper stride [] FinishThread=Returned control ->
  loop_region_body iw (iteration_parent first) induction [] [] body (eval_region_in_context fuel iw cfg serial_context)
    index [] memory=Returned ([],final) ->
  exists next,enter_loop iw (iteration_parent second) induction [] [] body (index+stride) upper stride [] FinishThread=Returned next /\
    thread_execution iw cfg mapped_context control memory next final /\ memory_global_domains final.
Proof.
  intros bound fuel iw cfg serial_context mapped_context first second induction body index upper stride control memory final
    Hserial Hmapped Hglobal Hagree Hid Hbody Hactive Hrange Hstride Econtrol Ebody.
  unfold loop_region_body in Ebody;cbn [iteration_parent resume_environment bind_runtime_values] in Ebody.
  destruct (bind_fresh first induction (ScalarBinding (make_bits iw Index index))) as [local|r| |r|r] eqn:Ebind;
    cbn [bind_execution bind_runtime_values] in Ebody;try discriminate.
  destruct (void_enter_loop_active_origin _ _ _ _ _ _ _ _ Hactive Econtrol) as [mapped [Emapped ->]].
  destruct (bounded_bind_fresh _ _ _ _ _ _ Hagree Hid Ebind) as [actual [Eactual Hagree_local]].
  rewrite Emapped in Eactual;inversion Eactual;subst actual.
  destruct (bounded_elementwise_region_correspondence_global fuel bound iw cfg serial_context mapped_context body local mapped memory final
    Hserial Hmapped Hglobal Hagree_local Hbody Ebody) as [Eiteration Hfinal].
  assert (Hnone:first induction=None).
  { unfold bind_fresh in Ebind;destruct (first induction);[discriminate|reflexivity]. }
  assert (Hmapped_none:second induction=None) by (rewrite <-(Hagree _ Hid);exact Hnone).
  destruct (void_enter_loop_total iw second induction body (index+stride) upper stride Hmapped_none
    ltac:(intros Hnext;apply Hrange;lia)) as [next Enext].
  exists next;split;[exact Enext|];split;[|exact Hfinal].
  eapply eval_region_thread_execution;[exact Eiteration|].
  cbn [resume_continuation iteration_resume loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index loop_upper loop_step];exact Enext.
Qed.
