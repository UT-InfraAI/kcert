(** * Exact body execution with arbitrary empty-result parent frames.
    A parent can resume another loop. The exit kind, following region, and
    continuation are parameters, so this result applies inside a loop nest. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import memory.RankOneAccess base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.IterationControl.
Import ListNotations.
Open Scope Z_scope.

Definition empty_iteration_parent expected env following :=
  {|resume_exit:=expected;resume_types:=[];resume_results:=[];resume_region:=following;resume_environment:=env|}.
Definition empty_iteration_frame expected env following induction body index upper stride :=
  {|loop_parent:=empty_iteration_parent expected env following;loop_induction:=induction;loop_arguments:=[];
    loop_types:=[];loop_region:=body;loop_next_index:=index+stride;loop_upper:=upper;loop_step:=stride|}.
Lemma parametric_enter_loop_total : forall iw expected parent following rest induction body index upper stride,
  parent induction=None -> (index<upper -> signed_index_range iw (index+stride)) ->
  exists control,enter_loop iw (empty_iteration_parent expected parent following) induction [] [] body
    index upper stride [] rest=Returned control.
Proof.
  intros iw expected parent following rest induction body index upper stride Hfresh Hrange.
  unfold enter_loop;cbn [runtime_arguments_check];destruct (index <? upper) eqn:Eactive.
  - apply Z.ltb_lt in Eactive;pose proof (proj2 (signed_index_rangeb_spec _ _) (Hrange Eactive)) as Eupdate.
    rewrite Eupdate;cbn [bind_runtime_values empty_iteration_parent resume_environment].
    unfold bind_fresh;rewrite Hfresh;cbn [bind_execution bind_runtime_values];eexists;reflexivity.
  - unfold resume_parent;cbn [empty_iteration_parent resume_environment resume_results bind_runtime_values bind_execution];eexists;reflexivity.
Qed.
Lemma parametric_enter_loop_active_origin : forall iw expected parent following rest induction body index upper stride control,
  index<upper -> enter_loop iw (empty_iteration_parent expected parent following) induction [] [] body
    index upper stride [] rest=Returned control ->
  exists local,bind_fresh parent induction (ScalarBinding (make_bits iw Index index))=Returned local /\
    control=ThreadRunning YieldExit [] body local
      (ResumeLoop (empty_iteration_frame expected parent following induction body index upper stride) rest).
Proof.
  intros iw expected parent following rest induction body index upper stride control Hactive E.
  unfold enter_loop in E;cbn [runtime_arguments_check] in E;rewrite (proj2 (Z.ltb_lt _ _) Hactive) in E.
  destruct (signed_index_rangeb iw (index+stride));[|discriminate].
  cbn [empty_iteration_parent resume_environment bind_runtime_values] in E.
  destruct (bind_fresh parent induction (ScalarBinding (make_bits iw Index index))) as [local|r| |r|r] eqn:Ebind;
    cbn [bind_execution bind_runtime_values] in E;try discriminate.
  inversion E;subst control;exists local;auto.
Qed.
Theorem parametric_enter_loop_boundary : forall iw expected parent following rest induction body index upper stride control,
  upper<=index -> enter_loop iw (empty_iteration_parent expected parent following) induction [] [] body
    index upper stride [] rest=Returned control -> control=ThreadRunning expected [] following parent rest.
Proof.
  intros iw expected parent following rest induction body index upper stride control Hdone E.
  unfold enter_loop in E;cbn [runtime_arguments_check] in E;rewrite (proj2 (Z.ltb_ge _ _) Hdone) in E.
  unfold resume_parent in E;cbn [empty_iteration_parent resume_environment resume_results resume_exit resume_types resume_region
    bind_runtime_values bind_execution] in E;inversion E;reflexivity.
Qed.
Theorem serial_body_parametric_iteration : forall bound fuel iw cfg serial_context mapped_context expected first second following rest
    induction body index upper stride control memory final,
  check_execution_context iw serial_context=Returned tt -> check_execution_context iw mapped_context=Returned tt ->
  memory_global_domains memory -> environments_agree_below bound first second -> (induction<bound)%nat ->
  bounded_elementwise_region bound body -> index<upper ->
  (forall next,index<=next<upper -> signed_index_range iw (next+stride)) -> 0<stride ->
  enter_loop iw (empty_iteration_parent expected second following) induction [] [] body index upper stride [] rest=Returned control ->
  loop_region_body iw (iteration_parent first) induction [] [] body
    (eval_region_in_context fuel iw cfg serial_context) index [] memory=Returned ([],final) ->
  exists next,enter_loop iw (empty_iteration_parent expected second following) induction [] [] body
    (index+stride) upper stride [] rest=Returned next /\
    thread_execution iw cfg mapped_context control memory next final /\ memory_global_domains final.
Proof.
  intros bound fuel iw cfg serial_context mapped_context expected first second following rest induction body index upper stride control memory final
    Hserial Hmapped Hglobal Hagree Hid Hbody Hactive Hrange Hstride Econtrol Ebody.
  unfold loop_region_body in Ebody;cbn [iteration_parent resume_environment bind_runtime_values] in Ebody.
  destruct (bind_fresh first induction (ScalarBinding (make_bits iw Index index))) as [local|r| |r|r] eqn:Ebind;
    cbn [bind_execution bind_runtime_values] in Ebody;try discriminate.
  destruct (parametric_enter_loop_active_origin _ _ _ _ _ _ _ _ _ _ _ Hactive Econtrol) as [mapped [Emapped ->]].
  destruct (bounded_bind_fresh _ _ _ _ _ _ Hagree Hid Ebind) as [actual [Eactual Hagree_local]].
  rewrite Emapped in Eactual;inversion Eactual;subst actual.
  destruct (bounded_elementwise_region_correspondence_global fuel bound iw cfg serial_context mapped_context
    body local mapped memory final Hserial Hmapped Hglobal Hagree_local Hbody Ebody) as [Eiteration Hfinal].
  assert (Hnone:first induction=None).
  { unfold bind_fresh in Ebind;destruct (first induction);[discriminate|reflexivity]. }
  assert (Hmapped_none:second induction=None) by (rewrite <-(Hagree _ Hid);exact Hnone).
  destruct (parametric_enter_loop_total iw expected second following rest induction body (index+stride) upper stride
    Hmapped_none ltac:(intros Hnext;apply Hrange;lia)) as [next Enext].
  exists next;split;[exact Enext|];split;[|exact Hfinal].
  eapply eval_region_thread_execution;[exact Eiteration|].
  cbn [resume_continuation empty_iteration_frame loop_parent loop_induction loop_arguments loop_types
    loop_region loop_next_index loop_upper loop_step];exact Enext.
Qed.
