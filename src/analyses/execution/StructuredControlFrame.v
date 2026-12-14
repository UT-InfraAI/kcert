(** * Source membership and caller frames for residual structured execution.
    The invariant follows arbitrary nested branches and typed loops. A caller
    property must be stable when fresh SSA bindings extend its environment. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationControl execution.StructuredBindingFrame.
Import ListNotations.

Inductive structured_region_part : structured_region -> structured_region -> Prop :=
  | StructuredPartSelf : forall region,structured_region_part region region
  | StructuredPartNext : forall child instruction following,
      structured_region_part child following -> structured_region_part child (RegionDo instruction following)
  | StructuredPartLoop : forall child lower upper step induction arguments initial results types body following,
      structured_region_part child body -> structured_region_part child
        (RegionDo (ForInstruction lower upper step induction arguments initial results types body) following)
  | StructuredPartYes : forall child condition results types yes no following,
      structured_region_part child yes -> structured_region_part child
        (RegionDo (IfInstruction condition results types yes no) following)
  | StructuredPartNo : forall child condition results types yes no following,
      structured_region_part child no -> structured_region_part child
        (RegionDo (IfInstruction condition results types yes no) following).
Theorem structured_region_part_trans : forall middle root,
  structured_region_part middle root -> forall child,structured_region_part child middle -> structured_region_part child root.
Proof.
  intros middle root H;induction H;intros item Hitem.
  - exact Hitem.
  - apply StructuredPartNext;auto.
  - eapply StructuredPartLoop;auto.
  - eapply StructuredPartYes;auto.
  - eapply StructuredPartNo;auto.
Qed.
Lemma structured_region_part_next : forall instruction following root,
  structured_region_part (RegionDo instruction following) root -> structured_region_part following root.
Proof. intros;eapply structured_region_part_trans;[exact H|];constructor 2;constructor. Qed.
Lemma structured_region_part_loop : forall lower upper step induction arguments initial results types body following root,
  structured_region_part (RegionDo (ForInstruction lower upper step induction arguments initial results types body) following) root ->
  structured_region_part body root.
Proof. intros;eapply structured_region_part_trans;[exact H|];eapply StructuredPartLoop;constructor. Qed.
Lemma structured_region_part_branches : forall condition results types yes no following root,
  structured_region_part (RegionDo (IfInstruction condition results types yes no) following) root ->
  structured_region_part yes root /\ structured_region_part no root.
Proof. intros;split;eapply structured_region_part_trans;[exact H|eapply StructuredPartYes;constructor|exact H|eapply StructuredPartNo;constructor]. Qed.

Definition environment_frame_property (P:runtime_environment->Prop) :=
  forall before after,existing_bindings_preserved before after -> P before -> P after.
Fixpoint structured_continuation_frame root (P:runtime_environment->Prop) continuation : Prop :=
  match continuation with
  | FinishThread=>True
  | ResumeBranch parent rest=>structured_region_part (resume_region parent) root /\
      P (resume_environment parent) /\ structured_continuation_frame root P rest
  | ResumeLoop loop rest=>structured_region_part (loop_region loop) root /\
      structured_region_part (resume_region (loop_parent loop)) root /\
      P (resume_environment (loop_parent loop)) /\ structured_continuation_frame root P rest end.
Definition structured_control_frame root (P:runtime_environment->Prop) control : Prop :=
  match control with
  | ThreadFinished=>True
  | ThreadRunning _ _ region env continuation=>structured_region_part region root /\ P env /\
      structured_continuation_frame root P continuation end.

Lemma structured_resume_parent_frame : forall root P parent rest values active,
  environment_frame_property P -> structured_region_part (resume_region parent) root ->
  P (resume_environment parent) -> structured_continuation_frame root P rest ->
  resume_parent parent rest values=Returned active -> structured_control_frame root P active.
Proof.
  intros root P parent rest values active Hstable Hregion Henv Hrest E;unfold resume_parent in E.
  destruct (bind_runtime_values (resume_environment parent) (resume_results parent) values)
    as [local|reason| |reason|reason] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
  inversion E;subst;split;[exact Hregion|];split;[|exact Hrest].
  eapply Hstable;[eapply bind_runtime_values_preserves_existing;exact Ebind|exact Henv].
Qed.
Lemma structured_enter_loop_frame : forall root P iw parent induction arguments types body index upper step values rest active,
  environment_frame_property P -> structured_region_part body root -> structured_region_part (resume_region parent) root ->
  P (resume_environment parent) -> structured_continuation_frame root P rest ->
  enter_loop iw parent induction arguments types body index upper step values rest=Returned active ->
  structured_control_frame root P active.
Proof.
  intros root P iw parent induction arguments types body index upper step values rest active Hstable Hbody Hfollowing Henv Hrest E.
  unfold enter_loop in E;destruct (runtime_arguments_check iw types values);[|discriminate].
  destruct (index <? upper)%Z.
  - destruct (signed_index_rangeb iw (index+step));[|discriminate].
    destruct (bind_runtime_values (resume_environment parent) (induction::arguments)
      (ScalarBinding (make_bits iw Index index)::values)) as [local|reason| |reason|reason] eqn:Ebind;
      cbn [bind_execution] in E;try discriminate.
    inversion E;subst;split;[exact Hbody|];split.
    + eapply Hstable;[eapply bind_runtime_values_preserves_existing;exact Ebind|exact Henv].
    + cbn [structured_continuation_frame loop_region loop_parent];auto.
  - eapply structured_resume_parent_frame;eassumption.
Qed.
Lemma structured_resume_continuation_frame : forall root P iw continuation values active,
  environment_frame_property P -> structured_continuation_frame root P continuation ->
  resume_continuation iw continuation values=Returned active -> structured_control_frame root P active.
Proof.
  intros root P iw continuation values active Hstable Hcontinuation E;destruct continuation as [|parent rest|loop rest].
  - destruct values;cbn in E;try discriminate;inversion E;exact I.
  - destruct Hcontinuation as [Hfollowing [Henv Hrest]];eapply structured_resume_parent_frame;eassumption.
  - destruct Hcontinuation as [Hbody [Hfollowing [Henv Hrest]]];
    eapply structured_enter_loop_frame with (parent:=loop_parent loop) (body:=loop_region loop);eassumption.
Qed.
Lemma structured_begin_loop_frame : forall root P iw parent induction arguments types body lower upper step values rest active,
  environment_frame_property P -> structured_region_part body root -> structured_region_part (resume_region parent) root ->
  P (resume_environment parent) -> structured_continuation_frame root P rest ->
  begin_loop iw parent induction arguments types body lower upper step values rest=Returned active ->
  structured_control_frame root P active.
Proof.
  intros root P iw parent induction arguments types body lower upper step values rest active Hstable Hbody Hfollowing Henv Hrest E.
  unfold begin_loop in E;destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length (resume_results parent)) (length types));[|discriminate].
  destruct (scalar_arguments_check iw [Index;Index;Index] [lower;upper;step] && runtime_arguments_check iw types values);[|discriminate].
  destruct lower,upper,step;try discriminate.
  destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
  eapply structured_enter_loop_frame with (parent:=parent) (body:=body);eassumption.
Qed.
Lemma structured_begin_branch_frame : forall root P iw parent types yes no condition env rest active,
  structured_region_part yes root -> structured_region_part no root -> structured_region_part (resume_region parent) root ->
  P env -> P (resume_environment parent) -> structured_continuation_frame root P rest ->
  begin_branch iw parent types yes no condition env rest=Returned active -> structured_control_frame root P active.
Proof.
  intros root P iw parent types yes no condition env rest active Hyes Hno Hfollowing Henv Hparent Hrest E.
  unfold begin_branch in E;destruct (scalar_arguments_check iw [Integer W1] [condition]);[|discriminate].
  destruct condition as [ty bits|ty];[|discriminate];destruct (bits=?0)%Z;inversion E;subst;cbn;auto.
Qed.

Theorem structured_control_step_frame : forall root P iw cfg context control memory active final,
  environment_frame_property P -> check_execution_context iw context=Returned tt ->
  structured_control_frame root P control -> step_thread iw cfg context control memory=Returned (active,final) ->
  structured_control_frame root P active.
Proof.
  intros root P iw cfg context control memory active final Hstable Hcontext Hframe E.
  destruct control as [expected types region env rest|];[|unfold step_thread in E;rewrite Hcontext in E;discriminate].
  destruct Hframe as [Hregion [Henv Hrest]];destruct region as [kind ids|instruction following].
  - unfold step_thread in E;rewrite Hcontext in E;cbn [bind_execution] in E.
    destruct (exit_eqb kind expected);[|discriminate].
    destruct (lookup_bindings env ids) as [values|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    destruct (runtime_arguments_check iw types values);[|discriminate].
    destruct (resume_continuation iw rest values) as [next|reason| |reason|reason] eqn:Eresume;
      cbn [bind_execution] in E;try discriminate.
    inversion E;subst;eapply structured_resume_continuation_frame;eassumption.
  - pose proof (structured_region_part_next _ _ _ Hregion) as Hfollowing.
    destruct (primitive_instruction instruction) eqn:Hprimitive.
    + rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext) in E.
      destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory)
        as [[local state]|reason| |reason|reason] eqn:Einstruction;cbn [bind_execution] in E;try discriminate.
      inversion E;subst;split;[exact Hfollowing|];split;[|exact Hrest].
      eapply Hstable;[eapply structured_instruction_preserves_existing;exact Einstruction|exact Henv].
    + destruct instruction;cbn [primitive_instruction] in Hprimitive;try discriminate;
        unfold step_thread in E;rewrite Hcontext in E;cbn [bind_execution] in E.
      * destruct (lookup_scalar env condition) as [value|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (begin_branch _ _ _ _ _ _ _ _) as [next|reason| |reason|reason] eqn:Ebranch;
          cbn [bind_execution] in E;try discriminate.
        inversion E;subst;destruct (structured_region_part_branches _ _ _ _ _ _ _ Hregion) as [Hyes Hno].
        eapply structured_begin_branch_frame with (parent:={|resume_exit:=expected;resume_types:=types;
          resume_results:=results;resume_region:=following;resume_environment:=env|});[exact Hyes|exact Hno|exact Hfollowing|exact Henv|exact Henv|exact Hrest|exact Ebranch].
      * destruct (lookup_scalar env lower) as [lo|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_scalar env upper) as [hi|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_scalar env step) as [delta|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_bindings env initial) as [values|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
        destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [next|reason| |reason|reason] eqn:Eloop;
          cbn [bind_execution] in E;try discriminate.
        inversion E;subst;eapply structured_begin_loop_frame with (parent:={|resume_exit:=expected;resume_types:=types;
          resume_results:=results;resume_region:=following;resume_environment:=env|});[exact Hstable| |exact Hfollowing|exact Henv|exact Hrest|exact Eloop].
        eapply structured_region_part_loop;exact Hregion.
Qed.

Theorem parameter_environment_frame_property : forall parameters values,
  environment_frame_property (parameter_environment parameters values).
Proof. intros parameters values before after Hframe Henv;eapply parameter_environment_preserved;eassumption. Qed.
Theorem structured_initial_control_frame : forall root P env,
  P env -> structured_control_frame root P (initial_thread_control root env).
Proof. intros;split;[constructor|];split;[exact H|exact I]. Qed.

Theorem structured_execution_frame : forall iw cfg context control memory active final,
  check_execution_context iw context=Returned tt -> thread_execution iw cfg context control memory active final ->
  forall root P,environment_frame_property P -> structured_control_frame root P control -> structured_control_frame root P active.
Proof.
  intros iw cfg context control memory active final Hcontext Hrun;induction Hrun;intros root P Hstable Hframe.
  - exact Hframe.
  - apply IHHrun;[exact Hstable|];eapply structured_control_step_frame;eassumption.
Qed.
